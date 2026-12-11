(** * Guards through a call's arguments

    [IR.guards] lifts the [BTop2] checks of [BComp a c]'s second part to its input only when a is a path.
    [guardsp] also lifts them when a packs paths ([BPair]s of [BPath]s, and other parts it does not
    follow): a function called on arguments, as [QCHUNK] on (((qz, z^16), z^2 .. z^14), the chunk of Q),
    checks words of the caller's input.  [resolve a g]: the input's path that a's result has at g. *)

From Stdlib Require Import Bool List ZArith Lia String.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BN254 Require Import Cert.IR.
Import ListNotations.

Fixpoint resolve (a : blk) (g : list bool) : option (list bool) :=
  match a with
  | BPath p => Some (p ++ g)
  | BPair x y => match g with b :: g' => resolve (if b then y else x) g' | [] => None end
  | _ => None
  end.

Lemma resolve_sound w a : forall g p v x,
  resolve a g = Some p -> eval w (compile a) v = Some x -> get_path g x = get_path p v.
Proof.
  induction a; intros g p0 v x Hr He; cbn [resolve compile] in *; try discriminate Hr.
  - injection Hr as <-. rewrite eval_at_path in He. destruct (get_path p v) as [u|] eqn:Ep; [|discriminate].
    cbn [eval] in He. injection He as <-. rewrite get_path_app, Ep. reflexivity.
  - destruct g as [|b g]; [discriminate Hr|]. cbn [eval] in He.
    destruct (eval w (compile a1) v) as [x1|] eqn:E1; [|discriminate].
    destruct (eval w (compile a2) v) as [x2|] eqn:E2; [|discriminate]. injection He as <-.
    cbn [get_path]. destruct b; [eapply IHa2 | eapply IHa1]; eassumption.
Qed.

Fixpoint guardsp (b : blk) : list (list bool) :=
  match b with
  | BTop2 q => [q]
  | BPair a c => guardsp a ++ guardsp c
  | BComp a c => guardsp a ++ flat_map (fun g => match resolve a g with Some q => [q] | None => [] end) (guardsp c)
  | _ => []
  end.

Lemma guardsp_sound w b : forall v r,
  eval w (compile b) v = Some r -> Forall (below_254 v) (guardsp b).
Proof.
  induction b; intros v r He; cbn [guardsp compile] in *; try apply Forall_nil.
  - cbn [eval] in He. destruct (eval w (compile b1) v) as [x|] eqn:E1; [|discriminate].
    destruct (eval w (compile b2) v) as [y|] eqn:E2; [|discriminate].
    apply Forall_app. split; [eapply IHb1 | eapply IHb2]; eassumption.
  - cbn [eval] in He. destruct (eval w (compile b1) v) as [x|] eqn:E1; [|discriminate].
    apply Forall_app. split; [eapply IHb1; exact E1|].
    pose proof (IHb2 x r He) as Hc. apply Forall_flat_map. eapply Forall_impl; [|exact Hc].
    intros g Hg. destruct (resolve b1 g) as [q|] eqn:Er; [|apply Forall_nil].
    constructor; [|apply Forall_nil]. intros X Hq HX. apply Hg; [|exact HX].
    rewrite (resolve_sound w b1 g q v x Er E1). exact Hq.
  - constructor; [|constructor]. intros X Hq HX.
    apply (top2_check_succeeds w q v X Hq HX). unfold succeeds. congruence.
Qed.

(** A check that succeeds, on an input matching A: its input matches A with the guarded words below 2^254,
    and its facts hold. *)
Corollary cfacts_guarded rho w ir F A Fs v r :
  compile ir = F -> cfacts ir (fold_right tighten A (guardsp ir)) = Some Fs -> matches rho v A ->
  eval w F v = Some r -> Forall (fact_ok rho) Fs.
Proof.
  intros <- Hc Hm He. pose proof (matches_tighten_all rho _ v A Hm (guardsp_sound w ir v r He)) as Ht.
  exact (cfacts_sound rho w ir _ Fs v r Hc Ht He).
Qed.

(** * Parts of the input a term does not read

    A value no [aval] describes (a SHA context) can be replaced by [VUnit] where the check does not read it. *)

(** [setp q u v]: v with its component at q replaced by u. *)
Fixpoint setp (q : list bool) (u v : value) : value :=
  match q with
  | [] => u
  | b :: q' => match v with VPair x y => if b then VPair x (setp q' u y) else VPair (setp q' u x) y | _ => v end
  end.

(** [noread q t]: t, on its input, never reads the component at q (it reads its input only through
    projections, a [Comp]'s first part and a [Pair]'s two parts). *)
Fixpoint noread (q : list bool) (t : term) : bool :=
  match t with
  | Unit | Witness _ => true
  | Const _ _ => match q with [] => false | _ => true end
  | Comp a _ => noread q a
  | Pair a c => noread q a && noread q c
  | InjL a | InjR a => noread q a
  | Take u => match q with false :: q' => noread q' u | true :: _ => true | [] => false end
  | Drop u => match q with true :: q' => noread q' u | false :: _ => true | [] => false end
  | _ => false
  end.

Lemma noread_sound w t : forall q u v, noread q t = true -> eval w t (setp q u v) = eval w t v.
Proof.
  induction t as [| | t IH | t IH | t IH | t IH | a IHa b IHb | a IHa b IHb | a IHa b IHb | j | k x | n];
    intros q u v H; cbn [noread] in H; try discriminate H.
  - reflexivity.
  - cbn [eval]. rewrite IH by exact H. reflexivity.
  - cbn [eval]. rewrite IH by exact H. reflexivity.
  - destruct q as [|[|] q]; try discriminate H; destruct v; cbn [setp eval]; try reflexivity; apply IH, H.
  - destruct q as [|[|] q]; try discriminate H; destruct v; cbn [setp eval]; try reflexivity; apply IH, H.
  - cbn [eval]. rewrite IHa by exact H. reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. cbn [eval]. rewrite IHa, IHb by assumption. reflexivity.
  - destruct q as [|b q]; [discriminate H|]. destruct v; try reflexivity. cbn [setp]. destruct b; reflexivity.
  - reflexivity.
Qed.
