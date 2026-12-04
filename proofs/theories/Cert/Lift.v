(** * A term read through a pair: the export's terms from main's

    The export is main's check with the witness nodes read from its input instead: where main's term t reads v,
    the export's t' reads (v, H), H the hints.  [lift tb t t'] checks (by computation) that t' is t so changed:
    t' = [Take t]; [Comp]/[Pair] congruence (the second part of a [Comp] reads t's own values, so it is the same
    term), or [Comp (Pair s' (Drop Iden)) u'] (the hints passed along to u'); [Witness n] read as [Drop q], (n, q)
    in the table [tb].  [lift_ok]: on an env whose witness n is q of H, eval t' (v, H) = eval t v.
    [wfree t]: t has no witness nodes, so its value does not depend on the env ([wfree_eval]). *)

From Stdlib Require Import List ZArith String Bool.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
Import ListNotations.

Definition jet_eq_dec (a b : jet) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Fixpoint term_eqb (a b : term) : bool :=
  match a, b with
  | Iden, Iden | Unit, Unit => true
  | InjL x, InjL y | InjR x, InjR y | Take x, Take y | Drop x, Drop y => term_eqb x y
  | Comp x1 x2, Comp y1 y2 | Case x1 x2, Case y1 y2 | Pair x1 x2, Pair y1 y2 => term_eqb x1 y1 && term_eqb x2 y2
  | Jet j, Jet k => if jet_eq_dec j k then true else false
  | Const k x, Const l y => Nat.eqb k l && Z.eqb x y
  | Witness n, Witness m => String.eqb n m
  | _, _ => false
  end.

Lemma term_eqb_eq a b : term_eqb a b = true -> a = b.
Proof.
  revert b; induction a; intros []; cbn [term_eqb]; intros H; try discriminate H;
    repeat match goal with
           | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
           | IH : forall b, term_eqb ?x b = true -> ?x = b, H : term_eqb ?x _ = true |- _ => apply IH in H; subst
           end; try reflexivity.
  - destruct (jet_eq_dec j j0); [subst; reflexivity | discriminate H].
  - apply Nat.eqb_eq in H. apply Z.eqb_eq in H0. subst. reflexivity.
  - apply String.eqb_eq in H. subst. reflexivity.
Qed.

Fixpoint wfree (t : term) : bool :=
  match t with
  | Witness _ => false
  | InjL s | InjR s | Take s | Drop s => wfree s
  | Comp s u | Case s u | Pair s u => wfree s && wfree u
  | _ => true
  end.

Lemma wfree_eval w w' t a : wfree t = true -> eval w t a = eval w' t a.
Proof.
  revert a; induction t; intros a H; cbn [wfree] in H; cbn [eval]; try reflexivity;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H end.
  - rewrite IHt by exact H. reflexivity.
  - rewrite IHt by exact H. reflexivity.
  - destruct a; try reflexivity. apply IHt, H.
  - destruct a; try reflexivity. apply IHt, H.
  - rewrite IHt1 by exact H. destruct (eval w' t1 a); [apply IHt2, H0 | reflexivity].
  - destruct a as [| | | x c]; try reflexivity. destruct x; try reflexivity; [apply IHt1, H | apply IHt2, H0].
  - rewrite IHt1, IHt2 by assumption. reflexivity.
  - discriminate H.
Qed.

Fixpoint lookup (tb : list (string * term)) (n : string) : option term :=
  match tb with
  | [] => None
  | (m, q) :: tb' => if String.eqb n m then Some q else lookup tb' n
  end.

Fixpoint lift (tb : list (string * term)) (t t' : term) {struct t'} : bool :=
  match t' with
  | Take t0 => term_eqb t t0
  | Comp s' u' =>
      match t with
      | Comp s u =>
          (lift tb s s' && term_eqb u u') ||
          match s' with Pair s1 (Drop Iden) => lift tb s s1 && lift tb u u' | _ => false end
      | _ => false
      end
  | Pair s' u' => match t with Pair s u => lift tb s s' && lift tb u u' | _ => false end
  | Drop q =>
      match t with
      | Witness n => match lookup tb n with Some q0 => term_eqb q q0 | None => false end
      | _ => false
      end
  | Unit => match t with Unit => true | _ => false end
  | _ => false
  end.

Lemma lift_ok tb w H : forall t' t, lift tb t t' = true ->
  (forall n q, lookup tb n = Some q -> w n = eval w q H) ->
  forall v, eval w t' (VPair v H) = eval w t v.
Proof.
  fix IH 1. intros t' t Hl Hw v. destruct t' as [| | | |t0|q|s' u'| |s' u'| | |]; cbn [lift] in Hl; try discriminate Hl.
  - destruct t; try discriminate Hl; reflexivity.
  - cbn [eval]. apply term_eqb_eq in Hl. subst. reflexivity.
  - destruct t; try discriminate Hl. destruct (lookup tb name) as [q0|] eqn:Eq; [|discriminate Hl].
    apply term_eqb_eq in Hl. subst. cbn [eval]. symmetry. exact (Hw _ _ Eq).
  - destruct t as [| | | | | |s u| | | | |]; try discriminate Hl. apply orb_prop in Hl. destruct Hl as [Hl|Hl].
    + apply andb_prop in Hl. destruct Hl as [Hs Hu]. apply term_eqb_eq in Hu. subst.
      cbn [eval]. rewrite (IH s' s Hs Hw v). reflexivity.
    + destruct s' as [| | | | | | | |s1 b| | |]; try discriminate Hl.
      destruct b as [| | | | |b| | | | | |]; try discriminate Hl. destruct b; try discriminate Hl.
      apply andb_prop in Hl. destruct Hl as [Hs Hu].
      cbn [eval]. rewrite (IH s1 s Hs Hw v). destruct (eval w s v) as [b|]; [|reflexivity].
      exact (IH u' u Hu Hw b).
  - destruct t as [| | | | | | | |s u| | |]; try discriminate Hl. apply andb_prop in Hl. destruct Hl as [Hs Hu].
    cbn [eval]. rewrite (IH s' s Hs Hw v), (IH u' u Hu Hw v). reflexivity.
Qed.

(** The table of the witness nodes of t read as [Drop q] in t', by the same alignment. *)
Fixpoint collect (t t' : term) {struct t'} : list (string * term) :=
  match t, t' with
  | Witness n, Drop q => [(n, q)]
  | Comp s u, Comp s' u' => collect s s' ++ collect u u' ++
      match s' with Pair s1 (Drop Iden) => collect s s1 | _ => [] end
  | Pair s u, Pair s' u' => collect s s' ++ collect u u'
  | _, _ => []
  end.
