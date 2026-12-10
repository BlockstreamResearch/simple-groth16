(** * [main]'s run: what acceptance implies

    main = comp w_in (comp (pair M B) unit), with M (path 211) = comp @O (comp (pair (comp main_setup main_final)
    n10965) unit) ([main_check]) and B (path 212) the binding of the public input to the transaction
    (comp (pair n10970 @OO) n10974, with [sig_all_hash], which the model lacks: M7b).  [main_with B] is main for
    any binding term B; once the model has [sig_all_hash], main = [main_with] its binding by reflexivity, as for
    the cuts [main_setup] and [main_final].

    w_in's value is (the 17 input words, a word for the binding): [input_of W] with [words_ok W], an assumption on
    its type like [leaves_typed].  [main_impl]: a run of [main_with B] that succeeds has −A, C on E and B on E',
    the public input below r, the committed words below 2^254 (a_c, every committed leaf's a ([leaf_low]), Q's
    80 words), the identity [combine_rels] of the relations at z = Q'(z^2) z M(z) in F_p, r =
    SHA(transcript) and z = SHA(r, Q). *)

From Stdlib Require Import List ZArith Lia String.
From Common Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Term.
From BN254 Require Import Arith.Constants Arith.Blocks Cert.Zp.
From BN254 Require Import Pairing.Relations Generated.Functions Generated.MainLoop Generated.MainSetup Generated.MainFinal Generated.MainRange.
From BN254 Require Import Functions.Words Main.Loop Main.LoopInv Main.Values Main.Setup Main.Start Main.SetupChecks Main.SetupEnd Main.FinalMain Main.Range.
Import ListNotations. Open Scope Z_scope.

Definition w_in : term := Witness "w_in".
Definition main_body : term := Comp (Pair (Comp main_setup main_final) n10965) Unit.
Definition main_check : term := Comp (Take Iden) main_body.
Definition main_with (B : term) : term := Comp w_in (Comp (Pair main_check B) Unit).

(** What a run of main's check on its words that succeeds has. *)
Definition impl_spec (W : nat -> Z) (w : env) (Qw : nat -> Z) : Prop :=
  (on_g1 (fe (W 1%nat)) (fe (W 2%nat)) /\ on_g2 (fe (W 3%nat), fe (W 4%nat)) (fe (W 5%nat), fe (W 6%nat)) /\
   on_g1 (fe (W 7%nat)) (fe (W 8%nat))) /\
  W 0%nat < FR /\
  Forall (fun x => x < 2 ^ 254) [W 9%nat; W 10%nat; W 11%nat; W 12%nat; W 13%nat; W 14%nat] /\
  (forall n, (n < 88)%nat -> leaf_low w n) /\
  (forall j, (j < 80)%nat -> Qw j < 2 ^ 254) /\
  (exists X, 0 <= X < 2 ^ 256 /\ fe X = fe (W 0%nat) mod p /\
     let z := fe (W 16%nat) in let r := fe (W 15%nat) in
     eqp (combine_rels (num_ring z) (relations (num_ring z) (main_values W w X) LINES COMMIT) (parities COMMIT) r)
         (qz_at z Qw * (z * (z ^ 12 - 18 * z ^ 6 + 82)))) /\
  (exists h0 h, eval w n1488 (input_of W) = Some h0 /\ fold_left (tstep w) ksteps (Some h0) = Some h /\
     sha_finalize h = Some (encode 8 (W 15%nat))) /\
  (exists Q, eval w wq VUnit = Some Q /\
     match z_ctx (encode 8 (W 15%nat)) Q with Some c => sha_finalize c | None => None end = Some (encode 8 (W 16%nat))).

Theorem check_impl W Qw w u :
  words_ok W -> leaves_typed w -> (forall j, 0 <= Qw j < 2 ^ 256) -> eval w wq VUnit = Some (q_value Qw) ->
  eval w main_body (input_of W) = Some u -> impl_spec W w Qw.
Proof.
  intros HW Ht HQ Hq Hu. unfold main_body in Hu. cbn [eval] in Hu.
  destruct (eval w main_setup (input_of W)) as [a|] eqn:Ea; [|discriminate Hu].
  destruct (eval w main_final a) as [u1|] eqn:Ef; [|discriminate Hu].
  destruct (eval w n10965 (input_of W)) as [u2|] eqn:Er; [|discriminate Hu].
  split; [exact (main_on_curve W w a HW Ea)|].
  split; [exact (main_range W w u2 HW Er)|].
  split.
  { destruct (setup_start w _ a Ea) as (ac & _ & _ & _ & _ & Hac & Htop & _).
    cbn [input_of] in Hac. subst ac. unfold w2 in Htop.
    apply (TOP2_correct w); [|exact Htop]. repeat apply Forall_cons; try apply Forall_nil; apply HW; lia. }
  destruct (main_final_identity W w a u1 Qw HW Ht HQ Hq Ea Ef) as [HQl HId].
  destruct (main_final_hashes W w a u1 HW Ht Ea Ef) as [Hlow Hh].
  split; [exact Hlow|]. split; [exact HQl|]. split; [exact HId|]. exact Hh.
Qed.

Theorem main_impl W e Qw w B u :
  words_ok W -> leaves_typed w -> w "w_in"%string = Some (VPair (input_of W) e) ->
  (forall j, 0 <= Qw j < 2 ^ 256) -> eval w wq VUnit = Some (q_value Qw) ->
  eval w (main_with B) VUnit = Some u -> impl_spec W w Qw.
Proof.
  intros HW Ht Hw HQ Hq Hu. unfold main_with, main_check, w_in in Hu. cbn [eval] in Hu. rewrite Hw in Hu.
  cbn [eval] in Hu.
  destruct (eval w main_body (input_of W)) as [u1|] eqn:Eb; [|try destruct (eval w B _); discriminate Hu].
  exact (check_impl W Qw w u1 HW Ht HQ Hq Eb).
Qed.
