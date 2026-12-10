(** * The export: main's check with the hints as its witness

    [Generated/Verifier.v]'s [export : (main, hints) -> 1] ([tools/export.py]) is main's check [main_body]
    ([Main/Impl.v]) with its 89 witness nodes (the loop's 88 leaves [wl_i] and Q's [wq]) read from the hints:
    [export_lift] checks it by computation ([Cert/Lift.v]), with the table [TB] of the reads taken from the two
    terms ([collect]).  [henv H]: main's witness that the hints H stand for (witness n is q of H, (n, q) in [TB]).
    [export_main]: on any env, the export on (m, H) is [main_body] on m with the witness [henv H].
    [export_impl]: so a run of the export that succeeds on main's words and hints (L, Q) has what [main_impl]
    states ([impl_spec]), of main's run on its words with the witness [henv (L, Q)]. *)

From Stdlib Require Import List ZArith String.
From Groth16 Require Import Simplicity.Value Simplicity.Term Cert.Lift.
From Groth16 Require Import Generated.MainSetup Generated.MainFinal Generated.MainRange.
From Groth16 Require Import Main.Values Main.Start Main.FinalMain Main.Impl.
From Groth16 Require Generated.Verifier.
Import ListNotations. Open Scope Z_scope.

Definition export : term := Generated.Verifier.export.

Definition TB : list (string * term) := Eval vm_compute in collect main_body export.

Lemma export_lift : lift TB main_body export = true.
Proof. vm_compute. reflexivity. Qed.

Lemma export_wfree : wfree export = true.
Proof. vm_compute. reflexivity. Qed.

Lemma TB_wfree : forallb (fun e => wfree (snd e)) TB = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lookup_wfree tb n q : forallb (fun e => wfree (snd e)) tb = true -> lookup tb n = Some q -> wfree q = true.
Proof.
  induction tb as [|[m q0] tb IH]; cbn [lookup forallb snd]; intros Hf Hl; [discriminate Hl|].
  apply andb_prop in Hf. destruct Hf as [H0 Hf].
  destruct (String.eqb n m); [injection Hl as <-; exact H0 | exact (IH Hf Hl)].
Qed.

(** Main's witness that the hints H stand for. *)
Definition henv (H : value) : env :=
  fun n => match lookup TB n with Some q => eval (fun _ => None) q H | None => None end.

Theorem export_main w m H : eval w export (VPair m H) = eval (henv H) main_body m.
Proof.
  rewrite (wfree_eval w (henv H) export _ export_wfree).
  apply (lift_ok TB (henv H) H export main_body export_lift).
  intros n q Hq. unfold henv. rewrite Hq. apply wfree_eval. exact (lookup_wfree TB n q TB_wfree Hq).
Qed.

Lemma henv_wq L Q : eval (henv (VPair L Q)) wq VUnit = Some Q.
Proof. reflexivity. Qed.

Theorem export_impl W L Qw w u :
  words_ok W -> leaves_typed (henv (VPair L (q_value Qw))) -> (forall j, 0 <= Qw j < 2 ^ 256) ->
  eval w export (VPair (input_of W) (VPair L (q_value Qw))) = Some u ->
  impl_spec W (henv (VPair L (q_value Qw))) Qw.
Proof.
  intros HW Ht HQ Hu. rewrite export_main in Hu.
  exact (check_impl W Qw _ u HW Ht HQ (henv_wq L (q_value Qw)) Hu).
Qed.
