(** * The deployed verifier, run inside the model

    [Generated/Verifier.v] is the closed export [build/proofs/groth16_verifier.simpl] (the raw part
    of the contract, the one its CMR commits to), translated; [Generated/Witness.v] holds the
    fixture's witness and the differential test's cases ([proofs/groth16-bn254/fixtures/multiplier]).

    These are runs, not proofs about every input: they check the level-0 model (the semantics,
    the jets, SHA-256 and the translation) against rust-simplicity on the real program.  If the
    model were wrong, a proof about it would be about the wrong program.  [just prove-run]
    checks this file; it takes several minutes. *)

From Stdlib Require Import ZArith String List Bool.
From Common Require Import Simplicity.Value Simplicity.Term.
From BN254 Require Import Generated.Verifier Generated.Witness.
Import ListNotations.

Definition run (main hints : value) : bool :=
  match eval (fun _ => None) export (VPair main hints) with
  | Some VUnit => true
  | _ => false
  end.

(** The witness of the fixture proof is accepted, as the Bit Machine accepts it. *)
Example fixture_accepted : run MAIN HINTS = true.
Proof. vm_compute. reflexivity. Qed.

(** Every case of the differential test whose binding holds: the model accepts exactly the
    proofs arkworks and simple-groth16's Python verifier accept.  The list names any case where
    it does not. *)
Definition disagreements : list string :=
  map (fun '(name, _, _, _) => name)
      (filter (fun '(_, ok, main, hints) => negb (Bool.eqb (run main hints) ok)) cases).

Example cases_agree : disagreements = [].
Proof. vm_compute. reflexivity. Qed.
