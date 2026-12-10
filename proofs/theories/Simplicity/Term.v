(** * Simplicity programs and what they compute

    The nine combinators of Simplicity, the jets, word constants, and witness nodes, with
    Simplicity's denotational semantics: a program denotes a function from its input to its
    output that may fail.  [eval w t a] is [Some b] when [t] maps [a] to [b], and [None] when
    the program fails (a [verify] jet on 0), with [w] the values of the witness nodes.

    This is the semantics of BlockstreamResearch/simplicity [Coq/Simplicity/Core.v] (with the
    failure of its [Alg.v]), written untyped: a value of the wrong shape makes [eval] fail
    instead of being ruled out by a type.  On a well-typed program and input (and Simplicity
    accepts no other) the two agree.  An ill-typed input can only make [eval] fail, so a
    theorem "if [eval] succeeds then ..." loses nothing by being stated untyped: it covers
    every input, typed or not.

    Out of the model: the Bit Machine's resource limits and the spend's budget.  They can only
    make a program fail where [eval] succeeds, never the other way round. *)

From Stdlib Require Import ZArith String.
From Groth16 Require Import Simplicity.Value Simplicity.Jets.

Inductive term : Type :=
| Iden
| Unit
| InjL (t : term)
| InjR (t : term)
| Take (t : term)
| Drop (t : term)
| Comp (s t : term)
| Case (s t : term)
| Pair (s t : term)
| Jet (j : jet)
| Const (k : nat) (x : Z)  (* the word x of 2^k bits *)
| Witness (name : string).

(** The values of the witness nodes, by name. *)
Definition env := string -> option value.

Fixpoint eval (w : env) (t : term) (a : value) {struct t} : option value :=
  match t with
  | Iden => Some a
  | Unit => Some VUnit
  | InjL s => option_map VInl (eval w s a)
  | InjR s => option_map VInr (eval w s a)
  | Take s => match a with VPair x _ => eval w s x | _ => None end
  | Drop s => match a with VPair _ y => eval w s y | _ => None end
  | Comp s u => match eval w s a with Some b => eval w u b | None => None end
  | Case s u =>
      match a with
      | VPair (VInl x) c => eval w s (VPair x c)
      | VPair (VInr y) c => eval w u (VPair y c)
      | _ => None
      end
  | Pair s u =>
      match eval w s a, eval w u a with
      | Some b, Some c => Some (VPair b c)
      | _, _ => None
      end
  | Jet j => jet_sem j a
  | Const k x => match a with VUnit => Some (encode k x) | _ => None end
  | Witness n => w n
  end.

(** ** How a successful run decomposes *)

Lemma eval_comp_some w s u a b :
  eval w (Comp s u) a = Some b -> exists c, eval w s a = Some c /\ eval w u c = Some b.
Proof. cbn [eval]. destruct (eval w s a) as [c|]; [eauto | discriminate]. Qed.

Lemma eval_pair_some w s u a b :
  eval w (Pair s u) a = Some b ->
  exists c d, eval w s a = Some c /\ eval w u a = Some d /\ b = VPair c d.
Proof.
  cbn [eval]. destruct (eval w s a) as [c|], (eval w u a) as [d|]; try discriminate.
  intros H. injection H as <-. eauto.
Qed.

Lemma eval_take_some w s a b :
  eval w (Take s) a = Some b -> exists x y, a = VPair x y /\ eval w s x = Some b.
Proof. destruct a; cbn [eval]; try discriminate. eauto. Qed.

Lemma eval_drop_some w s a b :
  eval w (Drop s) a = Some b -> exists x y, a = VPair x y /\ eval w s y = Some b.
Proof. destruct a; cbn [eval]; try discriminate. eauto. Qed.

(** ** Words through [take] and [drop]: the high and the low half *)

Lemma eval_take_word w s k x :
  eval w (Take s) (encode (S k) x) = eval w s (encode k (x / modulus k)).
Proof. rewrite encode_S. reflexivity. Qed.

Lemma eval_drop_word w s k x :
  eval w (Drop s) (encode (S k) x) = eval w s (encode k x).
Proof. rewrite encode_S. reflexivity. Qed.

Lemma eval_const w k x : eval w (Comp Unit (Const k x)) VUnit = Some (encode k x).
Proof. reflexivity. Qed.

(** [comp unit (const x)] is the constant x on any input. *)
Lemma eval_unit_const w k x a : eval w (Comp Unit (Const k x)) a = Some (encode k x).
Proof. reflexivity. Qed.
