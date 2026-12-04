(** * Reading a term back as blocks (M3)

    [decompile] guesses the [blk] a term was written from, by the shapes of the templates of
    [Arith/Blocks.v].  It is not trusted: a function's lemma checks [compile ir = F] by conversion,
    so a wrong guess only makes that check fail.  It saves writing each function's IR by hand. *)

From Stdlib Require Import ZArith List.
From Groth16 Require Import Simplicity.Value Simplicity.Jets Simplicity.Term.
From Groth16 Require Import Arith.Constants Arith.Blocks Cert.IR.
Import ListNotations.
Open Scope Z_scope.

(** C1^-1 mod p_s: [mul_const]'s [fe_multiply] constant is c C1 mod p_s. *)
Definition C1_inv : Z := 0xcf9bb18d1ece5fd647afba497e7ea7a2687e956e978e3572c3df73e82782fee8.

Fixpoint path_of (t : term) : option (list bool) :=
  match t with
  | Iden => Some []
  | Take t' => option_map (cons false) (path_of t')
  | Drop t' => option_map (cons true) (path_of t')
  | _ => None
  end.

(** The leaves of [crt_dot]'s [fe_add] sum, in order: a square or a product each. *)
Fixpoint jet_leaf (t : term) : option bool :=
  match t with
  | Take t' | Drop t' => jet_leaf t'
  | Jet FeSquare => Some true
  | Jet FeMultiply => Some false
  | _ => None
  end.

Fixpoint fe_sqs (t : term) : option (list bool) :=
  match t with
  | Comp (Pair a b) (Jet FeAdd) =>
      match fe_sqs a, fe_sqs b with Some x, Some y => Some (x ++ y) | _, _ => None end
  | _ => option_map (fun sq => [sq]) (jet_leaf t)
  end.

(** [reduce_t (Take Iden) (Drop Iden)], its constants left to the check. *)
Definition is_reduce (t : term) : bool :=
  match t with
  | Comp (Pair (Comp (Pair (Drop Iden)
                          (Comp (Pair (Comp (Pair (Take Iden) (Comp Unit (Const _ _))) (Jet FeMultiply))
                                      (Comp Unit (Const _ _))) (Jet ScalarMultiply)))
                    (Jet ScalarAdd))
               (Comp Unit (Const _ _)))
         (Jet ScalarMultiply) => true
  | _ => false
  end.

(** A [lin_const]'s operand, and its terms in the [fe_add] sum: (operand, c), c = k C1^-1 mod p_s. *)
Definition lop_of (t : term) : option lop :=
  match t with Comp Unit (Const _ k) => Some (LConst k) | _ => option_map LPath (path_of t) end.

Fixpoint lin_terms (t : term) : option (list (lop * Z)) :=
  match t with
  | Comp (Pair a b) (Jet FeAdd) =>
      match lin_terms a, lin_terms b with Some x, Some y => Some (x ++ y) | _, _ => None end
  | Comp (Pair x (Comp Unit (Const _ k))) (Jet FeMultiply) =>
      option_map (fun o => [(o, (k * C1_inv) mod p_s)]) (lop_of x)
  | _ => None
  end.

Definition bind {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some x => f x | None => None end.

Fixpoint decompile (t : term) : option blk :=
  match t with
  (* [reduce_dot]: the operand tree, the two sums, the reduction *)
  | Comp (Comp tree (Pair f _) as a) r =>
      match fe_sqs f, is_reduce r with
      | Some sqs, true => option_map (fun t' => BRd t' sqs) (decompile tree)
      | _, _ => bind (decompile a) (fun a' => option_map (BComp a') (decompile r))
      end
  (* [mul_const] *)
  | Comp (Pair (Comp (Pair x (Comp Unit (Const _ _))) (Jet ScalarMultiply))
               (Comp (Pair (Comp (Pair _ (Comp Unit (Const _ k))) (Jet FeMultiply)) _) (Jet ScalarMultiply)))
         (Jet ScalarAdd) =>
      option_map (fun x' => BMulConst x' ((k * C1_inv) mod p_s)) (decompile x)
  (* [lin_const]: the scalar sum, then the field sum by C23 *)
  | Comp (Pair _ (Comp (Pair fa (Comp Unit (Const _ _))) (Jet ScalarMultiply))) (Jet ScalarAdd) =>
      option_map BLin (lin_terms fa)
  (* [neg], then [add] *)
  | Comp (Pair (Comp x (Jet FeNegate)) (Comp Unit (Const _ c))) (Jet FeAdd) =>
      option_map (fun x' => BNeg x' c) (decompile x)
  | Comp (Pair x y) (Jet FeAdd) =>
      bind (decompile x) (fun x' => option_map (BAdd x') (decompile y))
  | Comp Unit (Const 8 c) => Some (BConst c)
  (* [top2_check]: the path's last 7 steps go into the word *)
  | Comp (Comp (Comp x (Jet Or1)) (Jet Complement1)) (Jet Verify) =>
      option_map (fun q => BTop2 (firstn (length q - 7) q)) (path_of x)
  | Comp x y => bind (decompile x) (fun x' => option_map (BComp x') (decompile y))
  | Pair x y => bind (decompile x) (fun x' => option_map (BPair x') (decompile y))
  | Unit => Some BUnit
  | Iden | Take _ | Drop _ => option_map BPath (path_of t)
  | _ => None
  end.

(** ** Checks ([cfacts])

    [decompile_ck]: as [decompile], with [curve.eq_check] ([BEq]: [Verify] of [is_zero_t] of [sub] a b, n the
    depth of [zero_flag_body n]'s [or1_t]s), [curve.zero_check] ([BZero]: [zero_check_t] of d) and a check under a
    projection ([BUnder]); kept apart from [decompile],
    whose nested patterns Rocq compiles into a large term. *)
Fixpoint or_depth (t : term) : nat :=
  match t with Comp (Pair l _) (Jet Or1) => S (or_depth l) | _ => O end.

Fixpoint decompile_ck (t : term) : option blk :=
  match decompile t with
  | Some b => Some b
  | None =>
      match t with
      | Comp x y =>
          match x, y with
          | Comp (Comp (Pair a (Comp (Pair (Comp b (Jet FeNegate)) (Comp Unit (Const _ c))) (Jet FeAdd))) (Jet FeAdd)) body,
            Jet Verify =>
              bind (decompile a) (fun a' => option_map (fun b' => BEq a' b' c (or_depth body)) (decompile b))
          | _, Comp body (Jet Verify) => option_map (fun d => BZero d (or_depth body)) (decompile x)
          | _, _ => bind (decompile_ck x) (fun x' => option_map (BComp x') (decompile_ck y))
          end
      | Pair x y => bind (decompile_ck x) (fun x' => option_map (BPair x') (decompile_ck y))
      | Take u => option_map (BUnder [false]) (decompile_ck u)
      | Drop u => option_map (BUnder [true]) (decompile_ck u)
      | _ => None
      end
  end.
