(** * A block IR and its checker (A6)

    Copied from groth16-bn254/theories/Cert/IR.v (commit a0290b7): [pexpr], [aval], [matches], [aget_path],
    the structural blocks.  Changed: an abstract value is an element ([AElem b0 b1 f]: two words below b0 and b1
    whose value in F_q is f), or anything ([AAny]: a value the checker does not follow, such as a SHA-256
    context); the arithmetic blocks are [Fp.dot] ([BDot], [Arith/Dot.v]: [dot_t], [dot_spec]) and [Fp.lin]'s word
    path ([BLin]: [lin_t], [lin_spec]); [BAny] is a term the checker does not look into.

    A function of [main] is, by conversion, a tree of these blocks ([compile ir = F]).  [acheck] runs it on an
    abstract input: it checks each block's precondition on the bounds, the conditions [Fp._plan] checks when it
    writes the block, and gives the bounds and the value of the result.  [acheck_sound] is proven once: when a
    run of the program succeeds, its result is one the abstract result stands for (partial correctness; a block
    may fail, as [BAny]'s jets can).  The IR of a function is written by [tools/ir2rocq.py] (D-A-11). *)

From Stdlib Require Import ZArith Bool List Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Arith.Constants Arith.Montgomery Generated.Cores Arith.Blocks Arith.Dot.
Import ListNotations.
Open Scope Z_scope.

(** ** Field elements as expressions *)

Inductive pexpr : Type :=
| PVar (n : nat)
| PConst (c : Z)
| PAdd (a b : pexpr)
| PMul (a b : pexpr)
| PNeg (a : pexpr).

Fixpoint pden (rho : nat -> Z) (e : pexpr) : Z :=
  match e with
  | PVar n => rho n
  | PConst c => c
  | PAdd a b => pden rho a + pden rho b
  | PMul a b => pden rho a * pden rho b
  | PNeg a => - pden rho a
  end.

(** ** Abstract values *)

Inductive aval : Type :=
| AElem (b0 b1 : Z) (f : pexpr)
| APair (a b : aval)
| AUnit
| AAny.

(** x is an element of two words below b0 and b1, whose value in F_q is f. *)
Definition melem (rho : nat -> Z) (x : value) (b0 b1 : Z) (f : pexpr) : Prop :=
  exists X0 X1, x = elem X0 X1 /\ 0 <= X0 <= b0 /\ 0 <= X1 <= b1 /\ X0 < 2 ^ 256 /\ X1 < 2 ^ 256 /\
                fe2 X0 X1 = pden rho f mod q.

Fixpoint matches (rho : nat -> Z) (x : value) (A : aval) {struct A} : Prop :=
  match A with
  | AElem b0 b1 f => melem rho x b0 b1 f
  | APair a b => match x with VPair x1 x2 => matches rho x1 a /\ matches rho x2 b | _ => False end
  | AUnit => x = VUnit
  | AAny => True
  end.

Fixpoint aget_path (p : list bool) (A : aval) : option aval :=
  match p with
  | [] => Some A
  | b :: p' => match A with APair a1 a2 => aget_path p' (if b then a2 else a1) | _ => None end
  end.

Lemma matches_path rho p : forall x A A',
  matches rho x A -> aget_path p A = Some A' -> exists x', get_path p x = Some x' /\ matches rho x' A'.
Proof.
  induction p as [|b p IH]; intros x A A' Hm Hp; cbn in Hp.
  - injection Hp as <-. exists x. split; [reflexivity | exact Hm].
  - destruct A as [| a1 a2 | |]; try discriminate.
    destruct x; try contradiction. destruct Hm as [H1 H2].
    cbn. destruct b; eapply IH; eassumption.
Qed.

(** ** Blocks *)

Definition konst_t (k0 k1 : Z) : term := Comp Unit (Const 9 (k0 * 2 ^ 256 + k1)).

Inductive blk : Type :=
| BPath (p : list bool)
| BPair (a b : blk)
| BUnit
| BComp (a b : blk)
| BKonst (k0 k1 : Z)
| BDot (d : dotp)
| BLin (plus minus : list zop) (k0 k1 : Z)
| BAny (t : term).

Fixpoint compile (b : blk) : term :=
  match b with
  | BPath p => at_path p Iden
  | BPair a b => Pair (compile a) (compile b)
  | BUnit => Unit
  | BComp a b => Comp (compile a) (compile b)
  | BKonst k0 k1 => konst_t k0 k1
  | BDot d => dot_t d
  | BLin pl mi k0 k1 => lin_t pl mi k0 k1
  | BAny t => t
  end.

(** ** The checker *)

Definition is_word (x : Z) : bool := (0 <=? x) && (x <? 2 ^ 256).

(** An operand's bounds and value: an element of the input, or a constant. *)
Definition aop (A : aval) (o : opnd) : option (Z * Z * pexpr) :=
  match o with
  | OPath q => match aget_path q A with Some (AElem b0 b1 f) => Some (b0, b1, f) | _ => None end
  | OKonst k0 k1 => Some (k0, k1, PConst (fe2 k0 k1))
  end.

Definition aop_ok (A : aval) (o : opnd) : bool :=
  match aop A o with Some (b0, b1, _) => is_word b0 && is_word b1 | None => false end.

Definition aopd (A : aval) (o : opnd) : Z * Z * pexpr :=
  match aop A o with Some x => x | None => (0, 0, PConst 0) end.

Definition ab0 (A : aval) (o : opnd) : Z := fst (fst (aopd A o)).
Definition ab1 (A : aval) (o : opnd) : Z := snd (fst (aopd A o)).
Definition af (A : aval) (o : opnd) : pexpr := snd (aopd A o).

(** [Fp._bound]: the bound of a part. *)
Definition partb (b0 b1 : Z) (pt : part) : Z :=
  match pt with PLo => b0 | PHi => b1 | PL => Z.min b0 (2 ^ 128 - 1) | PH => b0 / 2 ^ 128 end.

Definition prodb (A : aval) (p : prod) : Z :=
  partb (ab0 A (px p)) (ab1 A (px p)) (ppx p) * partb (ab0 A (py p)) (ab1 A (py p)) (ppy p).

Definition colb (A : aval) (d : dotp) (c : nat) (s : bool) : Z := zsum (map (prodb A) (filter (sel_c c s) (prods_of d))).

Definition mask_b (A : aval) (t : dterm) : bool :=
  (length (tmask t) =? length (tparts (tcut t)))%nat &&
  forallb (fun cm => snd cm ||
             (partb (ab0 A (tx t)) (ab1 A (tx t)) (snd (fst (fst cm))) *
              partb (ab0 A (ty t)) (ab1 A (ty t)) (snd (fst cm)) =? 0))
          (combine (tparts (tcut t)) (tmask t)).

Definition zop_b (A : aval) (z : zop) : bool :=
  aop_ok A (zo z) && (zlo z || (ab0 A (zo z) =? 0)) && (zhi z || (ab1 A (zo z) =? 0)).

Definition zhib (A : aval) (l : list zop) : Z := zsum (map (fun z => ab0 A (zo z) + ab1 A (zo z) * p_s) l).

Fixpoint psum_e (es : list pexpr) : pexpr :=
  match es with [] => PConst 0 | e :: es' => PAdd e (psum_e es') end.

Definition sgn_e (b : bool) (e : pexpr) : pexpr := if b then PNeg e else e.

(** The dot's bounds, as [Fp._plan] computes them. *)
Definition dB (A : aval) (d : dotp) (c : nat) : Z := colb A d c false + off_c d c.
Definition dzB (A : aval) (d : dotp) : Z :=
  match dz d with Some (pl, _, nz) => zhib A pl + nz | None => 0 end.
Definition dtmax (A : aval) (d : dotp) : Z :=
  (dB A d 0 + K128 * Z.min (dB A d 1) (p_s - 1) + (p_s - 1) * Q0) / p_s.
Definition dt2max (A : aval) (d : dotp) : Z :=
  (dB A d 2 + K128 * (dB A d 1 / p_s) + (p_s - 1) * Q1 + dtmax A d + (p_s - 1) * Q0) / p_s.
Definition dzmax (A : aval) (d : dotp) : Z := dB A d 3 + (p_s - 1) * Q1 + dt2max A d + dzB A d.

Definition dot_f (A : aval) (d : dotp) : pexpr :=
  let prods := psum_e (map (fun t => sgn_e (tneg t) (PMul (af A (tx t)) (af A (ty t)))) (dterms d)) in
  match dz d with
  | Some (pl, mi, _) => PAdd prods (PAdd (psum_e (map (fun z => af A (zo z)) pl)) (PNeg (psum_e (map (fun z => af A (zo z)) mi))))
  | None => prods
  end.

Definition dcheck (A : aval) (d : dotp) : option aval :=
  let ops := flat_map (fun t => [tx t; ty t]) (dterms d) in
  let znz := match dz d with Some (_, _, nz) => nz | None => 0 end in
  let zok := match dz d with
             | Some (pl, mi, nz) => forallb (zop_b A) pl && forallb (zop_b A) mi && (zhib A mi <=? nz)
             | None => true
             end in
  if forallb (aop_ok A) ops && forallb (mask_b A) (dterms d) && zok &&
     negb (match prods_of d with [] => true | _ => false end) &&
     forallb (fun c => colb A d c true <=? off_c d c) [0; 1; 2; 3]%nat &&
     (has_h d || (off_c d 1 =? 0)) &&
     (dB A d 1 <? CRT_RANGE) && (dtmax A d <? n_s) && (dt2max A d <? n_s) && (dzmax A d <? CRT_RANGE) &&
     ((off_c d 0 + K128 * off_c d 1 + p_s * off_c d 2 + p_s * p_s * off_c d 3 + p_s * p_s * znz) mod q =? 0) &&
     (negb (dfold d) || (dzmax A d / p_s + Constants.FOLD1 <? n_s))
  then Some (AElem (if dfold d then FOLD0 else Z.min (dzmax A d) (p_s - 1))
                   (dzmax A d / p_s + (if dfold d then Constants.FOLD1 else 0)) (dot_f A d))
  else None.

(** [Fp._lin]'s word path: the sums of the first and of the second words stay below ρ and n_s. *)
Definition lcheck (A : aval) (plus minus : list zop) (k0 k1 : Z) : option aval :=
  let s0 := zsum (map (fun z => ab0 A (zo z)) plus) in let s1 := zsum (map (fun z => ab1 A (zo z)) plus) in
  let m0 := zsum (map (fun z => ab0 A (zo z)) minus) in let m1 := zsum (map (fun z => ab1 A (zo z)) minus) in
  if forallb (zop_b A) plus && forallb (zop_b A) minus && (m0 <=? k0) && (m1 <=? k1) &&
     (s0 + k0 <? p_s) && (s1 + k1 <? n_s) && ((k0 + k1 * p_s) mod q =? 0)
  then Some (AElem (s0 + k0) (s1 + k1)
                   (PAdd (psum_e (map (fun z => af A (zo z)) plus)) (PNeg (psum_e (map (fun z => af A (zo z)) minus)))))
  else None.

Fixpoint acheck (b : blk) (A : aval) : option aval :=
  match b with
  | BPath q => aget_path q A
  | BPair a b => match acheck a A, acheck b A with Some x, Some y => Some (APair x y) | _, _ => None end
  | BUnit => Some AUnit
  | BComp a b => match acheck a A with Some x => acheck b x | None => None end
  | BKonst k0 k1 => if is_word k0 && is_word k1 then Some (AElem k0 k1 (PConst (fe2 k0 k1))) else None
  | BDot d => dcheck A d
  | BLin pl mi k0 k1 => lcheck A pl mi k0 k1
  | BAny _ => Some AAny
  end.

(** ** Soundness *)

(** The words of an operand, read from the input (decoded; the checks below show they are words). *)
Definition dec8 (x : value) : Z := match decode 8 x with Some X => X | None => 0 end.

Definition val_of (V : value) (o : opnd) : Z * Z :=
  match o with
  | OPath q => match get_path q V with Some (VPair a b) => (dec8 a, dec8 b) | _ => (0, 0) end
  | OKonst k0 k1 => (k0, k1)
  end.

Lemma dec8_encode X : 0 <= X < 2 ^ 256 -> dec8 (encode 8 X) = X.
Proof. intros H. unfold dec8. rewrite decode_encode_small by (rewrite modulus_8; exact H). reflexivity. Qed.

Lemma is_word_spec x : is_word x = true -> 0 <= x < 2 ^ 256.
Proof. unfold is_word. intros H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. Qed.

Lemma fe2_mod X0 X1 : fe2 X0 X1 mod q = fe2 X0 X1.
Proof. unfold fe2. apply Z.mod_mod. pose proof q_pos. lia. Qed.

(** An operand the checker accepts is an element of the input, within its bounds, of its value. *)
Lemma aop_sound rho V A o b0 b1 f :
  matches rho V A -> aop A o = Some (b0, b1, f) -> is_word b0 && is_word b1 = true ->
  ow V o (val_of V o) /\ fst (val_of V o) <= b0 /\ snd (val_of V o) <= b1 /\
  fe2 (fst (val_of V o)) (snd (val_of V o)) = pden rho f mod q.
Proof.
  intros Hm Ha Hw. apply andb_prop in Hw as [Hw0 Hw1]. apply is_word_spec in Hw0, Hw1.
  destruct o as [p | k0 k1]; cbn [aop] in Ha.
  - destruct (aget_path p A) as [[c0 c1 g| | |]|] eqn:Ep; try discriminate. injection Ha as <- <- <-.
    destruct (matches_path rho p V A _ Hm Ep) as (x & Hx & HX).
    destruct HX as (X0 & X1 & -> & H0 & H1 & H0w & H1w & Hf).
    unfold val_of. rewrite Hx. unfold elem. rewrite !dec8_encode by lia. cbn [fst snd].
    split; [| split; [lia | split; [lia | exact Hf]]].
    split; [cbn; lia|]. split; [cbn; lia|]. exact Hx.
  - injection Ha as <- <- <-. cbn [val_of fst snd pden]. rewrite fe2_mod.
    split; [| split; [lia | split; [lia | reflexivity]]]. split; [cbn; lia|]. split; [cbn; lia|]. reflexivity.
Qed.

Lemma aop_ok_sound rho V A o :
  matches rho V A -> aop_ok A o = true ->
  ow V o (val_of V o) /\ 0 <= fst (val_of V o) <= ab0 A o /\ 0 <= snd (val_of V o) <= ab1 A o /\
  fe2 (fst (val_of V o)) (snd (val_of V o)) = pden rho (af A o) mod q.
Proof.
  intros Hm Hok. unfold aop_ok, ab0, ab1, af, aopd in *.
  destruct (aop A o) as [[[b0 b1] f]|] eqn:Ea; [|discriminate]. cbn [fst snd].
  destruct (aop_sound rho V A o b0 b1 f Hm Ea Hok) as (Hw & H0 & H1 & Hf).
  destruct Hw as (Hw0 & Hw1 & Hw). split; [split; [exact Hw0 | split; [exact Hw1 | exact Hw]]|].
  split; [lia|]. split; [lia|]. exact Hf.
Qed.

(** A part is below its bound. *)
Lemma part_le X0 X1 b0 b1 pt :
  0 <= X0 <= b0 -> 0 <= X1 <= b1 -> X0 < 2 ^ 256 -> 0 <= part_val X0 X1 pt <= partb b0 b1 pt.
Proof.
  intros H0 H1 Hw. destruct pt; cbn [part_val partb]; try lia.
  - pose proof (Z.mod_pos_bound X0 (2 ^ 128) ltac:(lia)). pose proof (Z.mod_le X0 (2 ^ 128) ltac:(lia) ltac:(lia)). lia.
  - split; [apply Z.div_pos; lia | apply Z.div_le_mono; lia].
Qed.
