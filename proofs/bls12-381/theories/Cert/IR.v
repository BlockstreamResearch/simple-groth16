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

Definition dznz (d : dotp) : Z := match dz d with Some (_, _, nz) => nz | None => 0 end.

Definition dzok (A : aval) (d : dotp) : bool :=
  match dz d with
  | Some (pl, mi, nz) => forallb (zop_b A) pl && forallb (zop_b A) mi && (zhib A mi <=? nz)
  | None => true
  end.

Definition dcond (A : aval) (d : dotp) : bool :=
  forallb (aop_ok A) (flat_map (fun t => [tx t; ty t]) (dterms d)) && forallb (mask_b A) (dterms d) && dzok A d &&
  negb (match prods_of d with [] => true | _ => false end) &&
  forallb (fun c => colb A d c true <=? off_c d c) [0; 1; 2; 3]%nat &&
  (has_h d || (off_c d 1 =? 0)) &&
  (dB A d 1 <? CRT_RANGE) && (dtmax A d <? n_s) && (dt2max A d <? n_s) && (dzmax A d <? CRT_RANGE) &&
  ((off_c d 0 + K128 * off_c d 1 + p_s * off_c d 2 + p_s * p_s * off_c d 3 + p_s * p_s * dznz d) mod q =? 0) &&
  (negb (dfold d) || (dzmax A d / p_s + Constants.FOLD1 <? n_s)).

Definition dcheck (A : aval) (d : dotp) : option aval :=
  if dcond A d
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

(** *** Sums *)

Lemma zsum_map_mod {X} (f g : X -> Z) l :
  (forall x, In x l -> f x mod q = g x mod q) -> zsum (map f l) mod q = zsum (map g l) mod q.
Proof.
  pose proof q_pos as Hq. induction l as [|x l IH]; intros Hf; [reflexivity|]. unfold zsum in *. cbn [map fold_right].
  rewrite Z.add_mod, (Hf x (or_introl eq_refl)), IH, <- Z.add_mod by (lia || (intros; apply Hf; right; assumption)).
  reflexivity.
Qed.

Lemma zsum_mul_r {X} (f : X -> Z) c l : zsum (map f l) * c = zsum (map (fun x => f x * c) l).
Proof. unfold zsum. induction l as [|x l IH]; cbn [map fold_right]; [ring | rewrite <- IH; ring]. Qed.

Lemma zsum_add {X} (f g : X -> Z) l : zsum (map (fun x => f x + g x) l) = zsum (map f l) + zsum (map g l).
Proof. unfold zsum. induction l as [|x l IH]; cbn [map fold_right]; [reflexivity | rewrite IH; ring]. Qed.

Lemma pden_psum rho es : pden rho (psum_e es) = zsum (map (pden rho) es).
Proof. induction es as [|e es IH]; cbn [psum_e pden map zsum fold_right]; [reflexivity | unfold zsum in *; rewrite IH; reflexivity]. Qed.

Lemma pden_sgn rho b e : pden rho (sgn_e b e) = sgn b * pden rho e.
Proof. destruct b; cbn [sgn_e sgn pden]; ring. Qed.

Lemma zsum_le {X} (f g : X -> Z) l : Forall (fun x => 0 <= f x <= g x) l -> 0 <= zsum (map f l) <= zsum (map g l).
Proof. unfold zsum. induction 1; cbn; lia. Qed.

Lemma expand_ops t p : In p (expand t) -> px p = tx t /\ py p = ty t.
Proof.
  unfold expand. intros Hin. apply in_map_iff in Hin. destruct Hin as (cab & <- & _). split; reflexivity.
Qed.

Lemma prods_ops d p : In p (prods_of d) -> exists t, In t (dterms d) /\ px p = tx t /\ py p = ty t.
Proof.
  unfold prods_of. intros Hin. apply in_flat_map in Hin. destruct Hin as (t & Ht & Hp).
  exists t. split; [exact Ht | apply expand_ops, Hp].
Qed.

(** *** A dot the checker accepts *)

Lemma dcond_spec A d : dcond A d = true ->
  (forall o, In o (flat_map (fun t => [tx t; ty t]) (dterms d)) -> aop_ok A o = true) /\
  (forall t, In t (dterms d) -> mask_b A t = true) /\ dzok A d = true /\ prods_of d <> [] /\
  (forall c, In c [0; 1; 2; 3]%nat -> colb A d c true <= off_c d c) /\ (has_h d = false -> off_c d 1 = 0) /\
  dB A d 1 < CRT_RANGE /\ dtmax A d < n_s /\ dt2max A d < n_s /\ dzmax A d < CRT_RANGE /\
  (off_c d 0 + K128 * off_c d 1 + p_s * off_c d 2 + p_s * p_s * off_c d 3 + p_s * p_s * dznz d) mod q = 0 /\
  (dfold d = true -> dzmax A d / p_s + Constants.FOLD1 < n_s).
Proof.
  unfold dcond. intros H.
  repeat match goal with H : andb _ _ = true |- _ => apply andb_prop in H; destruct H end.
  repeat match goal with H : forallb _ _ = true |- _ => rewrite forallb_forall in H end.
  repeat match goal with H : (_ <? _) = true |- _ => apply Z.ltb_lt in H end.
  repeat match goal with H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
  repeat split; try assumption.
  - destruct (prods_of d); [discriminate | discriminate].
  - intros c Hc. match goal with H : forall x, In x [0; 1; 2; 3]%nat -> _ |- _ => specialize (H c Hc) end. apply Z.leb_le. assumption.
  - intros E. match goal with H : (has_h d || _) = true |- _ => rewrite E in H; cbn in H; apply Z.eqb_eq in H; exact H end.
  - intros E. match goal with H : (negb (dfold d) || _) = true |- _ => rewrite E in H; cbn in H; apply Z.ltb_lt in H; exact H end.
Qed.

Section DSound.
  Variables (rho : nat -> Z) (w : env) (V : value) (A : aval) (d : dotp).
  Hypothesis Hm : matches rho V A.
  Hypothesis Hd : dcond A d = true.

  Notation val := (val_of V).

  Let Hops : forall o, In o (flat_map (fun t => [tx t; ty t]) (dterms d)) -> aop_ok A o = true.
  Proof. apply (dcond_spec A d Hd). Qed.

  Lemma term_ops t : In t (dterms d) -> aop_ok A (tx t) = true /\ aop_ok A (ty t) = true.
  Proof.
    intros Ht. split; apply Hops; apply in_flat_map; exists t; (split; [exact Ht | cbn; tauto]).
  Qed.

  Lemma prod_ops p : In p (prods_of d) -> aop_ok A (px p) = true /\ aop_ok A (py p) = true.
  Proof.
    intros Hp. destruct (prods_ops d p Hp) as (t & Ht & -> & ->). apply term_ops, Ht.
  Qed.

  Lemma d_ops_ok : ops_ok V val (prods_of d).
  Proof.
    unfold ops_ok. apply Forall_forall. intros p Hp. destruct (prod_ops p Hp) as [Hx Hy].
    split; apply (aop_ok_sound rho V A); assumption.
  Qed.

  Lemma prod_bound p : In p (prods_of d) -> 0 <= prod_val val p <= prodb A p.
  Proof.
    intros Hp. destruct (prod_ops p Hp) as [Hx Hy].
    destruct (aop_ok_sound rho V A (px p) Hm Hx) as ((Hx0 & Hx1 & _) & Bx0 & Bx1 & _).
    destruct (aop_ok_sound rho V A (py p) Hm Hy) as ((Hy0 & Hy1 & _) & By0 & By1 & _).
    unfold prod_val, prodb, pv.
    pose proof (part_le (fst (val (px p))) (snd (val (px p))) (ab0 A (px p)) (ab1 A (px p)) (ppx p) Bx0 Bx1 ltac:(lia)).
    pose proof (part_le (fst (val (py p))) (snd (val (py p))) (ab0 A (py p)) (ab1 A (py p)) (ppy p) By0 By1 ltac:(lia)).
    split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg; lia].
  Qed.

  Lemma col_bound c s : 0 <= col_sum val (prods_of d) c s <= colb A d c s.
  Proof.
    unfold col_sum, colb. apply zsum_le. apply Forall_forall. intros p Hp.
    apply filter_In in Hp. apply prod_bound, Hp.
  Qed.

  Lemma d_mask : Forall (mask_ok val) (dterms d).
  Proof.
    apply Forall_forall. intros t Ht. destruct (dcond_spec A d Hd) as (_ & Hmb & _).
    specialize (Hmb t Ht). unfold mask_b in Hmb. apply andb_prop in Hmb as [Hl Hf].
    apply Nat.eqb_eq in Hl. rewrite forallb_forall in Hf.
    destruct (term_ops t Ht) as [Hx Hy].
    destruct (aop_ok_sound rho V A (tx t) Hm Hx) as ((Hx0 & Hx1 & _) & Bx0 & Bx1 & _).
    destruct (aop_ok_sound rho V A (ty t) Hm Hy) as ((Hy0 & Hy1 & _) & By0 & By1 & _).
    split; [exact Hl|]. apply Forall_forall. intros cm Hcm Hfalse. specialize (Hf cm Hcm).
    rewrite Hfalse in Hf. cbn [orb] in Hf. apply Z.eqb_eq in Hf.
    pose proof (part_le _ _ _ _ (snd (fst (fst cm))) Bx0 Bx1 ltac:(lia)).
    pose proof (part_le _ _ _ _ (snd (fst cm)) By0 By1 ltac:(lia)).
    fold val. apply Z.mul_eq_0 in Hf. nia.
  Qed.

  Lemma d_ty : Forall (fun t => 0 <= fst (val (ty t)) < 2 ^ 256) (dterms d).
  Proof.
    apply Forall_forall. intros t Ht. destruct (term_ops t Ht) as [_ Hy].
    destruct (aop_ok_sound rho V A (ty t) Hm Hy) as ((H0 & _) & _). exact H0.
  Qed.

  Lemma zop_sound z : zop_b A z = true ->
    (ow V (zo z) (val (zo z)) /\ (zlo z = false -> fst (val (zo z)) = 0) /\ (zhi z = false -> snd (val (zo z)) = 0)) /\
    0 <= fst (val (zo z)) <= ab0 A (zo z) /\ 0 <= snd (val (zo z)) <= ab1 A (zo z) /\
    fe2 (fst (val (zo z))) (snd (val (zo z))) = pden rho (af A (zo z)) mod q.
  Proof.
    unfold zop_b. intros H. apply andb_prop in H as [H Hh]. apply andb_prop in H as [Ho Hl].
    destruct (aop_ok_sound rho V A (zo z) Hm Ho) as (Hw & B0 & B1 & Hf).
    split; [split; [exact Hw | split] | split; [exact B0 | split; [exact B1 | exact Hf]]].
    - intros E. rewrite E in Hl. cbn in Hl. apply Z.eqb_eq in Hl. lia.
    - intros E. rewrite E in Hh. cbn in Hh. apply Z.eqb_eq in Hh. lia.
  Qed.

  Lemma d_zops : match dz d with Some (pl, mi, _) => zops_ok V val pl /\ zops_ok V val mi | None => True end.
  Proof.
    destruct (dcond_spec A d Hd) as (_ & _ & Hz & _). unfold dzok in Hz.
    destruct (dz d) as [[[pl mi] nz]|]; [|exact I].
    apply andb_prop in Hz as [Hz _]. apply andb_prop in Hz as [Hp Hmi]. rewrite forallb_forall in Hp, Hmi.
    split; apply Forall_forall; intros z Hz; [apply (zop_sound z (Hp z Hz)) | apply (zop_sound z (Hmi z Hz))].
  Qed.

  Lemma d_off1 : has_h d = false -> off_c d 1 = 0.
  Proof. apply (dcond_spec A d Hd). Qed.

  Lemma d_ne : prods_of d <> [].
  Proof. apply (dcond_spec A d Hd). Qed.

  Lemma ccol_bound c : In c [0; 1; 2; 3]%nat -> 0 <= Ccol val d c <= dB A d c.
  Proof.
    intros Hc. destruct (dcond_spec A d Hd) as (_ & _ & _ & _ & Hoff & _).
    pose proof (Hoff c Hc). pose proof (col_bound c false). pose proof (col_bound c true).
    unfold Ccol, dB. lia.
  Qed.

  Lemma zsum_lo_hi l : zsum_lo val l + p_s * zsum_hi val l = zsum (map (fun z => xval val (zo z)) l).
  Proof.
    unfold zsum_lo, zsum_hi, xval, zsum. induction l as [|z l IH]; cbn [map fold_right]; [ring | rewrite <- IH; ring].
  Qed.

  Lemma zval_bound : 0 <= zval val d <= dzB A d.
  Proof.
    destruct (dcond_spec A d Hd) as (_ & _ & Hz & _). unfold zval, dzB, zexact, dzok in *.
    destruct (dz d) as [[[pl mi] nz]|]; [|lia].
    apply andb_prop in Hz as [Hz Hn]. apply andb_prop in Hz as [Hp Hmi]. apply Z.leb_le in Hn.
    rewrite forallb_forall in Hp, Hmi. rewrite !zsum_lo_hi.
    assert (Hb : forall l, (forall z, In z l -> zop_b A z = true) ->
                 0 <= zsum (map (fun z => xval val (zo z)) l) <= zhib A l).
    { intros l Hl. unfold zhib. apply zsum_le. apply Forall_forall. intros z Hz.
      destruct (zop_sound z (Hl z Hz)) as (_ & B0 & B1 & _). unfold xval. pose proof p_s_bounds. nia. }
    pose proof (Hb pl Hp). pose proof (Hb mi Hmi). lia.
  Qed.
End DSound.

Lemma xval_cong rho V A o :
  matches rho V A -> aop_ok A o = true -> (xval (val_of V) o * R_inv) mod q = pden rho (af A o) mod q.
Proof. intros Hm Ho. destruct (aop_ok_sound rho V A o Hm Ho) as (_ & _ & _ & Hf). exact Hf. Qed.

Lemma mul3_cong s a a' b b' : a mod q = a' mod q -> b mod q = b' mod q -> (s * (a * b)) mod q = (s * (a' * b')) mod q.
Proof.
  intros Ha Hb. pose proof q_pos.
  rewrite (Z.mul_mod s (a * b)), (Z.mul_mod a b), Ha, Hb, <- (Z.mul_mod a' b'), <- (Z.mul_mod s (a' * b')) by lia.
  reflexivity.
Qed.

Lemma dot_value_cong rho V A d :
  matches rho V A -> dcond A d = true ->
  ((dot_value (val_of V) d * R_inv + (zval (val_of V) d - znz d)) * R_inv) mod q = pden rho (dot_f A d) mod q.
Proof.
  intros Hm Hd. pose proof q_pos as Hq.
  assert (Ht : (dot_value (val_of V) d * R_inv * R_inv) mod q =
               zsum (map (fun t => sgn (tneg t) * (pden rho (af A (tx t)) * pden rho (af A (ty t)))) (dterms d)) mod q).
  { unfold dot_value. rewrite !zsum_mul_r. apply zsum_map_mod. intros t Hin.
    destruct (term_ops A d Hd t Hin) as [Hx Hy].
    replace (sgn (tneg t) * (xval (val_of V) (tx t) * xval (val_of V) (ty t)) * R_inv * R_inv)
      with (sgn (tneg t) * ((xval (val_of V) (tx t) * R_inv) * (xval (val_of V) (ty t) * R_inv))) by ring.
    apply mul3_cong; apply xval_cong; assumption. }
  assert (Hz : ((zval (val_of V) d - znz d) * R_inv) mod q =
               match dz d with
               | Some (pl, mi, _) => (zsum (map (fun z => pden rho (af A (zo z))) pl) - zsum (map (fun z => pden rho (af A (zo z))) mi)) mod q
               | None => 0 end).
  { destruct (dcond_spec A d Hd) as (_ & _ & Hzk & _). unfold zval, znz, zexact, dzok in *.
    destruct (dz d) as [[[pl mi] nz]|]; [| rewrite Z.sub_0_r, Z.mul_0_l; reflexivity].
    apply andb_prop in Hzk as [Hzk _]. apply andb_prop in Hzk as [Hp Hmi]. rewrite forallb_forall in Hp, Hmi.
    replace (zsum_lo (val_of V) pl + p_s * zsum_hi (val_of V) pl - (zsum_lo (val_of V) mi + p_s * zsum_hi (val_of V) mi) + nz - nz)
      with ((zsum_lo (val_of V) pl + p_s * zsum_hi (val_of V) pl) - (zsum_lo (val_of V) mi + p_s * zsum_hi (val_of V) mi)) by ring.
    rewrite !(zsum_lo_hi V), Z.mul_sub_distr_r, !zsum_mul_r.
    rewrite Zminus_mod, (Zminus_mod (zsum (map (fun z => pden rho (af A (zo z))) pl))).
    f_equal. f_equal.
    - apply zsum_map_mod. intros z Hz. apply xval_cong; [exact Hm|]. unfold zop_b in Hp. specialize (Hp z Hz).
      apply andb_prop in Hp as [Hp _]. apply andb_prop in Hp as [Hp _]. exact Hp.
    - apply zsum_map_mod. intros z Hz. apply xval_cong; [exact Hm|]. unfold zop_b in Hmi. specialize (Hmi z Hz).
      apply andb_prop in Hmi as [Hmi _]. apply andb_prop in Hmi as [Hmi _]. exact Hmi. }
  replace ((dot_value (val_of V) d * R_inv + (zval (val_of V) d - znz d)) * R_inv)
    with (dot_value (val_of V) d * R_inv * R_inv + (zval (val_of V) d - znz d) * R_inv) by ring.
  rewrite Z.add_mod, Ht, Hz by lia. unfold dot_f.
  destruct (dz d) as [[[pl mi] nz]|].
  - cbn [pden]. rewrite !pden_psum, !map_map.
    replace (map (fun t => pden rho (sgn_e (tneg t) (PMul (af A (tx t)) (af A (ty t))))) (dterms d))
      with (map (fun t => sgn (tneg t) * (pden rho (af A (tx t)) * pden rho (af A (ty t)))) (dterms d))
      by (apply map_ext; intros t; rewrite pden_sgn; reflexivity).
    rewrite <- Z.add_mod by lia. f_equal; ring.
  - rewrite pden_psum, map_map, Z.add_0_r, Z.mod_mod by lia.
    f_equal. f_equal. apply map_ext. intros t. rewrite pden_sgn. reflexivity.
Qed.

Theorem dcheck_sound rho w V A d R r :
  matches rho V A -> dcheck A d = Some R -> eval w (dot_t d) V = Some r -> matches rho r R.
Proof.
  intros Hm Hc He. unfold dcheck in Hc. destruct (dcond A d) eqn:Hd; [|discriminate]. injection Hc as <-.
  destruct (dcond_spec A d Hd) as (_ & _ & _ & Hne & _ & _ & HB1 & HT & HT2 & HZ & Hoff & Hfo).
  pose proof (ccol_bound rho V A d Hm Hd) as CB. pose proof (zval_bound rho V A d Hm Hd) as ZB.
  pose proof ps_pos as Hps. pose proof ns_pos as Hns. pose proof q_pos as Hq. pose proof p_s_bounds as Hpsb.
  pose proof Q0_bounds. pose proof Q1_bounds.
  pose proof (CB 0%nat ltac:(cbn; tauto)) as C0. pose proof (CB 1%nat ltac:(cbn; tauto)) as C1.
  pose proof (CB 2%nat ltac:(cbn; tauto)) as C2. pose proof (CB 3%nat ltac:(cbn; tauto)) as C3.
  set (v := val_of V) in *.
  assert (Htm : red_tmax (Ccol v d 0) (Ccol v d 1) <= dtmax A d).
  { unfold red_tmax, dtmax. apply Z.div_le_mono; [lia|].
    pose proof (Z.mod_pos_bound (Ccol v d 1) p_s Hps). pose proof (Z.mod_le (Ccol v d 1) p_s ltac:(lia) ltac:(lia)).
    assert (Ccol v d 1 mod p_s <= Z.min (dB A d 1) (p_s - 1)) by lia. unfold K128. nia. }
  assert (Ht2m : red_t2max (Ccol v d 0) (Ccol v d 1) (Ccol v d 2) <= dt2max A d).
  { unfold red_t2max, dt2max. apply Z.div_le_mono; [lia|].
    assert (Ccol v d 1 / p_s <= dB A d 1 / p_s) by (apply Z.div_le_mono; lia). unfold K128 in *. nia. }
  assert (Hzm : red_zmax (Ccol v d 0) (Ccol v d 1) (Ccol v d 2) (Ccol v d 3) (zval v d) <= dzmax A d)
    by (unfold red_zmax, dzmax; lia).
  assert (HC0 : 0 <= Ccol v d 0) by lia. assert (HCh : 0 <= Ccol v d 1 < CRT_RANGE) by lia.
  assert (HC1 : 0 <= Ccol v d 2) by lia. assert (HC2 : 0 <= Ccol v d 3) by lia. assert (Hz : 0 <= zval v d) by lia.
  assert (HTr : red_tmax (Ccol v d 0) (Ccol v d 1) < n_s) by lia.
  assert (HT2r : red_t2max (Ccol v d 0) (Ccol v d 1) (Ccol v d 2) < n_s) by lia.
  assert (HZr : red_zmax (Ccol v d 0) (Ccol v d 1) (Ccol v d 2) (Ccol v d 3) (zval v d) < CRT_RANGE) by lia.
  pose proof (reduce2_words (Ccol v d 0) (Ccol v d 1) (Ccol v d 2) (Ccol v d 3) (zval v d)
                HC0 HCh HC1 HC2 Hz HTr HT2r HZr) as (HR0 & HR1 & HRb).
  assert (HRd : snd (reduce2 (Ccol v d 0) (Ccol v d 1) (Ccol v d 2) (Ccol v d 3) (zval v d)) <= dzmax A d / p_s)
    by (apply Z.div_le_lower_bound; [lia | nia]).
  assert (Hfold : dfold d = true -> snd (reduce2 (Ccol v d 0) (Ccol v d 1) (Ccol v d 2) (Ccol v d 3) (zval v d)) + Constants.FOLD1 < n_s).
  { intros E. specialize (Hfo E). lia. }
  destruct (dot_spec w V v d (d_ops_ok rho V A d Hm Hd) Hne (d_mask rho V A d Hm Hd) (d_ty rho V A d Hm Hd)
              (d_zops rho V A d Hm Hd) (d_off1 A d Hd) HC0 HCh HC1 HC2 Hz HTr HT2r HZr Hoff Hfold)
    as (Z0 & Z1 & He' & HZ0 & HZ1 & Hb & Hv).
  rewrite He in He'. injection He' as ->.
  exists Z0, Z1. split; [reflexivity|].
  assert (Hval : fe2 Z0 Z1 = pden rho (dot_f A d) mod q).
  { unfold fe2. rewrite <- Z.mul_mod_idemp_l, Hv, Z.mul_mod_idemp_l by lia. apply dot_value_cong; assumption. }
  assert (HRZ : RZ v d <= dzmax A d) by (unfold RZ; lia).
  assert (HRZd : RZ v d / p_s <= dzmax A d / p_s) by (apply Z.div_le_mono; lia).
  destruct (dfold d).
  - destruct Hb as [Hb0 Hb1]. repeat split; lia.
  - destruct Hb as [Hb0 Hb1].
    assert (Z1 <= dzmax A d / p_s) by (apply Z.div_le_lower_bound; [lia | nia]).
    assert (0 <= Z1 * p_s) by nia.
    assert (Hpv : p_s = 2 ^ 256 - 2 ^ 32 - 977) by reflexivity.
    repeat split; lia.
Qed.

(** *** A sum without products the checker accepts *)

Theorem lcheck_sound rho w V A pl mi k0 k1 R r :
  matches rho V A -> lcheck A pl mi k0 k1 = Some R -> eval w (lin_t pl mi k0 k1) V = Some r -> matches rho r R.
Proof.
  intros Hm Hc He. unfold lcheck in Hc. cbv zeta in Hc.
  match type of Hc with (if ?c then _ else _) = _ => destruct c eqn:Hd end; [|discriminate]. injection Hc as <-.
  repeat match goal with H : andb _ _ = true |- _ => apply andb_prop in H; destruct H end.
  repeat match goal with H : forallb _ _ = true |- _ => rewrite forallb_forall in H end.
  repeat match goal with H : (_ <? _) = true |- _ => apply Z.ltb_lt in H end.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
  repeat match goal with H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
  match goal with Hp : forall z, In z pl -> zop_b A z = true, Hmi : forall z, In z mi -> zop_b A z = true |- _ =>
    rename Hp into Hpl; rename Hmi into Hmil end.
  pose proof ps_pos. pose proof ns_pos. pose proof q_pos. pose proof p_s_bounds. pose proof n_s_bounds.
  set (v := val_of V) in *.
  assert (Zok : forall l, (forall z, In z l -> zop_b A z = true) -> zops_ok V v l).
  { intros l Hl. apply Forall_forall. intros z Hz. apply (zop_sound rho V A Hm z (Hl z Hz)). }
  assert (B0 : forall l, (forall z, In z l -> zop_b A z = true) ->
               0 <= zsum_lo v l <= zsum (map (fun z => ab0 A (zo z)) l)).
  { intros l Hl. unfold zsum_lo. apply zsum_le. apply Forall_forall. intros z Hz.
    destruct (zop_sound rho V A Hm z (Hl z Hz)) as (_ & B & _). exact B. }
  assert (B1 : forall l, (forall z, In z l -> zop_b A z = true) ->
               0 <= zsum_hi v l <= zsum (map (fun z => ab1 A (zo z)) l)).
  { intros l Hl. unfold zsum_hi. apply zsum_le. apply Forall_forall. intros z Hz.
    destruct (zop_sound rho V A Hm z (Hl z Hz)) as (_ & _ & B & _). exact B. }
  pose proof (B0 pl Hpl). pose proof (B0 mi Hmil). pose proof (B1 pl Hpl). pose proof (B1 mi Hmil).
  assert (HL : 0 <= lin_lo v pl mi k0 < p_s) by (unfold lin_lo; lia).
  assert (HH : 0 <= lin_hi v pl mi k1 < n_s) by (unfold lin_hi; lia).
  rewrite (lin_spec w V v pl mi k0 k1 (Zok pl Hpl) (Zok mi Hmil) HL HH) in He. injection He as <-.
  exists (lin_lo v pl mi k0), (lin_hi v pl mi k1). split; [reflexivity|].
  split; [unfold lin_lo; lia|]. split; [unfold lin_hi; lia|]. split; [lia|]. split; [lia|].
  unfold fe2. rewrite <- Z.mul_mod_idemp_l, (lin_value v pl mi k0 k1) by (lia || assumption).
  rewrite Z.mul_mod_idemp_l by lia. rewrite !(zsum_lo_hi V). rewrite Z.mul_sub_distr_r, !zsum_mul_r. cbn [pden].
  rewrite !pden_psum, !map_map. rewrite Zminus_mod.
  replace (zsum (map (fun z => pden rho (af A (zo z))) pl) + - zsum (map (fun z => pden rho (af A (zo z))) mi))
    with (zsum (map (fun z => pden rho (af A (zo z))) pl) - zsum (map (fun z => pden rho (af A (zo z))) mi)) by ring.
  rewrite (Zminus_mod (zsum (map (fun z => pden rho (af A (zo z))) pl))).
  f_equal. f_equal.
  - apply zsum_map_mod. intros z Hz. apply xval_cong; [exact Hm|]. specialize (Hpl z Hz). unfold zop_b in Hpl.
    apply andb_prop in Hpl as [Hpl _]. apply andb_prop in Hpl as [Hpl _]. exact Hpl.
  - apply zsum_map_mod. intros z Hz. apply xval_cong; [exact Hm|]. specialize (Hmil z Hz). unfold zop_b in Hmil.
    apply andb_prop in Hmil as [Hmil _]. apply andb_prop in Hmil as [Hmil _]. exact Hmil.
Qed.

(** ** The checker is sound *)

Lemma konst_eval w v k0 k1 :
  0 <= k0 < 2 ^ 256 -> 0 <= k1 < 2 ^ 256 -> eval w (konst_t k0 k1) v = Some (elem k0 k1).
Proof.
  intros H0 H1. unfold konst_t, elem. cbn [eval]. rewrite encode_S. change (modulus 8) with (2 ^ 256).
  replace ((k0 * 2 ^ 256 + k1) / 2 ^ 256) with k0
    by (rewrite Z.div_add_l by lia; rewrite Z.div_small by lia; ring).
  rewrite <- (encode_mod 8 (k0 * 2 ^ 256 + k1)). change (modulus 8) with (2 ^ 256).
  rewrite Z.add_comm, Z.mod_add, Z.mod_small by lia. reflexivity.
Qed.

Theorem acheck_sound rho w b : forall A R v r,
  acheck b A = Some R -> matches rho v A -> eval w (compile b) v = Some r -> matches rho r R.
Proof.
  induction b as [q | a IHa b IHb | | a IHa b IHb | k0 k1 | d | pl mi k0 k1 | t];
    intros A R v r Hc Hm He; cbn [acheck compile] in *.
  - rewrite eval_at_path in He. destruct (matches_path rho q v A R Hm Hc) as (x & Hx & HR).
    rewrite Hx in He. cbn [eval] in He. injection He as <-. exact HR.
  - destruct (acheck a A) as [X|] eqn:Ea; [|discriminate]. destruct (acheck b A) as [Y|] eqn:Eb; [|discriminate].
    injection Hc as <-. cbn [eval] in He.
    destruct (eval w (compile a) v) as [x|] eqn:Ex; [|discriminate]. destruct (eval w (compile b) v) as [y|] eqn:Ey; [|discriminate].
    injection He as <-. cbn [matches]. split; [eapply IHa | eapply IHb]; eassumption.
  - injection Hc as <-. cbn [eval] in He. injection He as <-. reflexivity.
  - destruct (acheck a A) as [X|] eqn:Ea; [|discriminate]. cbn [eval] in He.
    destruct (eval w (compile a) v) as [x|] eqn:Ex; [|discriminate].
    eapply IHb; [exact Hc | eapply IHa; eassumption | exact He].
  - destruct (is_word k0 && is_word k1) eqn:Ek; [|discriminate]. injection Hc as <-.
    apply andb_prop in Ek as [E0 E1]. apply is_word_spec in E0, E1.
    rewrite (konst_eval w v k0 k1 E0 E1) in He. injection He as <-.
    exists k0, k1. repeat split; try lia. cbn [pden]. rewrite fe2_mod. reflexivity.
  - eapply dcheck_sound; eassumption.
  - eapply lcheck_sound; eassumption.
  - injection Hc as <-. exact I.
Qed.
