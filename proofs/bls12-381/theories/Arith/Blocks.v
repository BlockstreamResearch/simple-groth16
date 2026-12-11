(** * Level 1: the two-word blocks of the generator (A5)

    Copied from groth16-bn254/theories/Arith/Blocks.v (commit a0290b7), its first part (words that terms
    compute, the jets as [Sym] writes them).  Changed: an element is two words (X0, X1) ([fp.py]); the blocks are
    [Fp.dot]'s parts, written from their parameters, and their lemmas.

    simple-groth16's [groth/bls12_381/fp.py] builds every field operation from a sum of products ([Fp.dot]) and a
    sum without products ([Fp.lin]).  A dot's text is its operands' tree, the CRT lanes of its columns, the lanes of
    the values it adds (z), then fixed stages: [Fp._reduce]'s stages a–c, d and e, which depend only on whether
    column 0 has a high part (h) and whether values are added (z), and [Fp._finish], which depends only on the
    fold.  The fixed parts are [Generated/Cores.v] ([tools/cores.py]); here they are proven once each, over any
    lanes ([core_eval]), as the pilot's [core_eval] (D-A-06). *)

From Stdlib Require Import ZArith Bool List Lia.
From Common Require Import Simplicity.Value Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BLS12381 Require Import Arith.Constants Arith.Montgomery Generated.Functions Generated.Cores.
Import ListNotations.
Open Scope Z_scope.

(** ** Words that terms compute *)

(** [t] computes the word X on input [v]. *)
Definition ew (w : env) (t : term) (v : value) (X : Z) : Prop :=
  0 <= X < 2 ^ 256 /\ eval w t v = Some (encode 8 X).

(** The value of an element in F_q: X R^-1 for X = X0 + X1 ρ. *)
Definition fe2 (X0 X1 : Z) : Z := ((X0 + X1 * p_s) * R_inv) mod q.

(** ** Evaluating a term on words, jet by jet *)

Lemma w_mod128 x : 0 <= x mod 2 ^ 128 < 2 ^ 256.
Proof. pose proof (Z.mod_pos_bound x (2 ^ 128) ltac:(lia)). lia. Qed.

(** A word's bound, by the shape of the goal (an [apply] of a lemma of another shape can make the unifier reduce
    a large modulus for minutes). *)
Ltac bnd := solve [ assumption
                  | match goal with
                    | |- 0 <= _ mod p_s < _ => apply mod_p_s_word
                    | |- 0 <= _ mod n_s < _ => apply mod_n_s_word
                    | |- 0 <= _ mod 2 ^ 128 < _ => apply w_mod128
                    end
                  | lia
                  | (split; vm_compute; congruence) ].

Ltac step_jet :=
  first [ rewrite fe_multiply_words by bnd | rewrite fe_add_words by bnd
        | rewrite scalar_multiply_words by bnd | rewrite scalar_add_words by bnd
        | rewrite fe_negate_word by bnd | rewrite scalar_negate_word by bnd
        | rewrite eq_256_words by bnd | rewrite and_1_bits | rewrite or_1_bits ].

Ltac sym_eval := repeat (cbn [eval]; step_jet); cbn [eval].

Lemma eval_comp_eq w s t v u : eval w s v = Some u -> eval w (Comp s t) v = eval w t u.
Proof. intros H. cbn [eval]. rewrite H. reflexivity. Qed.

Lemma eval_comp_chain w s t v u r : eval w s v = Some u -> eval w t u = r -> eval w (Comp s t) v = r.
Proof. intros H1 H2. rewrite (eval_comp_eq w s t v u H1). exact H2. Qed.

(** ** The reduction's fixed stages *)

(** What the stages compute on the lanes, for each variant: without h, column 0 is c0 alone; without z,
    nothing is added after the products ([Fp._reduce]). *)
Definition red_lanes (h z : bool) (c0p c0n hp hn c1p c1n c2p c2n zp zn : Z) : Z * Z :=
  let m := if h then fmul (fadd c0p (fmul hp K128)) C1 else fmul c0p C1 in
  let v0n := if h then sadd c0n (smul hp K128) else c0n in
  let hh := smul (sadd hn (sneg hp)) C3 in
  let t := smul (sadd v0n (smul m Q0)) C3 in
  let w1p := if h then fadd (fadd c1p (fmul m Q1)) (fmul hh K128) else fadd c1p (fmul m Q1) in
  let w1n := if h then sadd (sadd c1n (smul m Q1)) (smul hh K128) else sadd c1n (smul m Q1) in
  let m2 := fmul (fadd w1p t) C1 in
  let v1n := sadd w1n t in
  let t2 := smul (sadd v1n (smul m2 Q0)) C3 in
  let w2p := if z then fadd (fadd c2p (fmul m2 Q1)) zp else fadd c2p (fmul m2 Q1) in
  let w2n := if z then sadd (sadd c2n (smul m2 Q1)) zn else sadd c2n (smul m2 Q1) in
  (fadd w2p t2, sadd w2n t2).

(** [Fp._finish] without a fold: Z1 = (Z − Z0) / ρ from the lanes (Z0, Z mod n_s). *)
Definition fin (l : Z * Z) : Z * Z := (fst l, smul (sadd (snd l) (sneg (fst l))) C3).

Definition reduce2_var (h z : bool) (c0p c0n hp hn c1p c1n c2p c2n zp zn : Z) : Z * Z :=
  fin (red_lanes h z c0p c0n hp hn c1p c1n c2p c2n zp zn).

(** Every variant is [reduce2_lanes], with the absent lanes 0, on lanes that are residues. *)
Lemma reduce2_var_eq h z c0p c0n hp hn c1p c1n c2p c2n zp zn :
  0 <= c0p < p_s -> 0 <= c0n < n_s -> 0 <= c1p < p_s -> 0 <= c1n < n_s ->
  reduce2_var h z c0p c0n hp hn c1p c1n c2p c2n zp zn =
  reduce2_lanes c0p c0n (if h then hp else 0) (if h then hn else 0) c1p c1n c2p c2n
                (if z then zp else 0) (if z then zn else 0).
Proof.
  intros H0p H0n H1p H1n. pose proof ps_pos. pose proof ns_pos.
  unfold reduce2_var, red_lanes, fin, reduce2_lanes.
  destruct h, z; cbv zeta; [reflexivity | | |];
    unfold fadd, fmul, sadd, smul, sneg;
    rewrite ?Z.mul_0_l, ?Z.mod_0_l, ?Z.add_0_r, ?Z.opp_0, ?Z.mod_mod, ?(Z.mod_small c0p), ?(Z.mod_small c0n)
      by lia; reflexivity.
Qed.

Definition A_t (h z : bool) : term :=
  match h, z with true, true => A_HZ | true, false => A_HN | false, true => A_NZ | false, false => A_NN end.
Definition D_t (h z : bool) : term :=
  match h, z with true, true => D_HZ | true, false => D_HN | false, true => D_NZ | false, false => D_NN end.
Definition E_t (h z : bool) : term :=
  match h, z with true, true => E_HZ | true, false => E_HN | false, true => E_NZ | false, false => E_NN end.

(** The lanes, packed as [Fp._dot] packs them: column 0's (with h's), column 1's, column 2's; then z's. *)
Definition lanes_val (h z : bool) (c0p c0n hp hn c1p c1n c2p c2n zp zn : Z) : value :=
  let g0 := if h then VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 hp) (encode 8 hn))
            else VPair (encode 8 c0p) (encode 8 c0n) in
  let cols := VPair (VPair g0 (VPair (encode 8 c1p) (encode 8 c1n))) (VPair (encode 8 c2p) (encode 8 c2n)) in
  if z then VPair cols (VPair (encode 8 zp) (encode 8 zn)) else cols.

Ltac open_t t := let x := eval cbv delta [t] beta iota in t in change t with x.

Section Core.
  Variable w : env.

  Ltac out_of E := match type of E with _ = Some ?V => V end.
  Ltac stage E t inp :=
    eassert (E : eval w t inp = Some _); [let t' := eval cbv in t in change t with t'; sym_eval; reflexivity|].

  Ltac core_chain V0 a d e :=
    let H1 := fresh "Hs" in let H2 := fresh "Hs" in let H3 := fresh "Hs" in
    stage H1 a V0;
    let V1 := out_of H1 in stage H2 d V1;
    let V2 := out_of H2 in stage H3 e V2;
    eapply eval_comp_chain;
      [eapply eval_comp_chain; [eapply eval_comp_chain; [eassumption | exact H1] | exact H2] |];
    rewrite H3; unfold red_lanes, fadd, fmul, sadd, smul, sneg; cbn [fst snd]; reflexivity.

  (** The stages a–c, d and e compute [red_lanes] on any lanes, after any X that gives them. *)
  Lemma core_eval h z X v (c0p c0n hp hn c1p c1n c2p c2n zp zn : Z) :
    0 <= c0p < 2 ^ 256 -> 0 <= c0n < 2 ^ 256 -> 0 <= hp < 2 ^ 256 -> 0 <= hn < 2 ^ 256 ->
    0 <= c1p < 2 ^ 256 -> 0 <= c1n < 2 ^ 256 -> 0 <= c2p < 2 ^ 256 -> 0 <= c2n < 2 ^ 256 ->
    0 <= zp < 2 ^ 256 -> 0 <= zn < 2 ^ 256 ->
    eval w X v = Some (lanes_val h z c0p c0n hp hn c1p c1n c2p c2n zp zn) ->
    let L := red_lanes h z c0p c0n hp hn c1p c1n c2p c2n zp zn in
    eval w (Comp (Comp (Comp X (A_t h z)) (D_t h z)) (E_t h z)) v =
      Some (VPair (encode 8 (fst L)) (encode 8 (snd L))).
  Proof.
    intros. subst L.
    destruct h, z; cbn [A_t D_t E_t lanes_val] in *; cbv zeta in *.
    - core_chain (VPair (VPair (VPair (VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 hp) (encode 8 hn)))
                     (VPair (encode 8 c1p) (encode 8 c1n))) (VPair (encode 8 c2p) (encode 8 c2n)))
                     (VPair (encode 8 zp) (encode 8 zn))) A_HZ D_HZ E_HZ.
    - core_chain (VPair (VPair (VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 hp) (encode 8 hn)))
                     (VPair (encode 8 c1p) (encode 8 c1n))) (VPair (encode 8 c2p) (encode 8 c2n))) A_HN D_HN E_HN.
    - core_chain (VPair (VPair (VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 c1p) (encode 8 c1n)))
                     (VPair (encode 8 c2p) (encode 8 c2n))) (VPair (encode 8 zp) (encode 8 zn))) A_NZ D_NZ E_NZ.
    - core_chain (VPair (VPair (VPair (encode 8 c0p) (encode 8 c0n)) (VPair (encode 8 c1p) (encode 8 c1n)))
                     (VPair (encode 8 c2p) (encode 8 c2n))) A_NN D_NN E_NN.
  Qed.

  (** [Fp._finish] without a fold. *)
  Lemma fin_eval X v a b :
    0 <= a < 2 ^ 256 -> 0 <= b < 2 ^ 256 -> eval w X v = Some (VPair (encode 8 a) (encode 8 b)) ->
    eval w (Comp X F) v = Some (VPair (encode 8 (fst (fin (a, b)))) (encode 8 (snd (fin (a, b))))).
  Proof.
    intros Ha Hb HX. rewrite (eval_comp_eq w X F v _ HX).
    let t' := eval cbv in F in change F with t'. sym_eval.
    unfold fin, sadd, smul, sneg. cbn [fst snd]. reflexivity.
  Qed.
End Core.

(** ** The fold ([Fp._finish] with a fold) *)

(** The table's words: A_t − t 2^252 mod ρ (added to Z0) and B_t (added to Z1), as [fold2] adds them. *)
Definition FA (t : Z) : Z := (fst (nth (Z.to_nat t) FOLD (0, 0)) - t * FOLD_UNIT) mod p_s.
Definition FB (t : Z) : Z := snd (nth (Z.to_nat t) FOLD (0, 0)).

(** The select: [DIGIT4] on the top 4 bits, then the case tree of the 16 constants. *)
Definition fold_sel : term := match FOLD1 with Pair (Comp (Comp _ d) t) _ => Comp d t | _ => Unit end.

Lemma fold_select w x : 0 <= x < 16 ->
  eval w fold_sel (encode 2 x) = Some (VPair (encode 8 (FA x)) (encode 8 (FB x))).
Proof.
  intros Hx.
  assert (x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/ x = 7 \/ x = 8 \/ x = 9 \/ x = 10 \/
          x = 11 \/ x = 12 \/ x = 13 \/ x = 14 \/ x = 15) as Hc by lia.
  repeat (destruct Hc as [-> | Hc]; [vm_compute; reflexivity |]). subst x. vm_compute. reflexivity.
Qed.

Lemma div_252 x : x / modulus 7 / modulus 6 / modulus 5 / modulus 4 / modulus 3 / modulus 2 = x / FOLD_UNIT.
Proof.
  change (modulus 7) with (2 ^ 128). change (modulus 6) with (2 ^ 64). change (modulus 5) with (2 ^ 32).
  change (modulus 4) with (2 ^ 16). change (modulus 3) with (2 ^ 8). change (modulus 2) with (2 ^ 4).
  rewrite !Z.div_div by lia. reflexivity.
Qed.

Section Fold.
  Variable w : env.

  Lemma fold_eval X v zp zn :
    0 <= zp < p_s -> 0 <= zn < 2 ^ 256 -> eval w X v = Some (VPair (encode 8 zp) (encode 8 zn)) ->
    let Z1 := snd (fin (zp, zn)) in
    eval w (Comp (Comp (Comp X FOLD1) FOLD2) FOLD3) v =
      Some (VPair (encode 8 (fst (fold2 zp Z1))) (encode 8 (snd (fold2 zp Z1)))).
  Proof.
    intros Hzp Hzn HX Z1. pose proof p_s_bounds as Hps.
    assert (Ht : 0 <= zp / FOLD_UNIT < 16).
    { split; [apply Z.div_pos; [lia | reflexivity] | apply Z.div_lt_upper_bound; [reflexivity |]].
      rewrite (Z.mul_comm FOLD_UNIT 16), FOLD_UNIT_16. lia. }
    assert (H1 : eval w FOLD1 (VPair (encode 8 zp) (encode 8 zn)) =
                 Some (VPair (VPair (encode 8 (FA (zp / FOLD_UNIT))) (encode 8 (FB (zp / FOLD_UNIT))))
                             (VPair (encode 8 zp) (encode 8 Z1)))).
    { unfold FOLD1.
      rewrite (encode_S 7 zp), (encode_S 6 (zp / modulus 7)), (encode_S 5 (zp / modulus 7 / modulus 6)),
        (encode_S 4 (zp / modulus 7 / modulus 6 / modulus 5)),
        (encode_S 3 (zp / modulus 7 / modulus 6 / modulus 5 / modulus 4)),
        (encode_S 2 (zp / modulus 7 / modulus 6 / modulus 5 / modulus 4 / modulus 3)).
      cbn [eval].
      rewrite <- (encode_S 2 (zp / modulus 7 / modulus 6 / modulus 5 / modulus 4 / modulus 3)),
        <- (encode_S 3 (zp / modulus 7 / modulus 6 / modulus 5 / modulus 4)),
        <- (encode_S 4 (zp / modulus 7 / modulus 6 / modulus 5)), <- (encode_S 5 (zp / modulus 7 / modulus 6)),
        <- (encode_S 6 (zp / modulus 7)), <- (encode_S 7 zp).
      rewrite div_252.
      change (match eval w DIGIT4 (encode 2 (zp / FOLD_UNIT)) with Some b => eval w n222 b | None => None end)
        with (eval w fold_sel (encode 2 (zp / FOLD_UNIT))).
      rewrite fold_select by exact Ht. cbv beta iota.
      let t' := eval cbv in n226 in change n226 with t'. sym_eval. reflexivity. }
    assert (HA : 0 <= FA (zp / FOLD_UNIT) < 2 ^ 256) by (unfold FA; apply mod_p_s_word).
    assert (HB : 0 <= FB (zp / FOLD_UNIT) < 2 ^ 256).
    { destruct (fold_entry_spec _ _ (fold_table_ok (Z.to_nat (zp / FOLD_UNIT)) ltac:(lia))) as (_ & _ & HB & _).
      pose proof FOLD1_bounds. unfold FB. lia. }
    assert (HZ1 : 0 <= Z1 < 2 ^ 256) by (unfold Z1, fin, smul; cbn [snd]; apply mod_n_s_word).
    eapply eval_comp_chain; [eapply eval_comp_chain; [eapply eval_comp_chain; [exact HX | exact H1] |] |].
    - unfold FOLD2. cbn [eval]. reflexivity.
    - unfold FOLD3. cbn [eval]. rewrite fe_add_words, scalar_add_words by lia.
      unfold fold2, fadd, sadd, FA, FB. reflexivity.
  Qed.
End Fold.
