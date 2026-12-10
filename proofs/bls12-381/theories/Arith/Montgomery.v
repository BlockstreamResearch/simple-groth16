(** * Level 1: the two-step CRT-Montgomery reduction is exact, and the fold keeps the residue

    Copied from groth16-bn254/theories/Arith/Montgomery.v (commit a0290b7).  Changed: an element is two words
    (X0 + X1 ρ, R = ρ^2), so the reduction is two Montgomery steps, one per column, with the column 0 given as
    c0 and h (c0 + 2^128 h); and a fold ends it ([fp.py: Fp._reduce, Fp._finish, Field.fold]).

    A sum of products is known to the program only as its columns c0, h, c1, c2 (and a value z added at the end),
    each by its residues mod ρ ([fe_*] jets) and mod n_s ([scalar_*] jets).  [reduce2] is what the jets compute
    from those residues, in the generator's order:

    <<
      m  = (c0 + 2^128 hL) C1 mod ρ                    hL = h mod ρ, hH = (h − hL) / ρ (exact, scalar jets)
      T  = (c0 + 2^128 hL + m q0) / ρ                  exact, below n_s
      U1 = c1 + m q1 + 2^128 hH + T
      m2 = U1 C1 mod ρ
      T2 = (U1 + m2 q0) / ρ                            exact, below n_s
      Z  = c2 + m2 q1 + z + T2,   Z0 = Z mod ρ,  Z1 = (Z − Z0) / ρ
    >>

    [reduce2_spec]: under the generator's bounds ([red_tmax], [red_t2max], [red_zmax]: [fp.py: Fp._plan]),
    Z ρ^2 = c0 + 2^128 h + ρ c1 + ρ^2 c2 + ρ^2 z + (m + m2 ρ) q, so ([reduce2_mod_q]) Z = (the sum) R^-1 + z
    (mod q), and Z is at most [red_zmax].  [fold2_spec]: the fold replaces the top 4 bits t of Z0 by
    (A_t, B_t), keeps the residue mod q, and leaves Z0' <= FOLD0 < 2^253, Z1' <= Z1 + FOLD1. *)

From Stdlib Require Import ZArith List Lia.
From Common Require Import Simplicity.Jets.
From BLS12381 Require Import Arith.Constants.
Import ListNotations.
Open Scope Z_scope.

(** ** The jets on integers: [fe_add], [fe_multiply], [scalar_add], [scalar_multiply], [scalar_negate] *)

Definition fadd (a b : Z) : Z := (a + b) mod p_s.
Definition fmul (a b : Z) : Z := (a * b) mod p_s.
Definition sadd (a b : Z) : Z := (a + b) mod n_s.
Definition smul (a b : Z) : Z := (a * b) mod n_s.
Definition sneg (a : Z) : Z := (- a) mod n_s.

(** A residue in an argument may be dropped, and nested additions flattened. *)
Lemma fadd_l a b : fadd (a mod p_s) b = fadd a b.
Proof. unfold fadd. apply Z.add_mod_idemp_l. pose proof p_s_bounds. lia. Qed.
Lemma fadd_r a b : fadd a (b mod p_s) = fadd a b.
Proof. unfold fadd. apply Z.add_mod_idemp_r. pose proof p_s_bounds. lia. Qed.
Lemma fadd_fadd a b c : fadd (fadd a b) c = fadd (a + b) c.
Proof. apply fadd_l. Qed.
Lemma sadd_l a b : sadd (a mod n_s) b = sadd a b.
Proof. unfold sadd. apply Z.add_mod_idemp_l. pose proof n_s_bounds. lia. Qed.
Lemma sadd_r a b : sadd a (b mod n_s) = sadd a b.
Proof. unfold sadd. apply Z.add_mod_idemp_r. pose proof n_s_bounds. lia. Qed.
Lemma sadd_sadd a b c : sadd (sadd a b) c = sadd (a + b) c.
Proof. apply sadd_l. Qed.
Lemma fadd_sum a b c d : fadd (fadd a b + c) d = fadd (a + b + c) d.
Proof. unfold fadd at 2. rewrite <- fadd_l, Z.add_mod_idemp_l, fadd_l; [reflexivity|]. pose proof p_s_bounds. lia. Qed.
Lemma sadd_sum a b c d : sadd (sadd a b + c) d = sadd (a + b + c) d.
Proof. unfold sadd at 2. rewrite <- sadd_l, Z.add_mod_idemp_l, sadd_l; [reflexivity|]. pose proof n_s_bounds. lia. Qed.

(** Flatten nested [fadd]s (or [sadd]s) of products into one residue: the mods inside go first. *)
Ltac flat_adds :=
  unfold fmul, smul;
  repeat ((rewrite fadd_l) || (rewrite fadd_r) || (rewrite sadd_l) || (rewrite sadd_r) ||
          (rewrite fadd_sum) || (rewrite sadd_sum) || (rewrite fadd_fadd) || (rewrite sadd_sadd)).

(** ** The reduction, as the jets compute it ([Fp._reduce]: stages a to e; [Fp._finish] with fold=False) *)

(** On the lanes: the residues mod ρ (p) and mod n_s (n) of c0, h, c1, c2 and z, as the program has them. *)
Definition reduce2_lanes (c0p c0n hp hn c1p c1n c2p c2n zp zn : Z) : Z * Z :=
  let m := fmul (fadd c0p (fmul hp K128)) C1 in
  let v0n := sadd c0n (smul hp K128) in
  let hh := smul (sadd hn (sneg hp)) C3 in
  let t := smul (sadd v0n (smul m Q0)) C3 in
  let w1p := fadd (fadd c1p (fmul m Q1)) (fmul hh K128) in
  let w1n := sadd (sadd c1n (smul m Q1)) (smul hh K128) in
  let m2 := fmul (fadd w1p t) C1 in
  let v1n := sadd w1n t in
  let t2 := smul (sadd v1n (smul m2 Q0)) C3 in
  let w2p := fadd (fadd c2p (fmul m2 Q1)) zp in
  let w2n := sadd (sadd c2n (smul m2 Q1)) zn in
  let zp' := fadd w2p t2 in
  let zn' := sadd w2n t2 in
  (zp', smul (sadd zn' (sneg zp')) C3).

Definition reduce2 (c0 h c1 c2 z : Z) : Z * Z :=
  reduce2_lanes (c0 mod p_s) (c0 mod n_s) (h mod p_s) (h mod n_s) (c1 mod p_s) (c1 mod n_s)
                (c2 mod p_s) (c2 mod n_s) (z mod p_s) (z mod n_s).

(** The generator's bounds ([Fp._plan]: t_max, t2_max, z_max): the quotients T, T2 are at most [red_tmax],
    [red_t2max], and Z at most [red_zmax]. *)
Definition red_tmax (c0 h : Z) : Z := (c0 + K128 * (h mod p_s) + (p_s - 1) * Q0) / p_s.
Definition red_t2max (c0 h c1 : Z) : Z :=
  (c1 + K128 * (h / p_s) + (p_s - 1) * Q1 + red_tmax c0 h + (p_s - 1) * Q0) / p_s.
Definition red_zmax (c0 h c1 c2 z : Z) : Z := c2 + (p_s - 1) * Q1 + red_t2max c0 h c1 + z.

(** ** One Montgomery step *)

Lemma ps_pos : 0 < p_s.
Proof. apply p_s_bounds. Qed.

Lemma ns_pos : 0 < n_s.
Proof. apply n_s_bounds. Qed.

(** Y ρ, divided by ρ in the scalar jets: exact for Y below n_s. *)
Lemma smul_C3_exact (Y : Z) : 0 <= Y < n_s -> smul ((Y * p_s) mod n_s) C3 = Y.
Proof.
  intros HY. pose proof ns_pos. unfold smul.
  rewrite Z.mul_mod_idemp_l by lia.
  replace (Y * p_s * C3) with (Y * (p_s * C3)) by ring.
  rewrite <- Z.mul_mod_idemp_r, C3_spec, Z.mul_1_r by lia.
  apply Z.mod_small. lia.
Qed.

(** X − (X mod ρ), divided by ρ in the scalar jets: the quotient X / ρ, for X below ρ n_s. *)
Lemma div_rho_exact (X : Z) : 0 <= X < CRT_RANGE -> smul (sadd (X mod n_s) (sneg (X mod p_s))) C3 = X / p_s.
Proof.
  intros HX. pose proof ps_pos. pose proof ns_pos. unfold CRT_RANGE in HX.
  assert (E : sadd (X mod n_s) (sneg (X mod p_s)) = ((X / p_s) * p_s) mod n_s).
  { unfold sadd, sneg. rewrite Z.add_mod_idemp_r, Z.add_mod_idemp_l by lia. f_equal.
    pose proof (Z.div_mod X p_s ltac:(lia)). lia. }
  rewrite E. apply smul_C3_exact. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia.
Qed.

(** m = (X mod ρ) C1 mod ρ makes X + m q0 a multiple of ρ, and the scalar jets compute its quotient. *)
Lemma step_exact (X : Z) :
  0 <= X -> (X + (p_s - 1) * Q0) / p_s < n_s ->
  let m := ((X mod p_s) * C1) mod p_s in
  0 <= m < p_s /\ (X + m * Q0) mod p_s = 0 /\
  smul (sadd (X mod n_s) (smul m Q0)) C3 = (X + m * Q0) / p_s /\
  0 <= (X + m * Q0) / p_s <= (X + (p_s - 1) * Q0) / p_s.
Proof.
  intros HX Hb m. pose proof ps_pos. pose proof ns_pos. pose proof Q0_bounds.
  assert (Hm : 0 <= m < p_s) by (apply Z.mod_pos_bound; lia).
  assert (Hdiv : (X + m * Q0) mod p_s = 0).
  { rewrite Z.add_mod by lia. unfold m.
    rewrite Z.mul_mod_idemp_l by lia.
    replace (X mod p_s * C1 * Q0) with (X mod p_s * (Q0 * C1)) by ring.
    rewrite <- Z.mul_mod_idemp_r, C1_spec by lia.
    rewrite Z.add_mod_idemp_r by lia.
    replace (X mod p_s + X mod p_s * (p_s - 1)) with (X mod p_s * p_s) by ring.
    apply Z.mod_mul. lia. }
  assert (Hq : 0 <= (X + m * Q0) / p_s <= (X + (p_s - 1) * Q0) / p_s).
  { split; [apply Z.div_pos; nia|]. apply Z.div_le_mono; nia. }
  split; [exact Hm|]. split; [exact Hdiv|]. split; [|exact Hq].
  assert (E : sadd (X mod n_s) (smul m Q0) = (((X + m * Q0) / p_s) * p_s) mod n_s).
  { unfold sadd, smul. rewrite Z.add_mod_idemp_r, Z.add_mod_idemp_l by lia. f_equal.
    pose proof (Z.div_mod (X + m * Q0) p_s ltac:(lia)). lia. }
  rewrite E. apply smul_C3_exact. lia.
Qed.

(** ** The two steps *)

Section Reduce.
  Variables c0 h c1 c2 z : Z.
  Hypotheses (Hc0 : 0 <= c0) (Hh : 0 <= h < CRT_RANGE) (Hc1 : 0 <= c1) (Hc2 : 0 <= c2) (Hz : 0 <= z).
  Hypotheses (HT : red_tmax c0 h < n_s) (HT2 : red_t2max c0 h c1 < n_s)
             (HZ : red_zmax c0 h c1 c2 z < CRT_RANGE).

  Let hL := h mod p_s.
  Let hH := h / p_s.
  Let V0 := c0 + K128 * hL.

  Let hL_bounds : 0 <= hL < p_s.
  Proof. apply Z.mod_pos_bound, ps_pos. Qed.

  Let hH_nonneg : 0 <= hH.
  Proof. pose proof ps_pos. apply Z.div_pos; lia. Qed.

  Let h_split : h = hL + p_s * hH.
  Proof. pose proof ps_pos. pose proof (Z.div_mod h p_s ltac:(lia)). unfold hL, hH. lia. Qed.

  (** The lanes of the first step are V0's residues, and hh is hH. *)
  Let m_eq : fmul (fadd (c0 mod p_s) (fmul hL K128)) C1 = ((V0 mod p_s) * C1) mod p_s.
  Proof.
    pose proof ps_pos. unfold fmul, fadd, V0. f_equal. f_equal.
    rewrite (Z.mul_comm K128 hL). rewrite (Z.add_mod c0 (hL * K128)) by lia. reflexivity.
  Qed.

  Let v0n_eq : sadd (c0 mod n_s) (smul hL K128) = V0 mod n_s.
  Proof.
    pose proof ns_pos. unfold sadd, smul, V0.
    rewrite (Z.mul_comm K128 hL). rewrite (Z.add_mod c0 (hL * K128)) by lia. reflexivity.
  Qed.

  Let hh_eq : smul (sadd (h mod n_s) (sneg hL)) C3 = hH.
  Proof. apply div_rho_exact. exact Hh. Qed.

  Let V0_nonneg : 0 <= V0.
  Proof. unfold V0, K128. pose proof hL_bounds. lia. Qed.

  Let step1 := step_exact V0 V0_nonneg HT.

  Let m := ((V0 mod p_s) * C1) mod p_s.
  Let T := (V0 + m * Q0) / p_s.
  Let U1 := c1 + m * Q1 + hH * K128 + T.

  Let T_eq : T * p_s = V0 + m * Q0.
  Proof.
    pose proof ps_pos. destruct step1 as (_ & Hdiv & _ & _).
    pose proof (Z.div_mod (V0 + m * Q0) p_s ltac:(lia)). fold m in Hdiv. unfold T. lia.
  Qed.

  Let U1_nonneg : 0 <= U1.
  Proof.
    destruct step1 as (Hm & _ & _ & HTb). fold m in Hm, HTb. fold T in HTb.
    pose proof Q1_bounds. unfold U1, K128. nia.
  Qed.

  Let U1_bound : U1 <= c1 + K128 * hH + (p_s - 1) * Q1 + red_tmax c0 h.
  Proof.
    destruct step1 as (Hm & _ & _ & HTb). fold m in Hm, HTb. fold T in HTb.
    pose proof Q1_bounds. unfold U1, red_tmax. fold hL V0.
    assert (m * Q1 <= (p_s - 1) * Q1) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
  Qed.

  Let HU1 : (U1 + (p_s - 1) * Q0) / p_s < n_s.
  Proof.
    pose proof ps_pos. pose proof Q0_bounds.
    eapply Z.le_lt_trans; [|exact HT2]. unfold red_t2max. fold hH.
    apply Z.div_le_mono; [lia|]. pose proof U1_bound. lia.
  Qed.

  Let step2 := step_exact U1 U1_nonneg HU1.

  Let m2 := ((U1 mod p_s) * C1) mod p_s.
  Let T2 := (U1 + m2 * Q0) / p_s.
  Let Zv := c2 + m2 * Q1 + z + T2.

  Let T2_eq : T2 * p_s = U1 + m2 * Q0.
  Proof.
    pose proof ps_pos. destruct step2 as (_ & Hdiv & _ & _).
    pose proof (Z.div_mod (U1 + m2 * Q0) p_s ltac:(lia)). fold m2 in Hdiv. unfold T2. lia.
  Qed.

  Let Zv_bounds : 0 <= Zv <= red_zmax c0 h c1 c2 z.
  Proof.
    pose proof ps_pos. pose proof Q0_bounds. pose proof Q1_bounds.
    destruct step2 as (Hm2 & _ & _ & HT2b). fold m2 in Hm2, HT2b. fold T2 in HT2b.
    assert (HT2m : T2 <= red_t2max c0 h c1).
    { eapply Z.le_trans; [exact (proj2 HT2b)|]. unfold red_t2max. fold hH.
      apply Z.div_le_mono; [lia|]. pose proof U1_bound. lia. }
    assert (m2 * Q1 <= (p_s - 1) * Q1) by (apply Z.mul_le_mono_nonneg_r; lia).
    unfold Zv, red_zmax. nia.
  Qed.

  (** The lanes, step by step. *)
  Let lanes :
    reduce2 c0 h c1 c2 z = (Zv mod p_s, smul (sadd (Zv mod n_s) (sneg (Zv mod p_s))) C3).
  Proof.
    pose proof ps_pos. pose proof ns_pos.
    destruct step1 as (_ & _ & Ht & _). fold m in Ht. fold T in Ht.
    destruct step2 as (_ & _ & Ht2 & _). fold m2 in Ht2. fold T2 in Ht2.
    unfold reduce2, reduce2_lanes. fold hL. rewrite m_eq, v0n_eq. fold m. rewrite Ht. fold T.
    unfold sneg at 1. fold (sneg hL). rewrite hh_eq.
    assert (Ew1p : fadd (fadd (fadd (c1 mod p_s) (fmul m Q1)) (fmul hH K128)) T = U1 mod p_s).
    { flat_adds. reflexivity. }
    assert (Ev1n : sadd (sadd (sadd (c1 mod n_s) (smul m Q1)) (smul hH K128)) T = U1 mod n_s).
    { flat_adds. reflexivity. }
    assert (Em2 : fmul (fadd (fadd (fadd (c1 mod p_s) (fmul m Q1)) (fmul hH K128)) T) C1 = m2).
    { unfold fmul at 1. rewrite Ew1p. reflexivity. }
    cbv zeta. rewrite Em2, Ev1n, Ht2. fold T2.
    assert (Ezp : fadd (fadd (fadd (c2 mod p_s) (fmul m2 Q1)) (z mod p_s)) T2 = Zv mod p_s).
    { flat_adds. reflexivity. }
    assert (Ezn : sadd (sadd (sadd (c2 mod n_s) (smul m2 Q1)) (z mod n_s)) T2 = Zv mod n_s).
    { flat_adds. reflexivity. }
    rewrite Ezp, Ezn. reflexivity.
  Qed.

  Theorem reduce2_spec :
    exists m m2, 0 <= m < p_s /\ 0 <= m2 < p_s /\
      fst (reduce2 c0 h c1 c2 z) = Zv mod p_s /\ snd (reduce2 c0 h c1 c2 z) = Zv / p_s /\
      0 <= Zv <= red_zmax c0 h c1 c2 z /\
      Zv * (p_s * p_s) = c0 + K128 * h + p_s * c1 + p_s * p_s * c2 + p_s * p_s * z + (m + m2 * p_s) * q.
  Proof.
    pose proof ps_pos. pose proof ns_pos.
    destruct step1 as (Hm & _ & _ & _). fold m in Hm.
    destruct step2 as (Hm2 & _ & _ & _). fold m2 in Hm2.
    exists m, m2. rewrite lanes. cbn [fst snd].
    split; [exact Hm|]. split; [exact Hm2|]. split; [reflexivity|]. split.
    { apply div_rho_exact. pose proof Zv_bounds. lia. }
    split; [exact Zv_bounds|].
    assert (E1 : Zv * (p_s * p_s) = (c2 + m2 * Q1 + z) * (p_s * p_s) + (T2 * p_s) * p_s)
      by (unfold Zv; ring).
    rewrite E1, T2_eq.
    assert (E2 : (c2 + m2 * Q1 + z) * (p_s * p_s) + (U1 + m2 * Q0) * p_s
               = (c2 + m2 * Q1 + z) * (p_s * p_s) + (c1 + m * Q1 + hH * K128 + m2 * Q0) * p_s + T * p_s)
      by (unfold U1; ring).
    rewrite E2, T_eq. unfold V0. rewrite h_split, q_split. ring.
  Qed.

  (** Z is the two words (Z0, Z1). *)
  Theorem reduce2_words :
    let Zw := reduce2 c0 h c1 c2 z in
    0 <= fst Zw < p_s /\ 0 <= snd Zw /\ fst Zw + snd Zw * p_s <= red_zmax c0 h c1 c2 z.
  Proof.
    pose proof ps_pos. cbv zeta. destruct reduce2_spec as (m' & m2' & _ & _ & E0 & E1 & Hb & _).
    rewrite E0, E1. pose proof (Z.div_mod Zv p_s ltac:(lia)). pose proof (Z.mod_pos_bound Zv p_s ltac:(lia)).
    split; [lia|]. split; [apply Z.div_pos; lia|]. lia.
  Qed.

  (** In F_q: Z = (c0 + 2^128 h + ρ c1 + ρ^2 c2) R^-1 + z. *)
  Theorem reduce2_mod_q :
    let Zw := reduce2 c0 h c1 c2 z in
    (fst Zw + snd Zw * p_s) mod q =
    ((c0 + K128 * h + p_s * c1 + p_s * p_s * c2) * R_inv + z) mod q.
  Proof.
    pose proof ps_pos. pose proof q_pos. cbv zeta.
    destruct reduce2_spec as (m' & m2' & _ & _ & E0 & E1 & _ & E).
    rewrite E0, E1. replace (Zv mod p_s + Zv / p_s * p_s) with Zv
      by (pose proof (Z.div_mod Zv p_s ltac:(lia)); lia).
    rewrite <- (Z.mul_1_r Zv) at 1. rewrite <- R_inv_spec.
    rewrite Z.mul_mod_idemp_r by lia. rewrite Z.mul_assoc, E.
    set (S := c0 + K128 * h + p_s * c1 + p_s * p_s * c2).
    replace ((S + p_s * p_s * z + (m' + m2' * p_s) * q) * R_inv)
      with (S * R_inv + z * (p_s * p_s * R_inv) + ((m' + m2' * p_s) * R_inv) * q) by (unfold S; ring).
    rewrite Z.mod_add by lia.
    rewrite <- (Z.add_mod_idemp_r (S * R_inv)) by lia.
    rewrite <- (Z.mul_mod_idemp_r z (p_s * p_s * R_inv)) by lia.
    rewrite R_inv_spec, Z.mul_1_r, Z.add_mod_idemp_r by lia. reflexivity.
  Qed.
End Reduce.

(** ** The fold ([Fp._finish] with fold=True) *)

(** t, the top 4 bits of Z0, selects (A_t, B_t); the jets add A_t − t 2^252 (mod ρ) to Z0 and B_t to Z1. *)
Definition fold2 (Z0 Z1 : Z) : Z * Z :=
  let t := Z0 / FOLD_UNIT in
  let ab := nth (Z.to_nat t) FOLD (0, 0) in
  (fadd Z0 ((fst ab - t * FOLD_UNIT) mod p_s), sadd Z1 (snd ab)).

Lemma fold_entry_spec t ab :
  fold_entry_ok t ab = true ->
  0 <= fst ab < 2 ^ 250 /\ FOLD_UNIT - 1 + fst ab <= FOLD0 /\ 0 <= snd ab <= FOLD1 /\
  (fst ab + snd ab * p_s - t * FOLD_UNIT) mod q = 0.
Proof.
  unfold fold_entry_ok. intros H.
  repeat match goal with H : andb _ _ = true |- _ => apply andb_prop in H; destruct H end.
  rewrite Z.leb_le in *. rewrite Z.ltb_lt in *. rewrite Z.eqb_eq in *. lia.
Qed.

Theorem fold2_spec (Z0 Z1 : Z) :
  0 <= Z0 < p_s -> 0 <= Z1 -> Z1 + FOLD1 < n_s ->
  let t := Z0 / FOLD_UNIT in
  let ab := nth (Z.to_nat t) FOLD (0, 0) in
  fold2 Z0 Z1 = (Z0 mod FOLD_UNIT + fst ab, Z1 + snd ab) /\
  0 <= Z0 mod FOLD_UNIT + fst ab <= FOLD0 /\ 0 <= snd ab <= FOLD1 /\
  ((Z0 mod FOLD_UNIT + fst ab) + (Z1 + snd ab) * p_s) mod q = (Z0 + Z1 * p_s) mod q.
Proof.
  intros H0 H1 Hn t ab. pose proof ps_pos. pose proof ns_pos. pose proof q_pos. pose proof p_s_bounds.
  assert (HU : 0 < FOLD_UNIT) by reflexivity.
  assert (Ht : 0 <= t < 16).
  { unfold t. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
    rewrite (Z.mul_comm FOLD_UNIT 16), FOLD_UNIT_16. lia. }
  assert (Hok : fold_entry_ok t ab = true).
  { unfold ab. rewrite <- (Z2Nat.id t) at 1 by lia. apply fold_table_ok. lia. }
  destruct (fold_entry_spec t ab Hok) as (HA & HA0 & HB & Hq).
  pose proof (Z.div_mod Z0 FOLD_UNIT ltac:(lia)) as HZ0. fold t in HZ0.
  pose proof (Z.mod_pos_bound Z0 FOLD_UNIT HU) as HZm.
  pose proof fold_room.
  split.
  { unfold fold2. fold t ab. f_equal.
    - unfold fadd. rewrite Z.add_mod_idemp_r by lia.
      replace (Z0 + (fst ab - t * FOLD_UNIT)) with (Z0 mod FOLD_UNIT + fst ab) by lia.
      apply Z.mod_small. lia.
    - unfold sadd. apply Z.mod_small. lia. }
  split; [lia|]. split; [lia|].
  apply Z.mod_divide in Hq; [|lia]. destruct Hq as [k Hk].
  replace (Z0 mod FOLD_UNIT + fst ab + (Z1 + snd ab) * p_s)
    with (Z0 + Z1 * p_s + k * q) by lia.
  apply Z.mod_add. lia.
Qed.
