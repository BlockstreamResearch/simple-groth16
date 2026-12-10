(** * BLS12-381's parameters: the shared base of both tracks (G0, frozen)

    Copied from groth16-bn254/theories/Pairing/Relations.v (commit a0290b7), its head (F_p2, the twist's points,
    the Frobenius constants, [FROB_W], the loop's steps), with p from Arith/Constants.v and the integers from
    Math/BN254.v.  Changed: BLS12-381's x, p, r; ξ = 1 + u and the M-type twist b' = 4ξ; ψ divides by
    γ_{1,2}, γ_{1,3} ([PSI_X], [PSI_Y]); the loop runs over the bits of |x| (63 doublings, 5 additions, no NAF,
    no Frobenius additions).

    [groth/bls12_381/ref.py]: x = −0xd201000000010000, r = x^4 − x^2 + 1, p = (x − 1)^2 r / 3 + x; F_p2 = F_p[u]/(u^2 + 1);
    [poly.py: FROB_W]; [pairing.py: loop_steps].  Each constant is checked against its definition by computation.
    Track A and track B import this file and never edit it (proofs/bls12-381/CLAUDE.md, section Ownership). *)

From Stdlib Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.

(** ** The integers from x *)

(** [ref.X]: the curve's parameter, negative. *)
Definition x : Z := -0xd201000000010000.
Definition X_ABS : Z := 0xd201000000010000.

(** [ref.P], the base field's prime (381 bits), and [ref.R], the group order (255 bits). *)
Definition p : Z :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab.
Definition r : Z := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001.

Definition bls_r (x : Z) : Z := x ^ 4 - x ^ 2 + 1.
Definition bls_p (x : Z) : Z := (x - 1) ^ 2 * bls_r x / 3 + x.

Lemma x_abs : X_ABS = - x.
Proof. reflexivity. Qed.

Lemma r_of_x : r = bls_r x.
Proof. vm_compute. reflexivity. Qed.

(** The division by 3 in [bls_p] is exact. *)
Lemma p_div3 : ((x - 1) ^ 2 * bls_r x) mod 3 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma p_of_x : p = bls_p x.
Proof. vm_compute. reflexivity. Qed.

Lemma p_pos : 0 < p.
Proof. vm_compute. reflexivity. Qed.

Lemma p_bits : 2 ^ 380 <= p < 2 ^ 381.
Proof. split; vm_compute; congruence. Qed.

Lemma r_bits : 2 ^ 254 <= r < 2 ^ 255.
Proof. split; vm_compute; congruence. Qed.

(** p ≡ 1 (mod 6), so the exponents i (p − 1) / 6 of the Frobenius constants are exact; p ≡ 3 (mod 4), so u^2 + 1
    has no root and F_p2 is a field (track B proves it). *)
Lemma p_mod6 : p mod 6 = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma p_mod4 : p mod 4 = 3.
Proof. vm_compute. reflexivity. Qed.

(** ** F_p2 and the twist's points: (c0, c1) is c0 + c1 u, u^2 = −1 *)

Definition fp2 : Type := (Z * Z)%type.

Definition f2mul (a b : fp2) : fp2 :=
  ((fst a * fst b - snd a * snd b) mod p, (fst a * snd b + snd a * fst b) mod p).
Definition f2conj (a : fp2) : fp2 := (fst a, (- snd a) mod p).
Definition f2neg (a : fp2) : fp2 := ((- fst a) mod p, (- snd a) mod p).

(** a^n by squaring, on the binary digits of n (n is never unfolded to a unary nat). *)
Fixpoint f2pow_pos (a : fp2) (n : positive) : fp2 :=
  match n with
  | xH => (fst a mod p, snd a mod p)
  | xO m => let b := f2pow_pos a m in f2mul b b
  | xI m => let b := f2pow_pos a m in f2mul (f2mul b b) a
  end.
Definition f2pow (a : fp2) (n : Z) : fp2 :=
  match n with Zpos m => f2pow_pos a m | _ => (1, 0) end.

(** [ref.XI] = 1 + u, the non-residue of F_p6 = F_p2[v]/(v^3 − ξ). *)
Definition XI : fp2 := (1, 1).

(** [ref.TWIST_B] = 4ξ: E' is y^2 = x^3 + 4ξ over F_p2 (an M-type twist). *)
Definition TWIST_B : fp2 := (4, 4).

Lemma twist_b_xi : f2mul (4, 0) XI = TWIST_B.
Proof. vm_compute. reflexivity. Qed.

Definition g2pt : Type := (fp2 * fp2)%type.

Definition g2_neg (q : g2pt) : g2pt := (fst q, f2neg (snd q)).

(** [ref.FROB1][i] = ξ^(i (p − 1) / 6), for i = 2, 3. *)
Definition FROB1_2 : fp2 :=
  (0, 4002409555221667392624310435006688643935503118305586438271171395842971157480381377015405980053539358417135540939436).
Definition FROB1_3 : fp2 :=
  (1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257,
   1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257).

Lemma frob1_2_def : FROB1_2 = f2pow XI (2 * (p - 1) / 6).
Proof. vm_compute. reflexivity. Qed.

Lemma frob1_3_def : FROB1_3 = f2pow XI (3 * (p - 1) / 6).
Proof. vm_compute. reflexivity. Qed.

(** [ref.PSI_X], [ref.PSI_Y]: the inverses of [FROB1_2] and [FROB1_3]. *)
Definition PSI_X : fp2 :=
  (0, 4002409555221667392624310435006688643935503118305586438271171395842971157480381377015405980053539358417135540939437).
Definition PSI_Y : fp2 :=
  (2973677408986561043442465346520108879172042883009249989176415018091420807192182638567116318576472649347015917690530,
   1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257).

Lemma psi_x_inv : f2mul FROB1_2 PSI_X = (1, 0).
Proof. vm_compute. reflexivity. Qed.

Lemma psi_y_inv : f2mul FROB1_3 PSI_Y = (1, 0).
Proof. vm_compute. reflexivity. Qed.

(** ψ, the p-power Frobenius through the twist ([ref.g2_frobenius]): for an M-type twist the point (x, y) of E'
    is (x / w^2, y / w^3) on E, so ψ(x, y) = (conj(x) / γ_{1,2}, conj(y) / γ_{1,3}). *)
Definition g2_frobenius (q : g2pt) : g2pt :=
  (f2mul (f2conj (fst q)) PSI_X, f2mul (f2conj (snd q)) PSI_Y).

(** [poly.FROB_W]: t = π(w) = w^p modulo M = w^12 − 2w^6 + 2, as the terms (k, g) of g w^k: t = a w + b w^7.
    Its value is checked by track B (B5). *)
Definition FROB_W : list (nat * Z) :=
  [(1%nat, 3699099184852670630486504326366823957760732022002356992020042909103225195948437585701677765097109891745284740289733);
   (7%nat, 151655185184498381465642749684540099398075398968325446656007613510403227271200139370504932015952886146304766135027)].

(** ** The loop's steps *)

(** The binary digits of n, least significant first. *)
Fixpoint bits_lsb (fuel : nat) (n : Z) : list bool :=
  match fuel with
  | O => []
  | S f => if n =? 0 then [] else Z.odd n :: bits_lsb f (Z.div2 n)
  end.

(** [ref.ATE_BITS]: the bits of |x|, most significant first. *)
Definition ATE_BITS : list bool := rev (bits_lsb 70 X_ABS).

(** The value of a list of bits, most significant first. *)
Definition bits_val (bs : list bool) : Z :=
  fold_left (fun acc (b : bool) => 2 * acc + (if b then 1 else 0)) bs 0.

Lemma ate_bits_ok :
  bits_val ATE_BITS = X_ABS /\ length ATE_BITS = 64%nat /\ hd false ATE_BITS = true.
Proof. vm_compute. repeat split. Qed.

(** 'D' (a doubling), 'A' (an addition of B). *)
Inductive kind := KD | KA.

(** [pairing.loop_steps]: from the second most significant bit down, a doubling, then an addition for a bit 1. *)
Definition STEPS : list kind :=
  flat_map (fun b : bool => KD :: (if b then [KA] else [])) (tl ATE_BITS).

Definition is_kind (k k' : kind) : bool :=
  match k, k' with KD, KD | KA, KA => true | _, _ => false end.

Lemma steps_count :
  length (filter (is_kind KD) STEPS) = 63%nat /\ length (filter (is_kind KA) STEPS) = 5%nat /\
  length STEPS = 68%nat.
Proof. vm_compute. repeat split. Qed.
