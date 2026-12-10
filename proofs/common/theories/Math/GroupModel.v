(** * A computable model of the chord-tangent law, checked by slopes (M6a)

    Over any type with field operations that a map sends to a field's: [tbm] computes [k] P by double-and-add,
    each addition or doubling with a slope from a list, which [chk] checks by one multiplication; [mo_tbm]: if the
    run succeeds its result maps to [bmul k] of P's image.  [hasse_one]: when only one multiple of n lies in
    Hasse's interval of q, the group order is n.  Split out of BN254's [Math/GroupCerts.v], which keeps the
    certificates for BN254's groups. *)

From Stdlib Require Import ZArith Lia Zpow_facts.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq choice fintype finset div prime ssralg.
From mathcomp Require Import fingroup ring_tactic field_tactic.
From Common Require Import Math.Affine Math.GroupLaw Math.PointGroup.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Record ops (T : Type) := Ops {
  oadd : T -> T -> T; osub : T -> T -> T; omul : T -> T -> T; oneg : T -> T; oeq : T -> T -> bool; o0 : T }.

Section Model.
Variables (T : Type) (o : ops T).
Definition tdbl (s : T) (P : T * T) : T * T :=
  let x := osub o (omul o s s) (oadd o P.1 P.1) in (x, osub o (omul o s (osub o P.1 x)) P.2).
Definition tchord (s : T) (P Q : T * T) : T * T :=
  let x := osub o (osub o (omul o s s) P.1) Q.1 in (x, osub o (omul o s (osub o P.1 x)) P.2).
Definition tadd (s : T) (P Q : option (T * T)) : option (T * T) :=
  match P, Q with
  | None, _ => Q
  | Some _, None => P
  | Some p, Some q => if oeq o p.1 q.1 then (if oeq o p.2 (oneg o q.2) then None else Some (tdbl s p))
                      else Some (tchord s p q)
  end.
Definition chk (s : T) (P Q : option (T * T)) : bool :=
  match P, Q with
  | Some p, Some q =>
      if oeq o p.1 q.1 then
        (if oeq o p.2 (oneg o q.2) then true
         else let y2 := oadd o p.2 p.2 in let x2 := omul o p.1 p.1 in
              ~~ oeq o y2 (o0 o) && oeq o (omul o s y2) (oadd o (oadd o x2 x2) x2))
      else oeq o (omul o s (osub o q.1 p.1)) (osub o q.2 p.2)
  | _, _ => true
  end.
(** [k] P by double-and-add from the top bit, the slopes taken in order from [ss]. *)
Fixpoint tbm (k : positive) (P : option (T * T)) (ss : list T) : option (option (T * T) * list T) :=
  match k with
  | xH => Some (P, ss)
  | xO k' => match tbm k' P ss with
             | Some (Q, s :: ss') => if chk s Q Q then Some (tadd s Q Q, ss') else None
             | _ => None
             end
  | xI k' => match tbm k' P ss with
             | Some (Q, s :: s' :: ss') =>
                 if chk s Q Q && chk s' (tadd s Q Q) P then Some (tadd s' (tadd s Q Q) P, ss') else None
             | _ => None
             end
  end.

Variables (K : fieldType) (m : T -> K).
Hypotheses (madd : forall a b, m (oadd o a b) = m a + m b) (msub : forall a b, m (osub o a b) = m a - m b)
  (mmul : forall a b, m (omul o a b) = m a * m b) (mneg : forall a, m (oneg o a) = - m a)
  (meq : forall a b, oeq o a b = (m a == m b)) (m0 : m (o0 o) = 0).
Definition mo (P : option (T * T)) : option (K * K) := omap (fun p => (m p.1, m p.2)) P.

Lemma mo_add s P Q : chk s P Q -> mo (tadd s P Q) = add (mo P) (mo Q).
Proof.
  case: P Q => [[x1 y1]|] [[x2 y2]|] //=. rewrite !meq mneg.
  case: (eqVneq (m x1) (m x2)) => Hx /=.
  - case: (eqVneq (m y1) (- m y2)) => Hy //=. rewrite !(madd, mmul) m0 => /andP [Hy0 /eqP Hs].
    have Ey : m y1 + m y1 = 2%:R * m y1 by rewrite mulr_natl mulr2n.
    rewrite Ey in Hy0 Hs.
    have Hl : m s = dbl_l (m x1, m y1).
    { rewrite /dbl_l /= -[m s](mulfK Hy0) Hs. congr (_ / _). ring. }
    congr Some. rewrite /tdbl /aff_dbl /dbl_x /= !(msub, mmul, madd) -Hl. apply: (f_equal2 pair); ring.
  - move/eqP. rewrite mmul !msub => Hs.
    have Hd : m x2 - m x1 != 0 by rewrite subr_eq0 eq_sym.
    have Hl : m s = add_l (m x1, m y1) (m x2, m y2) by rewrite /add_l /= -Hs mulfK.
    congr Some. rewrite /tchord /aff_add /add_x /= !(msub, mmul) -Hl. apply: (f_equal2 pair); ring.
Qed.

Lemma mo_tbm k P ss R ss' : tbm k P ss = Some (R, ss') -> mo R = bmul k (mo P).
Proof.
  elim: k R ss' => [k IH|k IH|] R ss' /=.
  - case E: (tbm k P ss) => [[Q [|s [|s' ss2]]]|] //. case: ifP => // /andP [C1 C2] [<- _].
    by rewrite mo_add // mo_add // (IH _ _ E).
  - case E: (tbm k P ss) => [[Q [|s ss2]]|] //. case: ifP => // C [<- _]. by rewrite mo_add // (IH _ _ E).
  - by case=> <-.
Qed.
End Model.

(** One multiple of n in the Hasse interval of q: z = 1. *)
Lemma hasse_one (q n z : Z) : (0 <= z)%Z -> (0 < n)%Z -> ((z * n - q - 1) ^ 2 <= 4 * q)%Z ->
  (4 * q < (q + 1) ^ 2)%Z -> (0 <= 2 * n - q - 1)%Z -> (4 * q < (2 * n - q - 1) ^ 2)%Z -> z = 1%Z.
Proof.
  move=> Hz Hn H H0 H1 H2.
  have [E|[E|Hz2]] : (z = 0 \/ z = 1 \/ 2 <= z)%Z by lia.
  - subst z. nia.
  - by [].
  - have HA : (2 * n - q - 1 <= z * n - q - 1)%Z by nia.
    have : ((2 * n - q - 1) ^ 2 <= (z * n - q - 1) ^ 2)%Z by apply: Z.pow_le_mono_l; lia.
    lia.
Qed.
