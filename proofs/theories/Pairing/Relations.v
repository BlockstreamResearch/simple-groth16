(** * [pairing.relations], over a ring: the spec of the loop

    [pairing.py: relations, last_relation, frob_w, frob_even, step_points, parities, combine].  For
    the values of a witness (the points, the slopes lambda, the committed Miller values a, the
    window factors, tau), the relations R_k say that each step of the Miller loop and its end hold.
    The program computes their combination S at z ([combine_rels] over [num_ring z]), and checks
    S(z) = Q(z) M(z) (M5); M6b shows that the relations as polynomials give the pairing equation.

    As in the generator, they are written once over a ring, [ring_ops]: its operations only, the
    laws are not needed to define them.  [num_ring z] is F_p with the variable set to z, as
    [pairing.NumRing]; a ring of polynomials will serve M6b.  [Tests/RelationsTest.v] checks the port
    against the generator on the fixture's witness.

    The constants (kappa, the Frobenius constants, t_n) are copied from bn254.py and poly.py; M6a
    checks each against its definition.  The loop's steps come from the NAF of 6x + 2. *)

From Stdlib Require Import ZArith List.
From Groth16 Require Import Arith.Constants Cert.Zp.
Import ListNotations.
Open Scope Z_scope.

(** ** F_p2 and the twist's points: (c0, c1) is c0 + c1 u, u^2 = -1 *)

Definition fp2 : Type := (Z * Z)%type.

Definition f2mul (a b : fp2) : fp2 :=
  ((fst a * fst b - snd a * snd b) mod p, (fst a * snd b + snd a * fst b) mod p).
Definition f2conj (a : fp2) : fp2 := (fst a, (- snd a) mod p).
Definition f2neg (a : fp2) : fp2 := ((- fst a) mod p, (- snd a) mod p).

Definition g2pt : Type := (fp2 * fp2)%type.

Definition g2_neg (q : g2pt) : g2pt := (fst q, f2neg (snd q)).

(** bn254.FROB1, FROB3 (xi^(i (p^n - 1) / 6)), for i = 2, 3. *)
Definition FROB1_2 : fp2 :=
  (21575463638280843010398324269430826099269044274347216827212613867836435027261,
   10307601595873709700152284273816112264069230130616436755625194854815875713954).
Definition FROB1_3 : fp2 :=
  (2821565182194536844548159561693502659359617185244120367078079554186484126554,
   3505843767911556378687030309984248845540243509899259641013678093033130930403).
Definition FROB3_2 : fp2 :=
  (3772000881919853776433695186713858239009073593817195771773381919316419345261,
   2236595495967245188281701248203181795121068902605861227855261137820944008926).
Definition FROB3_3 : fp2 :=
  (19066677689644738377698246183563772429336693972053703295610958340458742082029,
   18382399103927718843559375435273026243156067647398564021675359801612095278180).

(** psi, the p-power Frobenius through the twist. *)
Definition g2_frobenius (q : g2pt) : g2pt :=
  (f2mul (f2conj (fst q)) FROB1_2, f2mul (f2conj (snd q)) FROB1_3).

(** kappa = 1 / (3 xi). *)
Definition KAPPA : fp2 :=
  (21621313080719284060999498358119991246151234191964923374119659383734918571893,
   4893712837199837956193302097516870446659744364436505290438606033355640005984).

(** poly.FROB_W: t_n = pi^n(w) modulo M, as the terms (k, g) of g w^k. *)
Definition FROB_W (n : nat) : list (nat * Z) :=
  match n with
  | 1%nat => [(1%nat, 13365409060938474037306578913838458522380504351979534994799168652879942015317);
              (7%nat, 16469823323077808223889137241176536799009286646108169935659301613961712198316)]
  | 2%nat => [(1%nat, 21888242871839275220042445260109153167277707414472061641714758635765020556617)]
  | _ => [(1%nat, 8962796994142561318020731828686235839805240740882031587688271515838210497910);
          (7%nat, 303847389135065887422783454877609941456349188919719272345083954437860409601)]
  end.

(** ** The loop's steps *)

Definition BN_X : Z := 4965661367192848881.

(** bn254.naf: the non-adjacent form, least significant digit first. *)
Fixpoint naf_fuel (fuel : nat) (n : Z) : list Z :=
  match fuel with
  | O => []
  | S f => if n =? 0 then [] else
             let d := if Z.odd n then 2 - Z.land n 3 else 0 in d :: naf_fuel f ((n - d) / 2)
  end.

Definition ATE_NAF : list Z := naf_fuel 70 (6 * BN_X + 2).

(** 'D', 'A+', 'A-', 'F1', 'F2'. *)
Inductive kind := KD | KAp | KAm | KF1 | KF2.

(** [pairing.loop_steps]: from the second most significant digit down, a doubling, then an
    addition of +-Q for a digit +-1; then the two Frobenius additions. *)
Definition STEPS : list kind :=
  flat_map (fun d => KD :: (if d =? 0 then [] else if 0 <? d then [KAp] else [KAm]))
           (rev (removelast ATE_NAF))
  ++ [KF1; KF2].

(** [pairing.step_points]: the point added at an addition step, for the G2 point B. *)
Definition step_point (B : g2pt) (kd : kind) : g2pt :=
  match kd with
  | KD | KAp => B
  | KAm => g2_neg B
  | KF1 => g2_frobenius B
  | KF2 => g2_neg (g2_frobenius (g2_frobenius B))
  end.

(** ** The values of a witness ([Prover.witness(...)['values']])

    -A, B, C; the 6 coefficients of a_c (E(c) = (a_c + w) / (a_c - w)); lambda at each step; a at
    each committed step ([] at the others); the window table entries (b1, b2) of each step; tau. *)
Record values := {
  vP : Z * Z;
  vB : g2pt;
  vC : Z * Z;
  vac : list Z;
  vlam : list fp2;
  va : list (list Z);
  vwin : list (list (fp2 * fp2));
  vtau : list Z }.

(** ** A ring's operations, as [pairing.Ring] *)

Record ring_ops := {
  carrier :> Type;
  radd : carrier -> carrier -> carrier;
  rsub : carrier -> carrier -> carrier;
  rmul : carrier -> carrier -> carrier;
  rk : Z -> carrier;                         (* a constant *)
  rX : carrier;                              (* the variable w *)
  reven : list Z -> carrier;                 (* an element of F_p6, sum a_k w^2k *)
  rconj_sub : carrier -> carrier -> carrier  (* x - y, where y(w) = x(-w) *)
}.

Section Relations.
  Variable R : ring_ops.
  Notation add := (radd R).
  Notation sub := (rsub R).
  Notation mul := (rmul R).
  Notation k := (rk R).
  Notation X := (rX R).

  Definition X3 : R := mul (mul X X) X.
  Definition X5 : R := mul (mul X3 X) X.
  Definition U : R := sub (mul X3 X3) (k 9).            (* u = w^6 - 9 *)

  (** An F_p2 element as a polynomial. *)
  Definition phi (a : fp2) : R := add (k (fst a)) (mul (k (snd a)) U).

  (** c3 xP w + c4 w^3: the line yP + c3 xP w + c4 w^3 at the G1 point Pt, without yP. *)
  Definition odd_line (Pt : Z * Z) (c3 c4 : R) : R := add (mul (mul (k (fst Pt)) X) c3) (mul X3 c4).

  (** sigma = (kappa + b1^2) w + b1 b2 w^3 + b2^2 w^5 of a window's table entry (b1, b2). *)
  Definition sigma (b : fp2 * fp2) : R :=
    let B1 := phi (fst b) in let B2 := phi (snd b) in
    add (add (mul (add (phi KAPPA) (mul B1 B1)) X) (mul (mul B1 B2) X3)) (mul (mul B2 B2) X5).

  (** The loop's state: T = (x, y), and u = N / D. *)
  Record lstate := { lx : R; ly : R; lN : R; lD : R }.

  (** Step i of kind kd: its relations are appended to rels.  cm, cp: E(c^-1) = cm / cp. *)
  Definition step (v : values) (lines : list (fp2 * fp2)) (commit : list bool) (cm cp : R)
      (acc : lstate * list R) (ik : nat * kind) : lstate * list R :=
    let (s, rels) := acc in
    let (i, kd) := ik in
    let lam := phi (nth i (vlam v) (0, 0)) in
    let x := lx s in let y := ly s in
    let '(slope, x2, N, D) :=
      match kd with
      | KD => (sub (mul lam y) (mul (k half3) (mul x x)), sub (mul lam lam) (mul (k 2) x),
               mul (lN s) (lN s), mul (lD s) (lD s))
      | _ => let q := step_point (vB v) kd in
             let xq := phi (fst q) in let yq := phi (snd q) in
             (sub (mul lam (sub xq x)) (sub yq y), sub (sub (mul lam lam) x) xq,
              match kd with KAp => mul (lN s) cm | KAm => mul (lN s) cp | _ => lN s end,
              match kd with KAp => mul (lD s) cp | KAm => mul (lD s) cm | _ => lD s end)
      end in
    let wins := nth i (vwin v) [] in
    let ND := fold_left (fun nd b => (mul (fst nd) (add (sigma b) (phi (snd b))),
                                      mul (snd nd) (sub (sigma b) (phi (snd b))))) wins (N, D) in
    let ND := if Nat.odd (length wins) then (mul (fst ND) X, mul (snd ND) X) else ND in
    let m := sub (mul lam x) y in
    let line := nth i lines ((0, 0), (0, 0)) in
    let oP := odd_line (vP v) (sub (k 0) lam) m in
    let oC := odd_line (vC v) (phi (fst line)) (phi (snd line)) in
    let lp := mul (add (k (snd (vP v))) oP) (add (k (snd (vC v))) oC) in
    let lm := mul (sub (k (snd (vP v))) oP) (sub (k (snd (vC v))) oC) in
    let N := mul (fst ND) lm in
    let D := mul (snd ND) lp in
    let y2 := sub m (mul lam x2) in
    if nth i commit false then
      let a := reven R (nth i (va v) []) in
      ({| lx := x2; ly := y2; lN := add a X; lD := sub a X |},
       rels ++ [slope; rconj_sub R (mul N (sub a X)) (mul D (add a X))])
    else ({| lx := x2; ly := y2; lN := N; lD := D |}, rels ++ [slope]).

  (** w^n, as the generator multiplies it out. *)
  Fixpoint xpow (n : nat) : R :=
    match n with O => k 1 | 1%nat => X | S n' => mul (xpow n') X end.

  (** t_n = pi^n(w). *)
  Definition frob_w (n : nat) : R :=
    fold_left (fun acc kg => add acc (mul (k (snd kg)) (xpow (fst kg)))) (FROB_W n) (k 0).

  (** pi^n(a) = a(t_n) for a in F_p6, by Horner's rule in t_n^2. *)
  Definition frob_even (a : list Z) (n : nat) : R :=
    let t := frob_w n in let t2 := mul t t in
    fold_left (fun acc c => add (mul acc t2) (k c)) (tl (rev a)) (k (last a 0)).

  (** u pi(c'^-1) pi^2(c') pi^3(c'^-1) = tau, as a fraction's numerator. *)
  Definition last_relation (v : values) (N D : R) : R :=
    let t1 := frob_w 1 in let t2 := frob_w 2 in let t3 := frob_w 3 in
    let a1 := frob_even (vac v) 1 in let a2 := frob_even (vac v) 2 in let a3 := frob_even (vac v) 3 in
    let atau := reven R (vtau v) in
    let num := mul (mul (mul (mul N (sub a1 t1)) (add a2 t2)) (sub a3 t3)) (sub atau X) in
    let den := mul (mul (mul (mul D (add a1 t1)) (sub a2 t2)) (add a3 t3)) (add atau X) in
    rconj_sub R num den.

  (** The relations in order: each step's slope relation (and its committed value's), then the two
      of the G2 check (T after the loop against conj(B) times FROB3) and the last one. *)
  Definition relations (v : values) (lines : list (fp2 * fp2)) (commit : list bool) : list R :=
    let ac := reven R (vac v) in
    let cp := add ac X in let cm := sub ac X in
    let s0 := {| lx := phi (fst (vB v)); ly := phi (snd (vB v)); lN := cm; lD := cp |} in
    let (s, rels) := fold_left (step v lines commit cm cp) (combine (seq 0 (length STEPS)) STEPS) (s0, []) in
    rels ++ [sub (lx s) (phi (f2mul (f2conj (fst (vB v))) FROB3_2));
             sub (ly s) (phi (f2mul (f2conj (snd (vB v))) (f2neg FROB3_3)));
             last_relation v (lN s) (lD s)].

  (** S = S_o + r w S_e: S_o, S_e the sums of the odd and of the even relations by Horner's rule
      in r^2. *)
  Definition combine_rels (rels : list R) (odds : list bool) (r : Z) : R :=
    let r2 := k (r * r mod p) in
    let (ae, ao) := fold_left (fun (acc : R * R) (ro : R * bool) => let (ae, ao) := acc in
                                 if snd ro then (ae, add (mul ao r2) (fst ro)) else (add (mul ae r2) (fst ro), ao))
                              (combine rels odds) (k 0, k 0) in
    add ao (mul (mul (k r) X) ae).
End Relations.

(** For each relation, whether it is odd: a committed value's and the last one are. *)
Definition parities (commit : list bool) : list bool :=
  flat_map (fun c : bool => if c then [false; true] else [false]) commit ++ [false; false; true].

(** ** F_p with the variable set to z: [pairing.NumRing] *)

Definition peval (a : list Z) (x : Z) : Z := fold_right (fun c acc => (acc * x + c) mod p) 0 a.

Definition num_ring (z : Z) : ring_ops := {|
  carrier := Z;
  radd a b := (a + b) mod p;
  rsub a b := (a - b) mod p;
  rmul a b := (a * b) mod p;
  rk c := c mod p;
  rX := z mod p;
  reven a := peval a ((z mod p) * (z mod p) mod p);
  rconj_sub a b := (a - b) mod p |}.
