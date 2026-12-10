(** * [pairing.relations], over a ring: the spec of the loop

    Copied from groth16-bn254/theories/Pairing/Relations.v (commit a0290b7), from [ring_ops] on; its head (F_p2,
    the twist's points, the Frobenius constants, [FROB_W], the steps) is in [Base/Params.v].  Changed after
    [groth/bls12_381/pairing.py]: D alone (no N), committed values of 12 coefficients ([rfull], [rconj_full]),
    M-type lines times w^3, additions D (a_c + w) l_B l_C, window factors a − w, u = w^6 − 1, [last_relation] with
    one t = π(w), [combine_rels] with r2 given (not r^2), and [schedule]/[COMMIT] over [deg_ring].

    [pairing.py: relations, last_relation, frob_w, frob_even, parities, combine, schedule, DegRing, NumRing].
    For the values of a witness (the points, the slopes λ, the committed values f, the window factors' a,
    a_c, a_τ), the relations say that each step of the Miller loop and its end hold.  The program computes their
    combination S at z ([combine_rels] over [num_ring z]) and checks S(z) = Q(z) M(z) (A10); track B shows that
    the relations as polynomials give the pairing equation.

    As in the generator, they are written once over a ring, [ring_ops]: its operations only, the laws are not
    needed to define them.  [num_ring z] is F_p with the variable set to z ([pairing.NumRing]); [deg_ring] gives
    the degrees ([pairing.DegRing]), from which [schedule] picks the committed steps; a ring of polynomials will
    serve track B.  [Tests/RelationsTest.v] checks the port against the generator on the fixture's witness.

    Only the check with B a variable point is ported (the generator's [lines_b], B fixed, serves fflonk:
    D-G-08). *)

From Stdlib Require Import ZArith List.
From BLS12381 Require Import Base.Params.
Import ListNotations.
Open Scope Z_scope.

(** ** The values of a witness ([Prover.witness(...)['values']])

    −A, B, C; the 6 coefficients of a_c (E(c') = (a_c + w) / (a_c − w)); λ at each step; the 12 coefficients of
    the value f committed at each step ([] at the others); the a's of the window factors multiplied in at each
    step (6 coefficients each); a_τ. *)
Record values := {
  vP : Z * Z;
  vB : g2pt;
  vC : Z * Z;
  vac : list Z;
  vlam : list fp2;
  vf : list (list Z);
  vwin : list (list (list Z));
  vtau : list Z }.

(** −ψ(B), where the loop must end ([pairing.end_point]). *)
Definition end_point (B : g2pt) : g2pt := g2_neg (g2_frobenius B).

(** ** A ring's operations, as [pairing.PolyRing], [NumRing], [DegRing] *)

Record ring_ops := {
  carrier :> Type;
  radd : carrier -> carrier -> carrier;
  rsub : carrier -> carrier -> carrier;
  rmul : carrier -> carrier -> carrier;
  rk : Z -> carrier;                         (* a constant *)
  rX : carrier;                              (* the variable w *)
  reven : list Z -> carrier;                 (* an element of F_p6, sum a_k w^2k *)
  rfull : list Z -> carrier;                 (* an element of F_p12 by its 12 coefficients, sum a_k w^k *)
  rconj_full : list Z -> carrier;            (* its conjugate, w -> −w *)
  rconj_sub : carrier -> carrier -> carrier  (* x − y, where y(w) = x(−w) *)
}.

Section Relations.
  Variable R : ring_ops.
  Notation add := (radd R).
  Notation sub := (rsub R).
  Notation mul := (rmul R).
  Notation k := (rk R).
  Notation X := (rX R).

  Definition X2 : R := mul X X.
  Definition X3 : R := mul X2 X.
  Definition U : R := sub (mul X3 X3) (k 1).            (* u = w^6 − 1 *)

  (** An F_p2 element as a polynomial. *)
  Definition phi (a : fp2) : R := add (k (fst a)) (mul (k (snd a)) U).

  (** The line (times w^3) at the G1 point Pt with coefficients c3, c4: its even part c4 + c3 xP w^2 and its odd
      part yP w^3. *)
  Definition line (Pt : Z * Z) (c3 c4 : R) : R * R :=
    (add c4 (mul (mul (k (fst Pt)) X2) c3), mul (k (snd Pt)) X3).

  (** The loop's state: T = (x, y), D, and the last committed value's coefficients. *)
  Record lstate := { lx : R; ly : R; lD : R; lfl : list Z }.

  (** Step i of kind kd: its relations are appended to rels.  cp = a_c + w. *)
  Definition step (v : values) (lines : list (fp2 * fp2)) (commit : list bool) (cp : R)
      (acc : lstate * list R) (ik : nat * kind) : lstate * list R :=
    let (s, rels) := acc in
    let (i, kd) := ik in
    let lam := phi (nth i (vlam v) (0, 0)) in
    let x := lx s in let y := ly s in
    let xq := phi (fst (vB v)) in let yq := phi (snd (vB v)) in
    let '(rel, x2, D) :=
      match kd with
      | KD => (sub (mul (k 2) (mul lam y)) (mul (k 3) (mul x x)), sub (mul lam lam) (mul (k 2) x),
               mul (lD s) (lD s))
      | KA => (sub (mul lam (sub xq x)) (sub yq y), sub (sub (mul lam lam) x) xq, mul (lD s) cp)
      end in
    let D := fold_left (fun D a => mul D (sub (reven R a) X)) (nth i (vwin v) []) D in
    let m := sub (mul lam x) y in
    let '(eb, ob) := line (vP v) (sub (k 0) lam) m in
    let lc := nth i lines ((0, 0), (0, 0)) in
    let '(ec, oc) := line (vC v) (phi (fst lc)) (phi (snd lc)) in
    let D := mul D (mul (add eb ob) (add ec oc)) in
    let y2 := sub m (mul lam x2) in
    if nth i commit false then
      let fi := nth i (vf v) [] in
      let f := rfull R fi in
      ({| lx := x2; ly := y2; lD := f; lfl := fi |}, rels ++ [rel; sub D f])
    else ({| lx := x2; ly := y2; lD := D; lfl := lfl s |}, rels ++ [rel]).

  (** w^n, as the generator multiplies it out. *)
  Fixpoint xpow (n : nat) : R :=
    match n with O => k 1 | 1%nat => X | S n' => mul (xpow n') X end.

  (** t = π(w), from its two terms. *)
  Definition frob_w : R :=
    match FROB_W with
    | [] => k 0
    | (n0, g0) :: rest =>
        fold_left (fun t ng => add t (mul (k (snd ng)) (xpow (fst ng)))) rest (mul (k g0) (xpow n0))
    end.

  (** π(a) = a(t) for a in F_p6, by Horner's rule in t^2. *)
  Definition frob_even (a : list Z) : R :=
    let t := frob_w in let t2 := mul t t in
    fold_left (fun acc c => add (mul acc t2) (k c)) (tl (rev a)) (k (last a 0)).

  (** u π(c'^-1) = τ for u = N / D after the loop, as a fraction's numerator: π(c') = (a(t) + t) / (a(t) − t)
      for a = a_c, and τ = (a_τ + w) / (a_τ − w). *)
  Definition last_relation (v : values) (N D : R) : R :=
    let t := frob_w in let a := frob_even (vac v) in
    let atau := reven R (vtau v) in
    let num := mul (mul N (sub a t)) (sub atau X) in
    let den := mul (mul D (add a t)) (add atau X) in
    rconj_sub R num den.

  (** The relations in order: each step's slope relation (and its committed value's), then the two of the G2
      check (T after the loop against −ψ(B)) and the last one, on conj(f) of the last committed value f. *)
  Definition relations (v : values) (lines : list (fp2 * fp2)) (commit : list bool) : list R :=
    let ac := reven R (vac v) in
    let cp := add ac X in
    let s0 := {| lx := phi (fst (vB v)); ly := phi (snd (vB v)); lD := cp; lfl := [] |} in
    let (s, rels) := fold_left (step v lines commit cp) (combine (seq 0 (length STEPS)) STEPS) (s0, []) in
    let e := end_point (vB v) in
    rels ++ [sub (lx s) (phi (fst e)); sub (ly s) (phi (snd e));
             last_relation v (rconj_full R (lfl s)) (lD s)].

  (** S = S_o + r S_e: S_o and S_e the sums of the odd and of the even relations by Horner's rule in r2.  The
      program's r and r2 are elements made from the challenge's word ([pairing.combine]: from_mont of the word,
      and of its low 128 bits); here they are given. *)
  Definition combine_rels (rels : list R) (odds : list bool) (r r2 : Z) : R :=
    let (ae, ao) := fold_left (fun (acc : R * R) (ro : R * bool) => let (ae, ao) := acc in
                                 if snd ro then (ae, add (mul ao (k r2)) (fst ro))
                                 else (add (mul ae (k r2)) (fst ro), ao))
                              (combine rels odds) (k 0, k 0) in
    add ao (mul (k r) ae).
End Relations.

(** For each relation, whether it is odd: a committed value's and the last one are. *)
Definition parities (commit : list bool) : list bool :=
  flat_map (fun c : bool => if c then [false; true] else [false]) commit ++ [false; false; true].

(** ** F_p with the variable set to z: [pairing.NumRing] *)

(** [poly.evaluate]: a polynomial's value at x, by Horner's rule modulo p. *)
Definition peval (a : list Z) (x : Z) : Z := fold_right (fun c acc => (acc * x + c) mod p) 0 a.

Definition num_ring (z : Z) : ring_ops := {|
  carrier := Z;
  radd a b := (a + b) mod p;
  rsub a b := (a - b) mod p;
  rmul a b := (a * b) mod p;
  rk c := c mod p;
  rX := z mod p;
  reven a := peval a ((z mod p) * (z mod p) mod p);
  rfull a := peval a (z mod p);
  rconj_full a := peval a ((- (z mod p)) mod p);
  rconj_sub a b := (a - b) mod p |}.

(** ** The degrees of the relations, and the committed steps: [pairing.DegRing], [schedule] *)

(** The degree of 0. *)
Definition NEG : Z := - 10 ^ 9.

(** A value is the degrees of its even and of its odd part. *)
Definition deg_ring : ring_ops := {|
  carrier := Z * Z;
  radd a b := (Z.max (fst a) (fst b), Z.max (snd a) (snd b));
  rsub a b := (Z.max (fst a) (fst b), Z.max (snd a) (snd b));
  rmul a b := (Z.max (fst a + fst b) (snd a + snd b), Z.max (fst a + snd b) (snd a + fst b));
  rk _ := (0, NEG);
  rX := (NEG, 1);
  reven _ := (10, NEG);
  rfull _ := (10, 11);
  rconj_full _ := (10, 11);
  rconj_sub x _ := (NEG, snd x) |}.

(** [pairing._degrees] with no windows: values whose numbers do not matter, of the right lengths. *)
Definition deg_values : values := {|
  vP := (0, 0); vB := ((0, 0), (0, 0)); vC := (0, 0); vac := repeat 0 6;
  vlam := repeat (0, 0) (length STEPS); vf := repeat (repeat 0 12) (length STEPS); vwin := [];
  vtau := repeat 0 6 |}.

(** [pairing._shape]: the number of relations and the degree of S. *)
Definition shape (commit : list bool) : nat * Z :=
  let ds := map (fun d : Z * Z => Z.max (fst d) (snd d))
                (relations deg_ring deg_values (repeat ((0, 0), (0, 0)) (length STEPS)) commit) in
  (length ds, fold_left Z.max (tl ds) (hd NEG ds)).

Fixpoint set_nth {A : Type} (n : nat) (l : list A) (a : A) : list A :=
  match n, l with
  | O, _ :: t => a :: t
  | S n', h :: t => h :: set_nth n' t a
  | _, [] => []
  end.

(** [pairing.schedule]: every addition and the last step commit; left to right, a doubling is skipped whenever
    S stays within the degree cap. *)
Definition schedule (cap : Z) : list bool :=
  fold_left (fun commit i =>
               if is_kind KD (nth i STEPS KA) then
                 let c := set_nth i commit false in
                 if cap <? snd (shape c) then commit else c
               else commit)
            (seq 0 (length STEPS - 1)) (repeat true (length STEPS)).

Definition DEG_CAP : Z := 171.

(** [pairing.COMMIT], written out ([commit_schedule]: it is [schedule DEG_CAP]). *)
Definition COMMIT : list bool :=
  [false; true; false; false; true; false; true; false; true; false; true; false; true; false; true; false;
   true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false;
   true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false;
   true; false; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
   false; true; false; true].

Lemma commit_schedule : schedule DEG_CAP = COMMIT.
Proof. vm_compute. reflexivity. Qed.

(** [pairing.N_RELS], [pairing.DEG_S]: 104 relations, S of degree 158. *)
Lemma commit_shape : shape COMMIT = (104%nat, 158).
Proof. vm_compute. reflexivity. Qed.

Lemma commit_count : length COMMIT = length STEPS /\ length (filter (fun c : bool => c) COMMIT) = 33%nat.
Proof. vm_compute. split; reflexivity. Qed.
