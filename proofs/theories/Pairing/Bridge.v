(** * The step functions are steps of [relations]' loop (level 1 to the spec)

    [STEP_D_spec] and the others give each step function's outputs as polynomials in its inputs'
    field elements ([stepd_spec], [stepdc_spec], [stepa_spec]).  Here they meet the spec: when the
    inputs are the loop's values at z (the state of [Relations.step], the run values z^3, zeta,
    ..., r^2 and z, z^2, ..., z^10, lambda, the committed a, the point Q and the window factors, the
    line constants), the outputs are the next state of [Relations.step] over [num_ring z], with
    the step's new relations added to the Horner sums se and so.  M5's induction over the loop
    composes these.

    The valuations below ([stepd_val] ...) list the inputs in the step functions' order, as the
    specs number their variables. *)

From Stdlib Require Import ZArith List Ring ZArithRing Setoid Morphisms.
From Groth16 Require Import Arith.Constants Cert.Zp Pairing.Relations Functions.StepD Functions.StepA.
Import ListNotations.
Open Scope Z_scope.

Lemma mod_eqp a : eqp (a mod p) a.
Proof. unfold eqp. apply Z.mod_mod. exact p_nz. Qed.

(** ** The run values at z and r *)

(** [RUN_ANY]: z^3, zeta = z^6 - 9, z^3 zeta, -xP z, yP, xC z, xC z zeta, yC, r^2. *)
Definition run_any (z r : Z) (P C : Z * Z) : list Z :=
  let z3 := z * z * z in let zeta := z3 * z3 - 9 in
  [z3; zeta; z3 * zeta; - fst P * z; snd P; fst C * z; fst C * z * zeta; snd C; r * r].

(** [RUN_COMMIT]: z, z^2, z^4 .. z^10. *)
Definition run_commit (z : Z) : list Z :=
  let z2 := z * z in [z; z2; z2 * z2; z2 * z2 * z2; z2 * z2 * z2 * z2; z2 * z2 * z2 * z2 * z2].

(** An F_p2 element at z: c0 + c1 zeta. *)
Definition at_z (z : Z) (a : fp2) : Z := let z3 := z * z * z in fst a + snd a * (z3 * z3 - 9).

(** The 4 line constants of a step, as the program reads them. *)
Definition line_words (line : fp2 * fp2) : list Z :=
  [fst (fst line); snd (fst line); fst (snd line); snd (snd line)].

(** ** The window factors of an addition step

    [Relations.step] multiplies N and D by E(c^-1) or E(c), then by each window's factor in turn,
    then by w if the windows are odd in number; the program multiplies by their product g_N, g_D
    ([win_factors]), computed before the step. *)

(** One window: N and D times the window's two factors f, g. *)
Definition wmul (f g : fp2 * fp2 -> Z) (z : Z) (nd : Z * Z) (w : fp2 * fp2) : Z * Z :=
  (rmul (num_ring z) (fst nd) (f w), rmul (num_ring z) (snd nd) (g w)).

(** sigma + b2 and sigma - b2 at z, as [Relations.step] writes them (notations, so that the step's
    own fold is [wmul (wf1 z) (wf2 z) z] up to unfolding [wmul]). *)
Notation wf1 z := (fun w => radd (num_ring z) (sigma (num_ring z) w) (phi (num_ring z) (snd w))).
Notation wf2 z := (fun w => rsub (num_ring z) (sigma (num_ring z) w) (phi (num_ring z) (snd w))).

(** g_N, g_D of an addition step of kind kd with these windows; cm, cp: E(c^-1) = cm / cp. *)
Definition gfac (z : Z) (kd : kind) (cm cp : Z) (wins : list (fp2 * fp2)) : Z * Z :=
  let base := match kd with KAp => (cm, cp) | KAm => (cp, cm) | _ => (1, 1) end in
  let nd := fold_left (wmul (wf1 z) (wf2 z) z) wins base in
  if Nat.odd (length wins) then (rmul (num_ring z) (fst nd) (rX (num_ring z)), rmul (num_ring z) (snd nd) (rX (num_ring z)))
  else nd.

Lemma wfold_eqp f g z wins : forall x y x' y',
  eqp x x' -> eqp y y' ->
  eqp (fst (fold_left (wmul f g z) wins (x, y))) (fst (fold_left (wmul f g z) wins (x', y'))) /\
  eqp (snd (fold_left (wmul f g z) wins (x, y))) (snd (fold_left (wmul f g z) wins (x', y'))).
Proof.
  induction wins as [|w ws IH]; intros x y x' y' Hx Hy; cbn [fold_left fst snd]; [split; assumption|].
  unfold eqp in Hx, Hy. apply IH; unfold wmul, eqp; cbn [num_ring rmul fst snd]; rewrite !Z.mod_mod by exact p_nz.
  - rewrite (Z.mul_mod x _ p p_nz), (Z.mul_mod x' _ p p_nz), Hx. reflexivity.
  - rewrite (Z.mul_mod y _ p p_nz), (Z.mul_mod y' _ p p_nz), Hy. reflexivity.
Qed.

Lemma rmul_scale z a c f : eqp (rmul (num_ring z) (a * c) f) (a * rmul (num_ring z) c f).
Proof. unfold eqp; cbn [num_ring rmul]. rewrite Z.mod_mod, Z.mul_mod_idemp_r by exact p_nz. f_equal. ring. Qed.

Lemma wfold_scale f g z wins : forall a b c d,
  eqp (fst (fold_left (wmul f g z) wins (a * c, b * d))) (a * fst (fold_left (wmul f g z) wins (c, d))) /\
  eqp (snd (fold_left (wmul f g z) wins (a * c, b * d))) (b * snd (fold_left (wmul f g z) wins (c, d))).
Proof.
  induction wins as [|w ws IH]; intros a b c d; cbn [fold_left fst snd]; [split; reflexivity|].
  destruct (IH a b (rmul (num_ring z) c (f w)) (rmul (num_ring z) d (g w))) as [H1 H2].
  destruct (wfold_eqp f g z ws (rmul (num_ring z) (a * c) (f w)) (rmul (num_ring z) (b * d) (g w))
              (a * rmul (num_ring z) c (f w)) (b * rmul (num_ring z) d (g w))) as [H3 H4].
  1, 2: apply rmul_scale.
  change (wmul f g z (a * c, b * d) w) with (rmul (num_ring z) (a * c) (f w), rmul (num_ring z) (b * d) (g w)).
  change (wmul f g z (c, d) w) with (rmul (num_ring z) c (f w), rmul (num_ring z) d (g w)).
  split; etransitivity; [exact H3 | exact H1 | exact H4 | exact H2].
Qed.

Lemma wfold_start f g z wins x y a b c d :
  eqp x (a * c) -> eqp y (b * d) ->
  eqp (fst (fold_left (wmul f g z) wins (x, y))) (a * fst (fold_left (wmul f g z) wins (c, d))) /\
  eqp (snd (fold_left (wmul f g z) wins (x, y))) (b * snd (fold_left (wmul f g z) wins (c, d))).
Proof.
  intros Hx Hy. destruct (wfold_eqp f g z wins x y (a * c) (b * d) Hx Hy) as [H1 H2].
  destruct (wfold_scale f g z wins a b c d) as [H3 H4]. split; etransitivity; eassumption.
Qed.

(** ** The valuations: each step function's inputs, at z *)

(** [STEP_D_]: (N, D, se, x, y), [RUN_ANY], lambda, d. *)
Definition stepd_val (z r se : Z) (s : lstate (num_ring z)) (v : values) (lines : list (fp2 * fp2)) (i : nat)
    : nat -> Z :=
  fun j => nth j ([lN _ s; lD _ s; se; lx _ s; ly _ s] ++ run_any z r (vP v) (vC v)
                  ++ [fst (nth i (vlam v) (0, 0)); snd (nth i (vlam v) (0, 0))]
                  ++ line_words (nth i lines ((0, 0), (0, 0)))) 0.

(** [STEP_D]: (N, D, se, x, y), so, [RUN_ANY], [RUN_COMMIT], lambda, a, d. *)
Definition stepdc_val (z r se so : Z) (s : lstate (num_ring z)) (v : values) (lines : list (fp2 * fp2)) (i : nat)
    : nat -> Z :=
  fun j => nth j ([lN _ s; lD _ s; se; lx _ s; ly _ s; so] ++ run_any z r (vP v) (vC v) ++ run_commit z
                  ++ [fst (nth i (vlam v) (0, 0)); snd (nth i (vlam v) (0, 0))] ++ nth i (va v) []
                  ++ line_words (nth i lines ((0, 0), (0, 0)))) 0.

(** [STEP_A]: as [STEP_D], with (xQ, yQ, g_N, g_D) before d. *)
Definition stepa_val (z r se so cm cp : Z) (kd : kind) (s : lstate (num_ring z)) (v : values)
    (lines : list (fp2 * fp2)) (i : nat) : nat -> Z :=
  let q := step_point (vB v) kd in
  let g := gfac z kd cm cp (nth i (vwin v) []) in
  fun j => nth j ([lN _ s; lD _ s; se; lx _ s; ly _ s; so] ++ run_any z r (vP v) (vC v) ++ run_commit z
                  ++ [fst (nth i (vlam v) (0, 0)); snd (nth i (vlam v) (0, 0))] ++ nth i (va v) []
                  ++ [at_z z (fst q); at_z z (snd q); fst g; snd g]
                  ++ line_words (nth i lines ((0, 0), (0, 0)))) 0.


(** ** The bridge *)

Section Bridge.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Ltac bridge_ring :=
    repeat (first [apply Forall2_nil | apply Forall2_cons]);
    cbn [stepd_spec stepdc_spec stepa_spec stepd_val stepdc_val stepa_val nth app run_any run_commit line_words
         num_ring radd rsub rmul rk rX reven rconj_sub phi U X3 odd_line peval fold_right fst snd];
    cbv beta zeta delta [at_z];
    repeat setoid_rewrite mod_eqp.

  (** [STEP_D_]: a doubling step that commits nothing. *)
  Lemma stepd_step z r v lines commit cm cp i s rels se :
    nth i commit false = false -> nth i (vwin v) [] = [] ->
    let st := step (num_ring z) v lines commit cm cp (s, rels) (i, KD) in
    exists slope, snd st = rels ++ [slope] /\
      Forall2 eqp (stepd_spec (stepd_val z r se s v lines i))
                  [lN _ (fst st); lD _ (fst st); se * (r * r) + slope; lx _ (fst st); ly _ (fst st)].
  Proof.
    intros Hc Hw. cbv zeta. unfold step. rewrite Hc, Hw. cbn [fold_left length Nat.odd Nat.even negb fst snd].
    eexists. split; [reflexivity|]. bridge_ring. all: ring.
  Qed.

  (** [STEP_D]: a doubling step with a committed value a. *)
  Lemma stepdc_step z r v lines commit cm cp i s rels se so a0 a1 a2 a3 a4 a5 :
    nth i commit false = true -> nth i (vwin v) [] = [] -> nth i (va v) [] = [a0; a1; a2; a3; a4; a5] ->
    let st := step (num_ring z) v lines commit cm cp (s, rels) (i, KD) in
    exists slope crel, snd st = rels ++ [slope; crel] /\
      Forall2 eqp (stepdc_spec (stepdc_val z r se so s v lines i))
                  [lN _ (fst st); lD _ (fst st); se * (r * r) + slope; lx _ (fst st); ly _ (fst st);
                   so * (r * r) + crel].
  Proof.
    intros Hc Hw Ha. cbv zeta. unfold step, stepdc_val. rewrite Hc, Hw, Ha.
    cbn [fold_left length Nat.odd Nat.even negb fst snd].
    do 2 eexists. split; [reflexivity|]. bridge_ring. all: ring.
  Qed.

  (** [STEP_A]: an addition step (+-B, psi(B) or -psi^2(B)), with a committed value a, and its
      windows' factors g_N, g_D. *)
  Lemma stepa_step z r v lines commit cm cp i s rels se so kd a0 a1 a2 a3 a4 a5 :
    kd <> KD -> nth i commit false = true -> nth i (va v) [] = [a0; a1; a2; a3; a4; a5] ->
    let st := step (num_ring z) v lines commit cm cp (s, rels) (i, kd) in
    exists slope crel, snd st = rels ++ [slope; crel] /\
      Forall2 eqp (stepa_spec (stepa_val z r se so cm cp kd s v lines i))
                  [lN _ (fst st); lD _ (fst st); se * (r * r) + slope; lx _ (fst st); ly _ (fst st);
                   so * (r * r) + crel].
  Proof.
    intros Hk Hc Ha. cbv zeta. unfold step, stepa_val, gfac. rewrite Hc, Ha.
    set (wins := nth i (vwin v) []).
    destruct kd; [contradiction | | | |]; cbv beta iota zeta;
    (* the step's fold over the windows is [wmul (wf1 z) (wf2 z) z]'s *)
    match goal with |- context [fold_left ?f wins ?x] =>
      lazymatch f with wmul _ _ _ => fail | _ => change (fold_left f wins x) with (fold_left (wmul (wf1 z) (wf2 z) z) wins x) end
    end;
    (* G: the windows' product from E(c^-+1) (or 1), the program's g_N, g_D; ND: the step's N, D after them *)
    match goal with |- context [?t] => lazymatch t with fold_left (wmul _ _ _) wins (?c, _) =>
      lazymatch c with rmul _ _ _ => fail | lN _ _ => fail | _ => set (G := t) end end end;
    match goal with |- context [?t] => lazymatch t with fold_left (wmul _ _ _) wins _ => set (ND := t) end end;
    assert (E : eqp (fst ND) (lN _ s * fst G) /\ eqp (snd ND) (lD _ s * snd G))
      by (apply wfold_start; cbn [num_ring rmul]; first [apply mod_eqp | rewrite Z.mul_1_r; reflexivity]);
    clearbody ND G; destruct E as [E1 E2];
    destruct (Nat.odd (length wins)); do 2 eexists; (split; [reflexivity|]); bridge_ring;
    try setoid_rewrite E1; try setoid_rewrite E2; ring.
  Qed.
End Bridge.
