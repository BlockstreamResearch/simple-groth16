(** * [main]'s final on main's input: the identity is [combine_relations]' sum

    [Main/Final.v]'s [id_identity] holds for any valuation matching [env_av].  Here the input is the real one:
    (S, END) from setup and the loop ([main_start_ok], [main_end]), Q from the witness [wq] (its 80 words [Qw],
    an assumption on its type like [leaves_typed]), (r, z) the input's words ([setup_rz]).  [rho_f] values
    [env_av]'s variables ([env_matches]).  Then [final_s] ([combine_relations], with ω X1 = π^3(B)'s x part
    ([r1_eq]), Y1 its y part ([r2_eq]) and the last relation as N pn − D pd ([last_rel_eq])) and [final_qz]
    (Q'(z^2) z M(z), [qz_at]) give [main_final_identity]: a run of [main_final] after setup that succeeds has
    [combine_rels] of the relations at z equal to Q'(z^2) z (z^12 − 18 z^6 + 82) in F_p.  [main_final_hashes]: and
    r = SHA(h), h the transcript after the loop, and z = SHA(r, Q) ([z_ctx]). *)

From Stdlib Require Import List ZArith Lia Setoid Bool String.
From Common Require Import Simplicity.Value Simplicity.Sha256 Simplicity.Jets Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks Cert.Zp Cert.IR Cert.Guards.
From BN254 Require Import Pairing.Bounds Pairing.Relations Pairing.Bridge Generated.Functions Generated.MainLoop Generated.MainSteps Generated.MainSetup Generated.MainFinal.
From BN254 Require Import Functions.StepD Main.StepOk Main.Loop Main.LoopInv Main.Bodies Main.WinStepF Main.Values Main.Horner Main.Setup Main.Start Main.SetupEnd Main.Final.
Import ListNotations. Open Scope Z_scope.

Fixpoint inst (Wd : nat -> Z) (A : aval) : value :=
  match A with
  | AWord _ (PVar i) => encode 8 (Wd i)
  | AWord _ _ | AUnit => VUnit
  | APair a b => VPair (inst Wd a) (inst Wd b)
  end.

Fixpoint plain (A : aval) : bool :=
  match A with
  | AWord h (PVar _) => Z.eqb h W256
  | AWord _ _ => false
  | APair a b => plain a && plain b
  | AUnit => true
  end.

Lemma word_matches rho X h i :
  0 <= X <= h -> X < 2 ^ 256 -> rho i = fe X -> matches rho (encode 8 X) (AWord h (PVar i)).
Proof.
  intros Hh HX Hr. exists X. unfold mword. cbn [pden]. rewrite Hr, (Z.mod_small (fe X)) by apply fe_range.
  repeat split; first [reflexivity | lia].
Qed.

Lemma inst_matches Wd A :
  plain A = true -> (forall i, 0 <= Wd i < 2 ^ 256) -> matches (fun i => fe (Wd i)) (inst Wd A) A.
Proof.
  intros Hp HW. induction A as [h f | a IHa b IHb |]; cbn [plain inst] in *.
  - destruct f as [n| | | |]; try discriminate Hp. apply Z.eqb_eq in Hp. subst h.
    specialize (HW n). apply word_matches; [unfold W256; lia | lia | reflexivity].
  - apply andb_true_iff in Hp as [Ha Hb]. cbn [matches]. split; auto.
  - reflexivity.
Qed.

(** [rebound h A]: A with every bound h; [avars A]: its words' variables. *)
Fixpoint rebound (h : Z) (A : aval) : aval :=
  match A with AWord _ f => AWord h f | APair a b => APair (rebound h a) (rebound h b) | AUnit => AUnit end.
Fixpoint avars (A : aval) : list nat :=
  match A with AWord _ (PVar i) => [i] | AWord _ _ => [] | APair a b => avars a ++ avars b | AUnit => [] end.

(** Words placed by [inst] that match A with bound h are at most h. *)
Lemma inst_bound Wd h A rho :
  (forall i, 0 <= Wd i < 2 ^ 256) -> matches rho (inst Wd A) (rebound h A) -> forall i, In i (avars A) -> Wd i <= h.
Proof.
  intros HW. induction A as [h0 f | a IHa b IHb |]; cbn [inst rebound avars]; intros Hm i Hi.
  - destruct f as [n| | | |]; [| destruct Hi.. ]. destruct Hi as [<-|[]].
    destruct Hm as (X & HX & HXr & HX2 & _). apply (f_equal (decode 8)) in HX.
    rewrite !decode_encode_small in HX by (rewrite modulus_8; first [apply HW | lia]). injection HX as ->. lia.
  - destruct Hm as [Ha Hb]. apply in_app_or in Hi as [Hi|Hi]; eauto.
  - destruct Hi.
Qed.

Definition q_value (Qw : nat -> Z) : value := inst (fun i => Qw (i - 35)%nat) q_av.

Lemma q_plain : plain q_av = true.
Proof. vm_compute. reflexivity. Qed.

Lemma q_vars : avars q_av = seq 35 80.
Proof. vm_compute. reflexivity. Qed.

Lemma id_tight_shape : exists t1 t3, id_tight = APair t1 (APair (rebound F_HI q_av) t3).
Proof.
  exists (match id_tight with APair a _ => a | _ => AUnit end), (match id_tight with APair _ (APair _ c) => c | _ => AUnit end).
  vm_compute. reflexivity.
Qed.

Definition rho_f (z r se so : Z) (s : lstate (num_ring z)) (v : values) (cm cp X1 Y1 X : Z) (en : nat -> Z)
  (Qw : nat -> Z) (R Zw : Z) (i : nat) : Z :=
  if (i <? 21)%nat then sval z r se so s v i
  else if (i <? 25)%nat then restv z cm cp v (i - 21)
  else if (i <? 28)%nat then nth (i - 25) [fe X1; fe Y1; fe X] 0
  else if (i <? 35)%nat then en (i - 28)%nat
  else if (i <? 115)%nat then fe (Qw (i - 35)%nat)
  else nth (i - 115) [fe R; fe Zw] 0.

Ltac rf := cbv [rho_f Nat.ltb Nat.leb Nat.sub nth]; reflexivity.

Lemma KB_lt : KB < 2 ^ 256.
Proof. vm_compute. reflexivity. Qed.

Lemma env_matches z r se so s v cm cp X1 Y1 X en Qw R Zw st ra rc cpw cmw xbw ybw enw :
  matches (sval z r se so s v) st step_state -> matches (sval z r se so s v) (VPair ra rc) step_run ->
  matches (restv z cm cp v) (VPair (VPair cpw cmw) (VPair xbw ybw)) (ws [KB; KB; KB; KB] 0) ->
  0 <= X1 <= KB -> 0 <= Y1 <= KB -> 0 <= X < 2 ^ 256 -> matches en enw (ws END_HI 0) ->
  (forall j, 0 <= Qw j < 2 ^ 256) -> 0 <= R < 2 ^ 256 -> 0 <= Zw < 2 ^ 256 ->
  matches (rho_f z r se so s v cm cp X1 Y1 X en Qw R Zw)
    (VPair (VPair (VPair (VPair st VUnit) (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair (VPair (encode 8 X1) (encode 8 Y1)) (encode 8 X))))) enw)
           (VPair (q_value Qw) (VPair (encode 8 R) (encode 8 Zw))))
    env_av.
Proof.
  intros Hst Hrun Hrest HX1 HY1 HX Hen HQ HR HZ. pose proof KB_lt as Hkb.
  unfold env_av, s_av, rest. cbn [matches].
  repeat match goal with |- _ /\ _ => split end.
  - eapply matches_weaken; [exact Hst|]. unfold step_state. wk; rf.
  - reflexivity.
  - eapply matches_weaken; [exact Hrun|]. unfold step_run. wk; rf.
  - eapply matches_weaken; [exact Hrest|]. wk; rf.
  - cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat]. cbn [matches].
    split; (apply word_matches; [lia | lia | rf]).
  - cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat].
    apply word_matches; [unfold W256; lia | lia | rf].
  - eapply matches_weaken; [exact Hen|]. cbv [END_HI]. wk; rf.
  - eapply matches_weaken; [apply inst_matches; [exact q_plain | intro i; apply HQ]|]. unfold q_av, chunk_av. wk; rf.
  - cbv [ws balanced bal_fuel combine seq map length firstn skipn Nat.div2 fst snd Nat.add repeat]. cbn [matches].
    split; (apply word_matches; [unfold W256; lia | lia | rf]).
Qed.

Lemma frob3_2_eq : FROB3_2 = f2mul (OMEGA, 0) FROB1_2.
Proof. vm_compute. reflexivity. Qed.

Lemma frob3_3_eq : f2neg FROB3_3 = FROB1_3.
Proof. vm_compute. reflexivity. Qed.

Section Math.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  Lemma r1_eq z a b :
    eqp (rsub (num_ring z) a (phi (num_ring z) (f2mul (f2conj b) FROB3_2))) (a - OMEGA * at_z z (f2mul (f2conj b) FROB1_2)).
  Proof.
    rewrite frob3_2_eq. destruct b as [b0 b1], FROB1_2 as [f0 f1].
    cbv [phi U X3 f2mul f2conj at_z fst snd]. cbn [num_ring rsub radd rmul rk rX].
    repeat setoid_rewrite mod_eqp. ring.
  Qed.

  Lemma r2_eq z a b :
    eqp (rsub (num_ring z) a (phi (num_ring z) (f2mul (f2conj b) (f2neg FROB3_3)))) (a - at_z z (f2mul (f2conj b) FROB1_3)).
  Proof.
    rewrite frob3_3_eq. destruct b as [b0 b1], FROB1_3 as [f0 f1].
    cbv [phi U X3 f2mul f2conj at_z fst snd]. cbn [num_ring rsub radd rmul rk rX].
    repeat setoid_rewrite mod_eqp. ring.
  Qed.

  Lemma last_rel_eq z v N D :
    eqp (last_relation (num_ring z) v N D) (N * end_pn z (vac v) (vtau v) - D * end_pd z (vac v) (vtau v)).
  Proof.
    cbv [last_relation end_pn end_pd]. cbn [num_ring rsub radd rmul rconj_sub rk rX].
    repeat setoid_rewrite mod_eqp. ring.
  Qed.

End Math.

Lemma final_s_core C so se N D x y r z pn pd X1 Y1 R1 R2 R3 :
  eqp C (so * (r * r) + R3 + r * z * ((se * (r * r) + R1) * (r * r) + R2)) ->
  eqp R3 (N * pn - D * pd) -> eqp R1 (x - OMEGA * X1) -> eqp R2 (y - Y1) ->
  eqp (so * (r * r) + N * pn + D * ((- pd) mod p) + (se * (r ^ 4 mod p) + x * (r * r) - OMEGA * X1 * (r * r) + y - Y1) * (z * r mod p)) C.
Proof.
  intros HC H3 H1 H2. rewrite HC, H3, H1, H2. cbn [Z.pow Z.pow_pos Pos.iter]. repeat setoid_rewrite mod_eqp.
  unfold eqp. apply (f_equal (fun t => t mod p)). ring.
Qed.

Lemma final_s z r v X1 Y1 :
  let acc := fold_left (pstep z r v LINES (start_cm z v) (start_cp z v)) ksteps ((start_s0 z v, []), (0, 0)) in
  let s := fst (fst acc) in let se := fst (snd acc) in let so := snd (snd acc) in
  eqp (fe X1) (at_z z (fst (step_point (vB v) KF1))) -> eqp (fe Y1) (at_z z (snd (step_point (vB v) KF1))) ->
  eqp (so * (r * r) + lN _ s * end_pn z (vac v) (vtau v) + lD _ s * ((- end_pd z (vac v) (vtau v)) mod p)
       + (se * (r ^ 4 mod p) + lx _ s * (r * r) - OMEGA * fe X1 * (r * r) + ly _ s - fe Y1) * (z * r mod p))
      (combine_rels (num_ring z) (relations (num_ring z) v LINES COMMIT) (parities COMMIT) r).
Proof.
  intros acc s se so HX1 HY1. apply (final_s_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (combine_relations z r v LINES)).
  - apply last_rel_eq.
  - rewrite r1_eq. rewrite <- HX1. reflexivity.
  - rewrite r2_eq. rewrite <- HY1. reflexivity.
Qed.

Lemma final_s_val z r v X1 Y1 cm cp X en Qw R Zw :
  let acc := fold_left (pstep z r v LINES (start_cm z v) (start_cp z v)) ksteps ((start_s0 z v, []), (0, 0)) in
  eqp (fe X1) (at_z z (fst (step_point (vB v) KF1))) -> eqp (fe Y1) (at_z z (snd (step_point (vB v) KF1))) ->
  en 0%nat = end_pn z (vac v) (vtau v) -> en 1%nat = (- end_pd z (vac v) (vtau v)) mod p ->
  en 2%nat = r ^ 4 mod p -> en 3%nat = z * r mod p ->
  eqp (s_val (rho_f z r (fst (snd acc)) (snd (snd acc)) (fst (fst acc)) v cm cp X1 Y1 X en Qw R Zw))
      (combine_rels (num_ring z) (relations (num_ring z) v LINES COMMIT) (parities COMMIT) r).
Proof.
  intros acc HX1 HY1 H0 H1 H2 H3. rewrite <- (final_s z r v X1 Y1 HX1 HY1). fold acc.
  cbv [s_val rho_f Nat.ltb Nat.leb Nat.sub nth]. rewrite H0, H1, H2, H3. unfold sval. cbn [app nth run_any]. reflexivity.
Qed.

(** Q'(z^2): chunk k is Q's words 8k .. 8k + 7, Horner from chunk 9. *)
Definition qz_at (z : Z) (Qw : nat -> Z) : Z :=
  fold_right (fun k acc => acc * z ^ 16 + fold_right Z.add 0 (map (fun i => fe (Qw (8 * k + i)%nat) * z ^ Z.of_nat (2 * i)) (seq 0 8)))
             0 (seq 0 10).

Lemma final_qz z r se so s v cm cp X1 Y1 X en Qw R Zw :
  en 4%nat = z ^ 12 mod p -> en 5%nat = z ^ 14 mod p -> en 6%nat = z ^ 16 mod p ->
  eqp (qz_val (rho_f z r se so s v cm cp X1 Y1 X en Qw R Zw) * mz_val (rho_f z r se so s v cm cp X1 Y1 X en Qw R Zw))
      (qz_at z Qw * (z * (z ^ 12 - 18 * z ^ 6 + 82))).
Proof.
  intros H4 H5 H6.
  cbv [qz_val mz_val chunk_val zpow2 qz_at seq map fold_right nth Nat.add Nat.mul rho_f Nat.ltb Nat.leb Nat.sub].
  rewrite H4, H5, H6. unfold sval. cbn [app nth run_commit run_any].
  cbv [Z.of_nat Pos.of_succ_nat Pos.succ]. cbn [Z.pow Z.pow_pos Pos.iter]. repeat setoid_rewrite mod_eqp.
  unfold eqp. apply (f_equal (fun t => t mod p)). ring.
Qed.

(** Setup passes the input's (r, z) words through, at [true] of its output. *)
Lemma setup_rz w x a : eval w main_setup x = Some a -> exists b, a = VPair b (match x with VPair _ (VPair _ rz) => rz | _ => VUnit end).
Proof.
  rewrite main_setup_eq. intros H. apply eval_pair_some in H as (c & d & _ & Hd & ->). exists c.
  destruct x as [| | | x1 [| | | y rz]]; cbn [eval] in Hd; try discriminate Hd. injection Hd as <-. reflexivity.
Qed.

Definition main_tau (W : nat -> Z) : list Z := map (fun i => fe (wtau W i)) [17; 18; 19; 20; 21; 22]%nat.
Definition main_values (W : nat -> Z) (w : env) (X : Z) : values :=
  values_of (fe (W 1%nat), fe (W 2%nat)) ((fe (W 3%nat), fe (W 4%nat)), (fe (W 5%nat), fe (W 6%nat))) (fe (W 7%nat), fe (W 8%nat))
            [fe (W 9%nat); fe (W 10%nat); fe (W 11%nat); fe (W 12%nat); fe (W 13%nat); fe (W 14%nat)] (main_tau W) w X.

Theorem main_final_identity W w a u Qw :
  words_ok W -> leaves_typed w -> (forall j, 0 <= Qw j < 2 ^ 256) -> eval w wq VUnit = Some (q_value Qw) ->
  eval w main_setup (input_of W) = Some a -> eval w main_final a = Some u ->
  (forall j, (j < 80)%nat -> Qw j < 2 ^ 254) /\
  exists X, 0 <= X < 2 ^ 256 /\ fe X = fe (W 0%nat) mod p /\
    let z := fe (W 16%nat) in let r := fe (W 15%nat) in
    eqp (combine_rels (num_ring z) (relations (num_ring z) (main_values W w X) LINES COMMIT) (parities COMMIT) r)
        (qz_at z Qw * (z * (z ^ 12 - 18 * z ^ 6 + 82))).
Proof.
  intros HW Ht HQw Hq Ha Hu.
  destruct (setup_rz w _ a Ha) as [b Hb]. cbv [input_of w2] in Hb. subst a.
  destruct (main_end W w _ HW Ha) as (en & Hen & Hmen).
  destruct b as [| | | b0 en0]; cbn [get_path] in Hen; try discriminate Hen. injection Hen as ->.
  assert (Hq' : eval w wq (VPair (VPair b0 en) (VPair (encode 8 (W 15%nat)) (encode 8 (W 16%nat)))) = Some (q_value Qw)) by exact Hq.
  rewrite main_final_eq in Hu. cbn [eval] in Hu.
  destruct (eval w n10848 _) as [S|] eqn:ES; [|discriminate Hu]. rewrite Hq' in Hu.
  destruct (eval w ID_t _) as [r0|] eqn:EI; [|discriminate Hu].
  pose proof (main_start_ok W (main_tau W) w _ S HW Ht Ha ES) as HL.
  unfold loop_end in HL. cbv beta zeta in HL. destruct HL as (h & m1 & X & _ & HX & HfX & Hm1 & Hl & _).
  destruct Hm1 as (X1 & Y1 & -> & HX1 & HY1 & FX1 & FY1).
  unfold linv in Hl. cbv beta zeta in Hl.
  destruct Hl as (st & h' & ra & rc & cpw & cmw & xbw & ybw & -> & _ & Hst & Hrun & Hrest).
  epose proof (env_matches _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst Hrun Hrest HX1 HY1 HX Hmen HQw (HW 15%nat ltac:(lia)) (HW 16%nat ltac:(lia))) as HM.
  assert (HM' : matches _ (setp HQ VUnit (VPair (VPair (VPair (VPair st h') (VPair (VPair ra rc) (rest cpw cmw xbw ybw (VPair (VPair (encode 8 X1) (encode 8 Y1)) (encode 8 X))))) en) (VPair (q_value Qw) (VPair (encode 8 (W 15%nat)) (encode 8 (W 16%nat)))))) env_av) by exact HM.
  pose proof (id_identity _ w _ r0 HM' EI) as HI.
  split.
  { pose proof (id_tight_ok _ w _ r0 HM' EI) as HT. destruct id_tight_shape as (t1 & t3 & Et). rewrite Et in HT.
    cbn [setp HQ matches] in HT. destruct HT as [_ [Hqt _]].
    pose proof (inst_bound (fun i => Qw (i - 35)%nat) F_HI q_av _ (fun i => HQw (i - 35)%nat) Hqt) as HB.
    rewrite q_vars in HB. intros j Hj. specialize (HB (35 + j)%nat ltac:(apply in_seq; lia)).
    replace (35 + j - 35)%nat with j in HB by lia. unfold F_HI in HB. lia. }
  exists X. split; [exact HX|]. split; [exact HfX|]. cbv zeta.
  match type of HI with eqp (s_val ?rh) _ => transitivity (s_val rh) end.
  - symmetry. eapply final_s_val.
    + unfold eqp. rewrite FX1, Z.mod_mod by exact p_nz. reflexivity.
    + unfold eqp. rewrite FY1, Z.mod_mod by exact p_nz. reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - rewrite HI. apply final_qz; reflexivity.
Qed.

(** ** The two hashes

    r = SHA(h) ([n10945]) and z = SHA(r, Q) ([n10947]), as the context operations compute them. *)

(** A 256-bit equality check, [verify (t == s)]: if it succeeds and s is the word R, t is R. *)
Lemma eqv_ok w t s x u R :
  eval w (Comp (Comp (Pair t s) (Jet Eq256)) (Jet Verify)) x = Some u -> eval w s x = Some (encode 8 R) -> 0 <= R < 2 ^ 256 ->
  (forall d, eval w t x = Some d -> exists D, d = encode 8 D) -> eval w t x = Some (encode 8 R).
Proof.
  intros H Hs HR Ht. cbn [eval] in H. destruct (eval w t x) as [d|]; [|discriminate H].
  destruct (Ht d eq_refl) as [D ->]. rewrite Hs in H. rewrite <- (encode_mod 8 D) in H |- *.
  pose proof (modulus_8) as Hm. pose proof (Z.mod_pos_bound D (modulus 8) ltac:(rewrite Hm; lia)) as HD.
  rewrite eq_256_words in H by (rewrite <- Hm; lia). rewrite verify_bit in H.
  destruct (Z.eqb_spec (D mod modulus 8) R) as [<-|]; [reflexivity | discriminate H].
Qed.

Lemma finalize_word c d : sha_finalize c = Some d -> exists D, d = encode 8 D.
Proof. unfold sha_finalize. destruct (ctx_read c) as [[[[? ?] ?] ?]|]; intros H; [injection H as <-; eauto | discriminate]. Qed.

(** z's hash: init, r's 32 bytes, then Q's five 512-byte parts. *)
Definition sadd (n : nat) (c : option value) (d : value) : option value :=
  match c with Some c => sha_add n (VPair c d) | None => None end.
Definition z_ctx (r Q : value) : option value :=
  match Q with
  | VPair (VPair (VPair q0 q1) q2) (VPair q3 q4) =>
      sadd 9 (sadd 9 (sadd 9 (sadd 9 (sadd 9 (sadd 5 (sha_init VUnit) r) q0) q1) q2) q3) q4
  | _ => None
  end.

Lemma n10942_ctx w x en Q R Zw : eval w n10942 (VPair (VPair x en) (VPair Q (VPair R Zw))) = z_ctx R Q.
Proof.
  destruct Q as [| a | a | [| b | b | [| c | c | q0 q1] q2] [| d | d | q3 q4]];
    cbv [n10942 n10941 n10940 n10939 n10938 n10937 n10936]; cbn [eval jet_sem]; unfold z_ctx, sadd;
    repeat match goal with |- context [match ?c with Some _ => _ | None => _ end] =>
      lazymatch c with context [match _ with _ => _ end] => fail | _ => destruct c end end; reflexivity.
Qed.

(** So a run of [main_final] after setup that succeeds has every committed leaf's words below 2^254 ([leaf_low]),
    r = SHA(h), h the transcript after the loop's 88 leaves (from setup's [n1488]), and z = SHA(r, Q), Q the
    witness [wq]. *)
Theorem main_final_hashes W w a u :
  words_ok W -> leaves_typed w -> eval w main_setup (input_of W) = Some a -> eval w main_final a = Some u ->
  (forall n, (n < 88)%nat -> leaf_low w n) /\
  (exists h0 h, eval w n1488 (input_of W) = Some h0 /\ fold_left (tstep w) ksteps (Some h0) = Some h /\
     sha_finalize h = Some (encode 8 (W 15%nat))) /\
  (exists Q, eval w wq VUnit = Some Q /\
     match z_ctx (encode 8 (W 15%nat)) Q with Some c => sha_finalize c | None => None end = Some (encode 8 (W 16%nat))).
Proof.
  intros HW Ht Ha Hu.
  destruct (setup_rz w _ a Ha) as [b Hb]. cbv [input_of w2] in Hb. subst a.
  destruct b as [| | | b0 en]; [| | |].
  all: rewrite main_final_eq in Hu; cbn [eval] in Hu.
  1-3: destruct (eval w n10848 _); [discriminate Hu | discriminate Hu].
  destruct (eval w n10848 _) as [S|] eqn:ES; [|discriminate Hu].
  destruct (eval w wq _) as [Q|] eqn:EQ; [|discriminate Hu].
  destruct (eval w ID_t _) as [r0|] eqn:EI; [|discriminate Hu].
  destruct (eval w n10945 _) as [u1|] eqn:E1; [|discriminate Hu].
  destruct (eval w n10947 _) as [u2|] eqn:E2; [|discriminate Hu].
  pose proof (main_start_ok W (main_tau W) w _ S HW Ht Ha ES) as HL.
  unfold loop_end in HL. cbv beta zeta in HL. destruct HL as (h0 & m1 & X & Hh0 & _ & _ & _ & Hl & Hlow). split; [exact Hlow|].
  unfold linv in Hl. cbv beta zeta in Hl.
  destruct Hl as (st & h & ra & rc & cpw & cmw & xbw & ybw & -> & Hht & _).
  split.
  - exists h0, h. split; [exact Hh0|]. split; [exact Hht|].
    apply (eqv_ok w n10935 (Drop (Drop (Take Iden))) _ _ (W 15%nat)) in E1; [| reflexivity | apply HW; lia |].
    + exact E1.
    + intros d Hd. cbn [n10935 eval jet_sem] in Hd. exact (finalize_word _ _ Hd).
  - exists Q. split; [reflexivity|].
    apply (eqv_ok w n10943 (Drop (Drop (Drop Iden))) _ _ (W 16%nat)) in E2; [| reflexivity | apply HW; lia |].
    + cbv [n10943] in E2. cbn [eval jet_sem] in E2. rewrite n10942_ctx in E2. exact E2.
    + intros d Hd. cbv [n10943] in Hd. cbn [eval jet_sem] in Hd. rewrite n10942_ctx in Hd.
      destruct (z_ctx _ _) as [c|]; [exact (finalize_word _ _ Hd) | discriminate Hd].
Qed.
