(** * Primality certificates (M6a)

    Stdlib has [prime] ([Znumtheory]) but neither Fermat's little theorem nor a way to prove a 254-bit number prime.
    [fermat]: a^(q-1) = 1 mod q for q prime not dividing a (the map x -> a x mod q permutes 1 .. q-1).
    [pocklington]: N > 1 is prime if F = prod q^e (distinct primes q) divides N - 1, F^2 > N, a^(N-1) = 1 mod N,
    and no prime divisor of N divides a^((N-1)/q) - 1 for each q (every prime divisor d of N has F | d - 1).
    [check_cert]: a list of entries (N, a, [(q, e)]), each q being 2 or an N of an earlier entry, the conditions
    computed with [Zpow_mod] and [Z.gcd]; [check_cert_ok]: every N of a list it accepts is prime. *)

From Stdlib Require Import ZArith Znumtheory Zpow_facts Wf_Z List Permutation FinFun Lia Bool.
Import ListNotations. Open Scope Z_scope.

(** ** Small facts *)
Lemma mod_eq_divide q x y : 0 < q -> x mod q = y mod q -> (q | x - y).
Proof.
  intros Hq H. apply Z.mod_divide; [lia|]. rewrite Zminus_mod, H, Z.sub_diag. apply Z.mod_0_l. lia.
Qed.

Lemma mod_one q : 1 < q -> 1 mod q = 1.
Proof. intros Hq. apply Z.mod_small. lia. Qed.

Lemma rel_prime_pow x y e : rel_prime x y -> 0 <= e -> rel_prime x (y ^ e).
Proof.
  intros Hr He. pattern e. apply natlike_ind; [| |exact He].
  - rewrite Z.pow_0_r. apply rel_prime_sym, rel_prime_1.
  - intros k Hk IH. rewrite Z.pow_succ_r by exact Hk. apply rel_prime_mult; assumption.
Qed.

Lemma prime_divisor_exists u : 1 < u -> exists d, prime d /\ (d | u).
Proof.
  intros Hu. assert (H0 : 0 <= u) by lia. revert Hu. pattern u. apply Z_lt_induction; [|exact H0].
  intros x IH Hx. destruct (prime_dec x) as [Hp|Hn]; [exists x; split; [exact Hp | apply Z.divide_refl]|].
  destruct (not_prime_divide x Hx Hn) as (m & Hm & Hmx).
  destruct (IH m ltac:(lia) ltac:(lia)) as (d & Hd & Hdm). exists d. split; [exact Hd|].
  apply (Z.divide_trans _ m); assumption.
Qed.

(** N is prime if every prime divisor d of N has d^2 > N. *)
Lemma prime_of_big_divisors N : 1 < N -> (forall d, prime d -> (d | N) -> N < d * d) -> prime N.
Proof.
  intros HN Hd. destruct (prime_dec N) as [Hp|Hn]; [exact Hp|]. exfalso.
  destruct (not_prime_divide N HN Hn) as (m & Hm & [k Hk]).
  assert (Hk1 : 1 < k) by nia.
  assert (Hsmall : exists u, 1 < u /\ (u | N) /\ u * u <= N).
  { destruct (Z.le_ge_cases m k).
    - exists m. split; [lia|]. split; [exists k; exact Hk | nia].
    - exists k. split; [lia|]. split; [exists m; lia | nia]. }
  destruct Hsmall as (u & Hu & HuN & Huu). destruct (prime_divisor_exists u Hu) as (d & Hdp & Hdu).
  assert (Hle : d <= u) by (apply Z.divide_pos_le; [lia | exact Hdu]).
  assert (Hd2 : 2 <= d) by (apply prime_ge_2; exact Hdp).
  specialize (Hd d Hdp (Z.divide_trans _ _ _ Hdu HuN)). nia.
Qed.

(** ** Fermat's little theorem *)
Definition zprod (l : list Z) : Z := fold_right Z.mul 1 l.

Lemma zprod_perm l l' : Permutation l l' -> zprod l = zprod l'.
Proof.
  unfold zprod. induction 1 as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; cbn [fold_right].
  - reflexivity.
  - rewrite IH. reflexivity.
  - ring.
  - rewrite IH1. exact IH2.
Qed.

Lemma nodup_map_on (f : Z -> Z) l :
  NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  induction l as [|x l IH]; intros Hn Hi; cbn [map]; [constructor|].
  inversion Hn as [|? ? Hx Hl]; subst. constructor.
  - rewrite in_map_iff. intros (y & Hy & Hyl). apply Hx. rewrite (Hi x y) by (cbn; auto). exact Hyl.
  - apply IH; [exact Hl|]. intros u v Hu Hv. apply Hi; cbn; auto.
Qed.

Lemma rel_prime_zprod q l : (forall x, In x l -> rel_prime q x) -> rel_prime q (zprod l).
Proof.
  induction l as [|x l IH]; intros H; cbn [zprod fold_right].
  - apply rel_prime_sym, rel_prime_1.
  - apply rel_prime_mult; [apply H; left; reflexivity | apply IH; intros y Hy; apply H; right; exact Hy].
Qed.

Section Fermat.
  Variables (q a : Z).
  Hypotheses (Hq : prime q) (Ha : ~ (q | a)).

  Let L : list Z := map Z.of_nat (seq 1 (Z.to_nat (q - 1))).
  Let f (x : Z) : Z := a * x mod q.

  Lemma q_ge_2 : 2 <= q.
  Proof. apply prime_ge_2, Hq. Qed.

  Lemma in_L x : In x L <-> 1 <= x <= q - 1.
  Proof.
    pose proof q_ge_2 as Hq2. unfold L. rewrite in_map_iff. split.
    - intros (n & <- & Hn). apply in_seq in Hn. lia.
    - intros Hx. exists (Z.to_nat x). split; [lia|]. apply in_seq. lia.
  Qed.

  Lemma L_nodup : NoDup L.
  Proof. unfold L. apply (FinFun.Injective_map_NoDup Nat2Z.inj), seq_NoDup. Qed.

  Lemma f_in x : In x L -> In (f x) L.
  Proof.
    pose proof q_ge_2 as Hq2. rewrite !in_L. intros Hx. unfold f.
    pose proof (Z.mod_pos_bound (a * x) q ltac:(lia)).
    assert (a * x mod q <> 0); [|lia].
    intros Hz. apply Z.mod_divide in Hz; [|lia]. destruct (prime_mult q Hq a x Hz) as [Hd|Hd]; [exact (Ha Hd)|].
    apply Z.divide_pos_le in Hd; lia.
  Qed.

  Lemma f_inj x y : In x L -> In y L -> f x = f y -> x = y.
  Proof.
    pose proof q_ge_2 as Hq2. rewrite !in_L. intros Hx Hy H. unfold f in H.
    apply mod_eq_divide in H; [|lia]. replace (a * x - a * y) with (a * (x - y)) in H by ring.
    apply Gauss in H; [|apply prime_rel_prime; assumption].
    destruct (Z.lt_trichotomy x y) as [Hl|[He|Hl]]; [|exact He|].
    - apply Z.divide_opp_r in H. apply Z.divide_pos_le in H; lia.
    - apply Z.divide_pos_le in H; lia.
  Qed.

  Lemma prod_map_f l : zprod (map f l) mod q = (a ^ Z.of_nat (length l) * zprod l) mod q.
  Proof.
    pose proof q_ge_2 as Hq2. induction l as [|x l IH]; cbn [map zprod fold_right length].
    - rewrite Z.pow_0_r, Z.mul_1_l. reflexivity.
    - fold (zprod (map f l)). fold (zprod l). unfold f at 1.
      rewrite Z.mul_mod_idemp_l by lia. rewrite <- Z.mul_mod_idemp_r, IH, Z.mul_mod_idemp_r by lia.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. f_equal. ring.
  Qed.

  Theorem fermat_sec : a ^ (q - 1) mod q = 1.
  Proof.
    pose proof q_ge_2 as Hq2.
    assert (Hp : Permutation (map f L) L).
    { apply NoDup_Permutation_bis.
      - apply nodup_map_on; [exact L_nodup | exact f_inj].
      - rewrite length_map. lia.
      - intros y Hy. apply in_map_iff in Hy. destruct Hy as (x & <- & Hx). apply f_in, Hx. }
    pose proof (prod_map_f L) as HE. rewrite (zprod_perm _ _ Hp) in HE.
    assert (Hlen : Z.of_nat (length L) = q - 1) by (unfold L; rewrite length_map, length_seq; lia).
    rewrite Hlen in HE. symmetry in HE. apply mod_eq_divide in HE; [|lia].
    replace (a ^ (q - 1) * zprod L - zprod L) with (zprod L * (a ^ (q - 1) - 1)) in HE by ring.
    apply Gauss in HE.
    - apply Z.mod_divide in HE; [|lia].
      replace (a ^ (q - 1) mod q) with (((a ^ (q - 1) - 1) + 1) mod q) by (f_equal; ring).
      rewrite Zplus_mod, HE, Z.add_0_l, Z.mod_mod, mod_one by lia. reflexivity.
    - apply rel_prime_zprod. intros x Hx. apply rel_prime_sym, rel_prime_le_prime; [exact Hq|].
      apply in_L in Hx. lia.
  Qed.
End Fermat.

Theorem fermat q a : prime q -> ~ (q | a) -> a ^ (q - 1) mod q = 1.
Proof. exact (fermat_sec q a). Qed.

(** ** Powers equal to 1 modulo d *)
Section Powers.
  Variables (a d : Z).
  Hypothesis Hd : 1 < d.

  Lemma pow_mul_one k j : 0 <= k -> 0 <= j -> a ^ k mod d = 1 -> a ^ (k * j) mod d = 1.
  Proof.
    intros Hk Hj H. rewrite Z.pow_mul_r by assumption. rewrite Zpower_mod by lia. rewrite H, Z.pow_1_l by exact Hj.
    apply mod_one, Hd.
  Qed.

  Lemma pow_sub_one m k : 0 <= k <= m -> a ^ m mod d = 1 -> a ^ k mod d = 1 -> a ^ (m - k) mod d = 1.
  Proof.
    intros Hk Hm Hk1. rewrite <- Hm. replace m with ((m - k) + k) at 2 by ring.
    rewrite Z.pow_add_r by lia. rewrite <- Z.mul_mod_idemp_r, Hk1, Z.mul_1_r by lia. reflexivity.
  Qed.

  Lemma pow_gcd_one k : 0 <= k -> forall m, 0 <= m -> a ^ m mod d = 1 -> a ^ k mod d = 1 -> a ^ Z.gcd m k mod d = 1.
  Proof.
    intros Hk. assert (Hk' : 0 <= k) by exact Hk. revert Hk'. pattern k. apply Z_lt_induction; [|exact Hk].
    intros x IH Hx0 m Hm Hm1 Hx1.
    destruct (Z.eq_dec x 0) as [->|Hxn].
    - rewrite Z.gcd_0_r, Z.abs_eq by exact Hm. exact Hm1.
    - assert (Hx : 0 < x) by lia.
      replace (Z.gcd m x) with (Z.gcd x (m mod x)) by (rewrite (Z.gcd_comm x), Z.gcd_mod by lia; apply Z.gcd_comm).
      pose proof (Z.mod_pos_bound m x Hx).
      apply (IH (m mod x)); [lia | lia | lia | exact Hx1|].
      pose proof (Z.mul_div_le m x Hx). assert (Hq0 : 0 <= m / x) by (apply Z.div_pos; lia).
      replace (m mod x) with (m - x * (m / x)) by (rewrite Z.mod_eq; lia). apply pow_sub_one; [nia | exact Hm1 | apply pow_mul_one; [lia | exact Hq0 | exact Hx1]].
  Qed.
End Powers.

(** ** Pocklington's criterion *)
Definition prod_pow (qs : list (Z * Z)) : Z := fold_right (fun qe acc => fst qe ^ snd qe * acc) 1 qs.

Definition qs_ok (qs : list (Z * Z)) : Prop := Forall (fun qe => prime (fst qe) /\ 0 <= snd qe) qs.

Lemma prod_pow_pos qs : qs_ok qs -> 0 < prod_pow qs.
Proof.
  induction 1 as [|qe qs [Hq He] _ IH]; cbn [prod_pow fold_right]; [lia|]. fold (prod_pow qs).
  pose proof (prime_ge_2 _ Hq). apply Z.mul_pos_pos; [apply Z.pow_pos_nonneg; lia | exact IH].
Qed.

Lemma prod_pow_in qs q e : In (q, e) qs -> (q ^ e | prod_pow qs).
Proof.
  induction qs as [|[q' e'] qs IH]; cbn [In prod_pow fold_right fst snd]; [intros []|].
  intros [H|H].
  - injection H as -> ->. apply Z.divide_factor_l.
  - apply Z.divide_mul_r, IH, H.
Qed.

Lemma rel_prime_prod_pow q qs : prime q -> qs_ok qs -> ~ In q (map fst qs) -> rel_prime q (prod_pow qs).
Proof.
  intros Hq. induction 1 as [|[q' e] qs [Hq' He] _ IH]; cbn [prod_pow fold_right map In] in *; intros Hn.
  all: try (fold (prod_pow qs) in *; cbn [fst snd] in *).
  - apply rel_prime_sym, rel_prime_1.
  - apply rel_prime_mult; [|apply IH; tauto]. apply rel_prime_pow; [|exact He].
    apply prime_rel_prime; [exact Hq|]. intros Hd. apply Hn. left. symmetry. exact (prime_div_prime q q' Hq Hq' Hd).
Qed.

Lemma prod_pow_divide qs m :
  qs_ok qs -> NoDup (map fst qs) -> (forall q e, In (q, e) qs -> (q ^ e | m)) -> (prod_pow qs | m).
Proof.
  intros Hok. revert m. induction Hok as [|[q e] qs [Hq He] Hok IH]; intros m Hn Hd; cbn [prod_pow fold_right] in *.
  all: try (fold (prod_pow qs) in *; cbn [fst snd] in *).
  - apply Z.divide_1_l.
  - inversion Hn as [|? ? Hnq Hn']; subst. destruct (Hd q e (or_introl eq_refl)) as [c Hc].
    assert (HF : (prod_pow qs | q ^ e * c)).
    { replace (q ^ e * c) with m by lia. apply IH; [exact Hn'|]. intros q' e' Hi. apply Hd. right. exact Hi. }
    apply Gauss in HF.
    + destruct HF as [c' Hc']. exists c'. rewrite Hc, Hc'. ring.
    + apply rel_prime_pow; [|exact He]. apply rel_prime_sym, rel_prime_prod_pow; assumption.
Qed.

Theorem pocklington N a qs :
  1 < N -> qs_ok qs -> NoDup (map fst qs) -> (prod_pow qs | N - 1) -> N < prod_pow qs * prod_pow qs ->
  a ^ (N - 1) mod N = 1 ->
  Forall (fun qe => forall d, prime d -> (d | N) -> ~ (d | a ^ ((N - 1) / fst qe) - 1)) qs ->
  prime N.
Proof.
  intros HN Hok Hnd HF HFF Ha Hq. apply prime_of_big_divisors; [exact HN|]. intros d Hd HdN.
  pose proof (prime_ge_2 d Hd) as Hd2.
  pose proof (Z.div_mod (a ^ (N - 1)) N ltac:(lia)) as HaN. rewrite Ha in HaN.
  destruct HdN as [t Ht].
  (* a^(N-1) = 1 mod d, and d does not divide a *)
  assert (Had : a ^ (N - 1) mod d = 1).
  { rewrite HaN. generalize (a ^ (N - 1) / N). intros c. rewrite Ht.
    replace (t * d * c + 1) with (1 + (t * c) * d) by ring. rewrite Z.mod_add by lia. apply mod_one. lia. }
  assert (Hnd' : ~ (d | a)).
  { intros [c Hc]. replace (N - 1) with (Z.succ (N - 2)) in Had by ring.
    rewrite Z.pow_succ_r in Had by lia. rewrite Hc in Had.
    replace (c * d * (c * d) ^ (N - 2)) with ((c * (c * d) ^ (N - 2)) * d) in Had by ring.
    rewrite Z.mod_mul in Had; lia. }
  pose proof (fermat d a Hd Hnd') as Hf.
  set (g := Z.gcd (N - 1) (d - 1)).
  assert (Hg1 : a ^ g mod d = 1) by (apply pow_gcd_one; lia).
  assert (Hpe : forall q e, In (q, e) qs -> (q ^ e | d - 1)).
  { intros q e Hin. pose proof (proj1 (Forall_forall _ qs) Hok (q, e) Hin) as [Hqp He]. cbn in Hqp, He.
    pose proof (prime_ge_2 q Hqp) as Hq2.
    destruct (Zdivide_dec (q ^ e) (d - 1)) as [Hy|Hn]; [exact Hy|]. exfalso.
    destruct (Z.gcd_divide_l (N - 1) (d - 1)) as [s Hs]. change (Z.gcd (N - 1) (d - 1)) with g in Hs.
    assert (Hg0 : 0 < g).
    { pose proof (Z.gcd_nonneg (N - 1) (d - 1)) as Hg. change (Z.gcd (N - 1) (d - 1)) with g in Hg.
      destruct (Z.eq_dec g 0) as [E|E]; [|lia]. unfold g in E. apply Z.gcd_eq_0_l in E. lia. }
    destruct (Zdivide_dec q s) as [[j Hj]|Hqs].
    + (* g divides (N-1)/q, so a^((N-1)/q) = 1 mod d *)
      assert (He' : (N - 1) / q = g * j).
      { rewrite Hs, Hj. replace (j * q * g) with ((g * j) * q) by ring. apply Z.div_mul. lia. }
      assert (Hs0 : 0 <= s) by nia. assert (Hj0 : 0 <= j) by nia.
      pose proof (proj1 (Forall_forall _ qs) Hq (q, e) Hin d Hd (ex_intro _ t Ht)) as Hnot. cbn in Hnot.
      apply Hnot. rewrite He'. apply Z.mod_divide; [lia|]. rewrite Zminus_mod, pow_mul_one by lia.
      rewrite (mod_one d) by lia. reflexivity.
    + assert (Hd' : (q ^ e | s * g)).
      { rewrite <- Hs. apply (Z.divide_trans _ (prod_pow qs)); [apply prod_pow_in, Hin | exact HF]. }
      apply Gauss in Hd'.
      * apply Hn, (Z.divide_trans _ g); [exact Hd' | apply Z.gcd_divide_r].
      * apply rel_prime_sym, rel_prime_pow; [|exact He]. apply rel_prime_sym, prime_rel_prime; assumption. }
  pose proof (prod_pow_divide qs (d - 1) Hok Hnd Hpe) as HFd.
  pose proof (prod_pow_pos qs Hok). apply Z.divide_pos_le in HFd; [nia | lia].
Qed.

(** ** The certificate checker *)
Record entry : Type := Entry { en : Z; ea : Z; efs : list (Z * Z) }.

Fixpoint nodupb (l : list Z) : bool :=
  match l with [] => true | x :: l' => negb (existsb (Z.eqb x) l') && nodupb l' end.

Lemma nodupb_ok l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; cbn [nodupb]; intros H; [constructor|].
  apply andb_prop in H. destruct H as [Hx Hl]. constructor; [|exact (IH Hl)].
  intros Hin. apply negb_true_iff in Hx. rewrite (proj2 (existsb_exists _ _)) in Hx; [discriminate Hx|].
  exists x. split; [exact Hin | apply Z.eqb_refl].
Qed.

Definition check_entry (known : list Z) (c : entry) : bool :=
  let N := en c in let a := ea c in let qs := efs c in let F := prod_pow qs in
  (1 <? N) && forallb (fun qe => (0 <=? snd qe) && ((fst qe =? 2) || existsb (Z.eqb (fst qe)) known)) qs &&
  nodupb (map fst qs) && ((N - 1) mod F =? 0) && (N <? F * F) && (Zpow_mod a (N - 1) N =? 1) &&
  forallb (fun qe => Z.gcd (Zpow_mod a ((N - 1) / fst qe) N - 1) N =? 1) qs.

Fixpoint check_cert (known : list Z) (cs : list entry) : bool :=
  match cs with [] => true | c :: cs' => check_entry known c && check_cert (en c :: known) cs' end.

Lemma check_entry_ok known c : Forall prime known -> check_entry known c = true -> prime (en c).
Proof.
  intros Hk H. unfold check_entry in H. destruct c as [N a qs]; cbn [en ea efs] in *.
  repeat rewrite andb_true_iff in H. destruct H as ((((((HN & Hqs) & Hnd) & HF) & HFF) & Ha) & Hg).
  apply Z.ltb_lt in HN. apply Z.ltb_lt in HFF. apply Z.eqb_eq in HF, Ha.
  assert (Hok : qs_ok qs).
  { apply Forall_forall. intros [q e] Hin. pose proof (proj1 (forallb_forall _ qs) Hqs (q, e) Hin) as Hx.
    cbn [fst snd] in Hx. apply andb_true_iff in Hx. destruct Hx as [He Hq]. apply Z.leb_le in He.
    split; [|exact He]. cbn [fst]. apply orb_true_iff in Hq. destruct Hq as [Hq|Hq].
    - apply Z.eqb_eq in Hq. subst. apply prime_2.
    - apply existsb_exists in Hq. destruct Hq as (y & Hy & Hqy). apply Z.eqb_eq in Hqy. subst.
      exact (proj1 (Forall_forall _ known) Hk y Hy). }
  pose proof (prod_pow_pos qs Hok) as HF0.
  apply (pocklington N a qs HN Hok (nodupb_ok _ Hnd)).
  - apply Z.mod_divide; [lia | exact HF].
  - exact HFF.
  - rewrite <- Zpow_mod_correct by lia. exact Ha.
  - apply Forall_forall. intros [q e] Hin d Hd [t Ht] Hdiv. cbn [fst] in *.
    pose proof (proj1 (forallb_forall _ qs) Hg (q, e) Hin) as Hx. cbn [fst] in Hx. apply Z.eqb_eq in Hx.
    rewrite Zpow_mod_correct in Hx by lia.
    assert (Hdg : (d | Z.gcd (a ^ ((N - 1) / q) mod N - 1) N)).
    { apply Z.gcd_greatest; [|exists t; exact Ht].
      rewrite Z.mod_eq by lia. replace (a ^ ((N - 1) / q) - N * (a ^ ((N - 1) / q) / N) - 1)
        with ((a ^ ((N - 1) / q) - 1) + (- t * (a ^ ((N - 1) / q) / N)) * d) by (rewrite Ht; ring).
      apply Z.divide_add_r; [exact Hdiv | apply Z.divide_factor_r]. }
    rewrite Hx in Hdg. apply Z.divide_pos_le in Hdg; [|lia]. pose proof (prime_ge_2 d Hd). lia.
Qed.

Lemma check_cert_ok_gen known cs : Forall prime known -> check_cert known cs = true -> Forall (fun c => prime (en c)) cs.
Proof.
  revert known. induction cs as [|c cs IH]; intros known Hk H; cbn [check_cert] in H; [constructor|].
  apply andb_true_iff in H. destruct H as [Hc Hcs]. pose proof (check_entry_ok known c Hk Hc) as Hp.
  constructor; [exact Hp|]. apply (IH (en c :: known)); [constructor; assumption | exact Hcs].
Qed.

Theorem check_cert_ok cs : check_cert [] cs = true -> forall c, In c cs -> prime (en c).
Proof. intros H. apply Forall_forall, (check_cert_ok_gen [] cs (Forall_nil _) H). Qed.
