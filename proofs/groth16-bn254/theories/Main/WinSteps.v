(** * The steps with windows: 39, 46, 52, 76 (A-), 67 (A+), and the Frobenius steps 86 (F1), 87 (F2)
    Each own body is [wbody] of the step's slope inputs, the window factors [wfac l fin] and the step's line
    constants d.  Per step: l (the windows' digit paths and tables), d and fin are read off the body by
    computation ([win_gs], [win_d], [win_fin]); the body equation holds by [reflexivity]; the tables are well
    formed ([wok]); [acheck] accepts fin; and fin's result is [gfacb] of the windows ([fin_ok], by [fin_tac]).
    F1, F2 as [WindowsF]: their bytes' paths start one step earlier ([gs_ofF]), [fin_okF] by [fin_tacF]. *)
From Stdlib Require Import ZArith List Bool Lia Setoid.
From Common Require Import Simplicity.Value Simplicity.Term Simplicity.Layout.
From BN254 Require Import Arith.Constants Arith.Blocks.
From BN254 Require Import Cert.Zp Cert.IR Cert.Decompile Pairing.Bounds Pairing.Relations Pairing.Bridge.
From BN254 Require Import Generated.Functions Generated.MainLoop Functions.T6 Main.Steps Main.Windows Main.WindowsF Main.WinStep Main.WinStepF.
Import ListNotations.
Open Scope Z_scope.

(** The windows of a step's [wgs]: (digit path below [true;false;false;false], table) per [wcall']. *)
Fixpoint gs_of (t : term) : list (list bool * term) :=
  match t with
  | Comp (Pair (Comp (Comp pth _) tbl) _) _ =>
      match path_of pth with Some q => [(skipn 4 q, tbl)] | None => [] end
  | Pair a b => gs_of a ++ gs_of b
  | _ => []
  end.

Fixpoint gs_ofF (t : term) : list (list bool * term) :=
  match t with
  | Comp (Pair (Comp (Comp pth _) tbl) _) _ =>
      match path_of pth with Some q => [(skipn 3 q, tbl)] | None => [] end
  | Pair a b => gs_ofF a ++ gs_ofF b
  | _ => []
  end.

Definition win_gs (b : term) : term :=
  match b with Pair (Pair (Comp (Pair _ (Pair (Pair _ (Comp _ (Comp _ (Comp (Pair g _) _)))) _)) _) _) _ => g | _ => Unit end.
Definition win_fin (b : term) : term :=
  match b with Pair (Pair (Comp (Pair _ (Pair (Pair _ (Comp _ (Comp _ (Comp _ f)))) _)) _) _) _ => f | _ => Unit end.
Definition win_d (b : term) : term :=
  match b with Pair (Pair (Comp (Pair _ (Pair _ d)) _) _) _ => d | _ => Unit end.
Definition win_dec (b : term) : blk := match decompile (win_fin b) with Some f => f | None => BUnit end.

Ltac ok_tac := repeat (apply Forall_cons; [split; [reflexivity | vm_compute; reflexivity]|]); apply Forall_nil.

Section Fin.
  Add Ring Zp : Zp_ring (setoid eqp_equiv Zp_ext, morphism Zp_morph, constants [Zcst]).

  (** fin's two results are the products of the windows' factors with the base, in F_p. *)
  Ltac fin_tac R :=
    let z := fresh "z" in let X := fresh "X" in
    intros z X ? ? ? ? ? ? ? ? F1 F2 F3 FK F4 F5;
    unfold R, frho, wins_of, gfacb;
    cbv [ws balanced bal_fuel combine seq length firstn skipn Nat.div2 Nat.add weaken_ok];
    cbn [flat_map map app]; rewrite !t6pair_eq;
    cbn [nth app pden fst snd fold_left wmul Nat.odd Nat.even length negb num_ring rmul rX];
    repeat match goal with
           | |- context [nth 0 (t6_spec (t6v ?x _ _ _ _)) 0] =>
               rewrite (proj1 (t6_wfac z x _ _ _ _ F1 F2 F3 FK))
           | |- context [nth 1 (t6_spec (t6v ?x _ _ _ _)) 0] =>
               rewrite (proj2 (t6_wfac z x _ _ _ _ F1 F2 F3 FK))
           end;
    split; (split; [vm_compute; congruence|]);
    try rewrite F1; try rewrite F4; try rewrite F5;
    repeat match goal with
           | |- context [wfac1 ?zz ?e] => generalize (wfac1 zz e); intro
           | |- context [wfac2 ?zz ?e] => generalize (wfac2 zz e); intro
           end;
    repeat setoid_rewrite mod_eqp; ring.

  Definition l39 := Eval cbv [win_gs body_of n2502 gs_of path_of skipn app option_map] in gs_of (win_gs (body_of n2502)).
  Definition d39 := Eval cbv [win_d body_of n2502] in win_d (body_of n2502).
  Definition fin39 := Eval vm_compute in win_dec (body_of n2502).
  Lemma body39 : body_of n2502 = wbody (qyt KAm) (Comp (envA (bqt KAm)) (wfac l39 fin39)) d39.
  Proof. reflexivity. Qed.
  Definition R39 := Eval vm_compute in match acheck fin39 (fin_in 3) with Some R => R | None => AUnit end.
  Lemma chk39 : acheck fin39 (fin_in (length l39)) = Some R39. Proof. vm_compute. reflexivity. Qed.
  Lemma ok39 : Forall wok l39. Proof. unfold l39. ok_tac. Qed.
  Lemma fin39_ok : fin_ok l39 R39. Proof. unfold l39. fin_tac R39. Qed.

  Definition l46 := Eval cbv [win_gs body_of n3702 gs_of path_of skipn app option_map] in gs_of (win_gs (body_of n3702)).
  Definition d46 := Eval cbv [win_d body_of n3702] in win_d (body_of n3702).
  Definition fin46 := Eval vm_compute in win_dec (body_of n3702).
  Lemma body46 : body_of n3702 = wbody (qyt KAm) (Comp (envA (bqt KAm)) (wfac l46 fin46)) d46.
  Proof. reflexivity. Qed.
  Definition R46 := Eval vm_compute in match acheck fin46 (fin_in 4) with Some R => R | None => AUnit end.
  Lemma chk46 : acheck fin46 (fin_in (length l46)) = Some R46. Proof. vm_compute. reflexivity. Qed.
  Lemma ok46 : Forall wok l46. Proof. unfold l46. ok_tac. Qed.
  Lemma fin46_ok : fin_ok l46 R46. Proof. unfold l46. fin_tac R46. Qed.

  Definition l52 := Eval cbv [win_gs body_of n4900 gs_of path_of skipn app option_map] in gs_of (win_gs (body_of n4900)).
  Definition d52 := Eval cbv [win_d body_of n4900] in win_d (body_of n4900).
  Definition fin52 := Eval vm_compute in win_dec (body_of n4900).
  Lemma body52 : body_of n4900 = wbody (qyt KAm) (Comp (envA (bqt KAm)) (wfac l52 fin52)) d52.
  Proof. reflexivity. Qed.
  Definition R52 := Eval vm_compute in match acheck fin52 (fin_in 4) with Some R => R | None => AUnit end.
  Lemma chk52 : acheck fin52 (fin_in (length l52)) = Some R52. Proof. vm_compute. reflexivity. Qed.
  Lemma ok52 : Forall wok l52. Proof. unfold l52. ok_tac. Qed.
  Lemma fin52_ok : fin_ok l52 R52. Proof. unfold l52. fin_tac R52. Qed.

  Definition l67 := Eval cbv [win_gs body_of n6109 gs_of path_of skipn app option_map] in gs_of (win_gs (body_of n6109)).
  Definition d67 := Eval cbv [win_d body_of n6109] in win_d (body_of n6109).
  Definition fin67 := Eval vm_compute in win_dec (body_of n6109).
  Lemma body67 : body_of n6109 = wbody (qyt KAp) (Comp (envA (bqt KAp)) (wfac l67 fin67)) d67.
  Proof. reflexivity. Qed.
  Definition R67 := Eval vm_compute in match acheck fin67 (fin_in 4) with Some R => R | None => AUnit end.
  Lemma chk67 : acheck fin67 (fin_in (length l67)) = Some R67. Proof. vm_compute. reflexivity. Qed.
  Lemma ok67 : Forall wok l67. Proof. unfold l67. ok_tac. Qed.
  Lemma fin67_ok : fin_ok l67 R67. Proof. unfold l67. fin_tac R67. Qed.

  Definition l76 := Eval cbv [win_gs body_of n7313 gs_of path_of skipn app option_map] in gs_of (win_gs (body_of n7313)).
  Definition d76 := Eval cbv [win_d body_of n7313] in win_d (body_of n7313).
  Definition fin76 := Eval vm_compute in win_dec (body_of n7313).
  Lemma body76 : body_of n7313 = wbody (qyt KAm) (Comp (envA (bqt KAm)) (wfac l76 fin76)) d76.
  Proof. reflexivity. Qed.
  Definition R76 := Eval vm_compute in match acheck fin76 (fin_in 4) with Some R => R | None => AUnit end.
  Lemma chk76 : acheck fin76 (fin_in (length l76)) = Some R76. Proof. vm_compute. reflexivity. Qed.
  Lemma ok76 : Forall wok l76. Proof. unfold l76. ok_tac. Qed.
  Lemma fin76_ok : fin_ok l76 R76. Proof. unfold l76. fin_tac R76. Qed.
  Ltac fin_tacF R :=
    let z := fresh "z" in let X := fresh "X" in
    intros z X ? ? ? ? F1 F2 F3 FK;
    unfold R, frhoF, wins_of, gfacb;
    cbv [ws balanced bal_fuel combine seq length firstn skipn Nat.div2 Nat.add weaken_ok];
    cbn [flat_map map app]; rewrite !t6pair_eq;
    cbn [nth app pden fst snd fold_left wmul Nat.odd Nat.even length negb num_ring rmul rX];
    repeat match goal with
           | |- context [nth 0 (t6_spec (t6v ?x _ _ _ _)) 0] =>
               rewrite (proj1 (t6_wfac z x _ _ _ _ F1 F2 F3 FK))
           | |- context [nth 1 (t6_spec (t6v ?x _ _ _ _)) 0] =>
               rewrite (proj2 (t6_wfac z x _ _ _ _ F1 F2 F3 FK))
           end;
    split; (split; [vm_compute; congruence|]);
    try rewrite F1;
    repeat match goal with
           | |- context [wfac1 ?zz ?e] => generalize (wfac1 zz e); intro
           | |- context [wfac2 ?zz ?e] => generalize (wfac2 zz e); intro
           end;
    repeat setoid_rewrite mod_eqp; ring.

  Definition l86 := Eval cbv [win_gs body_of n8799 gs_ofF path_of skipn app option_map] in gs_ofF (win_gs (body_of n8799)).
  Definition d86 := Eval cbv [win_d body_of n8799] in win_d (body_of n8799).
  Definition fin86 := Eval vm_compute in win_dec (body_of n8799).
  Lemma body86 : body_of n8799 = wbody (qyF KF1) (Comp envF (wfacF l86 fin86)) d86.
  Proof. reflexivity. Qed.
  Definition R86 := Eval vm_compute in match acheck fin86 (fin_inF 5) with Some R => R | None => AUnit end.
  Lemma chk86 : acheck fin86 (fin_inF (length l86)) = Some R86. Proof. vm_compute. reflexivity. Qed.
  Lemma ok86 : Forall wok l86. Proof. unfold l86. ok_tac. Qed.
  Lemma fin86_ok : fin_okF l86 R86. Proof. unfold l86. fin_tacF R86. Qed.

  Definition l87 := Eval cbv [win_gs body_of n10848 gs_ofF path_of skipn app option_map] in gs_ofF (win_gs (body_of n10848)).
  Definition d87 := Eval cbv [win_d body_of n10848] in win_d (body_of n10848).
  Definition fin87 := Eval vm_compute in win_dec (body_of n10848).
  Lemma body87 : body_of n10848 = wbody (qyF KF2) (Comp envF (wfacF l87 fin87)) d87.
  Proof. reflexivity. Qed.
  Definition R87 := Eval vm_compute in match acheck fin87 (fin_inF 7) with Some R => R | None => AUnit end.
  Lemma chk87 : acheck fin87 (fin_inF (length l87)) = Some R87. Proof. vm_compute. reflexivity. Qed.
  Lemma ok87 : Forall wok l87. Proof. unfold l87. ok_tac. Qed.
  Lemma fin87_ok : fin_okF l87 R87. Proof. unfold l87. fin_tacF R87. Qed.
End Fin.
