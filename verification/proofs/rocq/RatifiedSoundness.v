(* SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk> *)
(* SPDX-License-Identifier: MPL-2.0 *)
(* Rocq recheck leg of Agda TB.Soundness (calculus §8, order-level soundness).
   Same statements as the Agda, over the carrier of RatifiedOrder.v.
   Order-level only: nothing about typed terms, executions, fix or `check`.
   Compile after RatifiedOrder.v:  coqc RatifiedOrder.v && coqc RatifiedSoundness.v *)
Require Import RatifiedOrder.

Definition eps : Grade := mkGrade present present present present intact single.
Definition liar : Grade := mkGrade falsified present present present intact single.

Theorem soundFromExact : forall g rho, g = rho -> gle g rho.
Proof. intros g rho e. subst. apply gle_refl. Qed.

Theorem sound_not_exact : ~ (forall g rho, gle g rho -> g = rho).
Proof. intro h. assert (e : liar = eps) by (apply h; reflexivity). discriminate e. Qed.

Theorem subSound : forall g' g rho, gle g' g -> gle g rho -> gle g' rho.
Proof. exact gle_trans. Qed.

Theorem sub_upward_unsound :
  ~ (forall g' g rho, gle g g' -> gle g rho -> gle g' rho).
Proof.
  intro h. assert (e : gle eps liar) by (apply (h eps liar liar); reflexivity).
  unfold gle in e. vm_compute in e. discriminate e.
Qed.

Theorem verdictSound : forall floor g rho, gle floor g -> gle g rho -> gle floor rho.
Proof. exact gle_trans. Qed.

Theorem verdict_needs_soundness :
  ~ (forall floor g rho, gle floor g -> gle floor rho).
Proof.
  intro h. assert (e : gle eps liar) by (apply (h eps eps liar); reflexivity).
  unfold gle in e. vm_compute in e. discriminate e.
Qed.

Theorem soundCompose : forall g1 g2 rho1 rho2,
  gle g1 rho1 -> gle g2 rho2 -> gle (gcomp g1 g2) (gcomp rho1 rho2).
Proof. intros g1 g2 rho1 rho2. apply gcomp_mono. Qed.

Theorem verdictSoundCompose : forall floor g1 g2 rho1 rho2,
  gle floor (gcomp g1 g2) -> gle g1 rho1 -> gle g2 rho2 ->
  gle floor (gcomp rho1 rho2).
Proof.
  intros floor g1 g2 rho1 rho2 v s1 s2.
  exact (gle_trans _ _ _ v (soundCompose g1 g2 rho1 rho2 s1 s2)).
Qed.

Theorem compose_needs_both :
  ~ (forall g1 g2 rho1 rho2, gle g1 rho1 -> gle (gcomp g1 g2) (gcomp rho1 rho2)).
Proof.
  intro h. assert (e : gle (gcomp eps eps) (gcomp eps liar)) by (apply h; reflexivity).
  unfold gle in e. vm_compute in e. discriminate e.
Qed.

Print Assumptions soundFromExact.
Print Assumptions sound_not_exact.
Print Assumptions subSound.
Print Assumptions sub_upward_unsound.
Print Assumptions verdictSound.
Print Assumptions verdict_needs_soundness.
Print Assumptions soundCompose.
Print Assumptions verdictSoundCompose.
Print Assumptions compose_needs_both.
