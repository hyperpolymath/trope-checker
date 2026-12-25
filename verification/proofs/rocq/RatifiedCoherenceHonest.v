(* SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk> *)
(* SPDX-License-Identifier: MPL-2.0 *)
(* Rocq recheck leg of Agda TB.Coherence (definitions, unit, refutation) and
   TB.CoherenceHonest.coherent-closed-▷. Same statements as the Agda.
   Compile after RatifiedOrder.v. *)
Require Import RatifiedOrder.

Definition bearerPresent (f : Fate) : bool :=
  match f with dropped => false | _ => true end.

Definition coh (x : bool) (b : Bond) : bool :=
  match x, b with
  | true, intact => true | true, misbound => true
  | false, withheld => true | false, severed => true
  | _, _ => false
  end.

Definition coherent (g : Grade) : bool := coh (bearerPresent (fBearer g)) (gBond g).
Definition Coherent (g : Grade) : Prop := coherent g = true.

Theorem eps_coherent :
  Coherent (mkGrade present present present present intact single).
Proof. reflexivity. Qed.

Theorem coherent_closed : forall g h,
  fBearer g <> falsified -> fBearer h <> falsified ->
  gBond g <> misbound -> gBond h <> misbound ->
  Coherent g -> Coherent h -> Coherent (gcomp g h).
Proof.
  intros [q1 b1 c1 r1 bo1 m1] [q2 b2 c2 r2 bo2 m2]; unfold Coherent, coherent; simpl.
  intros hf1 hf2 hb1 hb2.
  destruct b1; destruct b2; destruct bo1; destruct bo2; simpl;
    intros cg ch; try reflexivity; try discriminate;
    try (exfalso; apply hf1; reflexivity); try (exfalso; apply hf2; reflexivity);
    try (exfalso; apply hb1; reflexivity); try (exfalso; apply hb2; reflexivity).
Qed.

Theorem coherent_not_closed_misbound :
  ~ (forall g h, Coherent g -> Coherent h -> Coherent (gcomp g h)).
Proof.
  intro k.
  assert (e : Coherent (gcomp (mkGrade present present present present misbound single)
                              (mkGrade present dropped present present severed single)))
    by (apply k; reflexivity).
  unfold Coherent in e. vm_compute in e. discriminate e.
Qed.

Print Assumptions eps_coherent.
Print Assumptions coherent_closed.
Print Assumptions coherent_not_closed_misbound.
