(* SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk> *)
(* SPDX-License-Identifier: MPL-2.0 *)
(* Rocq recheck leg of Agda TB.TierTwo: on the unquotiented carrier a value is
   left-cancellative iff it is the unit. Same statements as the Agda, over the
   carrier of RatifiedOrder.v; Agda's ⊎ and × between propositions are
   rendered \/ and /\. Nothing about the A3 quotient.
   Compile after RatifiedOrder.v. *)
Require Import RatifiedOrder.

Definition LeftCancel {A : Type} (op : A -> A -> A) (g : A) : Prop :=
  forall a b, op g a = op g b -> a = b.

Definition epsT : Grade := mkGrade present present present present intact single.

Theorem fate_unit_or_collides : forall f,
  f = present \/ fcomp f present = fcomp f (atten (Q 0)).
Proof.
  intros [ | d | | | ]; [left; reflexivity | right | right; reflexivity ..].
  destruct d as [n | | ]; simpl; try reflexivity.
  rewrite <- plus_n_O. reflexivity.
Qed.

Theorem bond_unit_or_collides : forall b,
  b = intact \/ bcomp b intact = bcomp b withheld.
Proof. intros []; [left; reflexivity | right; reflexivity ..]. Qed.

Theorem merge_unit_or_collides : forall m,
  m = single \/ mcomp m single = mcomp m fused.
Proof. intros []; [left; reflexivity | right; reflexivity ..]. Qed.

Theorem fused_honest_not_cancel :
  mcomp fused single = mcomp fused fused /\ single <> fused.
Proof. split; [reflexivity | discriminate]. Qed.

Theorem conflated_not_cancel :
  mcomp conflated single = mcomp conflated fused /\ single <> fused.
Proof. split; [reflexivity | discriminate]. Qed.

Theorem withheld_honest_not_cancel :
  bcomp withheld intact = bcomp withheld withheld /\ intact <> withheld.
Proof. split; [reflexivity | discriminate]. Qed.

Theorem fate_leftCancel_unit : forall f, LeftCancel fcomp f -> f = present.
Proof.
  intros f lc. destruct (fate_unit_or_collides f) as [e | c]; [exact e |].
  apply lc in c. discriminate c.
Qed.

Theorem bond_leftCancel_unit : forall b, LeftCancel bcomp b -> b = intact.
Proof.
  intros b lc. destruct (bond_unit_or_collides b) as [e | c]; [exact e |].
  apply lc in c. discriminate c.
Qed.

Theorem merge_leftCancel_unit : forall m, LeftCancel mcomp m -> m = single.
Proof.
  intros m lc. destruct (merge_unit_or_collides m) as [e | c]; [exact e |].
  apply lc in c. discriminate c.
Qed.

Lemma gcomp_epsT_left : forall a, gcomp epsT a = a.
Proof. intros [q b c r bo m]. reflexivity. Qed.

Theorem epsT_leftCancel : LeftCancel gcomp epsT.
Proof.
  intros a b e. rewrite <- (gcomp_epsT_left a), <- (gcomp_epsT_left b). exact e.
Qed.

Theorem leftCancel_epsT : forall g, LeftCancel gcomp g -> g = epsT.
Proof.
  intros [q b c r bo m] lc.
  assert (hq : q = present).
  { apply fate_leftCancel_unit. intros x y e.
    exact (f_equal fQuality
      (lc (mkGrade x present present present intact single)
          (mkGrade y present present present intact single)
          (f_equal (fun z => mkGrade z (fcomp b present) (fcomp c present)
             (fcomp r present) (bcomp bo intact) (mcomp m single)) e))). }
  assert (hb : b = present).
  { apply fate_leftCancel_unit. intros x y e.
    exact (f_equal fBearer
      (lc (mkGrade present x present present intact single)
          (mkGrade present y present present intact single)
          (f_equal (fun z => mkGrade (fcomp q present) z (fcomp c present)
             (fcomp r present) (bcomp bo intact) (mcomp m single)) e))). }
  assert (hc : c = present).
  { apply fate_leftCancel_unit. intros x y e.
    exact (f_equal fContext
      (lc (mkGrade present present x present intact single)
          (mkGrade present present y present intact single)
          (f_equal (fun z => mkGrade (fcomp q present) (fcomp b present) z
             (fcomp r present) (bcomp bo intact) (mcomp m single)) e))). }
  assert (hr : r = present).
  { apply fate_leftCancel_unit. intros x y e.
    exact (f_equal fRecord
      (lc (mkGrade present present present x intact single)
          (mkGrade present present present y intact single)
          (f_equal (fun z => mkGrade (fcomp q present) (fcomp b present)
             (fcomp c present) z (bcomp bo intact) (mcomp m single)) e))). }
  assert (hbo : bo = intact).
  { apply bond_leftCancel_unit. intros x y e.
    exact (f_equal gBond
      (lc (mkGrade present present present present x single)
          (mkGrade present present present present y single)
          (f_equal (fun z => mkGrade (fcomp q present) (fcomp b present)
             (fcomp c present) (fcomp r present) z (mcomp m single)) e))). }
  assert (hm : m = single).
  { apply merge_leftCancel_unit. intros x y e.
    exact (f_equal gMerge
      (lc (mkGrade present present present present intact x)
          (mkGrade present present present present intact y)
          (f_equal (fun z => mkGrade (fcomp q present) (fcomp b present)
             (fcomp c present) (fcomp r present) (bcomp bo intact) z) e))). }
  subst. reflexivity.
Qed.

Theorem grade_leftCancel_iff : forall g,
  (LeftCancel gcomp g -> g = epsT) /\ (g = epsT -> LeftCancel gcomp g).
Proof.
  intro g. split; [apply leftCancel_epsT | intro e; subst; exact epsT_leftCancel].
Qed.

Theorem not_all_leftCancel : ~ (forall g, LeftCancel gcomp g).
Proof.
  intro h.
  pose proof (leftCancel_epsT (mkGrade dropped present present present intact single) (h _)) as e.
  discriminate e.
Qed.

Theorem non_unit_does_not_identify_all :
  ~ (forall f a b, f <> present -> fcomp f a = fcomp f b).
Proof.
  intro h.
  assert (e : fcomp (atten (Q 1)) present = fcomp (atten (Q 1)) dropped)
    by (apply h; discriminate).
  discriminate e.
Qed.

Print Assumptions fate_unit_or_collides.
Print Assumptions bond_unit_or_collides.
Print Assumptions merge_unit_or_collides.
Print Assumptions fused_honest_not_cancel.
Print Assumptions conflated_not_cancel.
Print Assumptions withheld_honest_not_cancel.
Print Assumptions fate_leftCancel_unit.
Print Assumptions bond_leftCancel_unit.
Print Assumptions merge_leftCancel_unit.
Print Assumptions epsT_leftCancel.
Print Assumptions leftCancel_epsT.
Print Assumptions grade_leftCancel_iff.
Print Assumptions not_all_leftCancel.
Print Assumptions non_unit_does_not_identify_all.
