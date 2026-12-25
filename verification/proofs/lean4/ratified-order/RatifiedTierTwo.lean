/-
SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
SPDX-License-Identifier: MPL-2.0

Core Lean (no Mathlib) recheck leg of Agda TB.TierTwo: on the unquotiented
carrier a value is left-cancellative iff it is the unit. Same statements as
the Agda, over the carrier of RatifiedOrder.lean; Agda's ⊎ and × between
propositions are rendered ∨ and ∧. Nothing about the A3 quotient.
Check after RatifiedOrder.lean (see RatifiedSoundness.lean).
-/
import RatifiedOrder

namespace TropeRatified

def LeftCancel {A : Type} (op : A → A → A) (g : A) : Prop :=
  ∀ a b, op g a = op g b → a = b

def epsT : Grade := ⟨.present, .present, .present, .present, .intact, .single⟩

theorem fate_unit_or_collides : ∀ f : Fate,
    f = .present ∨ fcomp f .present = fcomp f (.atten (.Q 0)) := by
  intro f
  cases f with
  | present => exact Or.inl rfl
  | atten d => cases d <;> exact Or.inr rfl
  | predicated => exact Or.inr rfl
  | dropped => exact Or.inr rfl
  | falsified => exact Or.inr rfl

theorem bond_unit_or_collides : ∀ b : Bond,
    b = .intact ∨ bcomp b .intact = bcomp b .withheld := by
  intro b; cases b
  · exact Or.inl rfl
  all_goals exact Or.inr rfl

theorem merge_unit_or_collides : ∀ m : Merge,
    m = .single ∨ mcomp m .single = mcomp m .fused := by
  intro m; cases m
  · exact Or.inl rfl
  all_goals exact Or.inr rfl

theorem fused_honest_not_cancel :
    mcomp .fused .single = mcomp .fused .fused ∧ Merge.single ≠ Merge.fused :=
  ⟨rfl, fun h => Merge.noConfusion h⟩

theorem conflated_not_cancel :
    mcomp .conflated .single = mcomp .conflated .fused ∧ Merge.single ≠ Merge.fused :=
  ⟨rfl, fun h => Merge.noConfusion h⟩

theorem withheld_honest_not_cancel :
    bcomp .withheld .intact = bcomp .withheld .withheld ∧ Bond.intact ≠ Bond.withheld :=
  ⟨rfl, fun h => Bond.noConfusion h⟩

theorem fate_leftCancel_unit : ∀ f : Fate, LeftCancel fcomp f → f = .present :=
  fun f lc => (fate_unit_or_collides f).elim id
    (fun c => Fate.noConfusion (lc .present (.atten (.Q 0)) c))

theorem bond_leftCancel_unit : ∀ b : Bond, LeftCancel bcomp b → b = .intact :=
  fun b lc => (bond_unit_or_collides b).elim id
    (fun c => Bond.noConfusion (lc .intact .withheld c))

theorem merge_leftCancel_unit : ∀ m : Merge, LeftCancel mcomp m → m = .single :=
  fun m lc => (merge_unit_or_collides m).elim id
    (fun c => Merge.noConfusion (lc .single .fused c))

theorem gcomp_epsT_left : ∀ a : Grade, gcomp epsT a = a := by
  intro ⟨q, b, c, r, bo, m⟩; rfl

theorem epsT_leftCancel : LeftCancel gcomp epsT :=
  fun a b e => (gcomp_epsT_left a).symm.trans (e.trans (gcomp_epsT_left b))

theorem leftCancel_epsT : ∀ g : Grade, LeftCancel gcomp g → g = epsT := by
  intro ⟨q, b, c, r, bo, m⟩ lc
  have hq : q = .present := fate_leftCancel_unit q (fun x y e =>
    congrArg Grade.fQuality
      (lc ⟨x, .present, .present, .present, .intact, .single⟩
          ⟨y, .present, .present, .present, .intact, .single⟩
          (congrArg (fun z => Grade.mkGrade z (fcomp b .present) (fcomp c .present)
            (fcomp r .present) (bcomp bo .intact) (mcomp m .single)) e)))
  have hb : b = .present := fate_leftCancel_unit b (fun x y e =>
    congrArg Grade.fBearer
      (lc ⟨.present, x, .present, .present, .intact, .single⟩
          ⟨.present, y, .present, .present, .intact, .single⟩
          (congrArg (fun z => Grade.mkGrade (fcomp q .present) z (fcomp c .present)
            (fcomp r .present) (bcomp bo .intact) (mcomp m .single)) e)))
  have hc : c = .present := fate_leftCancel_unit c (fun x y e =>
    congrArg Grade.fContext
      (lc ⟨.present, .present, x, .present, .intact, .single⟩
          ⟨.present, .present, y, .present, .intact, .single⟩
          (congrArg (fun z => Grade.mkGrade (fcomp q .present) (fcomp b .present) z
            (fcomp r .present) (bcomp bo .intact) (mcomp m .single)) e)))
  have hr : r = .present := fate_leftCancel_unit r (fun x y e =>
    congrArg Grade.fRecord
      (lc ⟨.present, .present, .present, x, .intact, .single⟩
          ⟨.present, .present, .present, y, .intact, .single⟩
          (congrArg (fun z => Grade.mkGrade (fcomp q .present) (fcomp b .present)
            (fcomp c .present) z (bcomp bo .intact) (mcomp m .single)) e)))
  have hbo : bo = .intact := bond_leftCancel_unit bo (fun x y e =>
    congrArg Grade.gBond
      (lc ⟨.present, .present, .present, .present, x, .single⟩
          ⟨.present, .present, .present, .present, y, .single⟩
          (congrArg (fun z => Grade.mkGrade (fcomp q .present) (fcomp b .present)
            (fcomp c .present) (fcomp r .present) z (mcomp m .single)) e)))
  have hm : m = .single := merge_leftCancel_unit m (fun x y e =>
    congrArg Grade.gMerge
      (lc ⟨.present, .present, .present, .present, .intact, x⟩
          ⟨.present, .present, .present, .present, .intact, y⟩
          (congrArg (fun z => Grade.mkGrade (fcomp q .present) (fcomp b .present)
            (fcomp c .present) (fcomp r .present) (bcomp bo .intact) z) e)))
  subst hq; subst hb; subst hc; subst hr; subst hbo; subst hm; rfl

theorem grade_leftCancel_iff : ∀ g : Grade,
    (LeftCancel gcomp g → g = epsT) ∧ (g = epsT → LeftCancel gcomp g) :=
  fun g => ⟨leftCancel_epsT g, fun e => e ▸ epsT_leftCancel⟩

theorem not_all_leftCancel : ¬ (∀ g : Grade, LeftCancel gcomp g) :=
  fun h => Fate.noConfusion (congrArg Grade.fQuality
    (leftCancel_epsT ⟨.dropped, .present, .present, .present, .intact, .single⟩ (h _)))

theorem non_unit_does_not_identify_all :
    ¬ (∀ f a b : Fate, f ≠ .present → fcomp f a = fcomp f b) :=
  fun h => Fate.noConfusion
    (h (.atten (.Q 1)) .present .dropped (fun e => Fate.noConfusion e))

end TropeRatified

#print axioms TropeRatified.fate_unit_or_collides
#print axioms TropeRatified.bond_unit_or_collides
#print axioms TropeRatified.merge_unit_or_collides
#print axioms TropeRatified.fused_honest_not_cancel
#print axioms TropeRatified.conflated_not_cancel
#print axioms TropeRatified.withheld_honest_not_cancel
#print axioms TropeRatified.fate_leftCancel_unit
#print axioms TropeRatified.bond_leftCancel_unit
#print axioms TropeRatified.merge_leftCancel_unit
#print axioms TropeRatified.epsT_leftCancel
#print axioms TropeRatified.leftCancel_epsT
#print axioms TropeRatified.grade_leftCancel_iff
#print axioms TropeRatified.not_all_leftCancel
#print axioms TropeRatified.non_unit_does_not_identify_all
