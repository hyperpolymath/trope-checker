{-# OPTIONS --safe --without-K --cubical-compatible --exact-split #-}
-- SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
-- SPDX-License-Identifier: MPL-2.0
--
-- Theorem B — tier-2 membership, the EXHAUSTIVE step (PROOF-STATUS "Tier-2
-- membership, exhaustive"; C2, the cancellation boundary). TB.Tier states six
-- per-element non-cancellation witnesses and none on the merge coordinate.
-- This module states the step that was missing in Agda: on the unquotiented
-- carrier an element is left-cancellative IFF it is the unit, on each
-- coordinate and on the grade. It is the Agda counterpart of Lean
-- `GradeR.gradeR_leftCancel_iff`.
--
-- SCOPE. "Unquotiented" matters: present and atten (Q 0) are distinct
-- constructors here and are the collision witnesses on fate. Under A3
-- normalisation they coincide and finite attenuation is cancellative on
-- normal forms (TB.Tier.Q-cancelʳ); this module says nothing about the
-- quotient.

module TB.TierTwo where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Nullary using (¬_)

open import TB.Grade

LeftCancel : ∀ {A : Set} → (A → A → A) → A → Set
LeftCancel _∙_ g = ∀ a b → g ∙ a ≡ g ∙ b → a ≡ b

--------------------------------------------------------------------------------
-- Per coordinate: a value is the unit, or it identifies one fixed pair of
-- distinct values. The pair does not depend on the value.
--------------------------------------------------------------------------------

fate-unit-or-collides : ∀ f → (f ≡ present) ⊎ (f ▷f present ≡ f ▷f atten (Q 0))
fate-unit-or-collides present    = inj₁ refl
fate-unit-or-collides (atten d)  = inj₂ (cong atten (sym (⊕d-unitR d)))
fate-unit-or-collides predicated = inj₂ refl
fate-unit-or-collides dropped    = inj₂ refl
fate-unit-or-collides falsified  = inj₂ refl

bond-unit-or-collides : ∀ b → (b ≡ intact) ⊎ (b ▷b intact ≡ b ▷b withheld)
bond-unit-or-collides intact   = inj₁ refl
bond-unit-or-collides withheld = inj₂ refl
bond-unit-or-collides severed  = inj₂ refl
bond-unit-or-collides misbound = inj₂ refl

merge-unit-or-collides : ∀ m → (m ≡ single) ⊎ (m ▷m single ≡ m ▷m fused)
merge-unit-or-collides single    = inj₁ refl
merge-unit-or-collides fused     = inj₂ refl
merge-unit-or-collides conflated = inj₂ refl

-- The merge witnesses TB.Tier lacked: honest Fused and deceptive Conflated
-- are each non-cancellative.
fused-honest-not-cancel : (fused ▷m single ≡ fused ▷m fused) × (single ≢ fused)
fused-honest-not-cancel = refl , λ ()

conflated-not-cancel : (conflated ▷m single ≡ conflated ▷m fused) × (single ≢ fused)
conflated-not-cancel = refl , λ ()

withheld-honest-not-cancel : (withheld ▷b intact ≡ withheld ▷b withheld) × (intact ≢ withheld)
withheld-honest-not-cancel = refl , λ ()

--------------------------------------------------------------------------------
-- The iff, per coordinate.
--------------------------------------------------------------------------------

private
  present≢atten0 : present ≢ atten (Q 0)
  present≢atten0 ()
  intact≢withheld : intact ≢ withheld
  intact≢withheld ()
  single≢fused : single ≢ fused
  single≢fused ()

  ⊥-from : ∀ {A B : Set} {x y : A} → x ≢ y → x ≡ y → B
  ⊥-from ne e with ne e
  ... | ()

fate-leftCancel⇒unit : ∀ f → LeftCancel _▷f_ f → f ≡ present
fate-leftCancel⇒unit f lc with fate-unit-or-collides f
... | inj₁ e = e
... | inj₂ c = ⊥-from present≢atten0 (lc present (atten (Q 0)) c)

bond-leftCancel⇒unit : ∀ b → LeftCancel _▷b_ b → b ≡ intact
bond-leftCancel⇒unit b lc with bond-unit-or-collides b
... | inj₁ e = e
... | inj₂ c = ⊥-from intact≢withheld (lc intact withheld c)

merge-leftCancel⇒unit : ∀ m → LeftCancel _▷m_ m → m ≡ single
merge-leftCancel⇒unit m lc with merge-unit-or-collides m
... | inj₁ e = e
... | inj₂ c = ⊥-from single≢fused (lc single fused c)

--------------------------------------------------------------------------------
-- The iff on the grade. A left-cancellative grade is left-cancellative in
-- each slot (vary one slot, hold the other five at the unit), so each slot is
-- its unit.
--------------------------------------------------------------------------------

ε-leftCancel : LeftCancel _▷_ ε
ε-leftCancel a b e = trans (sym (gmonoid-unitL a)) (trans e (gmonoid-unitL b))

leftCancel⇒ε : ∀ g → LeftCancel _▷_ g → g ≡ ε
leftCancel⇒ε (mkGrade q b c r bo m) lc
  with fate-leftCancel⇒unit q
         (λ x y e → cong fQuality
            (lc (mkGrade x present present present intact single)
                (mkGrade y present present present intact single)
                (cong (λ z → mkGrade z (b ▷f present) (c ▷f present) (r ▷f present)
                                       (bo ▷b intact) (m ▷m single)) e)))
     | fate-leftCancel⇒unit b
         (λ x y e → cong fBearer
            (lc (mkGrade present x present present intact single)
                (mkGrade present y present present intact single)
                (cong (λ z → mkGrade (q ▷f present) z (c ▷f present) (r ▷f present)
                                       (bo ▷b intact) (m ▷m single)) e)))
     | fate-leftCancel⇒unit c
         (λ x y e → cong fContext
            (lc (mkGrade present present x present intact single)
                (mkGrade present present y present intact single)
                (cong (λ z → mkGrade (q ▷f present) (b ▷f present) z (r ▷f present)
                                       (bo ▷b intact) (m ▷m single)) e)))
     | fate-leftCancel⇒unit r
         (λ x y e → cong fRecord
            (lc (mkGrade present present present x intact single)
                (mkGrade present present present y intact single)
                (cong (λ z → mkGrade (q ▷f present) (b ▷f present) (c ▷f present) z
                                       (bo ▷b intact) (m ▷m single)) e)))
     | bond-leftCancel⇒unit bo
         (λ x y e → cong gBond
            (lc (mkGrade present present present present x single)
                (mkGrade present present present present y single)
                (cong (λ z → mkGrade (q ▷f present) (b ▷f present) (c ▷f present)
                                       (r ▷f present) z (m ▷m single)) e)))
     | merge-leftCancel⇒unit m
         (λ x y e → cong gMerge
            (lc (mkGrade present present present present intact x)
                (mkGrade present present present present intact y)
                (cong (λ z → mkGrade (q ▷f present) (b ▷f present) (c ▷f present)
                                       (r ▷f present) (bo ▷b intact) z) e)))
... | refl | refl | refl | refl | refl | refl = refl

-- Tier-2 membership, exhaustive: left-cancellative iff the unit.
grade-leftCancel-iff : ∀ g → (LeftCancel _▷_ g → g ≡ ε) × (g ≡ ε → LeftCancel _▷_ g)
grade-leftCancel-iff g = leftCancel⇒ε g , to g
  where
  to : ∀ h → h ≡ ε → LeftCancel _▷_ h
  to .ε refl = ε-leftCancel

--------------------------------------------------------------------------------
-- NEGATIVE CONTROLS. The iff must not hold because LeftCancel is empty or
-- because everything is cancellative.
--------------------------------------------------------------------------------

-- LeftCancel is inhabited (by ε above) and is not universal: the honest
-- drop of the quality slot is not left-cancellative.
not-all-leftCancel : ¬ (∀ g → LeftCancel _▷_ g)
not-all-leftCancel h
  with leftCancel⇒ε (mkGrade dropped present present present intact single)
                    (h (mkGrade dropped present present present intact single))
... | ()

-- The collision is specific to the unquotiented pair: the same reasoning
-- with a pair the value does NOT identify proves nothing. atten (Q 1)
-- separates present from dropped, so "non-unit identifies every pair" is false.
non-unit-does-not-identify-all :
  ¬ (∀ f a b → f ≢ present → f ▷f a ≡ f ▷f b)
non-unit-does-not-identify-all h with h (atten (Q 1)) present dropped (λ ())
... | ()
