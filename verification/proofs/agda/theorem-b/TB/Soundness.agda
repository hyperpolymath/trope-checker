{-# OPTIONS --safe --without-K --cubical-compatible --exact-split #-}
-- SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
-- SPDX-License-Identifier: MPL-2.0
--
-- Theorem B — the order-level soundness results of calculus §8, in the
-- normative kernel. Until this module they were stated only in the Idris2
-- reference (Trope.Soundness.{soundFromExact,subSound,verdictSound}).
--
-- SCOPE, stated so nothing is read into it. Every statement here is about the
-- retention order ⊑ on grades and takes the residual ρ as a Grade. None is a
-- statement about a typed term, an execution, or the shipped `check`
-- function; none covers conservative lowering or `fix` (CO-1, OPEN), and none
-- covers the use-model floor floor(U), which in the shipped checker is a
-- partial per-coordinate demand and not a Grade (PROOF-STATUS, Modelling
-- notes). The floor in `verdictSound` is grade-shaped, as in the Idris source.
--
-- Each theorem is followed by a NEGATIVE CONTROL: a refutation of the nearest
-- false variant, so that the theorem cannot be holding vacuously or for a
-- trivial order.

module TB.Soundness where

open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import TB.Grade
open import TB.Order using (_⊑_; ⊑-refl)
open import TB.OrderLaws using (⊑-trans)
open import TB.Monotone using (▷-mono)

-- The grade that falsifies the quality slot and is ε elsewhere.
private
  liar : Grade
  liar = mkGrade falsified present present present intact single

--------------------------------------------------------------------------------
-- Grade soundness, exact lowering (§8 row 1, exact fragment): if the declared
-- grade equals the observed retention then g ⊑ ρ.
--------------------------------------------------------------------------------

soundFromExact : ∀ g ρ → g ≡ ρ → g ⊑ ρ
soundFromExact g .g refl = ⊑-refl g

-- Control: the converse is false. g ⊑ ρ does not force g ≡ ρ, so soundness is
-- strictly weaker than exactness (a sound grade may over-approximate loss).
sound-not-exact : ¬ (∀ g ρ → g ⊑ ρ → g ≡ ρ)
sound-not-exact h with h liar ε refl
... | ()

--------------------------------------------------------------------------------
-- T-Sub soundness (§5 T-Sub, §8): weakening DOWNWARD in retention preserves
-- soundness. g′ ⊑ g and g ⊑ ρ give g′ ⊑ ρ.
--------------------------------------------------------------------------------

subSound : ∀ g′ g ρ → g′ ⊑ g → g ⊑ ρ → g′ ⊑ ρ
subSound = ⊑-trans

-- Control: weakening UPWARD is unsound (§5: "claiming less loss than occurred
-- is unsound and has no rule"). From g ⊑ g′ and g ⊑ ρ one cannot conclude
-- g′ ⊑ ρ: the claim ε over a falsified residual is the counterexample.
sub-upward-unsound : ¬ (∀ g′ g ρ → g ⊑ g′ → g ⊑ ρ → g′ ⊑ ρ)
sub-upward-unsound h with h ε liar liar refl refl
... | ()

--------------------------------------------------------------------------------
-- Verdict soundness (§8 corollary), for a grade-shaped floor: floor ⊑ g and
-- g ⊑ ρ give floor ⊑ ρ.
--------------------------------------------------------------------------------

verdictSound : ∀ floor g ρ → floor ⊑ g → g ⊑ ρ → floor ⊑ ρ
verdictSound = ⊑-trans

-- Control: the grade-soundness premise is needed. A floor met by the DECLARED
-- grade says nothing about a residual the grade does not bound: floor ε is met
-- by g = ε, yet fails the falsified residual.
verdict-needs-soundness : ¬ (∀ floor g ρ → floor ⊑ g → floor ⊑ ρ)
verdict-needs-soundness h with h ε ε liar refl
... | ()

--------------------------------------------------------------------------------
-- Soundness composes (§7, the use of L4 at a composition site): if g₁ bounds
-- ρ₁ and g₂ bounds ρ₂ then g₁ ▷ g₂ bounds ρ₁ ▷ ρ₂. This is ▷-mono read as a
-- statement about declared grades and residuals; it assumes the residual of a
-- sequence is the ▷ of the residuals, which is a modelling premise here, not
-- a theorem about executions.
--------------------------------------------------------------------------------

soundCompose : ∀ g₁ g₂ ρ₁ ρ₂ → g₁ ⊑ ρ₁ → g₂ ⊑ ρ₂ → (g₁ ▷ g₂) ⊑ (ρ₁ ▷ ρ₂)
soundCompose g₁ g₂ ρ₁ ρ₂ = ▷-mono g₁ ρ₁ g₂ ρ₂

-- A sufficient verdict on a composite: floor ⊑ g₁ ▷ g₂ with both parts sound
-- gives floor ⊑ ρ₁ ▷ ρ₂.
verdictSoundCompose : ∀ floor g₁ g₂ ρ₁ ρ₂ →
  floor ⊑ (g₁ ▷ g₂) → g₁ ⊑ ρ₁ → g₂ ⊑ ρ₂ → floor ⊑ (ρ₁ ▷ ρ₂)
verdictSoundCompose floor g₁ g₂ ρ₁ ρ₂ v s₁ s₂ =
  ⊑-trans floor (g₁ ▷ g₂) (ρ₁ ▷ ρ₂) v (soundCompose g₁ g₂ ρ₁ ρ₂ s₁ s₂)

-- Control: one unsound component breaks the composite. Soundness of the first
-- part alone does not bound the sequence.
compose-needs-both : ¬ (∀ g₁ g₂ ρ₁ ρ₂ → g₁ ⊑ ρ₁ → (g₁ ▷ g₂) ⊑ (ρ₁ ▷ ρ₂))
compose-needs-both h with h ε ε ε liar refl
... | ()
