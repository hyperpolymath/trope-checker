{-# OPTIONS --safe --without-K --cubical-compatible --exact-split #-}
-- SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
-- SPDX-License-Identifier: MPL-2.0
--
-- Theorem B — headline pins. Every load-bearing theorem of each target is named
-- here via a `using` clause, so a green Smoke certifies the headlines exist with
-- the claimed types. (Same discipline as echo-types/Smoke.agda.)
module Smoke where

-- Target 1 — the grade algebra on the RATIFIED carrier (R-2026-07-07 (A1)/(A2),
-- ADR 0004): F1/F2′/F3 + F4 atoms.
open import TB.Grade using
  ( Grade ; ε ; _▷_
  ; gmonoid-assoc ; gmonoid-unitL ; gmonoid-unitR   -- F1: Monoid
  ; grade-comm                                      -- F2′: COMMUTATIVE (A1; replaces grade-not-comm)
  ; grade-conical                                   -- F3: conical
  ; falsified-absorbL ; falsified-absorbR           -- L5: two-sided zero (A1)
  ; dropped▷falsified ; dropped-absorbs-honest      -- the (A1) clause, pinned
  ; misbound-absorbL ; conflated-absorbL ; unknown-absorbL )

-- Target 1 — the retention order ⊑ (T-Sub; chain since (A2)) + L4 restored.
open import TB.Order using
  ( _⊑_ ; ⊑-refl
  ; fateDroppedLtePredicated ; fatePredicatedNotLteDropped  -- (A2) chain facts
  ; dplusMonoR ; dplusMonoL                                 -- fidelity monotonicity
  ; fateL4MonoR ; fateL4MonoL )                             -- L4, both arguments

-- A2-chain + retention-order: Fate is a chain (a total order), and ⊑ is a
-- decidable preorder on grades.
open import TB.OrderLaws using
  ( fateLte-trans ; fateLte-antisym ; fateLte-total ; fate-isTotalOrder  -- A2: chain
  ; dLte-isTotalOrder                                                      -- fidelity chain
  ; ⊑-trans ; ⊑-dec ; ⊑-isPreorder )                                      -- decidable preorder

-- L4 in full: bond and merge coordinates, and the grade-level lifting.
open import TB.Monotone using
  ( bondL4MonoR ; bondL4MonoL ; mergeL4MonoR ; mergeL4MonoL  -- L4-bond-merge
  ; gradeL4MonoR ; gradeL4MonoL ; ▷-mono )                  -- L4-lifting

-- F4 — the three-tier boundary, dynamically (closure, NOT homomorphism).
open import TB.Tier using
  ( Tier ; tierOf ; _⊓ᵗ_
  ; deceptive-absorbs-▷        -- L5 irreversibility, dynamic
  ; dTier-meet-hom            -- fidelity tier closure
  ; core-closed-▷ ; Q-cancelʳ -- cancellative core: closed + cancels
  ; unknown-not-cancel ; total-honest-not-cancel
  ; falsified-not-cancel ; dropped-honest-not-cancel
  ; predicated-honest-not-cancel ; severed-honest-not-cancel  -- three-tier strictness
  ; fate-tier-meet-hom-fails )  -- THE FINDING (new witness post-A1; fate-L4-fails RETIRED — L4 holds)

-- Target 1 — the intrinsic graded calculus.
open import TB.Syntax using
  ( Ty ; Ctx ; _∋_ ; _⊢_!_
  ; `var ; `lam ; `app ; `letc ; `preserve ; `attenuate ; `project ; `detach ; `collapse ; `sub )

-- Target 2 — substitution / "tropes follow values through cut".
open import TB.Substitution using
  ( subst                       -- grade-EXACT value substitution lemma
  ; _[_] ; cut-preserves-grade  -- single cut, grade preserved
  ; cut-left-grade              -- oriented cut g₁ ▷ g₂ (CBV convention)
  ; cut-grade-comm )            -- orientations agree (A1; replaces the retired
                                -- cut-orientation-matters / cut-symmetric-fails)

-- Target 3 — subject reduction respecting the F4 tiers.
open import TB.Reduction using
  ( _↝_ ; β-app ; β-let ; reduct
  ; β-redex-grade ; let-redex-grade          -- the real SR content (unit-law collapse)
  ; β-tier-preserved ; let-tier-preserved    -- tier respected across a step
  ; attenuate-stays-deceptive ; project-stays-deceptive ; seq-stays-core )

-- Target 4 — Honest Generation (HC-*) + Veridicality (L*).
open import TB.Honest using
  ( honest-closed-▷            -- honesty closed under ▷ (the metatheorem)
  ; ε-honest ; preserve-stays-honest ; attenuate-stays-honest
  ; genFate ; genBond ; genMerge          -- HC coverage
  ; fateDeceptiveUnique ; bondDeceptiveUnique ; mergeDeceptiveUnique  -- L uniqueness
  ; deceptiveDuals )

-- §8 order-level soundness in the kernel, each with its negative control.
open import TB.Soundness using
  ( soundFromExact ; sound-not-exact               -- exact lowering; not conversely
  ; subSound ; sub-upward-unsound                  -- T-Sub; upward weakening refuted
  ; verdictSound ; verdict-needs-soundness         -- verdict corollary (grade-shaped floor)
  ; soundCompose ; verdictSoundCompose ; compose-needs-both )  -- composition site

-- Tier-2 membership, the exhaustive step: left-cancellative iff the unit, on
-- the unquotiented carrier; the merge witnesses; and the controls.
open import TB.TierTwo using
  ( LeftCancel
  ; fate-unit-or-collides ; bond-unit-or-collides ; merge-unit-or-collides
  ; fused-honest-not-cancel ; conflated-not-cancel ; withheld-honest-not-cancel
  ; fate-leftCancel⇒unit ; bond-leftCancel⇒unit ; merge-leftCancel⇒unit
  ; ε-leftCancel ; leftCancel⇒ε ; grade-leftCancel-iff
  ; not-all-leftCancel ; non-unit-does-not-identify-all )

-- HC-4 coherence: the unit is coherent; coherence is not closed under ▷ once a
-- deceptive value is involved (two witnesses); the predicate is not trivial.
open import TB.Coherence using
  ( coherent ; Coherent ; ε-coherent ; incoherent-exists
  ; coherent-not-closed-misbound ; coherent-not-closed-falsified )

-- HC-4 coherence is closed under ▷ on the honest fragment.
open import TB.CoherenceHonest using
  ( bearerPresent-▷f ; coh-▷b ; coherent-closed-▷ ; honest-coherent-closed-▷ )
