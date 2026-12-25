{-# OPTIONS --safe --without-K --cubical-compatible --exact-split #-}
-- SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
-- SPDX-License-Identifier: MPL-2.0
--
-- Theorem B — HC-4 coherence IS closed under ▷ on the honest fragment.
-- TB.Coherence refutes closure in general (both witnesses use a deceptive
-- value); this module proves the positive half: if neither bearer is
-- Falsified and neither bond is Misbound, the composite of two coherent
-- grades is coherent. The hypotheses are exactly the bearer and bond
-- conjuncts of TB.Honest.Honest; the other four slots play no part in HC-4.

module TB.CoherenceHonest where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst; sym)

open import TB.Grade
open import TB.Coherence
open import TB.Honest using (Honest)

-- On honest fates the bearer of a composite is present iff both are.
bearerPresent-▷f : ∀ f₁ f₂ → f₁ ≢ falsified → f₂ ≢ falsified →
  bearerPresent (f₁ ▷f f₂) ≡ bearerPresent f₁ ∧ bearerPresent f₂
bearerPresent-▷f present present h₁ h₂ = refl
bearerPresent-▷f present (atten e) h₁ h₂ = refl
bearerPresent-▷f present predicated h₁ h₂ = refl
bearerPresent-▷f present dropped h₁ h₂ = refl
bearerPresent-▷f present falsified h₁ h₂ = ⊥-elim (h₂ refl)
bearerPresent-▷f (atten d) present h₁ h₂ = refl
bearerPresent-▷f (atten d) (atten e) h₁ h₂ = refl
bearerPresent-▷f (atten d) predicated h₁ h₂ = refl
bearerPresent-▷f (atten d) dropped h₁ h₂ = refl
bearerPresent-▷f (atten d) falsified h₁ h₂ = ⊥-elim (h₂ refl)
bearerPresent-▷f predicated present h₁ h₂ = refl
bearerPresent-▷f predicated (atten e) h₁ h₂ = refl
bearerPresent-▷f predicated predicated h₁ h₂ = refl
bearerPresent-▷f predicated dropped h₁ h₂ = refl
bearerPresent-▷f predicated falsified h₁ h₂ = ⊥-elim (h₂ refl)
bearerPresent-▷f dropped present h₁ h₂ = refl
bearerPresent-▷f dropped (atten e) h₁ h₂ = refl
bearerPresent-▷f dropped predicated h₁ h₂ = refl
bearerPresent-▷f dropped dropped h₁ h₂ = refl
bearerPresent-▷f dropped falsified h₁ h₂ = ⊥-elim (h₂ refl)
bearerPresent-▷f falsified present h₁ h₂ = ⊥-elim (h₁ refl)
bearerPresent-▷f falsified (atten e) h₁ h₂ = ⊥-elim (h₁ refl)
bearerPresent-▷f falsified predicated h₁ h₂ = ⊥-elim (h₁ refl)
bearerPresent-▷f falsified dropped h₁ h₂ = ⊥-elim (h₁ refl)
bearerPresent-▷f falsified falsified h₁ h₂ = ⊥-elim (h₁ refl)

-- The bond half, over the two bearer-presence bits.
coh-▷b : ∀ x b₁ y b₂ → b₁ ≢ misbound → b₂ ≢ misbound →
  coh x b₁ ≡ true → coh y b₂ ≡ true → coh (x ∧ y) (b₁ ▷b b₂) ≡ true
coh-▷b true intact true intact h₁ h₂ c₁ c₂ = refl
coh-▷b true intact true withheld h₁ h₂ c₁ ()
coh-▷b true intact true severed h₁ h₂ c₁ ()
coh-▷b true intact true misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b true intact false intact h₁ h₂ c₁ ()
coh-▷b true intact false withheld h₁ h₂ c₁ c₂ = refl
coh-▷b true intact false severed h₁ h₂ c₁ c₂ = refl
coh-▷b true intact false misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b true withheld true intact h₁ h₂ () c₂
coh-▷b true withheld true withheld h₁ h₂ () c₂
coh-▷b true withheld true severed h₁ h₂ () c₂
coh-▷b true withheld true misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b true withheld false intact h₁ h₂ () c₂
coh-▷b true withheld false withheld h₁ h₂ () c₂
coh-▷b true withheld false severed h₁ h₂ () c₂
coh-▷b true withheld false misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b true severed true intact h₁ h₂ () c₂
coh-▷b true severed true withheld h₁ h₂ () c₂
coh-▷b true severed true severed h₁ h₂ () c₂
coh-▷b true severed true misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b true severed false intact h₁ h₂ () c₂
coh-▷b true severed false withheld h₁ h₂ () c₂
coh-▷b true severed false severed h₁ h₂ () c₂
coh-▷b true severed false misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b true misbound true intact h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b true misbound true withheld h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b true misbound true severed h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b true misbound true misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b true misbound false intact h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b true misbound false withheld h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b true misbound false severed h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b true misbound false misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b false intact true intact h₁ h₂ () c₂
coh-▷b false intact true withheld h₁ h₂ () c₂
coh-▷b false intact true severed h₁ h₂ () c₂
coh-▷b false intact true misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b false intact false intact h₁ h₂ () c₂
coh-▷b false intact false withheld h₁ h₂ () c₂
coh-▷b false intact false severed h₁ h₂ () c₂
coh-▷b false intact false misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b false withheld true intact h₁ h₂ c₁ c₂ = refl
coh-▷b false withheld true withheld h₁ h₂ c₁ ()
coh-▷b false withheld true severed h₁ h₂ c₁ ()
coh-▷b false withheld true misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b false withheld false intact h₁ h₂ c₁ ()
coh-▷b false withheld false withheld h₁ h₂ c₁ c₂ = refl
coh-▷b false withheld false severed h₁ h₂ c₁ c₂ = refl
coh-▷b false withheld false misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b false severed true intact h₁ h₂ c₁ c₂ = refl
coh-▷b false severed true withheld h₁ h₂ c₁ ()
coh-▷b false severed true severed h₁ h₂ c₁ ()
coh-▷b false severed true misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b false severed false intact h₁ h₂ c₁ ()
coh-▷b false severed false withheld h₁ h₂ c₁ c₂ = refl
coh-▷b false severed false severed h₁ h₂ c₁ c₂ = refl
coh-▷b false severed false misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₂ refl)
coh-▷b false misbound true intact h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b false misbound true withheld h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b false misbound true severed h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b false misbound true misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b false misbound false intact h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b false misbound false withheld h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b false misbound false severed h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)
coh-▷b false misbound false misbound h₁ h₂ c₁ c₂ = ⊥-elim (h₁ refl)

-- Coherence is closed under ▷ when neither side is deceptive in the bearer
-- or the bond.
coherent-closed-▷ : ∀ g h →
  fBearer g ≢ falsified → fBearer h ≢ falsified →
  gBond g ≢ misbound → gBond h ≢ misbound →
  Coherent g → Coherent h → Coherent (g ▷ h)
coherent-closed-▷ (mkGrade q₁ b₁ c₁ r₁ bo₁ m₁) (mkGrade q₂ b₂ c₂ r₂ bo₂ m₂) hf₁ hf₂ hb₁ hb₂ cg ch =
  subst (λ z → coh z (bo₁ ▷b bo₂) ≡ true)
        (sym (bearerPresent-▷f b₁ b₂ hf₁ hf₂))
        (coh-▷b (bearerPresent b₁) bo₁ (bearerPresent b₂) bo₂ hb₁ hb₂ cg ch)

-- The form over TB.Honest.Honest.
honest-coherent-closed-▷ : ∀ g h → Honest g → Honest h →
  Coherent g → Coherent h → Coherent (g ▷ h)
honest-coherent-closed-▷ g h (_ , hf₁ , _ , _ , hb₁ , _) (_ , hf₂ , _ , _ , hb₂ , _) =
  coherent-closed-▷ g h hf₁ hf₂ hb₁ hb₂

-- NEGATIVE CONTROL: the honesty hypotheses are needed. This is
-- TB.Coherence.coherent-not-closed-misbound, re-exported so the pair is read
-- together; dropping the hypotheses gives a refutable statement.
hypotheses-needed = coherent-not-closed-misbound
