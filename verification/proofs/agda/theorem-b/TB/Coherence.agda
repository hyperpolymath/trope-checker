{-# OPTIONS --safe --without-K --cubical-compatible --exact-split #-}
-- SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
-- SPDX-License-Identifier: MPL-2.0
--
-- Theorem B — HC-4 coherence (calculus §3.2; Trope.Grade.coherent, ported
-- verbatim): Intact/Misbound only where the bearer is present,
-- Withheld/Severed only where it is absent. The unit is coherent
-- (Trope.Grade.epsilonCoherent). With TB.Honest.ε-honest this is the Agda leg
-- of "the unit is non-deceptive and HC-4-coherent".
--
-- FINDING, stated as two refutations and not more: coherence is NOT closed
-- under ▷ once a deceptive value is involved. Whether it is closed on the
-- honest fragment is NOT proved here (see PROOF-STATUS, Open).

module TB.Coherence where

open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import TB.Grade

bearerPresent : Fate → Bool
bearerPresent present    = true
bearerPresent (atten _)  = true
bearerPresent predicated = true
bearerPresent dropped    = false
bearerPresent falsified  = true

coh : Bool → Bond → Bool
coh true  intact   = true
coh true  misbound = true
coh true  withheld = false
coh true  severed  = false
coh false withheld = true
coh false severed  = true
coh false intact   = false
coh false misbound = false

coherent : Grade → Bool
coherent g = coh (bearerPresent (fBearer g)) (gBond g)

Coherent : Grade → Set
Coherent g = coherent g ≡ true

ε-coherent : Coherent ε
ε-coherent = refl

-- Control: the predicate is not trivially true. A present bearer with a
-- Severed bond is incoherent.
incoherent-exists : ¬ Coherent (mkGrade present present present present severed single)
incoherent-exists ()

-- Coherence is not closed under ▷. Witness 1: a Misbound bond (bearer
-- present) composed with an honest drop-and-sever leaves Misbound on an
-- absent bearer.
coherent-not-closed-misbound :
  ¬ (∀ g h → Coherent g → Coherent h → Coherent (g ▷ h))
coherent-not-closed-misbound k
  with k (mkGrade present present present present misbound single)
         (mkGrade present dropped present present severed single) refl refl
... | ()

-- Witness 2: a Falsified bearer (counted present) composed with an honest
-- drop-and-sever leaves Severed on a bearer counted present, by (A1).
coherent-not-closed-falsified :
  ¬ (∀ g h → Coherent g → Coherent h → Coherent (g ▷ h))
coherent-not-closed-falsified k
  with k (mkGrade present falsified present present intact single)
         (mkGrade present dropped present present severed single) refl refl
... | ()
