/-
SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
SPDX-License-Identifier: MPL-2.0

Core Lean (no Mathlib) recheck leg of Agda TB.Soundness (calculus §8,
order-level soundness). Same statements as the Agda, over the carrier of
RatifiedOrder.lean. Order-level only: nothing about typed terms, executions,
fix or `check`.

Check after RatifiedOrder.lean:
  lean -o RatifiedOrder.olean RatifiedOrder.lean
  LEAN_PATH=. lean RatifiedSoundness.lean
-/
import RatifiedOrder

namespace TropeRatified

def eps : Grade := ⟨.present, .present, .present, .present, .intact, .single⟩
def liar : Grade := ⟨.falsified, .present, .present, .present, .intact, .single⟩

theorem soundFromExact : ∀ g ρ : Grade, g = ρ → gle g ρ :=
  fun g _ e => e ▸ gle_refl g

theorem sound_not_exact : ¬ (∀ g ρ : Grade, gle g ρ → g = ρ) :=
  fun h => Fate.noConfusion (congrArg Grade.fQuality (h liar eps rfl))

theorem subSound : ∀ g' g ρ : Grade, gle g' g → gle g ρ → gle g' ρ := gle_trans

theorem sub_upward_unsound :
    ¬ (∀ g' g ρ : Grade, gle g g' → gle g ρ → gle g' ρ) :=
  fun h => Bool.noConfusion (show false = true from h eps liar liar rfl rfl)

theorem verdictSound : ∀ floor g ρ : Grade, gle floor g → gle g ρ → gle floor ρ :=
  gle_trans

theorem verdict_needs_soundness :
    ¬ (∀ floor g ρ : Grade, gle floor g → gle floor ρ) :=
  fun h => Bool.noConfusion (show false = true from h eps eps liar rfl)

theorem soundCompose : ∀ g₁ g₂ ρ₁ ρ₂ : Grade,
    gle g₁ ρ₁ → gle g₂ ρ₂ → gle (gcomp g₁ g₂) (gcomp ρ₁ ρ₂) :=
  fun g₁ g₂ ρ₁ ρ₂ => gcomp_mono g₁ ρ₁ g₂ ρ₂

theorem verdictSoundCompose : ∀ floor g₁ g₂ ρ₁ ρ₂ : Grade,
    gle floor (gcomp g₁ g₂) → gle g₁ ρ₁ → gle g₂ ρ₂ → gle floor (gcomp ρ₁ ρ₂) :=
  fun _ g₁ g₂ ρ₁ ρ₂ v s₁ s₂ => gle_trans _ _ _ v (soundCompose g₁ g₂ ρ₁ ρ₂ s₁ s₂)

theorem compose_needs_both :
    ¬ (∀ g₁ g₂ ρ₁ ρ₂ : Grade, gle g₁ ρ₁ → gle (gcomp g₁ g₂) (gcomp ρ₁ ρ₂)) :=
  fun h => Bool.noConfusion (show false = true from h eps eps eps liar rfl)

end TropeRatified

#print axioms TropeRatified.soundFromExact
#print axioms TropeRatified.sound_not_exact
#print axioms TropeRatified.subSound
#print axioms TropeRatified.sub_upward_unsound
#print axioms TropeRatified.verdictSound
#print axioms TropeRatified.verdict_needs_soundness
#print axioms TropeRatified.soundCompose
#print axioms TropeRatified.verdictSoundCompose
#print axioms TropeRatified.compose_needs_both
