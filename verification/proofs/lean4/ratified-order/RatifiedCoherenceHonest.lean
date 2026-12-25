/-
SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
SPDX-License-Identifier: MPL-2.0

Core Lean (no Mathlib) recheck leg of Agda TB.Coherence (definitions, unit,
refutation) and TB.CoherenceHonest.coherent-closed-▷. Same statements as the
Agda. Check after RatifiedOrder.lean (see RatifiedSoundness.lean).
-/
import RatifiedOrder

namespace TropeRatified

def bearerPresent : Fate → Bool
  | .dropped => false
  | _ => true

def coh : Bool → Bond → Bool
  | true, .intact => true
  | true, .misbound => true
  | false, .withheld => true
  | false, .severed => true
  | _, _ => false

def coherent (g : Grade) : Bool := coh (bearerPresent g.fBearer) g.gBond
def Coherent (g : Grade) : Prop := coherent g = true

theorem eps_coherent :
    Coherent ⟨.present, .present, .present, .present, .intact, .single⟩ := rfl

theorem coherent_closed : ∀ g h : Grade,
    g.fBearer ≠ .falsified → h.fBearer ≠ .falsified →
    g.gBond ≠ .misbound → h.gBond ≠ .misbound →
    Coherent g → Coherent h → Coherent (gcomp g h) := by
  intro ⟨q₁, b₁, c₁, r₁, bo₁, m₁⟩ ⟨q₂, b₂, c₂, r₂, bo₂, m₂⟩ hf₁ hf₂ hb₁ hb₂ cg ch
  cases b₁ <;> cases b₂ <;> cases bo₁ <;> cases bo₂ <;>
    first
      | rfl
      | exact Bool.noConfusion cg
      | exact Bool.noConfusion ch
      | exact absurd rfl hf₁
      | exact absurd rfl hf₂
      | exact absurd rfl hb₁
      | exact absurd rfl hb₂

theorem coherent_not_closed_misbound :
    ¬ (∀ g h : Grade, Coherent g → Coherent h → Coherent (gcomp g h)) :=
  fun k => Bool.noConfusion (show false = true from
    k ⟨.present, .present, .present, .present, .misbound, .single⟩
      ⟨.present, .dropped, .present, .present, .severed, .single⟩ rfl rfl)

end TropeRatified

#print axioms TropeRatified.eps_coherent
#print axioms TropeRatified.coherent_closed
#print axioms TropeRatified.coherent_not_closed_misbound
