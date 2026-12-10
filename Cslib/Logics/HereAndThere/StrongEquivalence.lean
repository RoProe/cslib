/-
Copyright (c) 2026 Robin Proeckl, Kai Sauerwald. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Proeckl, Kai Sauerwald
-/

module

public import Cslib.Logics.HereAndThere.Equilibrium

/-! # Strong Equivalence

Two theories are strongly equivalent if adding the same theory to both always gives the same
equilibrium models. Strong equivalence coincides with equivalence in Here-and-There logic.

## Main definitions

- `HT.StronglyEquivalent`: same equilibrium models under every extension.

## Main results

- `HT.Equivalent.stronglyEquivalent`: equivalent theories are strongly equivalent.

## References

* [V. Lifschitz, D. Pearce, A. Valverde, *Strongly Equivalent Logic Programs*][Lifschitz2001]
-/

@[expose] public section

universe u

namespace Cslib.Logic.HT

open scoped InferenceSystem

variable {Atom : Type u}

/-- Two theories are strongly equivalent if they have the same equilibrium models under every
extension. -/
def StronglyEquivalent (Γ Δ : Theory Atom) : Prop :=
  ∀ (Θ : Theory Atom) (T : Set Atom),
    IsEquilibriumModel T (Γ ∪ Θ) ↔ IsEquilibriumModel T (Δ ∪ Θ)

/-- Equivalent theories are strongly equivalent. -/
theorem Equivalent.stronglyEquivalent {Γ Δ : Theory Atom} (h : Equivalent Γ Δ) :
    StronglyEquivalent Γ Δ := by
  intro Θ _
  exact (h.union_right Θ).isEquilibriumModel_iff 

end Cslib.Logic.HT
