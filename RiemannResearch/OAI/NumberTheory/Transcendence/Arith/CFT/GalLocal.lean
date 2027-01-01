/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.Local.Pointed
public import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.CFT.Char

set_option autoImplicit false

-- Use the same transparency for rational casts as Mathlib 4.34.
attribute [local implicit_reducible] Rat.castHom

/-!
# Finite places and Galois characters
Shared definitions with Gross. Frobenius existence and independence results elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Char

open Classical
open scoped Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)

/-- Unramified at v. -/
def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker

/-- Split (locally trivial) at v. -/
def Split : Prop :=
  decompGroup v ≤ χ.ker

/-- Value on arithmetic Frobenius if unramified, else zero. -/
def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0

@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]

variable {χ v}

theorem Split.isUnramified (h : χ.Split v) : χ.IsUnramified v :=
  (inertiaAt_le_decompAt K _).trans h

theorem Split.atPrime_eq_one (h : χ.Split v) : χ.atPrime v = 1 := by
  rw [atPrime, if_pos h.isUnramified]
  exact h (arithFrobAt_mem_decompAt K _)

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
