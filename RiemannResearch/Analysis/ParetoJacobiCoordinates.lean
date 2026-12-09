import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Pareto Jacobi expression on physical coordinates

Coordinate `n` represents physical site `n+1`. We give the formal linear
expression on all complex sequences and compute its action on the first
residue atom and on the constant sequence. The first site uses the zero
boundary value at physical site zero. The expression and first-order
arithmetic identity are from §§5–6 of
`RiemannResearch/RH/MellinJacobiOperator20260928.md`.

The statements in this file concern coordinates. For the closed Hilbert-space
operator, one must additionally check that the sequence and its formal image
are in the weighted Hilbert space.
-/

noncomputable section

namespace RiemannResearch.Analysis.ParetoJacobi

open Complex

private def action (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => -(I / 2) * f 1
  | n + 1 => I / 2 * (((n : ℂ) + 3) * f n - ((n : ℂ) + 2) * f (n + 2))

/-- The Jacobi difference expression in the original physical-site basis. -/
def B : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun := action
  map_add' f g := by
    funext n
    cases n <;> simp only [action, Pi.add_apply] <;> ring
  map_smul' c f := by
    funext n
    cases n <;> simp only [action, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

theorem B_apply_zero (f : ℕ → ℂ) : B f 0 = -(I / 2) * f 1 := rfl

theorem B_apply_succ (f : ℕ → ℂ) (n : ℕ) :
    B f (n + 1) = I / 2 * (((n : ℂ) + 3) * f n - ((n : ℂ) + 2) * f (n + 2)) := rfl

/-- The raw first-site indicator, before multiplication by its norm correction. -/
def firstSite : ℕ → ℂ
  | 0 => 1
  | _ + 1 => 0

/-- The physical atom `(m % 2) / 2` with physical site `m = n+1`. -/
def g2 (n : ℕ) : ℂ := if Even n then 1 / 2 else 0

/-- Restore the physical index and its literal normalized residue. -/
theorem g2_eq_physical_residue (n : ℕ) : g2 n = (((n + 1) % 2 : ℕ) : ℂ) / 2 := by
  by_cases h : Even n
  · have he := Nat.even_iff.mp h
    have hr : (n + 1) % 2 = 1 := by omega
    simp [g2, h, hr]
  · have he := Nat.not_even_iff.mp h
    have hr : (n + 1) % 2 = 0 := by omega
    simp [g2, h, hr]

theorem g2_add_two (n : ℕ) : g2 (n + 2) = g2 n := by
  have h : Even (n + 2) ↔ Even n := by
    simp only [Nat.even_iff]
    omega
  simp only [g2, h]

theorem g2_add_one (n : ℕ) : g2 (n + 1) = 1 / 2 - g2 n := by
  by_cases h : Even n <;> simp [g2, Nat.even_add_one, h]

theorem B_succ_of_step_eq (f : ℕ → ℂ) (n : ℕ) (h : f (n + 2) = f n) :
    B f (n + 1) = I / 2 * f n := by
  rw [B_apply_succ, h]
  ring

theorem B_one : B (1 : ℕ → ℂ) = (I / 2) • (1 : ℕ → ℂ) - I • firstSite := by
  funext n
  cases n with
  | zero =>
    change -(I / 2) * 1 = I / 2 * 1 - I * 1
    ring
  | succ n =>
    change I / 2 * (((n : ℂ) + 3) * 1 - ((n : ℂ) + 2) * 1) = I / 2 * 1 - I * 0
    ring

theorem B_g2 : B g2 = (I / 4) • (1 : ℕ → ℂ) - (I / 2) • g2 := by
  funext n
  cases n with
  | zero =>
    change -(I / 2) * g2 1 = I / 4 * 1 - I / 2 * g2 0
    norm_num [g2, Nat.even_iff]
    ring
  | succ n =>
    change B g2 (n + 1) = I / 4 * 1 - I / 2 * g2 (n + 1)
    rw [B_succ_of_step_eq g2 n (g2_add_two n), g2_add_one]
    ring

/-- The second Jacobi iterate recovers the first site, including its boundary coefficient. -/
theorem g2_add_four_smul_B_sq : g2 + (4 : ℂ) • B (B g2) = firstSite := by
  simp only [B_g2, map_sub, map_smul, B_one]
  funext n
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]

/-- A two-periodic tail permits arbitrary initial data. -/
def EventuallyTwoPeriodic (f : ℕ → ℂ) : Prop :=
  ∃ N, ∀ n ≥ N, f (n + 2) = f n

/-- The coordinate expression preserves two-periodicity outside a finite set. -/
theorem EventuallyTwoPeriodic.apply_B {f : ℕ → ℂ} (hf : EventuallyTwoPeriodic f) :
    EventuallyTwoPeriodic (B f) := by
  obtain ⟨N, h⟩ := hf
  refine ⟨N + 1, ?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    have hn : n ≥ N := by omega
    change B f ((n + 2) + 1) = B f (n + 1)
    rw [B_succ_of_step_eq f (n + 2) (h (n + 2) (by omega)),
      B_succ_of_step_eq f n (h n hn), h n hn]

end RiemannResearch.Analysis.ParetoJacobi
