/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.PrimeDeterminantGapModes
import RiemannResearch.Analysis.HarmonicFejerBackground
import RiemannResearch.Analysis.FejerFrequencyGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Projection and the normalized Pareto row reconstruction

Source: the proposed projection of off-line pairs onto the critical line.
Occurrence labels are preserved. Normalizing the complex rows removes
their radial factors exactly, even before passing to a limit.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open ActualZeroOrdinate ParetoGap ActualOrdinatePath FejerFrequencyGrid
open RiemannResearch.RH.Pareto.ReflectedTransport
open scoped ComplexConjugate

def verticalProjection (z : ℂ) : ℂ := ⟨1/2,z.im⟩

/-- Keep the labels even when their projections agree. -/
def projectedLabel (T : ℝ) (i : Copies T) : ℂ := verticalProjection i.1.1

theorem projectedLabel_injective_iff (T : ℝ) :
    Function.Injective (projectedLabel T) ↔
      ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  rw [← copyOrdinate_injective_iff]
  constructor
  · intro h i j hij
    apply h
    exact Complex.ext rfl hij
  · intro h i j hij
    have he := congrArg Complex.im hij
    exact h he

theorem decode_tie {E : Set ℕ} (h₂ : 1 ∈ E) (h₃ : 2 ∈ E) {z w : ℂ}
    (hz : Strip z) (hw : Strip w) {L : ℝ} (hL : 0 < L) :
    decoded L E z w = 0 ↔ verticalProjection w = verticalProjection z := by
  rw [decoded_zero_iff h₂ h₃ hz hw hL,sub_eq_zero]
  exact ⟨fun h => Complex.ext rfl h,fun h => by
    have he := congrArg Complex.im h
    exact he⟩

def ratio (z w : ℂ) (n : ℕ) : ℂ :=
  row w n * conj (row z n) / ((‖row w n‖ : ℂ) * ‖row z n‖)

theorem ratio_project (z w : ℂ) (n : ℕ) :
    ratio (verticalProjection z) (verticalProjection w) n = ratio z w n := by
  unfold ratio
  rw [normalized_product,normalized_product]
  rfl

/-- A finite Laurent polynomial in a single normalized row product. -/
def rowKernel (M : ℕ) (z w : ℂ) (k : ℤ) (n : ℕ) : ℝ :=
  (∑ i : Fin M, ∑ l : Fin M, (ratio z w n ^ ((i.val:ℤ) - l.val) *
    ZeroOrdinate.phase ((i.val:ℝ)-l.val) (-(2*Real.pi*k/(M:ℝ)))).re) / (M:ℝ)^2

theorem rowKernel_eq (M : ℕ) (z w : ℂ) (k : ℤ) (n : ℕ) :
    rowKernel M z w k n = gridKernel M
      (Real.pi * (ell n / (2*Real.pi)) * (w.im-z.im) - Real.pi*k/M) := by
  rw [rowKernel,gridKernel_eq_cosAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [ratio,normalized_product]
  have hh : Real.pi * (ell n / (2*Real.pi)) = ell n / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hh]
  have he : ZeroOrdinate.phase (ell n) (w.im - z.im) ^ ((i.val:ℤ) - l.val) *
      ZeroOrdinate.phase ((i.val:ℝ)-l.val) (-(2*Real.pi*k/(M:ℝ))) =
      ZeroOrdinate.phase 1 (((i.val:ℝ)-l.val) *
        (2 * (ell n / 2 * (w.im-z.im) - Real.pi*k/M))) := by
    unfold ZeroOrdinate.phase
    rw [← Complex.exp_int_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,ZeroOrdinate.phase,one_mul,Complex.exp_ofReal_mul_I_re]

def projectedProbe (n : ℕ) (b T : ℝ) (k : ℤ) (j : ℕ) (r : ℤ) :=
  rowKernel (bins (ell n / (2*Real.pi)) b T) (verticalProjection (point T j r))
    (verticalProjection (point T j (r+1))) k n

theorem projectedProbe_eq (n : ℕ) (b : ℝ) :
    projectedProbe n b = probe (ell n / (2*Real.pi)) b := by
  funext T k j r
  rw [projectedProbe,rowKernel_eq,probe]
  simp only [verticalProjection,edge_eq]

theorem site_scale_pos {n : ℕ} (hn : 0 < n) : 0 < ell n / (2*Real.pi) := by
  have h : 0 < ell n := Real.log_pos (lt_add_of_pos_left _ (Nat.cast_pos.mpr hn))
  exact div_pos h (by positivity)

/-- The projected row ratios and two-point prime determinants agree in
each joint test in the limit. No distributional assumption on the zeros. -/
theorem projected_determinant {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {d : ℕ} (r k : Fin d → ℤ) :
    Tendsto (fun T => averages r k (projectedProbe n b) T -
      averages r k (primeProbe b) T) atTop (𝓝 0) := by
  rw [projectedProbe_eq]
  have h := (probe_limit (site_scale_pos hn) hb r k).sub (prime_limit b r k)
  simp only [sub_sub_sub_cancel_right,sub_self] at h
  exact h

/--
info: 'RiemannResearch.Analysis.HarmonicGap.projectedLabel_injective_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projectedLabel_injective_iff

/--
info: 'RiemannResearch.Analysis.HarmonicGap.decode_tie'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decode_tie

/--
info: 'RiemannResearch.Analysis.HarmonicGap.ratio_project'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratio_project

/--
info: 'RiemannResearch.Analysis.HarmonicGap.rowKernel_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rowKernel_eq

/--
info: 'RiemannResearch.Analysis.HarmonicGap.projectedProbe_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projectedProbe_eq

/--
info: 'RiemannResearch.Analysis.HarmonicGap.projected_determinant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projected_determinant

end RiemannResearch.Analysis.HarmonicGap
