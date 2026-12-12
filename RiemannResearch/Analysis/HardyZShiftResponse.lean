import RiemannResearch.Analysis.HardyZSignStopLoss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Shift average of the linearized Hardy detector

For a simple critical zero with absolute weighted slope d, cell fraction u
and gain c/h, the linear model has score min(1,c*d*min(u,1-u)).
The local response and the finite saturation bound below are exact.
The analytic comparison with the nonlinear Hardy function is separate.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate

def kernel (x : ℝ) := if x ≤ 2 then x / 4 else 1 - 1 / x

theorem score_linear {x u : ℝ} (hx : 0 ≤ x) (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    score (-(x*u)) (x*(1-u)) = min 1 (x*u) := by
  have ha := mul_nonneg hx hu.1
  have hb := mul_nonneg hx (show 0 ≤ 1-u by linarith [hu.2])
  have hc : 0 ≤ -(x*u) + x*(1-u) := by nlinarith [hu.2]
  rw [score_eq, overlap, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
  congr 1
  ring

private theorem integral_linear (x b : ℝ) :
    (∫ u in (0 : ℝ)..b, x*u) = x * (b^2 / 2) := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Symmetric shift average. The second half is the reflection of the first. -/
theorem kernel_integral {x : ℝ} (hx : 0 ≤ x) :
    2 * (∫ u in (0 : ℝ)..1 / 2, score (-(x*u)) (x*(1-u))) = kernel x := by
  have hs : (∫ u in (0 : ℝ)..1 / 2, score (-(x*u)) (x*(1-u))) =
      ∫ u in (0 : ℝ)..1 / 2, min 1 (x*u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hu
    exact score_linear hx hu
  rw [hs, kernel]
  split_ifs with h
  · have hm : (∫ u in (0 : ℝ)..1 / 2, min 1 (x*u)) = ∫ u in (0 : ℝ)..1 / 2, x*u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hu
      exact min_eq_right (by nlinarith [hu.2])
    rw [hm, integral_linear]
    ring
  · have hp : 0 < x := by linarith
    have hd : 1/x ≤ 1/2 := by rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)]; linarith
    have hc : Continuous (fun u : ℝ => min 1 (x*u)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1/x)) (hc.intervalIntegrable (1/x) (1/2))]
    have hm : (∫ u in (0 : ℝ)..1/x, min 1 (x*u)) = ∫ u in (0 : ℝ)..1/x, x*u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by positivity : (0:ℝ) ≤ 1/x)] at hu
      exact min_eq_right (by rw [mul_comm]; exact (le_div_iff₀ hp).mp hu.2)
    have ht : (∫ u in (1/x)..1/2, min 1 (x*u)) = ∫ _u in (1/x)..1/2, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hd] at hu
      exact min_eq_left (by rw [mul_comm]; exact (div_le_iff₀ hp).mp hu.1)
    rw [hm,ht,integral_linear,intervalIntegral.integral_const,smul_eq_mul]
    field_simp
    ring

theorem kernel_lt_one (x : ℝ) : kernel x < 1 := by
  unfold kernel
  split_ifs with h
  · linarith
  · have : 0 < x := by linarith
    exact sub_lt_self _ (by positivity)

theorem kernel_linear (x : ℝ) : kernel x ≤ x / 4 := by
  unfold kernel
  split_ifs with h
  · exact le_rfl
  · have : 0 < x := by linarith
    field_simp
    nlinarith [sq_nonneg (x-2)]

theorem kernel_tangent {b : ℝ} (hb : 2 ≤ b) (x : ℝ) :
    kernel x ≤ (1 - 2/b) + x/b^2 := by
  have hp : 0 < b := by linarith
  unfold kernel
  split_ifs with h
  · have h₁ := mul_nonneg (show 0 ≤ 2-x by linarith) (show 0 ≤ b^2 - 4 by nlinarith)
    field_simp
    nlinarith only [h₁, sq_nonneg (b-2)]
  · have : 0 < x := by linarith
    field_simp
    nlinarith only [sq_nonneg (b-x)]

/-- Sharp fixed-budget obstruction. The denominator includes all zeros,
even if only a subset of them contributes to the sum. -/
theorem kernel_sum_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ) {N b : ℝ}
    (hn : (s.card : ℝ) ≤ N) (h : (∑ i ∈ s, x i) ≤ b * N) :
    (∑ i ∈ s, kernel (x i)) ≤ N * kernel b := by
  conv_rhs => rw [kernel]
  split_ifs with hb
  · calc
      _ ≤ ∑ i ∈ s, x i / 4 := Finset.sum_le_sum fun i _ => kernel_linear _
      _ = (∑ i ∈ s, x i) / 4 := by rw [Finset.sum_div]
      _ ≤ _ := by linarith
  · have hp : 0 < b := by linarith
    have hf : 0 ≤ 1 - 2/b := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
    calc
      _ ≤ ∑ i ∈ s, ((1 - 2/b) + x i/b^2) :=
        Finset.sum_le_sum fun i _ => kernel_tangent (by linarith) _
      _ = (s.card : ℝ) * (1 - 2/b) + (∑ i ∈ s, x i)/b^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
      _ ≤ N * (1 - 2/b) + b * N/b^2 :=
        add_le_add (mul_le_mul_of_nonneg_right hn hf)
          (div_le_div_of_nonneg_right h (sq_nonneg _))
      _ = _ := by field_simp; ring

/-- Even the optimal distribution of a fixed finite first-moment budget
among simple critical zeros leaves a strictly positive relative deficit. -/
theorem simple_kernel_gap {T b : ℝ} (x : Copies T → ℝ)
    (hn : 0 < Ncount 0 T) (h : (∑ i ∈ simpleCriticalCopies T, x i) ≤ b * (Ncount 0 T : ℝ)) :
    (∑ i ∈ simpleCriticalCopies T, kernel (x i)) / (Ncount 0 T : ℝ) ≤ kernel b ∧
      kernel b < 1 := by
  have hc : ((simpleCriticalCopies T).card : ℝ) ≤ Ncount 0 T := by
    exact_mod_cast (simpleCriticalCount_le_criticalLineCount T).trans
      (criticalLineCount_le_count T)
  refine ⟨(div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (Ncount 0 T : ℝ))).mpr ?_, kernel_lt_one _⟩
  rw [mul_comm]
  exact kernel_sum_bound _ _ hc h

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.kernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_integral

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.kernel_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_sum_bound

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.simple_kernel_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_kernel_gap

end RiemannResearch.Analysis.CriticalSignDetector
