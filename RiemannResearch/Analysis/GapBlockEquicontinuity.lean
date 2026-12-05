import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Equicontinuity of empirical consecutive-gap characteristic functions

The common-height unfolded transform is globally Lipschitz in its frequency
vector. The finite-height constant for the sum of coordinate differences
converges to one. Convergence on a dense set consequently determines
convergence at every frequency for a continuous candidate limit.
-/

noncomputable section
open Filter Zeta23 Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapBlockEquicontinuity
open ActualInfinitePrimeTorus ActualZeroOrdinate

def unfolded {d : ℕ} (T : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  validBlockTransform T (fun i => Real.log T / (2 * Real.pi) * ξ i)

def coefficient (d : ℕ) (T : ℝ) : ℝ :=
  (Real.log T / (2 * Real.pi)) * T / ((Ncount 0 T - d : ℕ) : ℝ)

private theorem validFraction_limit (d : ℕ) :
    Tendsto (fun T : ℝ => validFraction T d) atTop (𝓝 1) :=
  validFraction_tendsto (fun _ : ℝ => d)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)

theorem coefficient_tendsto_one (d : ℕ) :
    Tendsto (coefficient d) atTop (𝓝 1) := by
  have hv := validFraction_limit d
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).div
    (tendsto_count_div_mainTerm.mul hv) (by norm_num : (1 : ℝ) * 1 ≠ 0)
  simp only [one_mul, div_one] at hd
  apply hd.congr'
  filter_upwards [valid_eventually (fun _ => d) hv, eventually_count_pos,
    eventually_gt_atTop (1 : ℝ)] with T hJ hN hT
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj : ((Ncount 0 T - d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have ht : T ≠ 0 := (lt_trans zero_lt_one hT).ne'
  have hl : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  dsimp only [Pi.div_apply, Pi.mul_apply, validFraction, coefficient]
  field_simp [hn,hj,ht,hl,Real.pi_ne_zero] <;> ring

theorem unfolded_lipschitz_finite {d : ℕ} {T : ℝ} (hT : 1 ≤ T) (hd : d < Ncount 0 T)
    (ξ η : Fin d → ℝ) :
    ‖unfolded T ξ - unfolded T η‖ ≤ coefficient d T * ∑ i, |ξ i - η i| := by
  let L : ℝ := Real.log T / (2 * Real.pi)
  have hl : 0 ≤ L := div_nonneg (Real.log_nonneg hT) (by positivity)
  have ht : 0 ≤ T := zero_le_one.trans hT
  have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hj : 0 < ((Ncount 0 T - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  have hv : 0 < validFraction T d := div_pos hj hn
  change ‖validBlockTransform T (fun i => L * ξ i) - validBlockTransform T (fun i => L * η i)‖ ≤ _
  rw [validBlockTransform_eq hd, validBlockTransform_eq hd, ← sub_div, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
  apply (div_le_div_of_nonneg_right
    (gapBlockTransform_lipschitz ht (fun i => L * ξ i) (fun i => L * η i)) hv.le).trans_eq
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg hl]
  rw [← Finset.mul_sum]
  dsimp only [validFraction, coefficient, L]
  field_simp [hn.ne',hj.ne',Real.pi_ne_zero] <;> ring

/-- The eventual height is independent of both frequency vectors. -/
theorem eventually_unfolded_lipschitz (d : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ ξ η : Fin d → ℝ,
      dist (unfolded T ξ) (unfolded T η) ≤ (2 * (d : ℝ)) * dist ξ η := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), valid_eventually (fun _ => d) (validFraction_limit d),
    (coefficient_tendsto_one d).eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with T ht hj hc
  intro ξ η
  have hi : ∑ i : Fin d, |ξ i - η i| ≤ (d : ℝ) * dist ξ η := by
    calc
      _ ≤ ∑ _i : Fin d, dist ξ η := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.dist_eq] using dist_le_pi_dist ξ η i
      _ = _ := by simp
  rw [dist_eq_norm]
  calc
    _ ≤ coefficient d T * (∑ i, |ξ i-η i|) := unfolded_lipschitz_finite ht (by omega) ξ η
    _ ≤ 2 * (∑ i, |ξ i-η i|) :=
      mul_le_mul_of_nonneg_right hc.le (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    _ ≤ 2 * ((d : ℝ) * dist ξ η) := mul_le_mul_of_nonneg_left hi (by norm_num)
    _ = _ := by ring

/-- Checking the arithmetic values on a dense set suffices when the candidate
limit is continuous. Equicontinuity does not evaluate any of those values. -/
theorem tendsto_of_dense {d : ℕ} (D : Set (Fin d → ℝ)) (hD : Dense D)
    (φ : (Fin d → ℝ) → ℂ) (hφ : Continuous φ)
    (h : ∀ ξ ∈ D, Tendsto (fun T : ℝ => unfolded T ξ) atTop (𝓝 (φ ξ))) :
    ∀ ξ, Tendsto (fun T : ℝ => unfolded T ξ) atTop (𝓝 (φ ξ)) := by
  intro ξ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp (hφ.continuousAt (x := ξ))) (ε / 3) he
  let K : ℝ := 2 * (d : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK' : 0 < K+1 := by linarith
  have hR : 0 < min δ ((ε/3)/(K+1)) := lt_min hδ (div_pos he hK')
  obtain ⟨y, hyD, hxy⟩ := (Metric.mem_closure_iff.mp (hD ξ)) _ hR
  have hym : dist y ξ < δ := by
    rw [dist_comm]; exact hxy.trans_le (min_le_left _ _)
  have hxsmall : K * dist ξ y < ε / 3 := by
    have hz := (lt_div_iff₀ hK').mp (hxy.trans_le (min_le_right _ _))
    nlinarith [dist_nonneg (x := ξ) (y := y)]
  have hs : dist (φ y) (φ ξ) < ε/3 := hd hym
  filter_upwards [eventually_unfolded_lipschitz d, (Metric.tendsto_nhds.mp (h y hyD)) _ he]
    with T hLip hyt
  have hx : dist (unfolded T ξ) (unfolded T y) < ε/3 :=
    (hLip ξ y).trans_lt hxsmall
  have hdist := dist_triangle (unfolded T ξ) (unfolded T y) (φ ξ)
  have hdist' := dist_triangle (unfolded T y) (φ y) (φ ξ)
  linarith

end RiemannResearch.Analysis.GapBlockEquicontinuity
