import RiemannResearch.Analysis.FMZDyadicLatticeExample
import RiemannResearch.Analysis.FMZLogarithmicTail
import Mathlib.Topology.Order.IntermediateValue

/-! # Heights realizing the exact old FMZ crossover
Section 4 of the FMZ Sobolev endpoint note. The inverse is used only at
large radii, where continuity gives a preimage above the requested radius. -/

noncomputable section
open Filter Set RiemannResearch.Fourier
open scoped Topology
namespace RiemannResearch.Analysis.FMZLogarithmicTail

def splitCutoff (L : ℝ) : ℝ := L / (16 * Real.log L)

private theorem eventually_inverse_exists :
    ∀ᶠ J : ℝ in atTop, ∃ L : ℝ, J ≤ L ∧ splitCutoff L = J := by
  have hsmall : Tendsto (fun J : ℝ => Real.log J / J) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall.eventually_lt_const (by norm_num : (0:ℝ) < 1/32)] with J hj hlog hbig
  have hpos := zero_lt_one.trans hj
  have hl := Real.log_pos hj
  have hJJ : J ≤ J^2 := by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hj.le)]
  have hlo : splitCutoff J ≤ J := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * Real.log J)).2
    nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]
  have hhi : J ≤ splitCutoff (J^2) := by
    have hx := (div_lt_iff₀ hpos).1 hbig
    unfold splitCutoff
    rw [Real.log_pow]
    push_cast
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hx.le hpos.le]
  have hcont : ContinuousOn splitCutoff (Icc J (J^2)) := by
    apply continuousOn_id.div (continuousOn_const.mul (Real.continuousOn_log.mono ?_)) ?_
    · intro x hx
      exact ne_of_gt (hpos.trans_le hx.1)
    · intro x hx
      exact mul_ne_zero (by norm_num) (Real.log_pos (hj.trans_le hx.1)).ne'
  obtain ⟨L, hmem, hval⟩ := intermediate_value_Icc hJJ hcont ⟨hlo, hhi⟩
  exact ⟨L, hmem.1, hval⟩

/-- An exact inverse at large radii, always at least its argument. -/
def splitLogHeight (J : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ L : ℝ, J ≤ L ∧ splitCutoff L = J then Classical.choose h else J

theorem tendsto_splitLogHeight : Tendsto splitLogHeight atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [eventually_ge_atTop x] with J hJ
  unfold splitLogHeight
  split_ifs with h
  · exact hJ.trans (Classical.choose_spec h).1
  · exact hJ

theorem eventually_splitCutoff_inverse :
    ∀ᶠ J : ℝ in atTop, splitCutoff (splitLogHeight J) = J := by
  filter_upwards [eventually_inverse_exists] with J h
  simp only [splitLogHeight, dif_pos h, (Classical.choose_spec h).2]

theorem split_log_ratio_tendsto :
    Tendsto (fun L : ℝ => Real.log L / Real.log (2 * splitCutoff L)) atTop (𝓝 1) := by
  have hll : Tendsto (fun L : ℝ => Real.log (Real.log L) / Real.log L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have h8 : Tendsto (fun L : ℝ => Real.log 8 / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hratio : Tendsto (fun L : ℝ => Real.log (2 * splitCutoff L) / Real.log L)
      atTop (𝓝 1) := by
    have h : Tendsto (fun L : ℝ => 1 - Real.log 8 / Real.log L -
        Real.log (Real.log L) / Real.log L) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub h8).sub hll
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have hp := zero_lt_one.trans hL
    have hl := Real.log_pos hL
    have he : 2 * splitCutoff L = L / (8 * Real.log L) := by
      dsimp [splitCutoff]; field_simp <;> ring
    rw [he, Real.log_div hp.ne' (by positivity), Real.log_mul (by norm_num) hl.ne']
    field_simp <;> ring
  simpa only [inv_one, inv_div] using hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

/-- Sample the actual dyadic lattice counterexample at log-heights that attain its
shell cutoff exactly. The high-mode term of the old majorant has this positive limit. -/
theorem dyadic_exact_split_limit {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ → ℝ, Tendsto L atTop atTop ∧
      (∀ᶠ j in atTop, splitCutoff (L j) = c * 2^(j+1)) ∧
      Tendsto (fun j => L j / 256 * modeTail FMZDyadicShells.dyadicTest
        (fun k => c * ‖k‖) (splitCutoff (L j))) atTop (𝓝 (c * Real.log 2 / 8)) := by
  let J (j : ℕ) := c * (2 : ℝ)^(j+1)
  have hJ : Tendsto J atTop atTop := by
    have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    simpa [J, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      hp.atTop_mul_const (mul_pos hc (by norm_num : (0:ℝ) < 2))
  let L (j : ℕ) := splitLogHeight (J j)
  have hL : Tendsto L atTop atTop := tendsto_splitLogHeight.comp hJ
  have he : ∀ᶠ j in atTop, splitCutoff (L j) = J j := hJ.eventually eventually_splitCutoff_inverse
  refine ⟨L, hL, he, ?_⟩
  let F := modeTail FMZDyadicShells.dyadicTest (fun k => c * ‖k‖)
  have hs : Tendsto (fun j => J j * Real.log (2 * J j) * F (J j))
      atTop (𝓝 (2 * c * Real.log 2)) := by
    simpa only [J, F, mul_assoc] using FMZDyadicShells.dyadicTest_logarithmic_limit hc
  have hr := split_log_ratio_tendsto.comp hL
  have hh := (hs.mul hr).div_const 16
  have hmain : (2 * c * Real.log 2) * 1 / 16 = c * Real.log 2 / 8 := by ring
  rw [hmain] at hh
  apply hh.congr'
  filter_upwards [he, hL.eventually_gt_atTop 1, hJ.eventually_ge_atTop 1] with j hj hjL hjJ
  dsimp only [Function.comp_apply]
  rw [hj]
  have hl := Real.log_pos hjL
  have h2J := Real.log_pos (show 1 < 2 * J j by linarith)
  have hmul : L j = J j * (16 * Real.log (L j)) :=
    (div_eq_iff (mul_ne_zero (by norm_num) hl.ne')).1 hj
  change J j * Real.log (2 * J j) * F (J j) * (Real.log (L j) / Real.log (2 * J j)) / 16 =
    L j / 256 * F (J j)
  calc
    _ = (J j * F (J j) * Real.log (L j) / 16) *
        (Real.log (2 * J j) / Real.log (2 * J j)) := by ring
    _ = (J j * (16 * Real.log (L j))) / 256 * F (J j) := by
      rw [div_self h2J.ne', mul_one]
      ring
    _ = _ := by rw [← hmul]

end RiemannResearch.Analysis.FMZLogarithmicTail
