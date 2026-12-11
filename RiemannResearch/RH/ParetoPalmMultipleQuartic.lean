import RiemannResearch.RH.ParetoComplexClassRowBound
import RiemannResearch.RH.ParetoPalmQuarticWindow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RealDeriv

/-! # A multiple critical zero forces a fixed-window deficit

Complexifying the unfolded height gives a disk of uniform radius. On that
disk each normalized legal pairing is bounded and has a double zero at the
origin. Schwarz's lemma gives a quadratic bound on the pairing and hence
a quartic bound on the legal diagonal.
-/

noncomputable section
open Filter Set Metric
open scoped Topology Asymptotics
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)

private def diskPoint (N : ℕ) (c : ℝ) (z : ℂ) : ℂ :=
  criticalPoint c + ((2 * Real.pi / Real.log ((N : ℝ) + 1) : ℝ) : ℂ) * (z * Complex.I)

private theorem diskPoint_real (N : ℕ) (c x : ℝ) :
    diskPoint N c x = criticalPoint (c + 2 * Real.pi * x / Real.log ((N : ℝ) + 1)) := by
  simp only [diskPoint, MellinFrequency.criticalPoint, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, div_eq_mul_inv]
  ring

private theorem diskPoint_strip {N : ℕ} (c : ℝ) {z : ℂ}
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) (hz : z ∈ ball 0 (1/32 : ℝ)) :
    1/4 < (diskPoint N c z).re ∧
      (1/2 - (diskPoint N c z).re)*Real.log ((N : ℝ) + 1) ≤ 1 := by
  let L := Real.log ((N : ℝ) + 1)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hzim : z.im < 1/32 := (le_abs_self _).trans_lt
    ((Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))
  have hi : 2*Real.pi*z.im < 1/4 := by
    have := mul_lt_mul_of_pos_left hzim (show 0 < 2*Real.pi by positivity)
    linarith [Real.pi_lt_four]
  have hr : (diskPoint N c z).re = 1/2 - (2*Real.pi*z.im)/L := by
    simp only [diskPoint, Complex.add_re, MellinFrequency.criticalPoint_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_sub, div_eq_mul_inv, L]
    ring
  rw [hr]
  have hidiv : (2*Real.pi*z.im)/L < 1/4 :=
    (div_lt_iff₀ hL0).mpr (by change 1 ≤ L at hL; linarith)
  constructor
  · linarith
  · change (1/2 - (1/2 - 2*Real.pi*z.im/L))*L ≤ 1
    calc
      _ = 2*Real.pi*z.im := by field_simp [hL0.ne'] <;> ring
      _ ≤ 1 := by linarith

private def diskPair (N : ℕ) (c : ℝ) (v : ClassFiber N) (z : ℂ) : ℂ :=
  ((Real.sqrt (Real.log ((N : ℝ) + 1)) : ℂ)⁻¹) *
    inner ℂ (complexClassRow N (diskPoint N c z)) v

private theorem diskPair_real (N : ℕ) (c : ℝ) (v : ClassFiber N) (x : ℝ) :
    diskPair N c v x = inner ℂ (chartClassVector N c x) v := by
  simp only [diskPair, diskPoint_real, chartClassVector, inner_smul_left, map_inv₀,
    Complex.conj_ofReal]
  rfl

private theorem diskPair_differentiable {N : ℕ} (c : ℝ) (v : ClassFiber N)
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) :
    DifferentiableOn ℂ (diskPair N c v) (ball 0 (1/32 : ℝ)) := by
  have he (s : ℂ) : inner ℂ (complexClassRow N s) v = ∑ r, v r * complexFeature N r s := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    apply Finset.sum_congr rfl
    intro r _
    change v r * star (star (complexFeature N r s)) = _
    rw [star_star]
  intro z hz
  have hs := (diskPoint_strip c hL hz).1
  have hchart : DifferentiableAt ℂ (diskPoint N c) z := by unfold diskPoint; fun_prop
  have hf (r : Fin N) : DifferentiableAt ℂ
      (fun w => v r * complexFeature N r (diskPoint N c w)) z :=
    ((complexFeature_differentiableAt N r hs).comp z hchart).const_mul _
  have hsum : DifferentiableAt ℂ (fun w => ∑ r, v r * complexFeature N r (diskPoint N c w)) z := by
    exact DifferentiableAt.fun_sum (u := Finset.univ) (fun i _ => hf i)
  have hpair : diskPair N c v = fun w =>
      ((Real.sqrt (Real.log ((N : ℝ) + 1)) : ℂ)⁻¹) *
        ∑ r, v r * complexFeature N r (diskPoint N c w) := by
    funext w
    rw [diskPair, he]
  rw [hpair]
  exact (hsum.const_mul _).differentiableWithinAt

private theorem diskPair_hasDerivAt_zero {N : ℕ} {c : ℝ} {v : ClassFiber N}
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) (hv : v ∈ complexLegalClassSpace N)
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c)) :
    HasDerivAt (diskPair N c v) 0 (0 : ℂ) := by
  have hinner := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (complexLegalClassSpace_le_derivative_orthogonal hm hv)
  have hr : HasDerivAt (fun t : ℝ => diskPair N c v (t : ℂ)) 0 0 := by
    simp_rw [diskPair_real]
    simpa [hinner] using ((chartClassVector_differentiable N c 0).hasDerivAt.inner ℂ
      (hasDerivAt_const (0 : ℝ) v))
  have hd : DifferentiableAt ℂ (diskPair N c v) (0 : ℂ) :=
    (diskPair_differentiable c v hL).differentiableAt (ball_mem_nhds _ (by norm_num))
  have hc : HasDerivAt (diskPair N c v) (deriv (diskPair N c v) 0) ((0 : ℝ) : ℂ) :=
    hd.hasDerivAt
  have heq : deriv (diskPair N c v) 0 = 0 := hc.comp_ofReal.unique hr
  simpa only [heq] using hd.hasDerivAt

/-- A bound on the actual legal projection diagonal, uniform over all
periods with logarithm at least one and all critical zeros of order ≥2. -/
theorem multiple_legal_diagonal_quartic :
    ∃ C > (0:ℝ), ∀ {N : ℕ} {c : ℝ}, 1 ≤ Real.log ((N : ℝ) + 1) →
      2 ≤ analyticOrderAt riemannZeta (criticalPoint c) → ∀ x : ℝ, |x| < 1/32 →
      legalQuotientDiagonal N c x ≤ C*x^4 := by
  obtain ⟨M,hM,hb⟩ := complexClassRow_bound
  refine ⟨(M * 32^2)^2, by positivity, ?_⟩
  intro N c hL hm x hx
  let W := complexLegalClassSpace N
  let y := W.starProjection (chartClassVector N c x)
  have hmz : riemannZeta (criticalPoint c) = 0 := by
    by_contra hn
    have hh := analyticOrderAt_eq_zero.mpr (Or.inr hn)
    rw [hh] at hm
    norm_num at hm
  have hy : y ∈ W := W.starProjection_apply_mem _
  have hzero : diskPair N c y 0 = 0 := by
    rw [← Complex.ofReal_zero, diskPair_real]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (complexLegalClassSpace_le_palm hmz hy)
  have maps : MapsTo (diskPair N c y) (ball 0 (1/32 : ℝ))
      (closedBall (diskPair N c y 0) (M * ‖y‖)) := by
    intro z hz
    have hs := diskPoint_strip c hL hz
    have hn := hb hL hs.1 hs.2
    rw [hzero, mem_closedBall_zero_iff]
    rw [diskPair, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt (Real.log ((N : ℝ) + 1)))⁻¹ *
          (‖complexClassRow N (diskPoint N c z)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _) (by positivity)
      _ = (‖complexClassRow N (diskPoint N c z)‖ /
          Real.sqrt (Real.log ((N : ℝ) + 1))) * ‖y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hder := diskPair_hasDerivAt_zero hL hy hm
  have ho : (fun z => diskPair N c y z - diskPair N c y 0) =o[𝓝 (0 : ℂ)] (fun z => ‖z - 0‖^1) := by
    simpa only [smul_zero, sub_zero, pow_one] using hder.isLittleO.norm_right
  have hxb : (x : ℂ) ∈ ball 0 (1/32 : ℝ) := mem_ball_zero_iff.mpr
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx)
  have H := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (diskPair_differentiable c y hL) maps ho hxb
  simp only [hzero, dist_zero_right, diskPair_real, Complex.norm_real, Real.norm_eq_abs] at H
  have hpr : W.starProjection y = y := Submodule.starProjection_eq_self_iff.mpr hy
  have hid : inner ℂ (chartClassVector N c x) y = inner ℂ y y := by
    have he := W.inner_starProjection_left_eq_right (chartClassVector N c x) y
    rw [hpr] at he
    exact he.symm
  rw [hid, inner_self_eq_norm_sq_to_K] at H
  have HH : ‖y‖^2 ≤ (M * ‖y‖) * (|x| / (1/32 : ℝ))^2 := by simpa using H
  have hyy : ‖y‖ ≤ (M*32^2) * x^2 := by
    by_cases h : ‖y‖ = 0
    · rw [h]; positivity
    have hpos := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h)
    have hmul : ‖y‖ * ‖y‖ ≤ ‖y‖ * ((M*32^2)*x^2) := calc
      ‖y‖ * ‖y‖ = ‖y‖^2 := (sq _).symm
      _ ≤ _ := HH
      _ = _ := by rw [div_pow, sq_abs]; ring
    by_contra! hn
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left hn hpos)
  have hdiag : legalQuotientDiagonal N c x = ‖y‖^2 := by
    rw [← legalClassKernel_diag_eq_legalQuotientDiagonal]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  rw [hdiag]
  calc
    _ ≤ ((M*32^2)*x^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hyy 2
    _ = _ := by ring

end RiemannResearch.RH.Pareto.ResidueMellin

namespace RiemannResearch.RH.Pareto.SparseComposite
open MeasureTheory QFullDivisorProjection ResidueMellin
open MellinFrequency (criticalPoint)

/-- On the actual running-LCM tower a critical zero of order at least two
forces a positive eventual deficit on one particular fixed bounded interval. -/
theorem lcmPalmDeficit_floor_of_multiple {c : ℝ}
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c)) :
    ∃ a : ℝ, 0 < a ∧ 2*a ≤ 1/64 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ j in atTop, ε ≤ lcmPalmDeficit j c (Icc a (2*a)) := by
  obtain ⟨C,hC,hq⟩ := multiple_legal_diagonal_quartic
  apply lcmPalmDeficit_floor_of_quartic hC.le (by norm_num : 0 < (1/64 : ℝ))
  have hl : Tendsto (fun j => Real.log ((compositeIndex j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (fun j => show (compositeIndex j : ℝ) ≤
        (compositeIndex j : ℝ) + 1 by linarith)
        (tendsto_natCast_atTop_atTop.comp compositeIndex_tendsto))
  filter_upwards [hl.eventually (eventually_ge_atTop (1:ℝ))] with j hj
  intro x hx
  exact hq hj hm x (hx.trans_lt (by norm_num))

/-- A single prescribed window detects a multiple zero at any critical anchor. -/
theorem lcmPalmDeficit_smallWindow_floor {c : ℝ}
    (hz : riemannZeta (criticalPoint c) = 0)
    (hm : 2 ≤ analyticOrderAt riemannZeta (criticalPoint c)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ε ≤ lcmPalmDeficit j c (Icc 0 (1 / 64)) := by
  obtain ⟨a, ha, hb, ε, hε, hf⟩ := lcmPalmDeficit_floor_of_multiple hm
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hf] with j hj
  apply hj.trans
  have hi : Icc a (2 * a) ⊆ Icc (0 : ℝ) (1 / 64) := Icc_subset_Icc ha.le hb
  exact setIntegral_mono_set
    (((continuous_unfoldedPalm_diag _ _).sub
      (continuous_legalQuotientDiagonal _ _)).continuousOn.integrableOn_Icc)
    (Eventually.of_forall fun x => sub_nonneg.mpr (legal_le_palm_diagonal hz (compositeIndex j) x))
    (Eventually.of_forall fun x => @hi x)

/-- Vanishing on [0,1/64] already forces simplicity at this anchor. -/
theorem critical_simple_of_smallWindow {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0)
    (h : Tendsto (fun j => lcmPalmDeficit j c (Icc 0 (1 / 64))) atTop (𝓝 0)) :
    analyticOrderAt riemannZeta (criticalPoint c) = 1 := by
  apply le_antisymm
  · apply ENat.lt_two_iff.mp
    apply lt_of_not_ge
    intro hm
    obtain ⟨ε, hε, hf⟩ := lcmPalmDeficit_smallWindow_floor hz hm
    exact (not_le_of_gt hε) (ge_of_tendsto h hf)
  · apply Order.one_le_iff_ne_zero.mpr
    intro hzero
    have ha := Zeta23.riemannZeta_analyticOnNhd_compl_one (criticalPoint c)
      (MellinFrequency.criticalPoint_ne_one c)
    exact (analyticOrderAt_eq_zero.mp hzero).elim (fun hn => hn ha) (fun hn => hn hz)

/-- Vanishing of all the actual bounded-window deficits at this critical
zero forces it to be simple. The converse is a separate lower estimate. -/
theorem critical_simple_of_lcmPalmDeficit_tendsto {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0)
    (h : ∀ (W : Set ℝ) (R : ℝ), MeasurableSet W → W ⊆ Icc (-R) R →
      Tendsto (fun j => lcmPalmDeficit j c W) atTop (𝓝 0)) :
    analyticOrderAt riemannZeta (criticalPoint c) = 1 := by
  exact critical_simple_of_smallWindow hz
    (h _ (1 / 64) measurableSet_Icc (Icc_subset_Icc (by norm_num) le_rfl))

end RiemannResearch.RH.Pareto.SparseComposite
