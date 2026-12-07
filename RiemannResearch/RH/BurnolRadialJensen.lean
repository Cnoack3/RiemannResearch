import RiemannResearch.RH.BurnolCayleyJensen
import RiemannResearch.RH.BurnolZeroProductConvergence
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Burnol's finite-circle means and the full logarithmic zero sum

The finite-radius Jensen formula is transported through the Cayley map with
analytic multiplicities. The projection product is from J.-F. Burnol,
"A note on Nyman's equivalent formulation of the Riemann Hypothesis",
Theorems 1.2 and 1.3, https://arxiv.org/abs/math/9910055.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Burnol

/-- Logarithmic circle mean of the pole-removed Cayley zeta function. -/
def jensenMean (r : ℝ) : ℝ :=
  Real.circleAverage (fun z => Real.log ‖diskZeta z‖) 0 r

/-- The Cayley coordinates of distinct right zeros are distinct. -/
def rightZeroDiskEmbedding : RightZero ↪ ℂ where
  toFun ρ := diskCoordinate ρ
  inj' := by
    intro ρ σ h
    apply Subtype.ext
    simpa only [cayley_diskCoordinate (rightZero_ne_zero _)] using congrArg cayley h

theorem rightZero_disk_norm (ρ : RightZero) :
    0 < ‖diskCoordinate ρ‖ ∧ ‖diskCoordinate ρ‖ < 1 := by
  rw [norm_diskCoordinate]
  have hp := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
  have hsq := factorSq_lt_one ρ.property.2
  rw [← factor_sq] at hsq
  exact ⟨hp, by nlinarith⟩

/-- Every disk zero has a unique preimage among the distinct right zeros. -/
theorem exists_rightZero_of_diskZeta_zero {z : ℂ} (hz : ‖z‖ < 1) (h : diskZeta z = 0) :
    ∃ ρ : RightZero, diskCoordinate ρ = z := by
  have h0 : z ≠ 0 := by rintro rfl; simp at h
  have hs := (diskZeta_zero_iff hz h0).1 h
  have hhalf := cayley_re_gt_half hz
  have hlt : (cayley z).re < 1 := lt_of_not_ge fun he => riemannZeta_ne_zero_of_one_le_re he hs
  exact ⟨⟨cayley z, ⟨hs, by linarith, hlt⟩, hhalf⟩,
    diskCoordinate_cayley (ne_one_of_norm_lt_one hz)⟩

/-- Neither the simple coordinate change nor the nonvanishing prefactor
changes the order of a right zero. -/
theorem analyticOrderAt_diskCoordinate (ρ : RightZero) :
    analyticOrderAt diskZeta (diskCoordinate ρ) = analyticOrderAt riemannZeta (ρ : ℂ) := by
  let a := diskCoordinate (ρ : ℂ)
  have ha : ‖a‖ < 1 := (rightZero_disk_norm ρ).2
  have ha0 : a ≠ 0 := norm_pos_iff.mp (rightZero_disk_norm ρ).1
  have hden := sub_ne_zero.mpr (ne_one_of_norm_lt_one ha).symm
  have hca : cayley a = (ρ : ℂ) := cayley_diskCoordinate (rightZero_ne_zero ρ)
  have hg : AnalyticAt ℂ cayley a := (analyticAt_const.sub analyticAt_id).inv hden
  have hd : HasDerivAt cayley (- (-(1 : ℂ)) / (1 - a)^2) a := by
    have hc : HasDerivAt (fun z : ℂ => 1-z) (-1) a := (hasDerivAt_id a).const_sub 1
    convert hc.inv hden using 1 <;> rfl
  have hderiv : deriv cayley a ≠ 0 := by rw [hd.deriv]; simp [hden]
  have hzeta : AnalyticAt ℂ riemannZeta (cayley a) := by
    rw [hca]
    exact analyticAt_riemannZeta (rightZero_ne_one ρ)
  have he : diskZeta =ᶠ[𝓝 a] id * (riemannZeta ∘ cayley) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const ha,
      eventually_ne_nhds ha0] with z hz hz0
    exact diskZeta_eq hz hz0
  have hid : analyticOrderAt (𝕜 := ℂ) id a = 0 :=
    analyticAt_id.analyticOrderAt_eq_zero.mpr (show id a ≠ 0 from ha0)
  change analyticOrderAt diskZeta a = _
  rw [analyticOrderAt_congr he, analyticOrderAt_mul analyticAt_id (hzeta.comp hg),
    hid, zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hg hderiv, hca]

/-- The exact charge of a right zero in a circle of positive radius.
The positive part includes boundary zeros with weight zero. -/
def radialCharge (r : ℝ) (ρ : RightZero) : ℝ :=
  (Zeta23.zeroMult ρ : ℝ) * max 0 (Real.log (r / factor ρ))

private theorem divisor_diskCoordinate {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (ρ : RightZero)
    (ha : ‖diskCoordinate ρ‖ ≤ r) :
    MeromorphicOn.divisor diskZeta (Metric.closedBall 0 |r|) (diskCoordinate ρ) =
      (Zeta23.zeroMult ρ : ℤ) := by
  have han := analyticOnNhd_diskZeta_closedBall (by rwa [abs_of_pos hr] : |r| < 1)
  have hmem : diskCoordinate ρ ∈ Metric.closedBall 0 |r| := by
    simpa [Metric.mem_closedBall, abs_of_pos hr] using ha
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hmem, analyticOrderAt_diskCoordinate]
  unfold Zeta23.zeroMult
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Zeta23.analyticOrderAt_riemannZeta_ne_top (rightZero_ne_one ρ))
  simp [← hn]

/-- Jensen's finite-radius identity as a sum over the actual right zeros,
with the same indexing and analytic multiplicities as Burnol's product. -/
theorem jensenMean_eq_tsum_radialCharge {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    jensenMean r = ∑' ρ : RightZero, radialCharge r ρ := by
  classical
  let U : Set ℂ := Metric.closedBall 0 |r|
  let D := MeromorphicOn.divisor diskZeta U
  let f : ℂ → ℝ := fun z => (D z : ℝ) * Real.log (r / ‖z‖)
  have hrad : |r| < 1 := by rwa [abs_of_pos hr]
  have han := analyticOnNhd_diskZeta_closedBall hrad
  have hs : Function.support f ⊆ D.support := by
    intro z hz
    change D z ≠ 0
    intro hD
    exact hz (by simp [f, hD])
  have hfin : (Function.support f).Finite :=
    (D.finiteSupport (isCompact_closedBall 0 |r|)).subset hs
  have hcov : Function.support f ⊆ Set.range rightZeroDiskEmbedding := by
    intro z hz
    have hD := hs hz
    have hm := D.supportWithinDomain hD
    have hnorm : ‖z‖ ≤ r := by simpa [U, Metric.mem_closedBall, abs_of_pos hr] using hm
    apply exists_rightZero_of_diskZeta_zero (hnorm.trans_lt hr1)
    by_contra hn
    apply hD
    change MeromorphicOn.divisor diskZeta U z = 0
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hm, (han z hm).analyticOrderAt_eq_zero.mpr hn]
    simp
  have hterm (ρ : RightZero) : f (rightZeroDiskEmbedding ρ) = radialCharge r ρ := by
    have hp := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
    change (D (diskCoordinate ρ) : ℝ) * Real.log (r / ‖diskCoordinate ρ‖) = _
    rw [norm_diskCoordinate]
    by_cases ha : factor ρ ≤ r
    · have hm : ‖diskCoordinate ρ‖ ≤ r := by rwa [norm_diskCoordinate]
      have hd := divisor_diskCoordinate hr hr1 ρ hm
      change D (diskCoordinate ρ) = _ at hd
      rw [hd, radialCharge, max_eq_right (Real.log_nonneg ((one_le_div hp).mpr ha))]
      norm_cast
    · have hm : diskCoordinate ρ ∉ U := by
        simpa [U, Metric.mem_closedBall, abs_of_pos hr, norm_diskCoordinate] using ha
      have hd : D (diskCoordinate ρ) = 0 := by
        rw [show D = MeromorphicOn.divisor diskZeta U from rfl, MeromorphicOn.divisor_def]
        simp [hm]
      have hl := Real.log_nonpos (div_nonneg hr.le hp.le) ((div_le_one hp).mpr (le_of_not_ge ha))
      simp [hd, radialCharge, max_eq_left hl]
  calc
    jensenMean r = ∑ᶠ z : ℂ, f z := by
      simpa [jensenMean, f, D, U, div_eq_mul_inv] using diskZeta_jensen hr.ne' hrad
    _ = ∑' z : ℂ, f z := by
      rw [finsum_eq_sum_of_support_subset f hfin.coe_toFinset.ge,
        tsum_eq_sum' hfin.coe_toFinset.ge]
    _ = ∑' ρ : RightZero, f (rightZeroDiskEmbedding ρ) :=
      (rightZeroDiskEmbedding.injective.tsum_eq hcov).symm
    _ = _ := tsum_congr hterm

private theorem inverse_factor (ρ : RightZero) :
    1 / factor ρ = ‖(ρ : ℂ) / (1 - ρ)‖ := by
  simp only [factor, one_div, ← norm_inv, inv_div]

theorem radialCharge_nonneg (r : ℝ) (ρ : RightZero) : 0 ≤ radialCharge r ρ :=
  mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

theorem radialCharge_le_full {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ρ : RightZero) :
    radialCharge r ρ ≤ (Zeta23.zeroMult ρ : ℝ) * Real.log ‖(ρ : ℂ) / (1 - ρ)‖ := by
  have hp := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
  have hf : factor ρ < 1 := by simpa only [norm_diskCoordinate] using (rightZero_disk_norm ρ).2
  rw [← inverse_factor]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact max_le (Real.log_nonneg ((one_le_div hp).mpr hf.le))
    (Real.log_le_log (div_pos hr hp) (div_le_div_of_nonneg_right hr1 hp.le))

private theorem radialCharge_one (ρ : RightZero) :
    radialCharge 1 ρ = (Zeta23.zeroMult ρ : ℝ) * Real.log ‖(ρ : ℂ)/(1-ρ)‖ := by
  have hp := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
  have hf : factor ρ < 1 := by simpa only [norm_diskCoordinate] using (rightZero_disk_norm ρ).2
  rw [radialCharge, ← inverse_factor, max_eq_right (Real.log_nonneg ((one_le_div hp).mpr hf.le))]

/-- The radial Jensen limit is the complete, absolutely convergent zero sum. -/
theorem jensenMean_tendsto_logarithmicZeroSum :
    Tendsto jensenMean (𝓝[<] (1 : ℝ)) (𝓝 logarithmicZeroSum) := by
  have hre : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
    ((lt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  have heq : jensenMean =ᶠ[𝓝[<] (1 : ℝ)] (fun r => ∑' ρ : RightZero, radialCharge r ρ) :=
    hre.mono fun _ h => jensenMean_eq_tsum_radialCharge h.1 h.2
  apply (tendsto_congr' heq).mpr
  apply tendsto_tsum_of_dominated_convergence summable_logarithmicZeroSum
  · intro ρ
    rw [← radialCharge_one]
    have hp := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
    have hcont : ContinuousAt (fun r : ℝ => radialCharge r ρ) 1 := by
      unfold radialCharge
      fun_prop (disch := positivity)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [hre] with r hr ρ
    rw [Real.norm_eq_abs, abs_of_nonneg (radialCharge_nonneg _ _)]
    exact radialCharge_le_full hr.1 hr.2.le ρ

/-- Vanishing along the boundary radii is equivalent to the actual RH. -/
theorem jensenMean_tendsto_zero_iff :
    Tendsto jensenMean (𝓝[<] (1 : ℝ)) (𝓝 0) ↔ RiemannHypothesis := by
  rw [← logarithmicZeroSum_zero_iff_rh]
  constructor
  · exact tendsto_nhds_unique jensenMean_tendsto_logarithmicZeroSum
  · intro h
    simpa [h] using jensenMean_tendsto_logarithmicZeroSum

private theorem summable_radialCharge {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Summable (radialCharge r) :=
  Summable.of_nonneg_of_le (radialCharge_nonneg _) (radialCharge_le_full hr hr1)
    summable_logarithmicZeroSum

/-- A finite set of distinct zeros pays its entire multiplicity-weighted
charge at the same radius. -/
theorem finite_radialCharge_le_jensenMean {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (S : Finset RightZero) : ∑ ρ ∈ S, radialCharge r ρ ≤ jensenMean r := by
  rw [jensenMean_eq_tsum_radialCharge hr hr1]
  exact (summable_radialCharge hr hr1.le).sum_le_tsum S (fun ρ _ => radialCharge_nonneg r ρ)

/-- An upper bound on the signed circle mean excludes all zeros in the
smaller open disk. The boundary is allowed. -/
theorem radius_div_le_factor_of_jensenMean_le {r u : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : 0 < u) (hJ : jensenMean r ≤ Real.log u) (ρ : RightZero) : r / u ≤ factor ρ := by
  have hf := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
  have hm : 1 ≤ (Zeta23.zeroMult ρ : ℝ) := by exact_mod_cast rightZero_mult_pos ρ
  have hc := finite_radialCharge_le_jensenMean hr hr1 {ρ}
  simp only [Finset.sum_singleton] at hc
  have hl : Real.log (r / factor ρ) ≤ Real.log u := calc
    _ ≤ max 0 (Real.log (r / factor ρ)) := le_max_right _ _
    _ ≤ radialCharge r ρ := by
      simpa only [one_mul, radialCharge] using
        (mul_le_mul_of_nonneg_right hm (le_max_left 0 (Real.log (r / factor ρ))))
    _ ≤ _ := hc.trans hJ
  have h := (Real.log_le_log_iff (div_pos hr hf) hu).mp hl
  exact (div_le_iff₀ hu).mpr (by simpa only [mul_comm] using (div_le_iff₀ hf).mp h)

/-- The exact radial remainder counts each zero up to a logarithmic cap. -/
theorem logarithmicZeroSum_sub_jensenMean {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    logarithmicZeroSum - jensenMean r =
      ∑' ρ : RightZero, (Zeta23.zeroMult ρ : ℝ) *
        min (Real.log (1 / factor ρ)) (Real.log (1 / r)) := by
  rw [logarithmicZeroSum, jensenMean_eq_tsum_radialCharge hr hr1,
    ← summable_logarithmicZeroSum.tsum_sub (summable_radialCharge hr hr1.le)]
  apply tsum_congr
  intro ρ
  have hp := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
  rw [← inverse_factor, radialCharge, ← mul_sub]
  simp only [one_div, Real.log_inv, Real.log_div hr.ne' hp.ne']
  by_cases h : Real.log r ≤ Real.log (factor ρ)
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left (neg_le_neg h), sub_zero]
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h)), min_eq_right (neg_le_neg (le_of_not_ge h))]
    ring

/-- Eventual upper bounds by a null allowance are only needed on a cofinal
subsequence of any chosen radii tending to one from below. -/
theorem rh_of_frequently_jensenMean_le {r ε : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝[<] (1 : ℝ))) (he : Tendsto ε atTop (𝓝 0))
    (hsmall : ∃ᶠ n in atTop, jensenMean (r n) ≤ ε n) : RiemannHypothesis := by
  apply logarithmicZeroSum_zero_iff_rh.mp
  apply le_antisymm _ logarithmicZeroSum_nonneg
  by_contra! h
  have hg := (jensenMean_tendsto_logarithmicZeroSum.comp hr).eventually_const_lt
    (show logarithmicZeroSum / 2 < logarithmicZeroSum by linarith)
  have hl := he.eventually_lt_const (show 0 < logarithmicZeroSum / 2 by linarith)
  obtain ⟨n, hn, hn', hn''⟩ := (hsmall.and_eventually (hg.and hl)).exists
  exact (not_lt_of_ge hn) (hn''.trans hn')

/-- The circle means converge to the logarithm of Burnol's squared
projection product with its exact normalization. -/
theorem jensenMean_tendsto_neg_half_log_productSq :
    Tendsto jensenMean (𝓝[<] (1 : ℝ)) (𝓝 (-(Real.log productSq) / 2)) := by
  rw [productSq_eq_exp_neg_two_logarithmicZeroSum, Real.log_exp,
    show -(-2 * logarithmicZeroSum) / 2 = logarithmicZeroSum by ring]
  exact jensenMean_tendsto_logarithmicZeroSum

#print axioms jensenMean_eq_tsum_radialCharge
/--
info: 'RiemannResearch.RH.Burnol.jensenMean_tendsto_neg_half_log_productSq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jensenMean_tendsto_neg_half_log_productSq
/--
info: 'RiemannResearch.RH.Burnol.logarithmicZeroSum_sub_jensenMean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logarithmicZeroSum_sub_jensenMean
#print axioms rh_of_frequently_jensenMean_le

end RiemannResearch.RH.Burnol
