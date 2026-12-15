import RiemannResearch.Analysis.RiemannSiegelUnfolding
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.DyadicPrimeGapContourTail
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicFujiiTriangle
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Complete
import Mathlib.Tactic

/-! # Unfold both ends of a dyadic pair by the Riemann–Siegel angle

Arias de Reyna and Rodgers, arXiv:2311.13441, §1.1, gives the
unfolding convention. The elementary Stirling argument extends
gamma_window_error to both orientations and arbitrary block lengths.
All estimates include pairs at identical heights.
-/
noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open ActualZeroOrdinate ActualZeroDiscrepancy DyadicGapVarianceDuality
open DyadicPrimeGapZeroMode RiemannSiegelUnfolding

def U (t : ℝ) := theta t / Real.pi
def height (T : ℝ) := cutoffOrdinate (2*T)
def position (T : ℝ) (i : ℕ) := U (height T i)
def lengthU (T : ℝ) := U (2*T) - U T
def countD (T : ℝ) := ((ranks T).card : ℝ)

theorem countD_eq {T : ℝ} (ht : 0 ≤ T) : countD T = (Ncount T (2*T):ℝ) := by
  rw [countD, blockCard_eq ht, DyadicAnchoredSinePairs.block_mass ht]

theorem height_bounds {T : ℝ} (ht : 0 ≤ T) {i : ℕ} (hi : i ∈ ranks T) :
    height T i ∈ Icc T (2*T) :=
  ⟨((mem_ranks_iff ht).mp hi).2.le, cutoffOrdinate_le (2*T) i⟩

theorem unfold_gap (x y : ℝ) : U y - U x = ∫ t in x..y, mu t := by
  rw [U,U,theta_div_pi_eq_smoothCount,theta_div_pi_eq_smoothCount,smoothCount_sub]

theorem unfold_gap_stirling :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → ∀ t ∈ Icc T (2*T), ∀ v ∈ Icc T (2*T),
      |(U v - U t) - scale T * (v-t)| ≤ K * |v-t| := by
  obtain ⟨B, hB⟩ := gammaFacts.stirling
  let K := |B| + Real.log 3 / (2 * Real.pi)
  have hl : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro T ht t ht1 v hv
  have hp : 0 < T := zero_lt_one.trans_le ht
  have he (u : ℝ) (hu : u ∈ uIoc t v) : ‖mu u - scale T‖ ≤ K := by
    have hlu : T ≤ u := (le_min ht1.1 hv.1).trans hu.1.le
    have huu : u ≤ 2*T := hu.2.trans (max_le ht1.2 hv.2)
    have hgu := ht.trans hlu
    have hpu := hp.trans_le hlu
    have hb := hB u (by rwa [abs_of_pos hpu])
    rw [abs_of_pos hpu] at hb
    have hb' : |mu u - scale u| ≤ |B| := by
      rw [scale, show Real.log (u / (2 * Real.pi)) / (2 * Real.pi) =
        (1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi)) by ring]
      exact hb.trans ((div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        (div_le_self (abs_nonneg _) (one_le_pow₀ hgu)))
    have heq : scale u - scale T = (Real.log u - Real.log T) / (2 * Real.pi) := by
      unfold scale
      rw [Real.log_div hpu.ne' (by positivity), Real.log_div hp.ne' (by positivity)]
      ring
    have hu3 := Real.log_le_log hpu (show u ≤ 3 * T by linarith)
    rw [Real.log_mul (by norm_num) hp.ne'] at hu3
    rw [Real.norm_eq_abs]
    refine (abs_sub_le (mu u) (scale u) (scale T)).trans (add_le_add hb' ?_)
    rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.log_le_log hp hlu)) (by positivity))]
    exact div_le_div_of_nonneg_right (by linarith only [hu3]) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => mu u - scale T) (a := t) (b := v) (C := K) he
  rw [intervalIntegral.integral_sub ((RvM.mu_continuous gammaFacts).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,
    Real.norm_eq_abs,mul_comm (v-t)] at hi
  rw [unfold_gap]
  exact hi

theorem relative_unfolding :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T : ℝ in atTop, 0 ≤ e T ∧ e T ≤ 1/2 ∧
      ∀ t ∈ Icc T (2*T), ∀ v ∈ Icc T (2*T),
        |(U v - U t) - scale T * (v-t)| ≤ e T * |scale T * (v-t)| := by
  obtain ⟨K,hK,h⟩ := unfold_gap_stirling
  have he := scale_atTop.const_div_atTop K
  refine ⟨_,he,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),scale_atTop.eventually (eventually_gt_atTop 0),
    he.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with T ht hs hu
  change 0 < scale T at hs
  refine ⟨div_nonneg hK hs.le,hu,?_⟩
  intro t h1 v h2
  rw [abs_mul,abs_of_pos hs,← mul_assoc,div_mul_cancel₀ _ hs.ne']
  exact h T ht t h1 v h2

theorem eventually_geometry :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧ 0 < scale T ∧
      T ≤ countD T ∧ T*scale T ≤ 2*countD T ∧
      ∀ t ∈ Icc T (2*T), ∀ v ∈ Icc T (2*T), t ≤ v →
        scale T * (v-t) / 2 ≤ U v - U t := by
  obtain ⟨e,_,he⟩ := relative_unfolding
  filter_upwards [eventually_gt_atTop (0:ℝ),scale_atTop.eventually (eventually_ge_atTop 2),
    contour_scale_intensity.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2<1)),he]
    with T ht hs hi h
  change 2 ≤ scale T at hs
  have hp : 0 < scale T := by linarith
  change 1/2 < countD T / (T*scale T) at hi
  have hd := (lt_div_iff₀ (by positivity : 0 < T*scale T)).mp hi
  refine ⟨ht,hp,by nlinarith [mul_le_mul_of_nonneg_left hs ht.le],by linarith,?_⟩
  intro t h1 v h2 htv
  have h0 := mul_nonneg hp.le (sub_nonneg.mpr htv)
  have hh := (abs_le.mp (h.2.2 t h1 v h2)).1
  rw [abs_of_nonneg h0] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h.2.1 h0]

theorem countD_atTop : Tendsto countD atTop atTop :=
  tendsto_atTop_mono' _ (eventually_geometry.mono (fun _ h => h.2.2.1)) tendsto_id

theorem lengthU_atTop : Tendsto lengthU atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  filter_upwards [eventually_geometry,scale_atTop.eventually (eventually_ge_atTop 2)] with T h hs
  change 2 ≤ scale T at hs
  have ht := h.1
  have hh := h.2.2.2.2 T ⟨le_rfl,by linarith⟩ (2*T) ⟨by linarith,le_rfl⟩ (by linarith)
  change T ≤ U (2*T) - U T
  nlinarith only [hh,mul_le_mul_of_nonneg_left hs ht.le]

theorem lengthU_ratio : Tendsto (fun T => lengthU T / countD T) atTop (𝓝 1) := by
  obtain ⟨e,he,h⟩ := relative_unfolding
  have hu : Tendsto (fun T => lengthU T / (T*scale T)) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [h,eventually_geometry] with T hs ht
    have hp := ht.1
    have hl := ht.2.1
    have hh := hs.2.2 T ⟨le_rfl,by linarith⟩ (2*T) ⟨by linarith,le_rfl⟩
    rw [show 2*T-T=T by ring,mul_comm (scale T),abs_of_pos (by positivity : 0 < T*scale T)] at hh
    rw [Real.norm_eq_abs,div_sub_one (by positivity : T*scale T ≠ 0),abs_div,
      abs_of_pos (by positivity : 0 < T*scale T)]
    exact (div_le_iff₀ (by positivity)).mpr hh
  have hq := hu.div contour_scale_intensity one_ne_zero
  rw [div_one] at hq
  apply hq.congr'
  filter_upwards [eventually_geometry] with T ht
  change lengthU T / (T*scale T) / (countD T/(T*scale T)) = lengthU T / countD T
  field_simp [ht.1.ne',ht.2.1.ne']

end RiemannResearch.Analysis.ExactDyadicUnfolding
