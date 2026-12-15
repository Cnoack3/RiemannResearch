import RiemannResearch.Analysis.UnfoldedEndpointLoss
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.ActualZeroWindowVariance
import Mathlib.Tactic

/-! # Change both coordinates in the actual factorial pair statistic

The prefix second moment controls the larger positive tent needed
for the error of replacing the two smooth coordinates by a linear gap.
No assumption on the frequency of tied heights is required.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open ActualZeroOrdinate ActualZeroWindowVariance MontgomeryPositiveGap
open DyadicPrimeGapZeroMode TentFourierIntegral TentSpectralPairing
open DyadicGapVarianceDuality (triangle)

private theorem prefix_sorted (T r : ℝ) :
    unfoldedWindowEnergy T r =
      (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
        max (r/(Real.log T/(2*Real.pi)) -
          |cutoffOrdinate T i - cutoffOrdinate T j|) 0) / T := by
  let w := fun x y : ℝ => max (r/(Real.log T/(2*Real.pi)) - |x-y|) 0
  have hs :
      (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
        w (cutoffOrdinate T i) (cutoffOrdinate T j)) =
      (∑ i : Copies T, ∑ j : Copies T, w i.1.1.im j.1.1.im) := by
    calc
      _ = ∑ i ∈ Finset.range (Ncount 0 T), ∑ d : Copies T,
            w (cutoffOrdinate T i) (copyOrdinate T d) :=
        Finset.sum_congr rfl fun i _ => cutoffOrdinate_sum T (w (cutoffOrdinate T i))
      _ = _ := cutoffOrdinate_sum T (fun x => ∑ d : Copies T, w x (copyOrdinate T d))
  exact congrArg (fun z : ℝ => z / T) hs.symm

private theorem prefix_scale :
    ∀ᶠ T : ℝ in atTop, 0 < Real.log (2*T)/(2*Real.pi) ∧
      Real.log (2*T)/(2*Real.pi) ≤ 2*scale T := by
  filter_upwards [eventually_geometry,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2*(2*Real.pi)^2)] with T hg ht hb
  have ht0 := hg.1
  have hp : 0 < 2*Real.pi := by positivity
  refine ⟨div_pos (Real.log_pos (by linarith)) hp,?_⟩
  have ha : 2*T ≤ (T/(2*Real.pi))^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hb ht0.le]
  have h := Real.log_le_log (by positivity) ha
  rw [Real.log_pow,Nat.cast_ofNat] at h
  rw [scale,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hp.le

theorem triangle_le_prefix {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ T : ℝ in atTop, triangle T r ≤ 4 * unfoldedWindowEnergy (2*T) (2*r) := by
  filter_upwards [eventually_geometry,prefix_scale] with T hg hl
  have ht := hg.1
  have hd := ht.trans_le hg.2.2.1
  have hs := hg.2.1
  let S := Finset.range (Ncount 0 (2*T))
  let w := fun i j => max (2*r/(Real.log (2*T)/(2*Real.pi)) -
    |height T i - height T j|) 0
  have hw (i j : ℕ) : 0 ≤ w i j := le_max_right _ _
  have sub : ranks T ⊆ S := fun _ hi =>
    Finset.mem_range.mpr ((mem_ranks_iff ht.le).mp hi).1
  have hr' : r ≤ scale T * (2*r/(Real.log (2*T)/(2*Real.pi))) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hl.1).mpr
    linarith only [mul_le_mul_of_nonneg_left hl.2 hr]
  have hpt (i j : ℕ) :
      tent r (scale T * (height T j - height T i)) ≤ scale T * w i j := by
    unfold w
    rw [tent,abs_mul,abs_of_pos hs,abs_sub_comm (height T j)]
    refine max_le ?_ (mul_nonneg hs.le (hw i j))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hs.le)
    rw [mul_sub]
    exact sub_le_sub hr' le_rfl
  have hsum :
      (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i,
        tent r (scale T * (height T j - height T i))) ≤
      scale T * (∑ i ∈ S, ∑ j ∈ S, w i j) := by
    simp only [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg hs.le (hw i j))
    refine Finset.sum_le_sum fun i _ => ?_
    exact (Finset.sum_le_sum (fun j _ => hpt i j)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans sub)
        (fun j _ _ => mul_nonneg hs.le (hw i j)))
  rw [prefix_sorted]
  let A := ∑ i ∈ S, ∑ j ∈ S, w i j
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw i j
  refine (div_le_div_of_nonneg_right hsum hd.le).trans ?_
  change scale T * A / countD T ≤ 4 * (A/(2*T))
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hd (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right hg.2.2.2.1 hA]

theorem triangle_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → ∀ᶠ T : ℝ in atTop,
      triangle T r ≤ C*(r+r^2) := by
  obtain ⟨C,hC,h⟩ := MicroscopicSelbergPrimeTrace.energy_envelope
  refine ⟨16*C,by positivity,?_⟩
  intro r hr
  obtain ⟨A,ha⟩ := eventually_atTop.1 (h (2*r) (by positivity))
  filter_upwards [triangle_le_prefix hr,eventually_ge_atTop A,eventually_ge_atTop (0:ℝ)]
    with T hu ht ht0
  linarith only [hu,ha (2*T) (by linarith),mul_nonneg hC hr]

theorem tent_change {x y e r : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (hb : e ≤ 1 / 2)
    (h : |x - y| ≤ e * |y|) : |tent r x - tent r y| ≤ e * tent (4 * r) y := by
  have hc := abs_le.mp (abs_abs_sub_abs_le_abs_sub x y)
  by_cases hy : 2*r ≤ |y|
  · have hx : r ≤ |x| := by
      linarith only [hc.1,h,hy,mul_le_mul_of_nonneg_right hb (abs_nonneg y)]
    rw [tent,tent,max_eq_right (sub_nonpos.mpr hx),
      max_eq_right (sub_nonpos.mpr (by linarith : r ≤ |y|)),sub_self,abs_zero]
    exact mul_nonneg he (le_max_right _ _)
  have hh : |tent r x - tent r y| ≤ |x-y| := by
    simp only [tent,max_def]
    split_ifs <;> exact abs_le.mpr ⟨by linarith [abs_nonneg (x-y)],
      by linarith [abs_nonneg (x-y)]⟩
  exact hh.trans (h.trans (mul_le_mul_of_nonneg_left
    (le_trans (by linarith : |y| ≤ 4*r-|y|) (le_max_left _ _)) he))

theorem factorial_sub_triangle {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => factorial T (tent r) - triangle T r) atTop (𝓝 0) := by
  obtain ⟨e,he,h⟩ := relative_unfolding
  obtain ⟨C,hC,hb⟩ := triangle_envelope
  have ht := he.mul_const (C*(4*r+(4*r)^2))
  rw [zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h,hb (4*r) (by positivity),eventually_geometry] with T hs hu hg
  have hd := hg.1.trans_le hg.2.2.1
  have h0 := hs.1
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu h0)
  unfold factorial pairs triangle countD
  unfold countD at hd
  rw [← sub_div,abs_div,abs_of_pos hd,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  exact tent_change hr h0 hs.2.1 (hs.2.2 _ (height_bounds hg.1.le hi)
    _ (height_bounds hg.1.le (Finset.mem_of_mem_erase hj)))

theorem covariance_sub_triangle {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => covariance T (tent r) - triangle T r) atTop (𝓝 (r - r^2)) := by
  have ht := (covariance_sub_factorial_tendsto (R:=r) (tent_continuous r)
    (tent_integrable r) (fun x => by simp [tent]) (fun _ h => tent_eq_zero_of_le_abs h)).add
    (factorial_sub_triangle hr)
  rw [integral_tent_mass r hr,show tent r 0 = r by simp [tent,hr],add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun T => by ring)

end RiemannResearch.Analysis.ExactDyadicUnfolding
