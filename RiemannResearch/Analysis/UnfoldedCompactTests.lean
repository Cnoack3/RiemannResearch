import RiemannResearch.Analysis.UnfoldedPairComparison
import RiemannResearch.Analysis.UnfoldedEndpointLoss
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicVariancePCC
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-! # Exact unfolding of every continuous compactly supported pair test

The auxiliary scale log(T / (2π)) / (2π) supplies a common positive
envelope for both the logarithmic coordinate and the smooth one.
Uniform continuity on one fixed interval then suffices.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open ActualZeroCollisionCertificate ActualZeroOrdinate DyadicPrimeGapZeroMode MontgomeryPositiveGap
open DyadicGapVarianceDuality (ranks_sum triangle blockCard_eq scale_ratio_one)
open DyadicAnchoredSinePairs (block pairSum anchoredTest DyadicGUE2 sineDensity)
open TentSpectralPairing TentFourierIntegral

theorem anchored_eq_ranks {T : ℝ} (ht : 0 ≤ T) (f : ℝ → ℝ) :
    anchoredTest T f = (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i,
      f (unfoldingScale T * (height T j - height T i))) / countD T := by
  classical
  let g := fun x y : ℝ => f (unfoldingScale T * (y-x))
  have full : (∑ i ∈ ranks T, ∑ j ∈ ranks T, g (height T i) (height T j)) =
      pairSum (block T) (block T) (fun d => f (unfoldingScale T * d)) := by
    have each (x : ℝ) := ranks_sum ht (g x)
    unfold height
    simp_rw [each]
    rw [ranks_sum ht (fun x => ∑ z ∈ block T, (zeroMult z : ℝ) * g x z.im)]
    simp only [pairSum,g,Finset.mul_sum,mul_assoc]
  have elem (i : ℕ) (hi : i ∈ ranks T) :
      (∑ j ∈ ranks T, g (height T i) (height T j)) =
        (∑ j ∈ (ranks T).erase i, f (unfoldingScale T * (height T j - height T i))) +
          f 0 := by
    rw [← Finset.sum_erase_add _ _ hi]
    simp [g]
  have he := Finset.sum_congr rfl elem
  rw [full,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at he
  rw [anchoredTest,he,← blockCard_eq ht,add_sub_cancel_right,countD]

private theorem common_change :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ T : ℝ in atTop,
      0 ≤ e T ∧ e T ≤ 1/2 ∧ ∀ i ∈ ranks T, ∀ j ∈ ranks T,
        let d := height T j - height T i
        |position T j - position T i - scale T*d| ≤ e T*|scale T*d| ∧
        |unfoldingScale T*d - scale T*d| ≤ e T*|scale T*d| := by
  obtain ⟨e,he,h⟩ := relative_unfolding
  let a := fun T => unfoldingScale T / scale T - 1
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [inv_div,inv_one,sub_self,a] using
      ((scale_ratio_one.inv₀ one_ne_zero).sub_const 1)
  have hh := he.add ha.abs
  rw [abs_zero,add_zero] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [h,hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),eventually_geometry]
    with T hs hb hg
  refine ⟨add_nonneg hs.1 (abs_nonneg _),hb.le,?_⟩
  intro i hi j hj
  let d := height T j - height T i
  constructor
  · exact (hs.2.2 _ (height_bounds hg.1.le hi) _ (height_bounds hg.1.le hj)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _))
  · have heq : unfoldingScale T*d - scale T*d = a T * (scale T*d) := by
      unfold a
      field_simp [hg.2.1.ne']
    change |unfoldingScale T*d - scale T*d| ≤ _
    rw [heq,abs_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs.1) (abs_nonneg _)

private theorem continuous_error {R η : ℝ} (hr : 0 < R) (he : 0 < η)
    {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ x, R ≤ |x| → f x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y z e : ℝ, 0 ≤ e → e ≤ 1/2 → e*(4*R) < δ →
      |x-z| ≤ e*|z| → |y-z| ≤ e*|z| →
      |f x - f y| ≤ η * tent (2*R+1) z := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=-(3*R)) (b:=3*R)).uniformContinuousOn_of_continuous
      hc.continuousOn) η he
  refine ⟨δ,hd,?_⟩
  intro x y z e h0 hb hes hx hy
  have hz := mul_le_mul_of_nonneg_right hb (abs_nonneg z)
  have h1 := abs_le.mp (abs_abs_sub_abs_le_abs_sub x z)
  have h2 := abs_le.mp (abs_abs_sub_abs_le_abs_sub y z)
  by_cases hw : 2*R ≤ |z|
  · rw [hf x (by linarith),hf y (by linarith),sub_self,abs_zero]
    exact mul_nonneg he.le (le_max_right _ _)
  have hxy : dist x y < δ := by
    rw [Real.dist_eq]
    linarith only [abs_sub_le x z y,abs_sub_comm z y,hx,hy,hes,
      mul_le_mul_of_nonneg_left (le_of_not_ge hw) h0]
  have hx' := abs_le.mp (show |x| ≤ 3*R by linarith)
  have hy' := abs_le.mp (show |y| ≤ 3*R by linarith)
  have hv := h x hx' y hy' hxy
  rw [Real.dist_eq] at hv
  exact hv.le.trans (le_mul_of_one_le_right he.le
    (le_trans (by linarith : 1 ≤ 2*R+1-|z|) (le_max_left _ _)))

theorem factorial_sub_anchored {R : ℝ} (hr : 0 < R) {f : ℝ → ℝ}
    (hc : Continuous f) (hf : ∀ x, R ≤ |x| → f x = 0) :
    Tendsto (fun T => factorial T f - anchoredTest T f) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := triangle_envelope
  obtain ⟨e,he,h⟩ := common_change
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  let b := 2*R+1
  let M := C*(b+b^2)
  have hM : 0 ≤ M := by unfold M b; positivity
  let η := ε / (M+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hx⟩ := continuous_error hr hη hc hf
  have hd := he.mul_const (4*R)
  rw [zero_mul] at hd
  filter_upwards [h,hd.eventually_lt_const hδ,hb b (by unfold b; positivity),
    eventually_geometry] with T ht hw hu hg
  have hp' := hg.1.trans_le hg.2.2.1
  rw [Real.dist_eq,sub_zero,anchored_eq_ranks hg.1.le]
  have hh : η * M < ε := by
    have heq : η * (M+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  refine lt_of_le_of_lt (le_trans ?_ (mul_le_mul_of_nonneg_left hu hη.le)) hh
  unfold factorial pairs triangle countD
  unfold countD at hp'
  rw [← sub_div,abs_div,abs_of_pos hp',← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp'.le
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hz := ht.2.2 i hi j (Finset.mem_of_mem_erase hj)
  exact hx _ _ _ _ ht.1 ht.2.1 hw hz.1 hz.2

private theorem even_support {R : ℝ} {f : ℝ → ℝ} (hf : ∀ x, R ≤ |x| → f x = 0) :
    Function.support f ⊆ Ioc (-R) R := by
  intro x hx
  have h : |x| < R := lt_of_not_ge fun h => hx (hf x h)
  exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

private theorem even_integrable {R : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ x, R ≤ |x| → f x = 0) : Integrable f :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc ((even_support hf).trans Ioc_subset_Icc_self))

theorem covariance_sub_anchored {R : ℝ} (hr : 0 < R) {f : ℝ → ℝ} (hc : Continuous f)
    (he : ∀ x, f (-x) = f x) (hf : ∀ x, R ≤ |x| → f x = 0) :
    Tendsto (fun T => covariance T f - anchoredTest T f) atTop (𝓝 (f 0 - ∫ u, f u)) := by
  have ht := (covariance_sub_factorial_tendsto hc (even_integrable hc hf) he hf).add
    (factorial_sub_anchored hr hc hf)
  rw [add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun _ => by ring)

private theorem profile_integral {R : ℝ} (hr : 0 < R) {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ x, R ≤ x → f x = 0) :
    (2 * ∫ u in (0:ℝ)..R, f u * sineDensity u) =
      (∫ u, f |u|) - ∫ u, f |u| * Real.sinc (Real.pi*u)^2 := by
  let F := fun u => f |u| * sineDensity u
  have hF : Continuous F := by unfold F sineDensity; fun_prop
  have he (x : ℝ) : F (-x) = F x := by simp [F,sineDensity]
  have hs : Function.support F ⊆ Ioc (-R) R :=
    even_support (fun x hx => by simp [F,hf _ hx])
  have hneg := intervalIntegral.integral_comp_neg (a:=0) (b:=R) F
  simp only [he,neg_zero] at hneg
  have hpos : (∫ u in (0:ℝ)..R, F u) = ∫ u in (0:ℝ)..R, f u * sineDensity u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hr.le] at hu
    simp [F,abs_of_nonneg hu.1]
  have hi : Integrable (fun u => f |u|) :=
    even_integrable (R:=R) (by fun_prop) (fun _ h => hf _ h)
  have hj : Integrable (fun u => f |u| * Real.sinc (Real.pi*u)^2) :=
    even_integrable (R:=R) (by fun_prop) (fun _ h => by simp [hf _ h])
  have hk : (∫ u, F u) = (∫ u, f |u|) - ∫ u, f |u| * Real.sinc (Real.pi*u)^2 := by
    simp only [F,sineDensity,mul_sub,mul_one]
    exact integral_sub hi hj
  rw [← hk,← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (-R) 0)
      (hF.intervalIntegrable 0 R),← hneg,hpos,two_mul]

def CovarianceLaw : Prop :=
  ∀ (f : ℝ → ℝ) (b : ℝ), Continuous f → 0 < b → (∀ u, b ≤ u → f u = 0) →
    Tendsto (fun T => covariance T (fun u => f |u|)) atTop
      (𝓝 (f 0 - ∫ u, f |u| * Real.sinc (Real.pi*u)^2))

theorem dyadicGUE2_iff_covarianceLaw : DyadicGUE2 ↔ CovarianceLaw := by
  have h (f : ℝ → ℝ) (b : ℝ) (hc : Continuous f) (hb : 0 < b)
      (hf : ∀ u, b ≤ u → f u = 0) :=
    covariance_sub_anchored hb (f:=fun u => f |u|) (by fun_prop)
      (fun u => by simp) (fun _ hu => hf _ hu)
  constructor
  · intro hg f b hc hb hf
    have ht := (h f b hc hb hf).add (hg f b hc hb hf)
    rw [profile_integral hb hc hf,abs_zero] at ht
    convert ht using 2 <;> ring
  · intro hg f b hc hb hf
    have ht := (hg f b hc hb hf).sub (h f b hc hb hf)
    rw [abs_zero] at ht
    rw [profile_integral hb hc hf]
    convert ht using 2 <;> ring

end RiemannResearch.Analysis.ExactDyadicUnfolding
