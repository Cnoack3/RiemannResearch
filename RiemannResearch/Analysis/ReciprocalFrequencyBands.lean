import RiemannResearch.Analysis.HighBandTies
import RiemannResearch.Analysis.HighBandClosePairs
import RiemannResearch.Analysis.HighBandPairCriterion
import RiemannResearch.Analysis.UnfoldedSpectralTail
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.PositiveSpectralDilation
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicGUE2Tests
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Tactic

/-! # Detecting concentration at the origin on fixed high frequency bands

For any prescribed lower frequency L, a single finite band above L per
tolerance suffices to test for vanishing mass at the origin. Both endpoints
and the width are fixed before the height tends to infinity. The estimates
retain ordered pairs of different occurrences at the same height.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open MontgomeryPositiveGap DyadicAnchoredSinePairs

def onBand (T r A B : ℝ) := ∫ ξ in band A B, signedDensity T r ξ

theorem onBand_error :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ A B : ℝ, 1 ≤ A → A ≤ B →
      |onBand T r A B - spectralDilation T r| ≤ K * (A*r^2 + 1/B) := by
  obtain ⟨C,hC,h⟩ := inner_quadratic
  obtain ⟨D,hD,g⟩ := truncation_error
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,g] with T ht gt
  intro r hr A B ha hb
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have hb' : 0 < B := ha'.trans_le hb
  have he : truncated T r B = truncated T r A + onBand T r A B :=
    core_split hb (spectral_dilation_exact T hr).1
  have hu := abs_le.mp (ht r A ha)
  have hv := abs_le.mp (gt r hr B (ha.trans hb))
  rw [he] at hv
  rw [show (C+D)*(A*r^2+1/B) = C*A*r^2 + D/B + (D*A*r^2 + C/B) by ring]
  have hn : 0 ≤ D*A*r^2 + C/B := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hn]

theorem onBand_pairs :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ A B : ℝ, 1 ≤ A → A ≤ B →
      |onBand T r A B - pairDilation T r| ≤ K * (A*r^2 + 1/B) := by
  obtain ⟨K,hK,h⟩ := onBand_error
  refine ⟨K+17,by positivity,?_⟩
  filter_upwards [h,tentError_bound] with T ht gt
  intro r hr A B ha hb
  have hp : 0 ≤ 2*r := by positivity
  have hb' : 0 < B := zero_lt_one.trans_le (ha.trans hb)
  have hx : spectralDilation T r = tentError T (2*r) - 3/2 * tentError T r := by
    rw [(spectral_dilation_exact T hr).2,tentError,tentError,(tent_error T hp).2,
      (tent_error T hr).2]
  have hu := abs_le.mp (ht r hr A B ha hb)
  rw [hx] at hu
  have hv := abs_le.mp (gt r hr)
  have hw := abs_le.mp (gt _ hp)
  have hn : r^2 ≤ A*r^2 + 1/B := by
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg r),
      show (0:ℝ) ≤ 1/B by positivity]
  unfold pairDilation
  apply abs_le.mpr
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hw.1,hw.2,hn,sq_nonneg r]

def FarBandUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ r : ℚ, 0 < r ∧ ∃ A B : ℝ,
    1 ≤ A ∧ L ≤ A ∧ A ≤ B ∧ A*(r:ℝ) ≤ ε ∧ 1/B ≤ ε*r ∧
      ∀ᶠ T : ℝ in atTop, onBand T r A B ≤ ε*r

def NearOriginSmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop, closePairs T d ≤ ε

private theorem choose_band {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) (L : ℝ) :
    ∃ r : ℚ, 0 < r ∧ 2*(r:ℝ) ≤ d ∧ ∃ A B : ℝ, 1 ≤ A ∧ L ≤ A ∧ A ≤ B ∧
      A*(r:ℝ) ≤ δ ∧ 1/B ≤ δ*r := by
  let A := max 1 L
  have ha : 1 ≤ A := le_max_left _ _
  have ha' : 0 < A := zero_lt_one.trans_le ha
  obtain ⟨r,hr,h⟩ := exists_rat_btwn (show (0:ℝ) < min (d/2) (δ/A) by positivity)
  have hp : 0 < r := by exact_mod_cast hr
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  let B := max A (1/(δ*r))
  have hb : A ≤ B := le_max_left _ _
  have hb' : 0 < B := ha'.trans_le hb
  refine ⟨r,hp,by linarith,A,B,ha,le_max_right _ _,hb,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha').mp h2.le
  · rw [div_le_iff₀ hb',mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < δ*(r:ℝ))).mp (le_max_right A _)

private theorem farBandUpper_of_bound (F : ℝ → ℝ → ℝ)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ A B : ℝ, 1 ≤ A → A ≤ B →
      |onBand T r A B - F T r| ≤ K * (A*r^2 + 1/B))
    (f : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ r : ℚ, 0 < r → 2*(r:ℝ) ≤ d →
      ∀ᶠ T : ℝ in atTop, F T r ≤ ε*r) : FarBandUpper := by
  obtain ⟨K,hK,g⟩ := h
  intro ε he L
  obtain ⟨d,hd,hf⟩ := f _ (half_pos he)
  let δ := min ε (ε/(4*K))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨r,hr,hd',A,B,ha,hl,hb,h1,h2⟩ := choose_band hδ hd L
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have h3 : δ ≤ ε := min_le_left _ _
  have h4 := (le_div_iff₀ (by positivity : 0 < (4:ℝ)*K)).mp (show δ ≤ ε/(4*K) from min_le_right _ _)
  refine ⟨r,hr,A,B,ha,hl,hb,h1.trans h3,h2.trans (mul_le_mul_of_nonneg_right h3 hp.le),?_⟩
  filter_upwards [g,hf r hr hd'] with T ht hm
  have hu := (abs_le.mp (ht _ hp.le A B ha hb)).2
  have hd'' : K*(A*(r:ℝ)^2+1/B) ≤ K*(2*δ*r) := by
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith only [h2,mul_le_mul_of_nonneg_right h1 hp.le]
  linarith only [hu,hm,hd'',mul_le_mul_of_nonneg_right h4 hp.le]

theorem farBandUpper_iff : FarBandUpper ↔ NearOriginSmall := by
  constructor
  · intro h ε he
    obtain ⟨K,hK,g⟩ := onBand_pairs
    let δ := ε/(2*(1+2*K))
    have hd : 0 < δ := by unfold δ; positivity
    have heq : δ*(2*(1+2*K)) = ε := div_mul_cancel₀ _ (by positivity)
    obtain ⟨r,hr,A,B,ha,_,hb,h1,h2,h3⟩ := h _ hd 1
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    refine ⟨r,hp,?_⟩
    filter_upwards [g,h3] with T ht hu
    have hl := (abs_le.mp (ht _ hp.le A B ha hb)).1
    have hs := (pairDilation_sandwich T hp.le).1
    have hd' : K*(A*(r:ℝ)^2+1/B) ≤ K*(2*δ*r) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      linarith only [h2,mul_le_mul_of_nonneg_right h1 hp.le]
    apply (mul_le_mul_iff_of_pos_right hp).mp
    linarith only [hl,hs,hu,hd',congrArg (fun x : ℝ => x*r) heq]
  · intro h
    apply farBandUpper_of_bound pairDilation onBand_pairs
    intro ε he
    obtain ⟨d,hd,hu⟩ := h ε he
    refine ⟨d,hd,?_⟩
    intro r hr hrd
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards [hu,closePairs_zero] with T ht hz
    have h1 := (pairDilation_sandwich T hp.le).2
    rw [hz] at h1
    have h2 := (closePairs_mono T hrd).trans ht
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hp.le,mul_nonneg hp.le (tieMean_nonneg T)]

theorem nearOriginSmall_ties (h : NearOriginSmall) : Tendsto tieMean atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd,hu⟩ := h _ (half_pos he)
  filter_upwards [hu,closePairs_zero] with T ht hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tieMean_nonneg T),← hz]
  exact ((closePairs_mono T hd.le).trans ht).trans_lt (half_lt_self he)

/-- Only one finite high band per tolerance and prescribed lower threshold.
The positive-gap law is still a separate mathematical requirement. -/
theorem dyadicGUE2_iff_pcc_farBandUpper :
    DyadicGUE2 ↔ PositiveGapPCC ∧ FarBandUpper := by
  constructor
  · intro h
    refine ⟨(dyadicGUE2_iff_pcc_and_ties.mp h).1,?_⟩
    apply farBandUpper_of_bound spectralDilation onBand_error
    intro ε he
    refine ⟨1,one_pos,?_⟩
    intro r hr _
    exact dyadicGUE2_iff_spectralUpper.mp h r hr _ (by positivity)
  · rintro ⟨hp,h⟩
    exact dyadicGUE2_iff_pcc_and_ties.mpr ⟨hp,nearOriginSmall_ties (farBandUpper_iff.mp h)⟩

end RiemannResearch.Analysis.ExactDyadicUnfolding
