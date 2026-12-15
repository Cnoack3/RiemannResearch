import RiemannResearch.Analysis.HighBandClosePairs
import RiemannResearch.Analysis.UnfoldedCompactTests
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicGUE2Tests
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import Mathlib.Tactic

/-! # Distinct-label ties detected entirely above frequency one

The width is chosen after the height. Finite blocks have arbitrarily
small widths resolving their distinct locations, with no lower bound
on the separation of zeta ordinates assumed.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing MontgomeryPositiveGap DyadicAnchoredSinePairs
open DyadicPrimeGapZeroMode (ranks)

theorem closePairs_mono (T : ℝ) : Monotone (closePairs T) := by
  intro x y h
  unfold closePairs factorial pairs
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  dsimp only
  split_ifs <;> linarith

theorem closePairs_zero :
    ∀ᶠ T : ℝ in atTop, closePairs T 0 = tieMean T := by
  filter_upwards [eventually_geometry,eventually_gt_atTop (1:ℝ)] with T h ht
  rw [tieMean,anchored_eq_ranks h.1.le,closePairs,factorial,pairs]
  congr 1
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hx := height_bounds h.1.le hi
  have hy := height_bounds h.1.le (Finset.mem_of_mem_erase hj)
  have hs : position T j = position T i ↔ height T j = height T i := by
    constructor
    · intro he
      unfold position at he
      have hp := h.2.1
      rcases lt_trichotomy (height T j) (height T i) with h'|h'|h'
      · have hh := h.2.2.2.2 _ hy _ hx h'.le
        linarith [mul_pos hp (sub_pos.mpr h')]
      · exact h'
      · have hh := h.2.2.2.2 _ hx _ hy h'.le
        linarith [mul_pos hp (sub_pos.mpr h')]
    · exact fun he => congrArg U he
  simp [abs_nonpos_iff,sub_eq_zero,hs,(DyadicAnchoredSinePairs.scale_pos ht).ne']

theorem resolve_locations (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ closePairs T (2*r) = closePairs T 0 := by
  classical
  let s := (ranks T ×ˢ ranks T).image (fun p => |position T p.2 - position T p.1|)
  let u := insert (4*δ) (s.filter (fun d => 0 < d))
  have hu : u.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  let m := u.min' hu
  have hp : 0 < m := by
    rcases Finset.mem_insert.mp (Finset.min'_mem u hu) with he|he
    · change m = 4*δ at he
      rw [he]
      positivity
    · exact (Finset.mem_filter.mp he).2
  have hm : m ≤ 4*δ := Finset.min'_le u _ (Finset.mem_insert_self _ _)
  refine ⟨m/4,by positivity,by linarith,?_⟩
  unfold closePairs factorial pairs
  congr 1
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  by_cases h : 0 < |position T j - position T i|
  · have hs : |position T j - position T i| ∈ s :=
      Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr
        ⟨hi,Finset.mem_of_mem_erase hj⟩,rfl⟩
    have hl : m ≤ |position T j - position T i| :=
      Finset.min'_le u _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs,h⟩))
    rw [if_neg (by linarith : ¬ |position T j - position T i| ≤ 2*(m/4)),if_neg (not_le.mpr h)]
  · rw [if_pos (by linarith : |position T j - position T i| ≤ 2*(m/4)),if_pos (le_of_not_gt h)]


/-- At each sufficiently large fixed height, shrinking the width reveals
exactly the normalized number of ordered ties. The cutoff is r⁻². -/
theorem high_signed_tie_limit :
    ∀ᶠ T : ℝ in atTop,
      Tendsto (fun r : ℝ => 2 * highSigned T r (1/r^2) / r) (𝓝[>] 0) (𝓝 (tieMean T)) := by
  obtain ⟨K,hK,h⟩ := high_signed_sandwich
  filter_upwards [h,closePairs_zero] with T ht hz
  obtain ⟨d,hd,hd1,heq⟩ := resolve_locations T zero_lt_one
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hu : 0 < min d (ε/(4*K)) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with r hr hr'
  have hp : 0 < r := hr
  have hl : r < d := (lt_min_iff.mp hr').1
  have ha : r * (4*K) < ε := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hr').2
  have hb : 1 ≤ 1/r^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨l,u⟩ := ht r hp.le _ hb
  rw [show 1/(1/r^2) = r^2 by simp] at l u
  have h1 := mul_le_mul_of_nonneg_left (closePairs_mono T hp.le) hp.le
  have h2 := mul_le_mul_of_nonneg_left (closePairs_mono T
    (show 2*r ≤ 2*d by linarith)) hp.le
  rw [heq] at h2
  rw [← hz,Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    linarith only [l,h1,mul_lt_mul_of_pos_right ha hp]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    linarith only [u,h2,mul_lt_mul_of_pos_right ha hp]

/-- Just one sufficiently fine width at each height. -/
def HighTieUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ r B : ℝ,
    0 < r ∧ r ≤ ε ∧ 1 ≤ B ∧ 1/B ≤ r^2 ∧ highSigned T r B ≤ ε*r

theorem highTieUpper_iff : HighTieUpper ↔ Tendsto tieMean atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := high_signed_sandwich
  constructor
  · intro hu
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let δ := ε/(4*(1+2*K))
    have hd : 0 < δ := by unfold δ; positivity
    have heq : δ*(4*(1+2*K)) = ε := div_mul_cancel₀ _ (by positivity)
    filter_upwards [h,closePairs_zero,hu δ hd] with T ht hz hw
    obtain ⟨r,B,hr,hr',hb,hb',hc⟩ := hw
    have hl := (ht r hr.le B hb).1
    have hm := closePairs_mono T hr.le
    rw [hz] at hm
    have hd' : K*(r^2+1/B) ≤ K*(2*δ*r) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      linarith only [hb',mul_le_mul_of_nonneg_right hr' hr.le]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (tieMean_nonneg T)]
    apply (mul_lt_mul_iff_of_pos_right hr).mp
    linarith only [hl,hc,hd',mul_le_mul_of_nonneg_left hm hr.le,
      congrArg (fun x : ℝ => x*r) heq,mul_pos he hr]
  · intro ht ε he
    filter_upwards [h,closePairs_zero,ht.eventually_lt_const (half_pos he)]
      with T hu hz hs
    have hd : 0 < min (min 1 ε) (ε/(4*K)) := by positivity
    obtain ⟨r,hr,hr',heq⟩ := resolve_locations T hd
    obtain ⟨h1,h2⟩ := le_min_iff.mp hr'
    obtain ⟨h3,h4⟩ := le_min_iff.mp h1
    let B := 1/r^2
    have hb : 1 ≤ B := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hb' : 1/B = r^2 := by simp [B]
    refine ⟨r,B,hr,h4,hb,hb'.le,?_⟩
    have hh := (hu r hr.le B hb).2
    rw [hb',heq,hz] at hh
    have ha := (le_div_iff₀ (by positivity : 0 < 4*K)).mp h2
    change tieMean T < ε/2 at hs
    linarith only [hh,mul_le_mul_of_nonneg_right ha hr.le,mul_lt_mul_of_pos_left hs hr,
      mul_nonneg hr.le (tieMean_nonneg T)]

theorem dyadicGUE2_iff_pcc_highTieUpper :
    DyadicGUE2 ↔ PositiveGapPCC ∧ HighTieUpper := by
  rw [highTieUpper_iff,dyadicGUE2_iff_pcc_and_ties]

end RiemannResearch.Analysis.ExactDyadicUnfolding
