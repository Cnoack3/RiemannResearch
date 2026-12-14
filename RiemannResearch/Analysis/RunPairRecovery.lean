import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunRiseSaving
import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Recovering a leading zero from upward jumps at adjacent slopes

A positive leader that occurs twice maximizes at all intermediate slopes.
A change therefore retires one zero. Charge these changes separately
from the two-position exceptions on either side of each slope pair.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- The same positive mode attains the two adjacent maxima. -/
def sharedPeak (j : ℕ) : Prop :=
  ∃ z ∈ modes j, 0 < rate j z ∧ rate j z = slopeRate j ∧
    rate (j+1) z = slopeRate (j+1)

private theorem rate_global {i : ℕ} (hi : 4 ≤ i) {T : ℝ} {w : ℂ}
    (hw : w ∈ cutoff T) : rate i w ≤ slopeRate i := by
  have hp : 0 < i := by omega
  have hp' : 0 < (i:ℝ) := by positivity
  have hl := riseSaving_le_line hi hw
  rw [savingLine_eq w hp] at hl
  apply le_of_mul_le_mul_right _ hp'
  rcases riseSaving_attained i with he | ⟨z,hz,he⟩
  · linarith only [hl,he,mul_nonneg (slopeRate_nonneg i) hp'.le]
  · rw [savingLine_eq z hp] at he
    linarith only [hl,he,mul_le_mul_of_nonneg_right (rate_le_slopeRate hz) hp'.le]

private theorem rate_affine (z : ℂ) {j : ℕ} (hj : 0 < j) :
    (j:ℝ) * rate j z = (j:ℝ) * (z.re - 1/2) + (z.re^2-z.im^2-1/4)/4 := by
  unfold rate
  field_simp

private theorem peak_of_repeat {i j : ℕ} (hi : 4 ≤ i) (hij : i < j) {z : ℂ}
    (ha : FirstLeader i z) (hb : FirstLeader j z) (hp : 0 < rate i z) (hp' : 0 < rate j z) :
    sharedPeak i := by
  have hz := slopeRate_le hp.le ha.2.1
  have h₁ : 0 < i := by omega
  have h₂ : 0 < i+1 := by omega
  have h₃ : 0 < j := by omega
  have ht : z ∈ modes (i+1) := by
    obtain ⟨hx,hy,hh⟩ := mem_cutoff.mp ha.1
    exact mem_cutoff.mpr ⟨hx,hy,hh.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ i)) (by norm_num))⟩
  have hn : 0 < rate (i+1) z := by
    have hu := rate_affine z h₂
    rw [Nat.cast_succ] at hu
    have hv := hp.trans (rate_lt hi ha.1)
    have hh := mul_pos (show 0 < (i:ℝ) by positivity) hp
    apply pos_of_mul_pos_right _ (show 0 ≤ (i:ℝ)+1 by positivity)
    linarith only [hu,hv,hh,rate_affine z h₁]
  refine ⟨z,ha.1,hp,le_antisymm (rate_le_slopeRate ha.1) hz,
    le_antisymm (rate_le_slopeRate ht) (slopeRate_le hn.le ?_)⟩
  intro w hw
  have h₀ := (rate_global hi hw).trans hz
  have hlast := (rate_global (show 4 ≤ j by omega) hw).trans (slopeRate_le hp'.le hb.2.1)
  have hh := rate_crossing z w h₁ h₂
  have hg := rate_crossing z w h₂ h₃
  have hl := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) i) (sub_nonpos.mpr h₀)
  have hr := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) (sub_nonpos.mpr hlast)
  by_contra! h
  have hm := mul_pos (show 0 < ((i+1:ℕ):ℝ) by positivity) (sub_pos.mpr h)
  rcases le_total w.re z.re with hle | hge
  · have hx := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_succ i) : (i:ℝ) ≤ ↑(i+1:ℕ)))
      (sub_nonpos.mpr hle)
    linarith only [hx,hh,hl,hm]
  · have hx := mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (show i+1 ≤ j by omega) : ((i+1:ℕ):ℝ) ≤ j))
      (sub_nonneg.mpr hge)
    linarith only [hx,hg,hr,hm]

open scoped Classical in
def switchBand (M : ℕ) : Finset ℕ :=
  (Finset.Ico M (M ^ 2)).filter (fun j => ¬ sharedPeak j)

/-- The number of changes costs only one count of the relevant zeros. -/
theorem switchBand_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((switchBand M).card:ℝ) ≤
      rightInclusiveCount (2 * (M:ℝ)) (1/2+b) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_first hb hd)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (4:ℕ)] with M hM h4
  let F := switchBand M
  let Z := (cutoff (2 * (M:ℝ))).filter (fun w : ℂ => 1/2+b ≤ w.re)
  have spec (i : ℕ) (hi : i ∈ F) : 4 ≤ i ∧ i ≤ M^2 ∧ ¬sharedPeak i ∧
      ∃ z, FirstLeader i z ∧ b < rate i z := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp h
    exact ⟨h4.trans hl,hu.le,h',hN i (hM.trans hl)⟩
  choose! z hz hp using fun i (hi : i ∈ F) => (spec i hi).2.2.2
  have hmem (i : ℕ) (hi : i ∈ F) : z i ∈ Z := by
    have h₁ := (hz i hi).1
    have h₂ := mode_height_of_pos_rate (spec i hi).1 (spec i hi).2.1 h₁ (hb.trans_lt (hp i hi))
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at h₂
    exact Finset.mem_filter.mpr ⟨h₂,by linarith only [hp i hi,rate_lt (spec i hi).1 h₁]⟩
  have diff (i j : ℕ) (hi : i ∈ F) (hj : j ∈ F) (hlt : i < j) : z i ≠ z j := by
    intro he
    have hj' := hz j hj
    have hr := hb.trans_lt (hp j hj)
    rw [← he] at hj' hr
    exact (spec i hi).2.2.1
      (peak_of_repeat (spec i hi).1 hlt (hz i hi) hj' (hb.trans_lt (hp i hi)) hr)
  have hF : F.card ≤ Z.card := by
    refine Finset.card_le_card_of_injOn z hmem ?_
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h => diff j i hj hi h he.symm)
      (le_of_not_gt fun h => diff i j hi hj h he)
  have hm : (Z.card : ℝ) ≤ rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
    have hm' : Z.card ≤ ∑ w ∈ Z, zeroMult w :=
      (Finset.card_eq_sum_ones _).le.trans (Finset.sum_le_sum fun _ hw =>
        multiplicity_pos (Finset.mem_filter.mp hw).1)
    refine (Nat.cast_le.mpr hm').trans_eq ?_
    rw [Nat.cast_sum, rightInclusiveCount, realSum]
    unfold Z
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp
  exact (Nat.cast_le.mpr hF).trans hm

/-- Ignore changes of maximizer and two-position exceptions at either endpoint. -/
def recoveryBand (M : ℕ) : Finset ℕ :=
  Finset.Ico M (M ^ 2) ∩ (switchBand M ∪ pairMissBand M ∪ (pairMissBand M).image Nat.pred)

theorem recoveryBand_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1/2) (hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < s) :
    Tendsto (fun M : ℕ => ((recoveryBand M).card:ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) := by
  have hsw : ∀ᶠ M : ℕ in atTop, ((switchBand M).card:ℝ) ≤
      3 * rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
    filter_upwards [switchBand_count hb hd] with M hm
    linarith only [hm,Nat.cast_nonneg (α := ℝ) (switchBand M).card]
  have hs := charged_power_zero hb switchBand hsw hu hq
  have hp := pairMissBand_power_zero hb hd hu hq
  have h := (hs.add hp).add hp
  rw [zero_add,zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards with M
  have hc : (recoveryBand M).card ≤
      (switchBand M).card + (pairMissBand M).card + (pairMissBand M).card := by
    unfold recoveryBand
    refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem recoveryBand_zero (hd : 0 < maximalDisplacement) :
    Tendsto (fun M : ℕ => ((recoveryBand M).card:ℝ) / (2*(M:ℝ))) atTop (𝓝 0) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 - (1/2+b))]
    linarith
  simpa only [Real.rpow_one] using recoveryBand_power_zero hb.le h₁ h₂ hq

def jumpBeta (j k l r : ℕ) : ℝ :=
  1/2 + (((j:ℝ)+1) * pairLog (j+1) l r - (j:ℝ) * pairLog j k r)

def jumpHeightSq (j k l r : ℕ) : ℝ :=
  (jumpBeta j k l r)^2 - 1/4 +
    4 * ((j:ℝ) * (jumpBeta j k l r - 1/2) - (j:ℝ) * pairLog j k r)

/-- Prime readings recover the same actual leading zero for all fixed choices
of the two progressions. The limit in r is taken at each fixed good slope. -/
theorem recover_leading_zero {M j : ℕ} (hM : 4 ≤ M) (hj : j ∈ Finset.Ico M (M ^ 2))
    (he : j ∉ recoveryBand M) :
    ∃ z ∈ modes j, 1/2 < z.re ∧ 0 < z.im ∧ rate j z = slopeRate j ∧
      rate (j+1) z = slopeRate (j+1) ∧ ∀ k l : ℕ,
        Tendsto (jumpBeta j k l) atTop (𝓝 z.re) ∧
        Tendsto (jumpHeightSq j k l) atTop (𝓝 (z.im^2)) := by
  classical
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
  have h4 := hM.trans hl
  have ho := fun h => he (Finset.mem_inter.mpr ⟨hj,h⟩)
  have h₁ : ¬ pairMiss j := fun hm => ho (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.le⟩,hm⟩)))
  have h₂ : ¬ pairMiss (j+1) := fun hm => ho (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨j+1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hm⟩,rfl⟩))
  have hpeak : sharedPeak j := by
    by_contra h
    exact ho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,h⟩)))
  obtain ⟨z,hz,hp,hz₀,hz₁⟩ := hpeak
  refine ⟨z,hz,by linarith only [hp,rate_lt h4 hz],(mem_cutoff.mp hz).2.1,hz₀,hz₁,?_⟩
  intro k l
  have ha := pairLog_tendsto h4 h₁ k
  have hb := pairLog_tendsto (show 4 ≤ j+1 by omega) h₂ l
  rw [← hz₀] at ha
  rw [← hz₁] at hb
  have hi := rate_affine z (show 0 < j by omega)
  have hi' := rate_affine z (show 0 < j+1 by omega)
  rw [Nat.cast_succ] at hi'
  have hβ : Tendsto (jumpBeta j k l) atTop (𝓝 z.re) := by
    have h := ((hb.const_mul ((j:ℝ)+1)).sub (ha.const_mul (j:ℝ))).const_add (1/2:ℝ)
    rw [show 1/2 + (((j:ℝ)+1)*rate (j+1) z - (j:ℝ)*rate j z) = z.re by
      linarith only [hi,hi']] at h
    exact h
  refine ⟨hβ,?_⟩
  have h := ((hβ.pow 2).sub_const (1/4:ℝ)).add
    ((((hβ.sub_const (1/2:ℝ)).const_mul (j:ℝ)).sub (ha.const_mul (j:ℝ))).const_mul 4)
  rw [show z.re^2 - 1/4 + 4 * ((j:ℝ)*(z.re-1/2) - (j:ℝ)*rate j z) = z.im^2 by
    linarith only [hi]] at h
  exact h

#print axioms switchBand_count
#print axioms recoveryBand_power_zero
#print axioms recoveryBand_zero
#print axioms recover_leading_zero
end RiemannResearch.Analysis.PrimeRuns
