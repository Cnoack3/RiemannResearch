import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryAveragePrimeMiddle
import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryWindowTranslationLoss
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# A signed prime comparison on every finite block of doubling widths

The weights are proportional to width after normalizing the integrated mass
by the bulk prediction r²/2. In that normalization the initial energy
costs a factor 2⁻ᴺ. The estimate is uniform in the initial width above one,
and keeps the boundary cost even for chains comparable to the height.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap ActualZeroOrdinate

/-- Sum before taking any positive parts. The final width is not sampled. -/
def signedBlock (T a : ℝ) (N : ℕ) :=
  (∑ j ∈ Finset.range N, 2*(averagePrimeMiddle T (gapWidth a j) -
    middleIntegral T (gapWidth a j))/gapWidth a j) / gapWidth a N

/-- Positive correction omitted by replacing the determinant by the bulk intensity. -/
def primeBlockLoss (T a : ℝ) (N : ℕ) :=
  (∑ j ∈ Finset.range N, (copyIntensity T^2*gapWidth a j -
    2*averagePrimeMiddle T (gapWidth a j)/gapWidth a j)) / gapWidth a N

theorem primeBlockLoss_nonneg {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (N : ℕ) :
    0 ≤ primeBlockLoss T a N := by
  refine div_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr ?_)
    (gapWidth_pos ha N).le
  apply (div_le_iff₀ (gapWidth_pos ha j)).mpr
  linarith only [averagePrimeMiddle_square ht (gapWidth_pos ha j).le]

theorem middleIntegral_telescope {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    2*middleIntegral T r/r =
      (2*r)*windowRatio T (2*r) - r*windowRatio T r := by
  have h := middleIntegral_ratio ht hr
  calc
    _ = r * (2*middleIntegral T r/r^2) := by field_simp
    _ = _ := by rw [h]; ring

theorem signedBlock_identity {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (N : ℕ) :
    signedBlock T a N + primeBlockLoss T a N =
      (windowRatio T a - copyIntensity T^2) / (2:ℝ)^N -
      (windowRatio T (gapWidth a N) - copyIntensity T^2) := by
  let f := fun j => gapWidth a j * (windowRatio T (gapWidth a j) - copyIntensity T^2)
  have he (j : ℕ) :
      2*(averagePrimeMiddle T (gapWidth a j)-middleIntegral T (gapWidth a j))/gapWidth a j +
        (copyIntensity T^2*gapWidth a j - 2*averagePrimeMiddle T (gapWidth a j)/gapWidth a j)
        = f j - f (j+1) := by
    unfold f
    rw [gapWidth_succ,mul_sub,sub_div,middleIntegral_telescope ht (gapWidth_pos ha j)]
    ring
  rw [signedBlock,primeBlockLoss,← add_div,← Finset.sum_add_distrib]
  simp_rw [he]
  rw [sum_drops]
  unfold f
  rw [gapWidth_zero]
  unfold gapWidth
  field_simp

theorem signedBlock_upper {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (N : ℕ) :
    signedBlock T a N + primeBlockLoss T a N ≤
      (windowRatio T a - copyIntensity T^2) / (2:ℝ)^N +
        copyIntensity T^2 * gapWidth a N / (unfoldedLength T + gapWidth a N) := by
  have hr := gapWidth_pos ha N
  have hd := unfoldedLength_pos ht
  have he : copyIntensity T^2 / (1+gapWidth a N/unfoldedLength T) =
      copyIntensity T^2 - copyIntensity T^2 * gapWidth a N /
        (unfoldedLength T+gapWidth a N) := by
    field_simp
    ring
  have h := windowRatio_floor ht hr
  rw [he] at h
  rw [signedBlock_identity ht ha]
  linarith only [h]

theorem signedBlock_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 1 ≤ a → ∀ N : ℕ,
      signedBlock T a N ≤ C/(2:ℝ)^N + 2*gapWidth a N/unfoldedLength T := by
  obtain ⟨C,hc,h⟩ := windowRatio_uniform
  have hv : Tendsto (fun T => copyIntensity T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  refine ⟨C,hc,?_⟩
  filter_upwards [h,(hv.pow 2).eventually_le_const (by norm_num : (1:ℝ)^2 < 2),
    eventually_gt_atTop (1:ℝ)] with T hu hn ht
  intro a ha N
  have hp := zero_lt_one.trans_le ha
  have hr := gapWidth_pos hp N
  have hd := unfoldedLength_pos ht
  refine le_trans (le_add_of_nonneg_right (primeBlockLoss_nonneg ht hp N))
    ((signedBlock_upper ht hp N).trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right ((sub_le_self _ (sq_nonneg _)).trans
      (hu a ha)) (by positivity)
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn hr.le)
      (by positivity : 0 ≤ unfoldedLength T + gapWidth a N)).trans
      (div_le_div_of_nonneg_left (by positivity) hd (le_add_of_nonneg_right hr.le))

/-- A vanishing signed upper error whenever the chain grows and the final
width is sublinear in the unfolded height. Both parameters may move. -/
theorem signedBlock_vanishing {a : ℝ → ℝ} {N : ℝ → ℕ}
    (ha : ∀ᶠ T in atTop, 1 ≤ a T) (hn : Tendsto N atTop atTop)
    (hr : Tendsto (fun T => gapWidth (a T) (N T) / unfoldedLength T) atTop (𝓝 0)) :
    Tendsto (fun T => max (signedBlock T (a T) (N T)) 0) atTop (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := signedBlock_uniform
  have hu := ((tendsto_const_nhds (x := C)).div_atTop
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hn)).add (hr.const_mul 2)
  simp only [Function.comp_def,mul_zero,zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => le_max_right _ _
  · filter_upwards [h,ha,eventually_gt_atTop (1:ℝ)] with T hb hx ht
    have hd := unfoldedLength_pos ht
    have hp := gapWidth_pos (zero_lt_one.trans_le hx) (N T)
    refine max_le ?_ (by positivity)
    rw [← mul_div_assoc]
    exact hb _ hx _

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.signedBlock_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedBlock_identity

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.signedBlock_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedBlock_vanishing

end RiemannResearch.Analysis.MontgomeryPrimeTrace
