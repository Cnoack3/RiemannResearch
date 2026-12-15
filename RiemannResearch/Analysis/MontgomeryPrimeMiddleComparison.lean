import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryMiddleAverage
import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryPrimePairDeterminant
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Tactic

/-!
# A positive prime comparison on the middle interval

Match the finite unnormalised prime measure to the actual zero
intensity. The sum of the relative shortages against this arithmetic
prediction is bounded on every dyadic chain in the unfolded prefix.
This leaves open the disappearance of each fixed-width shortage.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap ActualZeroOrdinate

def middlePrime (T r : ℝ) :=
  copyIntensity T^2 * ((∫ u in r..2*r, primePairDeterminant T u) / probeDiagonalMass T^2)

theorem middlePrime_eq (T r : ℝ) :
    middlePrime T r = copyIntensity T^2 *
      ((r*probeDiagonalMass T^2 - (primeProbeEnergy T (2*r) - primeProbeEnergy T r)) /
        probeDiagonalMass T^2) := by
  have hc : Continuous (primePairDeterminant T) := by
    unfold primePairDeterminant primeFourierProbe
    fun_prop
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 r (μ := volume)) (hc.intervalIntegrable r (2*r))
  rw [integral_primePairDeterminant,integral_primePairDeterminant] at hi
  have he : (∫ u in r..2*r, primePairDeterminant T u) =
      r*probeDiagonalMass T^2 - (primeProbeEnergy T (2*r) - primeProbeEnergy T r) := by
    linarith only [hi]
  rw [middlePrime,he]

theorem middlePrime_bounds {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    0 ≤ middlePrime T r ∧ middlePrime T r ≤ copyIntensity T^2*r := by
  have hab : r ≤ 2*r := by linarith
  have hc : Continuous (primePairDeterminant T) := by
    unfold primePairDeterminant primeFourierProbe
    fun_prop
  have h0 := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    hab (primePairDeterminant_nonneg ht)
  have h1 := intervalIntegral.integral_mono_on (μ := volume)
    hab (hc.intervalIntegrable r (2*r)) (g := fun _ => probeDiagonalMass T^2)
    intervalIntegrable_const
    (fun u _ => sub_le_self _ (sq_nonneg ‖primeFourierProbe T u‖))
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*r-r=r by ring] at h1
  refine ⟨mul_nonneg (sq_nonneg _) (div_nonneg h0 (sq_nonneg _)),
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  by_cases he : probeDiagonalMass T = 0
  · simp [he,hr]
  exact (div_le_iff₀ (sq_pos_of_ne_zero he)).mpr h1

theorem middlePrime_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => middlePrime T r) atTop (𝓝 (middleModel r)) := by
  have hc : Tendsto (fun T => copyIntensity T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  have h := (hc.pow 2).mul ((normalized_primePairMass_tendsto
    (show 0 ≤ 2*r by positivity)).sub (normalized_primePairMass_tendsto hr.le))
  rw [one_pow,one_mul] at h
  apply h.congr
  intro T
  simp only [middlePrime_eq,integral_primePairDeterminant,← sub_div]
  ring

def primeShortage (T r : ℝ) := max ((middlePrime T r - middleMass T r)/r) 0

theorem primeShortage_le {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    primeShortage T r ≤ middleShortage T r := by
  refine max_le_max ?_ le_rfl
  rw [sub_div]
  exact sub_le_sub ((div_le_iff₀ hr).mpr (middlePrime_bounds ht hr.le).2) le_rfl

theorem primeShortage_chain {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (N : ℕ) :
    ∑ n ∈ Finset.range N, primeShortage T (gapWidth a n) ≤
      10*windowRatio T a + 4*copyIntensity T^2*(gapWidth a N-a)/unfoldedLength T :=
  (Finset.sum_le_sum fun n _ => primeShortage_le ht (gapWidth_pos ha n)).trans
    (middleShortage_chain ht ha N)

theorem primeShortage_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 1 ≤ a → ∀ N : ℕ,
      gapWidth a N ≤ unfoldedLength T →
      ∑ n ∈ Finset.range N, primeShortage T (gapWidth a n) ≤ C := by
  obtain ⟨C,hc,h⟩ := middleShortage_uniform
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hu ht
  intro a ha N hn
  exact (Finset.sum_le_sum fun n _ => primeShortage_le ht
    (gapWidth_pos (one_pos.trans_le ha) n)).trans (hu a ha N hn)

def PrimeMiddleLower : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    middlePrime T q ≤ middleMass T q + ε

theorem primeMiddleLower_iff : PrimeMiddleLower ↔ MiddleLower := by
  constructor
  · intro h q hq ε he
    have hs := middlePrime_tendsto (show (0:ℝ) < q by exact_mod_cast hq)
    filter_upwards [h q hq _ (half_pos he),
      hs.eventually_const_le (sub_lt_self _ (half_pos he))] with T ht hb
    linarith only [ht,hb]
  intro h q hq ε he
  have hs := middlePrime_tendsto (show (0:ℝ) < q by exact_mod_cast hq)
  filter_upwards [h q hq _ (half_pos he),
    hs.eventually_le_const (lt_add_of_pos_right _ (half_pos he))] with T ht hb
  linarith only [ht,hb]

theorem positiveGapPCC_iff_primeMiddle (hf : FujiiArgumentIncrementUpper) :
    PositiveGapPCC ↔ PrimeMiddleLower :=
  (positiveGapPCC_iff_middleLower hf).trans primeMiddleLower_iff.symm

end RiemannResearch.Analysis.MontgomeryPrimeTrace
