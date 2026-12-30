import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSamplePositive
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The positive-part criterion for the actual labelled zeta ordinates

Source: *Mellin sampling at zeta ordinates*, page 8, theorem (D).
The signed estimate is deduced from the Gaussian comparison of theorem B.
Among the sign inputs of theorem C only the small-value estimate is used.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow ActualZeroOrdinate
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.MellinSamplePositive


/-- The original criterion (9) has zero tolerance. -/
def zeroPass (s : Finset Center) (u : ℝ) : Prop :=
  limsup (fun T => discrepancy s T u) atTop ≤ 0

def criterion503 : Prop :=
  ∀ s : Finset Center, 0.503 ≤ limsup (fraction (zeroPass s)) atTop

def AllSigns : Prop := ∀ s : Finset Center, ∀ P : Law, P ≠ target s → SignInputs (gap P (target s))

theorem criterion503_of_unit (rh : RiemannHypothesis) (h : UnitLimit ordinarySine) :
    criterion503 := by
  intro s
  have hp (u : ℝ) : zeroPass s u := (discrepancy_tendsto rh h s u).limsup_eq.le
  rw [(all_pass hp).limsup_eq]
  norm_num

theorem criterion_of_503 (h : criterion503) : criterion := by
  classical
  intro s
  refine ⟨1, one_pos, le_trans (by norm_num : (0.50000019 : ℝ) ≤ 0.503) ((h s).trans ?_)⟩
  have hb : ∀ᶠ R in atTop, fraction (pass s 1) R ≤ 1 := by
    filter_upwards [eventually_ge_atTop (ordinate 0)] with R hR
    have hn : (0:ℝ) < Ncount 0 R := by exact_mod_cast (ordinate_le_iff_count 0 R).mp hR
    rw [fraction, div_le_iff₀ hn, one_mul]
    exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_range (Ncount 0 R)).le)
  refine limsup_le_limsup (Eventually.of_forall fun R => ?_)
    (isCoboundedUnder_le_of_le _ (fraction_nonneg _)) (isBoundedUnder_of_eventually_le hb)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hle, hz⟩ := (mem_hits _ _ j).mp hj
  exact (mem_hits _ _ j).mpr ⟨hle, le_trans hz (Real.exp_pos _).le⟩

theorem unit_iff_criterion (rh : RiemannHypothesis) (hi : AllSigns) :
    UnitLimit ordinarySine ↔ criterion :=
  ⟨criterion_of_unit rh, unit_of_criterion rh MellinSampleGaussian.shift_bounds.1 hi⟩

theorem unit_iff_503 (rh : RiemannHypothesis) (hi : AllSigns) :
    UnitLimit ordinarySine ↔ criterion503 :=
  ⟨criterion503_of_unit rh, fun h => (unit_iff_criterion rh hi).mpr (criterion_of_503 h)⟩

def labelledGap (s : Finset Center) (Z : Law) (j : ℕ) :=
  gap Z (target s) (ordinate j)

def actualPositive (s : Finset Center) (R : ℝ) :=
  positivePart ordinate (labelledGap s ∘ actualLaw s) R

theorem signedEstimate_of_comparison
    (h : MellinSampleGaussian.GaussianComparison ordinate) (s : Finset Center) :
    SignedEstimate ordinate (labelledGap s ∘ actualLaw s) := by
  obtain ⟨K, c, hK, hc, h⟩ := MellinSampleGaussian.signed_average_decay h
  refine ⟨K+1, c, by linarith, hc, ?_⟩
  filter_upwards [h] with R hR T
  have ht := hR (actualLaw s T : Measure unitInterval) (target s : Measure unitInterval)
    (by infer_instance) (by infer_instance)
  unfold avg
  rw [div_eq_inv_mul]
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) (Real.exp_pos _).le)

/-- The count and summation inputs to (D). -/
structure PositiveInputs : Prop where
  comparison : MellinSampleGaussian.GaussianComparison ordinate
  summable : ∀ R : ℝ, 0 < R → Summable (MellinSamplePositive.weight ordinate R)
  count_pos : ∀ᶠ R : ℝ in atTop, 0 < (Ncount 0 R : ℝ)
  small : ∀ s : Finset Center, ∀ P : Law, P ≠ target s →
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fraction (fun u => |gap P (target s) u| ≤ Real.exp (-ε * u))) atTop (𝓝 0)
  mass_ratio : Tendsto
    (fun R => MellinSamplePositive.mass ordinate R / (Ncount 0 R : ℝ)) atTop (𝓝 0)
  count_ratio : ∀ ε : ℝ, 0 < ε → ε < 1/2 → Tendsto
    (fun R => (Ncount 0 ((1-ε)*R) : ℝ) / (Ncount 0 R : ℝ)) atTop (𝓝 (1-ε))

theorem actual_large_samples (h : PositiveInputs) (s : Finset Center)
    (P : Law) (hne : P ≠ target s) :
    LargeSamples ordinate (labelledGap s P) := by
  refine largeSamples_of_density (N := Ncount 0) ?_ h.count_pos h.mass_ratio h.count_ratio ?_
  · intro R _ j
    rw [ordinate_le_iff_count]
  · intro ε hε
    let p := fun u => |gap P (target s) u| ≤ Real.exp (-ε * u)
    exact ⟨hits p, h.small s P hne ε hε,
      fun R _ j hj hv => (mem_hits p R j).mpr ⟨hj, hv⟩⟩

/-- Theorem (D) applied to the actual unit reading laws. -/
theorem actual_positive_dichotomy (h : PositiveInputs) (s : Finset Center) :
    (Tendsto (actualLaw s) atTop (𝓝 (target s)) ∧ ∀ R : ℝ, 0 < R → actualPositive s R = 0) ∨
    (¬ Tendsto (actualLaw s) atTop (𝓝 (target s))) ∧
      (∀ᶠ R in atTop, 0 < actualPositive s R) ∧
      Tendsto (fun R => Real.log (actualPositive s R) / R) atTop (𝓝 0) :=
  dichotomy (G := labelledGap s) (P := actualLaw s) (Q := target s)
    h.summable (fun j => continuous_gap (target s) (ordinate j)) (fun _ => sub_self _)
    (fun Z j => gap_bound Z (target s) (ordinate j))
    (signedEstimate_of_comparison h.comparison s) (actual_large_samples h s)

/-- Decay on one unbounded set of centers per probe suffices for UnitLimit. -/
theorem unit_iff_cofinal_positive (rh : RiemannHypothesis) (h : PositiveInputs) :
    UnitLimit ordinarySine ↔ ∀ s : Finset Center, ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∃ᶠ R in atTop, actualPositive s R ≤ C * Real.exp (-d*R) := by
  constructor
  · intro hu s
    refine ⟨1, 1, one_pos, one_pos, Eventually.frequently ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hz : actualPositive s R = 0 :=
      positivePart_eq_zero (Δ := labelledGap s ∘ actualLaw s) (h.summable R hR)
        (fun T j => gap_bound (actualLaw s T) (target s) (ordinate j))
        (fun j => discrepancy_tendsto rh hu s (ordinate j))
    rw [hz, one_mul]
    exact (Real.exp_pos _).le
  · intro hh
    apply unit_of_laws rh
    intro s
    exact (law_limit_iff_cofinal_bound (G := labelledGap s) (P := actualLaw s) (Q := target s)
      h.summable (fun j => continuous_gap (target s) (ordinate j))
      (fun _ => sub_self _) (fun Z j => gap_bound Z (target s) (ordinate j))
      (signedEstimate_of_comparison h.comparison s) (actual_large_samples h s)).mpr (hh s)

end RiemannResearch.Analysis.UnitProbe.MellinSampling
