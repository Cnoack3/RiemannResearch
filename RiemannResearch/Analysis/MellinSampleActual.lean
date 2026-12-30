import RiemannResearch.Analysis.MellinSampleNormalization
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleWindowDecay
import RiemannResearch.Analysis.MellinSamplePositiveApplication
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSampleDecay
import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.AriasRodgersHeightCondition

/-!
# Mellin sampling on the actual labelled zeta ordinates

Source: *Mellin sampling at zeta ordinates*, pages 1, 4, 8 and 9.
For the tail transfer a subexponential bound on adjacent Gaussian masses
suffices. We obtain the needed bound from ordinary macroscopic counts.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis
open AriasRodgersHeight PoissonWindow ActualZeroOrdinate
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm
namespace MellinSamplePositive

theorem mass_scaled {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R => mass ordinate (x*R) / (Ncount 0 R : ℝ)) atTop (𝓝 0) := by
  have h := (mass_ratio.comp (tendsto_id.const_mul_atTop hx)).mul (count_ratio hx.le)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [(tendsto_id.const_mul_atTop hx).eventually
    (count_atTop.eventually (eventually_gt_atTop 0))] with R hR
  change 0 < (Ncount 0 (x*R) : ℝ) at hR
  change mass ordinate (x*R) / (Ncount 0 (x*R) : ℝ) * _ = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ hR.ne']

theorem adjacent_masses : ∀ᶠ R : ℝ in atTop,
    mass ordinate (R/2) + mass ordinate (2*R) ≤ 1 * Real.exp (R/16) * mass ordinate R := by
  have ht := ((mass_scaled (x := 1/2) (by norm_num)).add
    (mass_scaled (x := 2) (by norm_num))).add (count_ratio (x := 15/16) (by norm_num))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) + 0 + 15/16 < 1)),
    count_atTop.eventually (eventually_gt_atTop 0), eventually_gt_atTop (0 : ℝ)] with R h hN hR
  change mass ordinate (1/2*R) / (Ncount 0 R : ℝ) + mass ordinate (2*R) / (Ncount 0 R : ℝ) +
    (Ncount 0 (15/16*R) : ℝ) / (Ncount 0 R : ℝ) < 1 at h
  rw [show 1/2*R = R/2 by ring, ← add_div, ← add_div] at h
  rw [div_lt_iff₀ hN, one_mul] at h
  let s := Finset.range (Ncount 0 R) \ Finset.range (Ncount 0 (15/16*R))
  have hs : mass ordinate (R/2) + mass ordinate (2*R) ≤ (s.card : ℝ) := by
    have hcover : Finset.range (Ncount 0 R) ⊆ s ∪ Finset.range (Ncount 0 (15/16*R)) := by
      intro j hj
      by_cases hj' : j ∈ Finset.range (Ncount 0 (15/16*R))
      · exact Finset.mem_union_right _ hj'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)
    have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Finset.card_range, Finset.card_range] at hcard
    have hc : (Ncount 0 R : ℝ) ≤ s.card + (Ncount 0 (15/16*R) : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [one_mul]
  refine hs.trans ?_
  have hmul : (s.card : ℝ) * Real.exp (-R/16) ≤ mass ordinate R := by
    calc
      _ = ∑ _j ∈ s, Real.exp (-R/16) := by simp
      _ ≤ ∑ j ∈ s, weight ordinate R j := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [s, Finset.mem_sdiff, Finset.mem_range, ← ordinate_le_iff_count] at hj
        rw [show -R / 16 = -(1/16)*R by ring]
        exact weight_lower hR (by norm_num) (abs_le.mpr (by constructor <;> linarith [hj.1, hj.2]))
      _ ≤ _ := (weight_sum R hR).sum_le_tsum _ (fun j _ => (weight_pos _ _ _).le)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm] at hmul
  exact hmul

end MellinSamplePositive

namespace UnitProbe.MellinSampling
open MellinSamplePositive

/-- The analytic estimate used in (B), specialized to the actual
positive ordinates. -/
theorem comparison_of_guinand_weil (h : MellinSampleGaussian.GuinandWeilEnvelope) :
    MellinSampleGaussian.GaussianComparison ordinate :=
  MellinSampleGaussian.actual_comparison
    (MellinSampleGaussian.bound_of_envelope label_positive exp_label_sum h)

theorem actual_signed (h : MellinSampleGaussian.GuinandWeilEnvelope) (s : Finset Center) :
    SignedEstimate ordinate (fun T j => discrepancy s T (ordinate j)) :=
  signedEstimate_of_comparison (comparison_of_guinand_weil h) s

theorem of_signs (hc : MellinSampleGaussian.GaussianComparison ordinate)
    (hs : AllSigns) : PositiveInputs where
  comparison := hc
  summable := weight_sum
  count_pos := count_atTop.eventually (eventually_gt_atTop 0)
  small := fun s P hn => (hs s P hn).small
  mass_ratio := mass_ratio
  count_ratio := fun ε _ he => count_ratio (by linarith)

/-- Use the original reading itself in each expectation. Only the translated
Poisson field and the geometric hole events enter as auxiliary data. -/
def fieldOf {Ω : Type} [MeasurableSpace Ω] (X : ℝ → Readings Ω) (s : Finset Center)
    (H : ℝ → Ω → ℝ → ℝ) (holes : ℝ → ℝ → Set Ω) : MellinSampleDecay.Field Ω where
  μ T := (X T).μ
  Y T ω := product s ((X T).sample ω)
  H := H
  hole := holes

def fieldEstimates {Ω : Type} [MeasurableSpace Ω] (X : ℝ → Readings Ω) (s : Finset Center) :=
  ∃ H holes C a β, (fieldOf X s H holes).Estimates C a β

def Individual (s : Finset Center) : Prop :=
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ᶠ u : ℝ in atTop,
    limsup (fun T => |discrepancy s T u|) atTop ≤
      B * Real.exp (-c * MellinSampleDecay.rate (Real.log u))

theorem actual_individual {s : Finset Center} (hx : fieldEstimates heights s)
    (hy : fieldEstimates (fun _ => readings sineCloud ordinarySine) s) :
    Individual s := by
  obtain ⟨H, holes, C, a, β, hx⟩ := hx
  obtain ⟨H', holes', C', a', β', hy⟩ := hy
  obtain ⟨B,c,hB,hc,h⟩ := MellinSampleDecay.individual_samples _ _ hx hy
  refine ⟨B,c,hB,hc,?_⟩
  filter_upwards [h] with u hu
  refine le_trans (le_of_eq (limsup_congr ?_)) hu
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [discrepancy_eq s hT u]
  rfl

theorem empty_discrepancy (T u : ℝ) : discrepancy ∅ T u = 0 := by
  by_cases h : 0 < T
  · rw [discrepancy_eq ∅ h]
    have aux {Ω : Type} [MeasurableSpace Ω] (X : Readings Ω) (hX : IsProbabilityMeasure X.μ) :
        X.avg ((probe u).comp (scalar ∅)) =
          Real.cos (u * Real.log (Real.exp (4 * Real.pi) + 1)) := by
      letI := hX
      change MellinSampleDecay.sample X.μ (fun ω => product ∅ (X.sample ω)) u = _
      simp only [product_apply, Finset.prod_empty]
      exact MellinSampleDecay.sample_empty _ _
    rw [aux _ (heights_probability h), aux _ (by
      change IsProbabilityMeasure (ordinarySine : Measure Config)
      infer_instance), sub_self]
  · simp [discrepancy, actualLaw, h, gap]

theorem actual_window_decay {s : Finset Center} (h : Individual s) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      actualPositive s R ≤ B * Real.exp (-c * MellinSampleDecay.rate (Real.log R)) := by
  obtain ⟨B,c,hB,hc,hA⟩ := h
  refine ⟨2*B + 2*1, min (c/2) (1/16), by positivity, by positivity, ?_⟩
  exact positivePart_decay (Δ := discrepancy s) (fun i => (label_positive i).le)
    label_atTop weight_sum one_pos adjacent_masses (fun T i => gap_bound _ _ _) hB hc hA

end UnitProbe.MellinSampling
end RiemannResearch.Analysis
