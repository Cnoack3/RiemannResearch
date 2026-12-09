import RiemannResearch.Analysis.ReciprocalWeightedMarkedZeros
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Probability.ConditionalProbability

/-!
# Truncation and reflection of the reciprocal-square zero law

Conditioning on the positive occurrences through T gives the finite normalized law.
In the supremum-over-events convention its total variation error is exactly the
discarded probability. Horizontal reflection preserves the weights and gives zero
signed first moment. Source: the discrete conditioning and reflection computations.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23 ProbabilityTheory
open scoped Topology BigOperators ProbabilityTheory
namespace RiemannResearch.Analysis.ReciprocalWeightedZeros
open ActualZeroOrdinate

private theorem through_pos {T : ℝ} (h : 0 < Ncount 0 T) :
    0 < pmf.toMeasure (through T : Set PositiveCopies) := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp ((card_through T).symm ▸ h)
  exact (atom_pos c).trans_le (measure_mono (Set.singleton_subset_iff.mpr hc))

def cutoffLaw (T : ℝ) (h : 0 < Ncount 0 T) : ProbabilityMeasure PositiveCopies :=
  ⟨cond pmf.toMeasure (through T), cond_isProbabilityMeasure (through_pos h).ne'⟩

/-- Supremum over events of the absolute change in probability, attained on the omitted set. -/
theorem cutoff_totalVariation (T : ℝ) (hT : 0 < Ncount 0 T) :
    IsGreatest (Set.range fun V : Set PositiveCopies =>
      |(cutoffLaw T hT : Measure PositiveCopies).real V - pmf.toMeasure.real V|)
      (tailMass T / W) := by
  let μ := pmf.toMeasure
  let S : Set PositiveCopies := ↑(through T)
  have hs : MeasurableSet S := MeasurableSet.of_discrete
  have htail : μ.real Sᶜ = tailMass T / W := by
    have he : Sᶜ = {c | T < height c} := by
      ext c
      simp [S, mem_through]
    rw [he, Measure.real, tail_probability, ENNReal.toReal_ofReal]
    exact div_nonneg (tailMass_nonneg T) W_pos.le
  rw [← htail]
  constructor
  · refine ⟨Sᶜ, ?_⟩
    have he : (cond μ S) Sᶜ = 0 := by simp [cond_apply hs]
    change |((cond μ S) Sᶜ).toReal - μ.real Sᶜ| = μ.real Sᶜ
    simp [he, abs_of_nonneg measureReal_nonneg]
  · rintro _ ⟨V, rfl⟩
    let P := (cond μ S).real V
    let Q := (cond μ Sᶜ).real V
    have he : P * μ.real S + Q * μ.real Sᶜ = μ.real V := by
      have h := congrArg ENNReal.toReal (cond_add_cond_compl_eq (t := V) hs μ)
      rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul] at h
      exact h
    have hsum := probReal_add_probReal_compl (μ := μ) hs
    have hdiff : P - μ.real V = (P - Q) * μ.real Sᶜ := calc
      _ = P * (μ.real S + μ.real Sᶜ) - (P * μ.real S + Q * μ.real Sᶜ) := by rw [he, hsum, mul_one]
      _ = _ := by ring
    have hP₀ : 0 ≤ P := measureReal_nonneg
    have hQ₀ : 0 ≤ Q := measureReal_nonneg
    have hP₁ : P ≤ 1 := measureReal_le_one
    have hQ₁ : Q ≤ 1 := measureReal_le_one
    change |P - μ.real V| ≤ μ.real Sᶜ
    rw [hdiff, abs_mul, abs_of_nonneg (measureReal_nonneg : 0 ≤ μ.real Sᶜ)]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩ : |P-Q| ≤ 1)
      measureReal_nonneg).trans_eq (one_mul _)

/-- Every map on the actual occurrence labels preserves null sets under inverse image. -/
theorem reroot_absolutelyContinuous (r : PositiveCopies → PositiveCopies) :
    pmf.toMeasure.map r ≪ pmf.toMeasure := by
  intro s hs
  have he : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
    intro c hc
    have h := (atom_pos c).trans_le (measure_mono (Set.singleton_subset_iff.mpr hc))
    exact h.ne' hs)
  simp [he]

/-- Reflection cancels the signed first moment at every height and in the full law. -/
theorem signed_first_moment_zero :
    (∫ c, (c.1.1.re - 1 / 2) ∂pmf.toMeasure) = 0 := by
  let g : ℂ → ℝ := fun z => (z.re - 1 / 2) * (1 / z.im ^ 2)
  have hb (c : PositiveCopies) : |c.1.1.re - 1 / 2| ≤ 1 / 2 :=
    (displacement_lt_half (mem_cutoff_iff_zeta.mpr ⟨c.1.property.1, height_pos c, le_rfl⟩)).le
  have hs : Summable fun c : PositiveCopies => g c.1.1 := by
    apply Summable.of_norm_bounded (g := fun c => (1/2 : ℝ) * weight c)
      (weight_summable.mul_left _)
    intro c
    change ‖(c.1.1.re - 1 / 2) * weight c‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (weight_pos c)]
    exact mul_le_mul_of_nonneg_right (hb c) (weight_pos c).le
  have hfinite (T : ℝ) : ∑ c ∈ through T, g c.1.1 = 0 := by
    rw [sum_through T g]
    have h := realSum_reflect T g
    have he : (fun z => g (reflect z)) = (fun z => -g z) := by
      funext z
      simp only [g, reflect_re, reflect_im]
      ring
    rw [he, realSum, realSum] at h
    simp only [mul_neg, Finset.sum_neg_distrib] at h
    change ∑ z ∈ cutoff T, (zeroMult z : ℝ) * g z = 0
    linarith
  have hz : (∑' c : PositiveCopies, g c.1.1) = 0 := by
    apply tendsto_nhds_unique (hs.hasSum.comp tendsto_through)
    change Tendsto (fun T : ℝ => ∑ c ∈ through T, g c.1.1) atTop (𝓝 0)
    simp only [hfinite]
    exact tendsto_const_nhds
  have hi : Integrable (fun c : PositiveCopies => c.1.1.re - 1 / 2) pmf.toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (1/2)
      (ae_of_all _ fun c => by simpa only [Real.norm_eq_abs] using hb c)
  rw [pmf.integral_eq_tsum _ hi]
  calc
    _ = ∑' c : PositiveCopies, g c.1.1 / W := by
      apply tsum_congr
      intro c
      rw [pmf_apply, ENNReal.toReal_ofReal (div_nonneg (weight_pos _).le W_pos.le), smul_eq_mul]
      unfold g weight height
      ring
    _ = 0 := by rw [tsum_div_const, hz, zero_div]

#print axioms cutoff_totalVariation
#print axioms signed_first_moment_zero

end RiemannResearch.Analysis.ReciprocalWeightedZeros
