import RiemannResearch.Analysis.ActualSineBonferroniError
import RiemannResearch.Analysis.AriasRodgersHeightCondition

/-!
# Bonferroni errors for compact probes of the physically translated zeros

We keep one weight per occurrence and use the actual dyadic height measure.
The reference probability law is specified by its weighted sine factorial
moments. No asymptotic coefficient match is assumed for the empirical law.
See Arias de Reyna and Rodgers, Theorem 2(i), https://arxiv.org/abs/2311.13441,
for the physical height convention.
-/

noncomputable section
open MeasureTheory Finset
namespace RiemannResearch.Analysis.WeightedFactorialTest
open DysonFourPoint

/-- Finite Bonferroni comparison between two laws of marks in the unit
interval, when the reference law realizes the weighted sine factorial
coefficients. For a probe g, Q is its mass and η is its normalized weight. -/
theorem probability_weighted_sine_bonferroni
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → List ℝ)
    (hw : ∀ s a, a ∈ w s → a ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ k, Integrable (fun s => coefficient (w s) k) μ)
    (hv : Integrable (fun s => survival (w s)) μ)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (v : Ξ → List ℝ)
    (hw' : ∀ s a, a ∈ v s → a ∈ Set.Icc (0 : ℝ) 1)
    (hc' : ∀ k, Integrable (fun s => coefficient (v s) k) ν)
    (hv' : Integrable (fun s => survival (v s)) ν)
    (η : ProbabilityMeasure ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hmodel : ∀ k : ℕ, (∫ s, coefficient (v s) k ∂ν) =
      Q^k / k.factorial * windowMean η k) (m : ℕ) :
    |(∫ s, survival (w s) ∂μ) - ∫ s, survival (v s) ∂ν| ≤
      (∑ i ∈ range (2*m), |(∫ s, coefficient (w s) (i+1) ∂μ) -
        Q^(i+1) / (i+1).factorial * windowMean η (i+1)|) +
      Q^(2*m) / (2*m).factorial := by
  have hzero (l : List ℝ) : coefficient l 0 = 1 := by cases l <;> rfl
  have he := finite_bonferroni_survival_error μ w hw hc hv ν v hw' hc' hv' m
  rw [Finset.sum_range_succ'] at he
  simp only [hzero, integral_const, probReal_univ, one_smul, sub_self, abs_zero,
    add_zero] at he
  simp only [hmodel] at he
  have hb : ‖windowMean η (2*m)‖ ≤ 1 := by
    unfold windowMean
    simpa using (norm_integral_le_of_norm_le
      (μ := Measure.pi (fun _ : Fin (2*m) => (η : Measure ℝ))) (integrable_const (1 : ℝ))
      (ae_of_all _ fun z => norm_sineGram_det_le_one z))
  apply he.trans
  apply add_le_add le_rfl
  exact mul_le_of_le_one_right (div_nonneg (pow_nonneg hQ _) (by positivity))
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb))

end RiemannResearch.Analysis.WeightedFactorialTest


open MeasureTheory Set Zeta23
namespace RiemannResearch.Analysis.AriasRodgersHeight
open ActualZeroOrdinate ThreePrimeFirstGap MontgomeryPositiveGap WeightedFactorialTest DysonFourPoint

/-- Both signs of all occurrence labels up to a physical height. -/
def weightLabels (T C : ℝ) : Finset ℤ :=
  let b := 2*T + C / unfoldingScale T
  (Finset.range (Ncount 0 b)).image Int.ofNat ∪
    (Finset.range (Ncount 0 b)).image Int.negSucc

/-- A single finite label list works at every center in the dyadic window. -/
theorem exists_weightLabels_cover {g : ℝ → ℝ} (hs : HasCompactSupport g) {T : ℝ} (hT : 1 < T) :
    ∃ C : ℝ, ∀ t ∈ Icc T (2*T), ∀ j : ℤ, g (scaledPosition T t j) ≠ 0 →
      j ∈ weightLabels T C := by
  have hcompact : IsCompact (tsupport g) := hs
  obtain ⟨C,hC⟩ := hcompact.isBounded.exists_norm_le
  refine ⟨C, fun t ht j hj => ?_⟩
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hx : scaledPosition T t j ∈ tsupport g := subset_closure hj
  have hi : |scaledPosition T t j| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC _ hx
  have hd : |signedOrdinate j - t| ≤ C / unfoldingScale T :=
    (le_div_iff₀ hL).mpr (by simpa [scaledPosition, abs_mul, abs_of_pos hL, mul_comm] using hi)
  let b := 2*T + C / unfoldingScale T
  have hb : |signedOrdinate j| ≤ b := calc
    _ = |(signedOrdinate j - t) + t| := by rw [sub_add_cancel]
    _ ≤ |signedOrdinate j - t| + |t| := abs_add_le _ _
    _ ≤ b := by
      rw [abs_of_nonneg (le_trans (by linarith : 0 ≤ T) ht.1)]
      dsimp [b]
      linarith [ht.2]
  cases j with
  | ofNat i =>
    have hu : |ordinate i| ≤ b := by simpa [signedOrdinate] using hb
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr ((ordinate_le_iff_count i b).mp ((le_abs_self _).trans hu)), rfl⟩)
  | negSucc i =>
    have hu : |ordinate i| ≤ b := by simpa [signedOrdinate] using hb
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr ((ordinate_le_iff_count i b).mp ((le_abs_self _).trans hu)), rfl⟩)

/-- One weight per occurrence label, including at coincident ordinates. -/
def physicalMarks (J : Finset ℤ) (g : ℝ → ℝ) (T t : ℝ) : List ℝ :=
  J.toList.map (fun j => g (scaledPosition T t j))

/-- Integrability for arbitrary measurable bounded marks on a finite list of labels. -/
theorem finite_mark_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p : ι → Ω → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j s, p j s ∈ Icc (0:ℝ) 1) (l : List ι) :
    (∀ k, Integrable (fun s => coefficient (l.map (fun j => p j s)) k) μ) ∧
      Integrable (fun s => survival (l.map (fun j => p j s))) μ := by
  have hc (L : List ι) (k : ℕ) :
      Measurable (fun s => coefficient (L.map (fun j => p j s)) k) ∧
      ∀ s, |coefficient (L.map (fun j => p j s)) k| ≤ (2:ℝ)^L.length := by
    induction L generalizing k with
    | nil => cases k <;> exact ⟨measurable_const, by simp [coefficient]⟩
    | cons j L ih =>
      cases k with
      | zero =>
        refine ⟨measurable_const, fun s => ?_⟩
        change |(1:ℝ)| ≤ 2 ^ (L.length + 1)
        rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      | succ k =>
        refine ⟨(ih (k+1)).1.add ((hp j).mul (ih k).1), fun s => ?_⟩
        let a := coefficient (L.map (fun j => p j s)) (k+1)
        let b := coefficient (L.map (fun j => p j s)) k
        have hp1 : |p j s| ≤ 1 := (abs_of_nonneg (hb j s).1).le.trans (hb j s).2
        change |a + p j s * b| ≤ (2:ℝ)^(L.length + 1)
        calc
          _ ≤ |a| + |p j s * b| := abs_add_le _ _
          _ ≤ (2:ℝ)^L.length + (2:ℝ)^L.length := by
            rw [abs_mul]
            exact add_le_add ((ih (k+1)).2 s)
              ((mul_le_of_le_one_left (abs_nonneg _) hp1).trans ((ih k).2 s))
          _ = _ := by rw [pow_succ]; ring
  have hv (L : List ι) :
      Measurable (fun s => survival (L.map (fun j => p j s))) ∧
      ∀ s, |survival (L.map (fun j => p j s))| ≤ 1 := by
    induction L with
    | nil => exact ⟨measurable_const, by simp [survival]⟩
    | cons j L ih =>
      refine ⟨(measurable_const.sub (hp j)).mul ih.1, fun s => ?_⟩
      change |(1 - p j s)* survival (L.map (fun j => p j s))| ≤ 1
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb j s).2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hb j s).1)).trans (ih.2 s)
  constructor
  · intro k
    exact (integrable_const ((2:ℝ)^l.length)).mono' (hc l k).1.aestronglyMeasurable
      (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs] using (hc l k).2 s)
  · exact (integrable_const (1:ℝ)).mono' (hv l).1.aestronglyMeasurable
      (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs] using (hv l).2 s)

/-- Physical-height specialization for a Borel probe of compact support. The model moment
identity concerns only the stationary reference law. The same cutoff C covers all centers
and all Bonferroni orders. -/
theorem physical_weighted_sine_error
    {g : ℝ → ℝ} (hg : Measurable g) (hs : HasCompactSupport g) (hb : ∀ x, g x ∈ Icc (0:ℝ) 1)
    {T : ℝ} (hT : 1 < T)
    {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (v : Ξ → List ℝ) (hw' : ∀ s a, a ∈ v s → a ∈ Icc (0:ℝ) 1)
    (hc' : ∀ k, Integrable (fun s => coefficient (v s) k) ν)
    (hv' : Integrable (fun s => survival (v s)) ν)
    (η : ProbabilityMeasure ℝ)
    (hmodel : ∀ k : ℕ, (∫ s, coefficient (v s) k ∂ν) =
      (∫ x, g x)^k / k.factorial * windowMean η k) :
    ∃ C : ℝ, (∀ t ∈ Icc T (2*T), ∀ j : ℤ, g (scaledPosition T t j) ≠ 0 → j ∈ weightLabels T C) ∧
      ∀ m : ℕ,
        |(∫ t, survival (physicalMarks (weightLabels T C) g T t) ∂heightMeasure T) -
          ∫ s, survival (v s) ∂ν| ≤
        (∑ i ∈ Finset.range (2*m),
          |(∫ t, coefficient (physicalMarks (weightLabels T C) g T t) (i+1) ∂heightMeasure T) -
            (∫ x, g x)^(i+1) / (i+1).factorial * windowMean η (i+1)|) +
          (∫ x, g x)^(2*m) / (2*m).factorial := by
  obtain ⟨C,hC⟩ := exists_weightLabels_cover hs hT
  refine ⟨C,hC,?_⟩
  letI : IsProbabilityMeasure (heightMeasure T) := heightMeasure_probability (by linarith)
  let p := fun (j : ℤ) (t : ℝ) => g (scaledPosition T t j)
  have hp (j : ℤ) : Measurable (p j) :=
    hg.comp (continuous_const.mul (continuous_const.sub continuous_id)).measurable
  have hi := finite_mark_integrable (heightMeasure T) p hp
    (fun _ _ => hb _) (weightLabels T C).toList
  intro m
  refine probability_weighted_sine_bonferroni (heightMeasure T)
    (physicalMarks (weightLabels T C) g T) ?_ hi.1 hi.2
    ν v hw' hc' hv' η (∫ x, g x) (integral_nonneg fun x => (hb x).1) hmodel m
  intro t a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact hb _

/-- info: 'RiemannResearch.Analysis.AriasRodgersHeight.physical_weighted_sine_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_weighted_sine_error

end RiemannResearch.Analysis.AriasRodgersHeight
