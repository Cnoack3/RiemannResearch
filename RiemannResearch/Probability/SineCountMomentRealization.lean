import RiemannResearch.Probability.OrderedPointSetLaw
import RiemannResearch.Analysis.SineWindowClustering
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Choose.Sum

/-! # Sine count moments give an ordered realization

The integrated determinantal correlations for one and two windows imply
their Fredholm void probabilities by absolute binomial inversion. The order
one integral normalizes the Campbell law. The moment formulas here are the
coefficients of Soshnikov's (1.28)–(1.32), https://arxiv.org/pdf/math/0002099.
-/
noncomputable section
open Set Function MeasureTheory Filter
open scoped ENNReal

namespace RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint
open scoped BigOperators

/-- Binomial moments of the number of particles of an unlabelled field. -/
def particles (S : PointSet) (W : Window) := (S.points ∩ W.carrier).ncard

def binomialTest (W : Window) (k : ℕ) (S : PointSet) : ℝ := (particles S W).choose k

private theorem avoids_iff (S : PointSet) (W : Window) :
    S ∈ PointSet.avoids W.carrier ↔ particles S W = 0 := by
  obtain ⟨l,u,hw⟩ := W.bounded
  have hfin : (S.points ∩ W.carrier).Finite :=
    (S.locallyFinite l u).subset (inter_subset_inter_right _ hw)
  change Disjoint S.points W.carrier ↔ (S.points ∩ W.carrier).ncard = 0
  rw [ncard_eq_zero hfin, disjoint_iff_inter_eq_empty]

private def coeff (a : ℝ) (k : ℕ) : ℝ := a^k / k.factorial

private theorem summable_coeff (a : ℝ) : Summable (fun k => ‖coeff a k‖) := by
  simpa [coeff, Real.norm_eq_abs, abs_div, abs_pow] using Real.summable_pow_div_factorial |a|

private theorem meanBound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ι → ℝ) :
    ‖∫ x, (sineGram (f x)).det ∂μ‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le (μ := μ) (integrable_const (1 : ℝ))
    (ae_of_all _ fun x => norm_sineGram_det_le_one (f x))

/-- Integrated sine correlation densities. For a pair of disjoint windows
the count factors select distinct points throughout the two labelled tuples. -/
structure SineCountMoments (μ : ProbabilityMeasure PointSet) : Prop where
  one (W : Window) (k : ℕ) :
    Integrable (binomialTest W k) (μ : Measure PointSet) ∧
    (∫ S, binomialTest W k S ∂(μ : Measure PointSet)) =
      (W.length ^ k / k.factorial) * windowMean W.uniform k
  two (U V : Window) : ∀ᶠ n : ℕ in atTop, ∀ r s : ℕ,
    Integrable (fun S => binomialTest U r S * binomialTest (V.translated n) s S)
      (μ : Measure PointSet) ∧
    (∫ S, binomialTest U r S * binomialTest (V.translated n) s S ∂(μ : Measure PointSet)) =
      ((U.length^r / r.factorial) * (V.length^s / s.factorial)) *
        twoWindowMean U.uniform V.uniform r s n

private theorem signedChooseSum (n : ℕ) :
    (∑' k : ℕ, (-1 : ℝ)^k * (n.choose k : ℝ)) = if n = 0 then 1 else 0 := by
  classical
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun k hk => by
    have hnk : n < k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt hnk])]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [if_neg hn]
    exact_mod_cast Int.alternating_sum_range_choose_of_ne hn

private theorem signedChooseSummable (n : ℕ) :
    Summable (fun k : ℕ => ‖(-1 : ℝ)^k * (n.choose k : ℝ)‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range (n+1))
  intro k hk
  have hnk : n < k := by simpa using hk
  simp [Nat.choose_eq_zero_of_lt hnk]

private theorem real_void_of_expansion {ι : Type*} [Countable ι]
    (μ : Measure PointSet) (A : Set PointSet) (hA : MeasurableSet A)
    (F : ι → PointSet → ℝ) (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable (fun i => ∫ S, ‖F i S‖ ∂μ))
    (he : ∀ S, (∑' i, F i S) = A.indicator (fun _ => 1) S) :
    μ.real A = ∑' i, ∫ S, F i S ∂μ := by
  rw [integral_tsum_of_summable_integral_norm hF hs]
  simp_rw [he]
  exact (integral_indicator_one hA).symm

private theorem SineCountMoments.single_void {μ : ProbabilityMeasure PointSet}
    (h : SineCountMoments μ) (W : Window) :
    (μ : Measure PointSet).real (PointSet.avoids W.carrier) = windowSeries W.uniform W.length := by
  let F (k : ℕ) (S : PointSet) := (-1 : ℝ)^k * binomialTest W k S
  have hi (k : ℕ) : Integrable (F k) (μ : Measure PointSet) := (h.one W k).1.const_mul _
  have hs : Summable (fun k => ∫ S, ‖F k S‖ ∂(μ : Measure PointSet)) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (summable_coeff W.length)
    intro k
    have hn (S : PointSet) : ‖F k S‖ = binomialTest W k S := by simp [F, binomialTest, Real.norm_eq_abs, abs_mul, abs_pow]
    simp_rw [hn]
    rw [(h.one W k).2]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (meanBound _ id))
  rw [real_void_of_expansion (μ : Measure _) _ (measurableSet_avoids W) F hi hs (fun S => by
    change (∑' k, (-1 : ℝ)^k * ((particles S W).choose k : ℝ)) = _
    rw [signedChooseSum]
    by_cases he : particles S W = 0 <;> simp [Set.indicator, avoids_iff, he])]
  change (∑' k, ∫ S, (-1 : ℝ)^k * binomialTest W k S ∂(μ : Measure PointSet)) =
    ∑' k, ((-W.length)^k / k.factorial) * windowMean W.uniform k
  apply tsum_congr
  intro k
  rw [integral_const_mul, (h.one W k).2, show -W.length = (-1)*W.length by ring, mul_pow]
  ring

private theorem SineCountMoments.pair_void {μ : ProbabilityMeasure PointSet}
    (h : SineCountMoments μ) (U V : Window) : ∀ᶠ n : ℕ in atTop,
    (μ : Measure PointSet).real (PointSet.avoids U.carrier ∩ PointSet.avoids (V.translated n).carrier) =
      twoWindowSeries U.uniform V.uniform U.length V.length n := by
  filter_upwards [h.two U V] with n hn
  let T := V.translated n
  let F (p : ℕ × ℕ) (S : PointSet) :=
    ((-1 : ℝ)^p.1 * (-1)^p.2) * (binomialTest U p.1 S * binomialTest T p.2 S)
  have hi (p : ℕ × ℕ) : Integrable (F p) (μ : Measure PointSet) := (hn p.1 p.2).1.const_mul _
  have hs : Summable (fun p : ℕ × ℕ => ∫ S, ‖F p S‖ ∂(μ : Measure PointSet)) := by
    have major : Summable (fun p : ℕ × ℕ => ‖coeff U.length p.1‖ * ‖coeff V.length p.2‖) :=
      summable_mul_of_summable_norm (f := fun k => ‖coeff U.length k‖) (g := fun k => ‖coeff V.length k‖)
        (by simpa using summable_coeff U.length) (by simpa using summable_coeff V.length)
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) _ major
    intro p
    have hnorm (S : PointSet) : ‖F p S‖ = binomialTest U p.1 S * binomialTest T p.2 S := by
      simp [F, binomialTest, Real.norm_eq_abs, abs_mul, abs_pow]
    simp_rw [hnorm]
    rw [(hn p.1 p.2).2]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (meanBound _ _)
  rw [real_void_of_expansion (μ : Measure _) _ ((measurableSet_avoids U).inter (measurableSet_avoids T))
    F hi hs (fun S => by
      let a := particles S U
      let b := particles S T
      have hprod := tsum_mul_tsum_of_summable_norm (signedChooseSummable a) (signedChooseSummable b)
      rw [signedChooseSum, signedChooseSum] at hprod
      have he : (∑' p, F p S) = (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) := by
        rw [hprod]
        apply tsum_congr
        intro p
        dsimp [F,binomialTest,a,b]
        ring
      rw [he]
      by_cases ha : particles S U = 0 <;> by_cases hb : particles S T = 0 <;>
        simp [Set.indicator, Set.mem_inter_iff, avoids_iff, a, b, ha, hb] )]
  change (∑' p : ℕ × ℕ, ∫ S, ((-1 : ℝ)^p.1 * (-1)^p.2) *
    (binomialTest U p.1 S * binomialTest T p.2 S) ∂(μ : Measure PointSet)) =
    ∑' p : ℕ × ℕ, (((-U.length)^p.1 / p.1.factorial) * ((-V.length)^p.2 / p.2.factorial)) *
      twoWindowMean U.uniform V.uniform p.1 p.2 n
  apply tsum_congr
  intro p
  rw [integral_const_mul, (hn p.1 p.2).2, show -U.length = (-1)*U.length by ring,
    show -V.length = (-1)*V.length by ring, mul_pow, mul_pow]
  ring

private def unitWindow : Window := ⟨Ioc 0 1, measurableSet_Ioc, 0,1,Ioc_subset_Icc_self⟩

private theorem SineCountMoments.unit_count {μ : ProbabilityMeasure PointSet} (h : SineCountMoments μ) :
    ∫⁻ S, ((S.points ∩ Ioc 0 1).ncard : ℝ≥0∞) ∂(μ : Measure PointSet) = 1 := by
  have hw : unitWindow.length = 1 := by simp [Window.length, unitWindow, Measure.real, Real.volume_Ioc]
  have hm : windowMean unitWindow.uniform 1 = 1 := by
    simp [windowMean, Matrix.det_fin_one, sineGram, S]
  have hi := (h.one unitWindow 1).1
  have he := (h.one unitWindow 1).2
  rw [hw,hm] at he
  have hf := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun S => by
    change (0 : ℝ) ≤ ((particles S unitWindow).choose 1 : ℝ)
    positivity)
  simp [binomialTest, particles, unitWindow] at hf he
  simpa [he] using hf.symm

/-- An unlabelled sine field specified by its finite factorial moments gives
an actual ordered-law witness, with its two void formulas and unit intensity. -/
theorem orderedFieldLaw_spec {μ : ProbabilityMeasure PointSet} (h : SineCountMoments μ) :
    SineVoidLaw (orderedFieldLaw μ : Measure Config) ∧
      (∫⁻ z, (count z : ℝ≥0∞) ∂(orderedFieldLaw μ : Measure Config)) = 1 := by
  refine ⟨⟨fun W => (orderedFieldLaw_void μ W).trans (h.single_void W), ?_⟩,
    (orderedFieldLaw_intensity μ).trans h.unit_count⟩
  intro U V
  filter_upwards [h.pair_void U V] with n hn
  exact (orderedFieldLaw_pair μ U V n).trans hn

theorem sineProcessExists_of_countMoments {μ : ProbabilityMeasure PointSet} (h : SineCountMoments μ) :
    SineProcessExists := ⟨orderedFieldLaw μ, orderedFieldLaw_spec h⟩

/-- info: 'RiemannResearch.Probability.OrderedPalm.sineProcessExists_of_countMoments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineProcessExists_of_countMoments

end RiemannResearch.Probability.OrderedPalm
