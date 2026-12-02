import RiemannResearch.Analysis.ActualPrimeChronologicalHaar
import RiemannResearch.Analysis.ActualConsecutiveModerateGaps
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.PiNat

/-! # Joint law of a chronological prime-phase pair and an independent zero

At height `T`, every analytic occurrence has its own label. The starting rank is
uniform among the ranks with a partner at lag `ell`. The fourth coordinate
uses the entire cutoff independently. The phase space is the countable product
of the prime circles with its product topology.

Source: the user-provided joint-law argument, using the repository's actual
chronological Haar, displacement moment and single-occurrence Haar theorems.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactGaugeOrbitLaw

local instance jointLawTorusMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance jointLawTorusBorel : BorelSpace PrimeTorus := ⟨rfl⟩
local instance jointLawPairMeasurable : MeasurableSpace (PrimeTorus × PrimeTorus) := borel _
local instance jointLawPairBorel : BorelSpace (PrimeTorus × PrimeTorus) := ⟨rfl⟩

/-- Equality of the two sorted ordinate enumerations, including repeated heights. -/
private theorem orderedCopy_ordinate (T : ℝ) (j : Fin (Ncount 0 T)) :
    copyOrdinate T (orderedCopies T j) = cutoffOrdinate T j := by
  classical
  let a := fun i : Fin (Ncount 0 T) => copyOrdinate T (orderedCopies T i)
  let b := fun i : Fin (Ncount 0 T) => cutoffOrdinate T i
  have hb : Monotone b := fun _ _ h => cutoffOrdinate_monotone T h
  have hcard (x : ℝ) : (Finset.univ.filter fun i => a i ≤ x).card =
      (Finset.univ.filter fun i => b i ≤ x).card := by
    let f := fun t : ℝ => if t ≤ x then 1 else (0 : ℕ)
    have ha := (orderedCopies T).sum_comp (fun c => f (copyOrdinate T c))
    have hs := cutoffOrdinate_sum T f
    rw [← Fin.sum_univ_eq_sum_range] at hs
    simpa [f, a, b, Finset.sum_boole] using ha.trans hs.symm
  have he (x : ℝ) : a j ≤ x ↔ b j ≤ x := by
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (orderedCopies_monotone T),
        ← Tuple.lt_card_le_iff_apply_le_of_monotone hb]
    change (j.val < (Finset.univ.filter fun i => a i ≤ x).card) ↔
      (j.val < (Finset.univ.filter fun i => b i ≤ x).card)
    rw [hcard]
  exact le_antisymm ((he (b j)).mpr le_rfl) ((he (a j)).mp le_rfl)

private def rankBeta (T : ℝ) (j : ℕ) : ℝ :=
  if hj : j < Ncount 0 T then (orderedCopies T ⟨j,hj⟩).1.1.re else 1/2

private def rankOrdinate (T : ℝ) (j : ℕ) : ℝ :=
  if hj : j < Ncount 0 T then copyOrdinate T (orderedCopies T ⟨j,hj⟩) else T

private theorem rankOrdinate_eq (T : ℝ) (j : ℕ) : rankOrdinate T j = cutoffOrdinate T j := by
  by_cases hj : j < Ncount 0 T
  · simpa [rankOrdinate, hj] using orderedCopy_ordinate T ⟨j,hj⟩
  · simp [rankOrdinate, hj, cutoffOrdinate_of_count_le (Nat.le_of_not_gt hj)]

private def rankPair (T : ℝ) (lag j : ℕ) : PrimeTorus × PrimeTorus :=
  (phasePoint (rankOrdinate T j), phasePoint (rankOrdinate T (j + lag)))

private def rankAtoms {X : Type*} [MeasurableSpace X] (n : ℕ) (f : ℕ → X) : Measure X :=
  ∑ j ∈ Finset.range n, ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (f j)

private theorem rankAtoms_probability {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (f : ℕ → X) : IsProbabilityMeasure (rankAtoms n f) := by
  constructor
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [rankAtoms, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  simp [hn']

private def rankLaw {X : Type*} [MeasurableSpace X] (n : ℕ) (f : ℕ → X) :
    ProbabilityMeasure X :=
  if hn : 0 < n then ⟨rankAtoms n f, rankAtoms_probability hn f⟩
  else ⟨Measure.dirac (f 0), inferInstance⟩

private theorem integral_rankLaw {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ} (hn : 0 < n)
    (f : ℕ → X) (g : X → E) :
    ∫ x, g x ∂rankLaw n f = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, g (f j) := by
  have he : (rankLaw n f : Measure X) = rankAtoms n f := by simp [rankLaw, hn]
  rw [he]
  change (∫ x, g x ∂(∑ j ∈ Finset.range n, ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (f j))) = _
  rw [integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)), Finset.smul_sum]

private def validFraction (T : ℝ) (lag : ℕ) : ℝ :=
  ((Ncount 0 T - lag : ℕ) : ℝ) / (Ncount 0 T : ℝ)

private theorem validFraction_tendsto (ell : ℝ → ℕ)
    (h : Tendsto (fun T => (ell T : ℝ) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => validFraction T (ell T)) atTop (𝓝 1) := by
  have hh := (tendsto_chronologicalPairAverage ell h (1 : C(PrimeTorus × PrimeTorus, ℂ))).norm
  simpa [chronologicalPairAverage, validFraction, norm_div] using hh

private theorem valid_eventually (ell : ℝ → ℕ)
    (hv : Tendsto (fun T => validFraction T (ell T)) atTop (𝓝 1)) :
    ∀ᶠ T : ℝ in atTop, 0 < Ncount 0 T - ell T := by
  filter_upwards [hv.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with T hT
  by_contra! hz
  simp [validFraction, Nat.eq_zero_of_le_zero hz] at hT

private theorem rankPairLaw_tendsto (ell : ℝ → ℕ)
    (h : Tendsto (fun T => (ell T : ℝ) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => rankLaw (Ncount 0 T - ell T) (rankPair T (ell T)))
      atTop (𝓝 diagonalHaar) := by
  have hv := validFraction_tendsto ell h
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  let F : C(PrimeTorus × PrimeTorus, ℂ) := f.toContinuousMap
  have hv' := (Complex.continuous_ofReal.tendsto 1).comp hv
  have hi := (tendsto_chronologicalPairAverage ell h F).div hv' (by norm_num)
  simp only [Complex.ofReal_one, div_one] at hi
  apply hi.congr'
  filter_upwards [valid_eventually ell hv, eventually_count_pos] with T hm hn
  rw [integral_rankLaw hm]
  simp only [Pi.div_apply, Function.comp_apply, chronologicalPairAverage, validFraction,
    Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, rankPair, rankOrdinate_eq, F]
  have hmc : ((Ncount 0 T - ell T : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnc : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let S : ℂ := ∑ j ∈ Finset.range (Ncount 0 T - ell T),
    f (phasePoint (cutoffOrdinate T j), phasePoint (cutoffOrdinate T (j + ell T)))
  change (S / (Ncount 0 T : ℂ)) /
    (((Ncount 0 T - ell T : ℕ) : ℂ) / (Ncount 0 T : ℂ)) =
    ((Ncount 0 T - ell T : ℕ) : ℂ)⁻¹ * S
  field_simp [hmc, hnc]

private def insertHalf (z : PrimeTorus × PrimeTorus) : ℝ × (PrimeTorus × PrimeTorus) :=
  (1/2,z)

private theorem continuous_insertHalf : Continuous insertHalf :=
  continuous_const.prodMk continuous_id

private def markedStartLaw (T : ℝ) (lag : ℕ) :=
  rankLaw (Ncount 0 T - lag) (fun j => (rankBeta T j, rankPair T lag j))

private theorem rank_displacement_sum (T : ℝ) (lag : ℕ) :
    (∑ j ∈ Finset.range (Ncount 0 T - lag), |rankBeta T j - 1/2|) ≤
      ∑ c : Copies T, copyDisplacement T c := by
  calc
    _ ≤ ∑ j ∈ Finset.range (Ncount 0 T), |rankBeta T j - 1/2| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le ..))
        (fun _ _ _ => abs_nonneg _)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range, ← (orderedCopies T).sum_comp (copyDisplacement T)]
      apply Finset.sum_congr rfl
      intro j _
      simp [rankBeta, j.isLt, copyDisplacement]

/-- First rank, chronological partner, and an independent full-cutoff label.
The product factors group the three coordinates sampled from the valid start
separately from the phase sampled independently with all multiplicities. -/
def chronologicalIndependentLaw (T : ℝ) (lag : ℕ) :
    ProbabilityMeasure ((ℝ × (PrimeTorus × PrimeTorus)) × PrimeTorus) :=
  (markedStartLaw T lag).prod (empiricalProbability T)

private theorem markedStartLaw_tendsto (ell : ℝ → ℕ)
    (h : Tendsto (fun T => (ell T : ℝ) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => markedStartLaw T (ell T)) atTop
      (𝓝 (diagonalHaar.map continuous_insertHalf.measurable.aemeasurable)) := by
  let : MetricSpace PrimeTorus := TopologicalSpace.metrizableSpaceMetric PrimeTorus
  let base := fun T => rankLaw (Ncount 0 T - ell T) (rankPair T (ell T))
  have hz := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous base diagonalHaar
    (rankPairLaw_tendsto ell h) continuous_insertHalf
  have hv := validFraction_tendsto ell h
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hLip
  obtain ⟨K,hK⟩ := hLip
  have hbase := tendsto_iff_forall_lipschitz_integral_tendsto.mp hz f hb ⟨K,hK⟩
  have hD : Tendsto (fun T => (K:ℝ) * displacementMoment T 1 / validFraction T (ell T))
      atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_add, mul_zero, zero_div] using
      (((tendsto_displacementMoment 0).const_mul (K:ℝ)).div hv one_ne_zero)
  have hdiff : Tendsto (fun T => (∫ x, f x ∂markedStartLaw T (ell T)) -
      ∫ x, f x ∂((base T).map continuous_insertHalf.measurable.aemeasurable)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hD
    filter_upwards [valid_eventually ell hv, eventually_count_pos] with T hm hn
    let m := Ncount 0 T - ell T
    change ‖(∫ x, f x ∂rankLaw m (fun j => (rankBeta T j, rankPair T (ell T) j))) -
      ∫ x, f x ∂Measure.map insertHalf (rankLaw m (rankPair T (ell T)) : Measure _)‖ ≤ _
    rw [integral_rankLaw hm, integral_map continuous_insertHalf.measurable.aemeasurable
      hK.continuous.aestronglyMeasurable, integral_rankLaw hm]
    simp only [smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, Real.norm_eq_abs,
      abs_mul, abs_inv, Nat.abs_cast]
    have hs : ∑ j ∈ Finset.range m,
        |f (rankBeta T j, rankPair T (ell T) j) - f (insertHalf (rankPair T (ell T) j))| ≤
        (K:ℝ) * ∑ c : Copies T, copyDisplacement T c := by
      calc
        _ ≤ ∑ j ∈ Finset.range m, (K:ℝ) * |rankBeta T j - 1/2| := by
          apply Finset.sum_le_sum
          intro j _
          simpa [insertHalf, Prod.dist_eq, Real.dist_eq] using
            hK.dist_le_mul (rankBeta T j, rankPair T (ell T) j) (insertHalf (rankPair T (ell T) j))
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (rank_displacement_sum T (ell T)) K.coe_nonneg
    apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hs)
      (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq
    have hnr : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [displacementMoment, pow_one, validFraction]
    change (m : ℝ)⁻¹ * _ = _ / ((m : ℝ) / (Ncount 0 T : ℝ))
    field_simp [hnr, hmr]
  simpa only [sub_add_cancel, zero_add] using hdiff.add hbase

/-- On the infinite prime torus, the joint law of `(β_K,Z_K,Z_{K+ell},Z_J)`
converges to `(1/2,U,U,V)`. Here `U,V` have independent prime Haar laws and
`ell=o(log T)`. Equal heights and repeated zeros retain all analytic labels. -/
theorem tendsto_chronologicalIndependentLaw (ell : ℝ → ℕ)
    (h : Tendsto (fun T => (ell T : ℝ) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => chronologicalIndependentLaw T (ell T)) atTop
      (𝓝 ((diagonalHaar.map
        (show Continuous (fun z : PrimeTorus × PrimeTorus => ((1/2:ℝ), z)) from
          continuous_const.prodMk continuous_id).measurable.aemeasurable).prod primeHaar)) :=
  ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((markedStartLaw_tendsto ell h).prodMk_nhds tendsto_primeHaar)

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tendsto_chronologicalIndependentLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_chronologicalIndependentLaw

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
