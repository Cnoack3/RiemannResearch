import RiemannResearch.Analysis.AriasRodgersDyadicJointGaps
import RiemannResearch.Analysis.SinePalmJointGapFredholm
import RiemannResearch.Analysis.SinePalmTracyWidom
import Mathlib.Data.Set.Card

/-!
# The two-sided sine-Palm Fredholm law of actual dyadic neighboring gaps

The model input specifies the reduced sine point process by its factorial
moments. The arithmetic input is convergence of the zeta spacings in
Arias de Reyna and Rodgers, Theorem 2(iv), https://arxiv.org/abs/2311.13441.
Palm point-shift stationarity supplies their centered formulation.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SinePalmJointGap
open ThreePrimeFirstGap AriasRodgersSpacing PrimeCountingWindow ActualZeroOrdinate

private def otherLabels (l r : ℝ) (z : ℤ → ℝ) : Set ℤ :=
  {i | i ≠ 0 ∧ z i ∈ Icc l r}

/-- Number of nonroot labels in the closed interval. -/
def otherCount (l r : ℝ) (z : ℤ → ℝ) : ℕ := (otherLabels l r z).ncard

/-- The defining factorial moments of the reduced unit-intensity sine Palm
process, on ordered two-sided positions rooted at zero. Singletons are
included so that the absence of fixed boundary atoms follows from k = 1. -/
structure TwoSidedSinePalm (Q : ProbabilityMeasure (ℤ → ℝ)) : Prop where
  ordered : ∀ᵐ z ∂(Q : Measure (ℤ → ℝ)), StrictMono z ∧ z 0 = 0
  finite : ∀ l r, ∀ᵐ z ∂(Q : Measure (ℤ → ℝ)), {i : ℤ | i ≠ 0 ∧ z i ∈ Icc l r}.Finite
  measurable : ∀ l r, Measurable (otherCount l r)
  factorial : ∀ l r, l ≤ r → ∀ k : ℕ,
    Integrable (fun z => ((otherCount l r z).choose k : ℝ)) (Q : Measure (ℤ → ℝ)) ∧
    (∫ z, ((otherCount l r z).choose k : ℝ) ∂Q) = palmWindowMoment (-l) r k

private theorem singleton_first_moment (t : ℝ) : palmWindowMoment (-t) t 1 = 0 := by
  have he : (univ.pi fun _ : Fin 1 => Ioc (- -t) t) = (∅ : Set (Fin 1 → ℝ)) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have ht := hz 0 (Set.mem_univ _)
    simpa using ht
  unfold palmWindowMoment
  rw [he]
  simp

private theorem coordinate_ae_ne {Q : ProbabilityMeasure (ℤ → ℝ)} (h : TwoSidedSinePalm Q)
    {i : ℤ} (hi : i ≠ 0) (t : ℝ) : ∀ᵐ z ∂(Q : Measure (ℤ → ℝ)), z i ≠ t := by
  obtain ⟨hint, hm⟩ := h.factorial t t le_rfl 1
  simp only [Nat.choose_one_right, singleton_first_moment] at hint hm
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => Nat.cast_nonneg (otherCount t t z)) hint).mp hm
  filter_upwards [hz, h.finite t t] with z hc hf
  have hn : otherCount t t z = 0 := by exact_mod_cast (show (otherCount t t z : ℝ) = 0 from hc)
  have hemp : otherLabels t t z = ∅ := (Set.ncard_eq_zero hf).mp hn
  intro he
  have hm : i ∈ otherLabels t t z := ⟨hi, by simp [he]⟩
  simpa [hemp] using hm

private theorem count_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {z : ℤ → ℝ}
    (hz : StrictMono z) (h₀ : z 0 = 0) (hf : (otherLabels (-a) b z).Finite) :
    otherCount (-a) b z = 0 ↔ adjacentPair z ∈ Ioi a ×ˢ Ioi b := by
  rw [otherCount, Set.ncard_eq_zero hf, Set.eq_empty_iff_forall_notMem]
  change (∀ i : ℤ, ¬(i ≠ 0 ∧ -a ≤ z i ∧ z i ≤ b)) ↔ a < -z (-1) ∧ b < z 1
  have hneg := hz (show (-1 : ℤ) < 0 by decide)
  have hpos := hz (show (0 : ℤ) < 1 by decide)
  rw [h₀] at hneg hpos
  constructor
  · intro hv
    constructor
    · by_contra! he
      exact hv (-1) ⟨by decide, by linarith, hneg.le.trans hb⟩
    · by_contra! he
      exact hv 1 ⟨by decide, by linarith, he⟩
  · intro h i hi
    rcases lt_or_gt_of_ne hi.1 with hl | hr
    · have hm := hz.monotone (show i ≤ -1 by omega)
      linarith only [h.1, hm, hi.2.1]
    · have hm := hz.monotone (show 1 ≤ i by omega)
      linarith only [h.2, hm, hi.2.2]

/-- Exact model joint survival: the entire reduced window about the root is empty. -/
theorem pairLaw_survival {Q : ProbabilityMeasure (ℤ → ℝ)} (h : TwoSidedSinePalm Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (palmGapPairLaw Q : Measure (ℝ × ℝ)).real (Ioi a ×ˢ Ioi b) = palmTwoGapVoid a b := by
  have hs (k : ℕ) := h.factorial (-a) b (by linarith) k
  have he := palmTwoGapVoid_eq_empty_probability (Q : Measure (ℤ → ℝ)) (otherCount (-a) b)
    (h.measurable _ _) ha hb (fun k => (hs k).1) (fun k => by simpa using (hs k).2)
  rw [he]
  unfold palmGapPairLaw
  simp only [Measure.real, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply continuous_adjacentPair.measurable (measurableSet_Ioi.prod measurableSet_Ioi)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h.ordered, h.finite (-a) b] with z hz hf
  exact propext (count_zero_iff ha hb hz.1 hz.2 hf).symm

private theorem pairLaw_pos {Q : ProbabilityMeasure (ℤ → ℝ)} (h : TwoSidedSinePalm Q) :
    ∀ᵐ p ∂(palmGapPairLaw Q : Measure (ℝ × ℝ)), 0 < p.1 ∧ 0 < p.2 := by
  change ∀ᵐ p ∂Measure.map adjacentPair (Q : Measure (ℤ → ℝ)), 0 < p.1 ∧ 0 < p.2
  apply (ae_map_iff continuous_adjacentPair.measurable.aemeasurable
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).mpr
  filter_upwards [h.ordered] with z hz
  have hl := hz.1 (show (-1 : ℤ) < 0 by decide)
  have hr := hz.1 (show (0 : ℤ) < 1 by decide)
  rw [hz.2] at hl hr
  exact ⟨neg_pos.mpr hl, hr⟩

/-- The lower-orthant CDF is the inclusion-exclusion difference of the
two one-sided and one two-sided Fredholm determinants. -/
theorem pairLaw_cdf {Q : ProbabilityMeasure (ℤ → ℝ)} (h : TwoSidedSinePalm Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (palmGapPairLaw Q : Measure (ℝ × ℝ)).real (Iic a ×ˢ Iic b) = jointGapCDF a b := by
  let μ := (palmGapPairLaw Q : Measure (ℝ × ℝ))
  let A := {p : ℝ × ℝ | a < p.1}
  let B := {p : ℝ × ℝ | b < p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_fst
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_snd
  have hl : μ.real A = palmTwoGapVoid a 0 := by
    rw [← pairLaw_survival h ha le_rfl]
    apply measureReal_congr
    filter_upwards [pairLaw_pos h] with p hp
    exact propext ⟨fun hpa => ⟨hpa, hp.2⟩, fun hpa => hpa.1⟩
  have hr : μ.real B = palmTwoGapVoid 0 b := by
    rw [← pairLaw_survival h le_rfl hb]
    apply measureReal_congr
    filter_upwards [pairLaw_pos h] with p hp
    exact propext ⟨fun hpb => ⟨hp.1, hpb⟩, fun hpb => hpb.2⟩
  have hab : μ.real (A ∩ B) = palmTwoGapVoid a b := pairLaw_survival h ha hb
  have he : (A ∪ B)ᶜ = Iic a ×ˢ Iic b := by
    ext p
    change (¬(a < p.1 ∨ b < p.2)) ↔ p.1 ≤ a ∧ p.2 ≤ b
    simp only [not_or, not_lt]
  have hsum := measureReal_union_add_inter₀ (μ := μ) (s := A) hB.nullMeasurableSet
  have hcomp := measureReal_add_measureReal_compl (μ := μ) (hA.union hB)
  rw [he] at hcomp
  simp only [probReal_univ] at hcomp
  change μ.real (Iic a ×ˢ Iic b) = _
  unfold jointGapCDF
  linarith only [hcomp, hsum, hl, hr, hab]

private theorem pairLaw_null_frontier {Q : ProbabilityMeasure (ℤ → ℝ)} (h : TwoSidedSinePalm Q)
    {s u : Set ℝ} {a b : ℝ} (hs : frontier s = {a}) (hu : frontier u = {b}) :
    (palmGapPairLaw Q : Measure (ℝ × ℝ)) (frontier (s ×ˢ u)) = 0 := by
  unfold palmGapPairLaw
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply continuous_adjacentPair.measurable
    isClosed_frontier.measurableSet, ← compl_mem_ae_iff]
  filter_upwards [coordinate_ae_ne h (by decide : (-1 : ℤ) ≠ 0) (-a),
    coordinate_ae_ne h (by decide : (1 : ℤ) ≠ 0) b] with z hl hr
  change adjacentPair z ∉ frontier (s ×ˢ u)
  rw [frontier_prod_eq, hs, hu]
  rintro (hm | hm)
  · exact hr hm.2
  · have he : -z (-1) = a := hm.1
    exact hl (by linarith only [he])

/-- Actual fraction of dyadic centers whose true neighboring gaps fall in S. -/
def dyadicGapPairFraction (T : ℝ) (S : Set (ℝ × ℝ)) : ℝ := by
  classical
  exact (((dyadicGapStarts T).filter fun j => physicalGapPair T j ∈ S).card : ℝ) /
    (Ncount T (2 * T) : ℝ)

private theorem fraction_tendsto {Q : ProbabilityMeasure (ℤ → ℝ)} (h : CenteredGUEBlocks Q)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hfront : (palmGapPairLaw Q : Measure (ℝ × ℝ)) (frontier S) = 0) :
    Tendsto (fun T => dyadicGapPairFraction T S) atTop (𝓝 ((palmGapPairLaw Q : Measure (ℝ × ℝ)).real S)) := by
  classical
  have hraw := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (dyadicGapPairLaw_tendsto h) hfront
  have hh := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hraw
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ), DyadicAnchoredSinePairs.block_mass_pos] with T ht hD
  rw [DyadicAnchoredSinePairs.block_mass ht] at hD
  have hd : 0 < Ncount T (2 * T) := by exact_mod_cast hD
  let f (j : ℕ) : ℝ := if physicalGapPair T j ∈ S then 1 else 0
  have hN : Ncount 0 (2 * T) = Ncount 0 T + Ncount T (2 * T) := Ncount_add ht (by linarith)
  have hle : Ncount 0 T ≤ Ncount 0 (2 * T) := by omega
  have he := UniformLabels.integral_law _ hd (fun i => physicalGapPair T (Ncount 0 T + i))
    (S.indicator (1 : (ℝ × ℝ) → ℝ)) (measurable_const.indicator hS)
  rw [integral_indicator_one hS] at he
  change (dyadicGapPairLaw T : Measure _).real S = _
  rw [dyadicGapPairLaw, he]
  have hsum : (∑ i ∈ Finset.range (Ncount T (2 * T)), f (Ncount 0 T + i)) =
      ∑ j ∈ dyadicGapStarts T, f j := by
    rw [dyadicGapStarts, Finset.sum_Ico_eq_sub _ hle, hN, Finset.sum_range_add,
      add_sub_cancel_left]
  change _ = (((dyadicGapStarts T).filter _).card : ℝ) / _
  congr 1
  calc
    _ = ∑ i ∈ Finset.range (Ncount T (2 * T)), f (Ncount 0 T + i) := by
      simp only [f, Set.indicator_apply, Pi.one_apply]
    _ = _ := hsum.trans (by simp [f, Finset.sum_boole])

/-- Joint dyadic survival and joint dyadic CDF, with the same physical
anchor, under centered GUE for the reduced sine-Palm model. -/
theorem dyadic_joint_gap_law {Q : ProbabilityMeasure (ℤ → ℝ)} (model : TwoSidedSinePalm Q)
    (h : CenteredGUEBlocks Q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun T => dyadicGapPairFraction T (Ioi a ×ˢ Ioi b)) atTop (𝓝 (palmTwoGapVoid a b)) ∧
    Tendsto (fun T => dyadicGapPairFraction T (Iic a ×ˢ Iic b)) atTop (𝓝 (jointGapCDF a b)) := by
  rw [← pairLaw_survival model ha hb, ← pairLaw_cdf model ha hb]
  exact ⟨fraction_tendsto h (measurableSet_Ioi.prod measurableSet_Ioi)
    (pairLaw_null_frontier model frontier_Ioi frontier_Ioi),
    fraction_tendsto h (measurableSet_Iic.prod measurableSet_Iic)
    (pairLaw_null_frontier model frontier_Iic frontier_Iic)⟩

/-- Forward spacing condition (iv) is sufficient for a point-shift
stationary sine-Palm model. The model is specified by factorial moments. -/
theorem dyadic_joint_gap_law_of_conditionIV {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun T => dyadicGapPairFraction T (Ioi a ×ˢ Ioi b)) atTop (𝓝 (palmTwoGapVoid a b)) ∧
    Tendsto (fun T => dyadicGapPairFraction T (Iic a ×ˢ Iic b)) atTop (𝓝 (jointGapCDF a b)) :=
  dyadic_joint_gap_law model (centeredGUEBlocks_of_conditionIV hIV hshift) ha hb

/-- First take the dyadic height limit at fixed thresholds, then shrink both
thresholds along the ray (a,b). The coefficient is homogeneous of degree eight. -/
theorem dyadic_joint_repulsion_of_conditionIV {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ => (limUnder atTop fun T =>
      dyadicGapPairFraction T (Iic (t * a) ×ˢ Iic (t * b))) / t ^ 8)
      (𝓝[>] 0) (𝓝 (jointRepulsionCoefficient a b)) := by
  apply (jointGapCDF_div_eighth_tendsto ha hb).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [(dyadic_joint_gap_law_of_conditionIV model hshift hIV
    (mul_nonneg ht'.le ha) (mul_nonneg ht'.le hb)).2.limUnder_eq]

/-- The fraction of dyadic centers with both neighbors within t mean spacings
has iterated leading constant 31 π⁶ / 16200. -/
theorem dyadic_joint_equal_threshold_of_conditionIV {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable)) :
    Tendsto (fun t : ℝ => (limUnder atTop fun T =>
      dyadicGapPairFraction T (Iic t ×ˢ Iic t)) / t ^ 8)
      (𝓝[>] 0) (𝓝 (31 * Real.pi ^ 6 / 16200)) := by
  apply jointGapCDF_equal_threshold_constant.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [(dyadic_joint_gap_law_of_conditionIV model hshift hIV ht'.le ht'.le).2.limUnder_eq]

/-- The dyadic survival is the Tracy–Widom Fredholm series. Every entry,
including the diagonal Wronskian, comes from the same first-order system. -/
theorem dyadic_tracyWidom_survival_of_conditionIV {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun T => dyadicGapPairFraction T (Ioi a ×ˢ Ioi b)) atTop
      (𝓝 (∑' k : ℕ, (-1 : ℝ)^k * ((∫ z in (Set.univ.pi fun _ : Fin k => Ioc (-a) b),
        (Matrix.of (fun i j => SinePalmTracyWidom.integrableEntry (z i) (z j))).det)
          / k.factorial))) := by
  rw [← SinePalmTracyWidom.palmTwoGapVoid_eq_integrable_series]
  exact (dyadic_joint_gap_law_of_conditionIV model hshift hIV ha hb).1

/-- Distribution function of the two rescaled gaps inside a small square.
On the unit square its mixed density is 120 u² v² (u+v)² / 31. -/
def collisionShape (u v : ℝ) : ℝ :=
  (8 * u ^ 5 * v ^ 3 + 15 * u ^ 4 * v ^ 4 + 8 * u ^ 3 * v ^ 5) / 31

private theorem equal_coefficient_pos : 0 < 31 * Real.pi ^ 6 / 16200 := by positivity

private theorem eventually_square_cdf_pos :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < jointGapCDF t t := by
  filter_upwards [self_mem_nhdsWithin,
    jointGapCDF_equal_threshold_constant.eventually (lt_mem_nhds equal_coefficient_pos)] with t ht hp
  have htp : 0 < t := ht
  simpa only [zero_mul] using (lt_div_iff₀ (pow_pos htp 8)).mp hp

/-- The conditioning event has positive empirical mass at all sufficiently
large heights for every sufficiently small fixed positive threshold. -/
theorem dyadic_square_event_eventually_pos {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ T : ℝ in atTop,
      0 < dyadicGapPairFraction T (Iic t ×ˢ Iic t) := by
  filter_upwards [self_mem_nhdsWithin, eventually_square_cdf_pos] with t ht hp
  have htp : 0 < t := ht
  exact (dyadic_joint_gap_law_of_conditionIV model hshift hIV htp.le htp.le).2.eventually
    (lt_mem_nhds hp)

/-- Scaling the two thresholds together gives an eighth power with unit coefficient. -/
theorem collisionShape_diagonal (s : ℝ) : collisionShape s s = s ^ 8 := by
  unfold collisionShape
  ring

/-- Conditional rectangle law for the actual two neighboring gaps, given
that both are at most t. For u,v in [0,1] the numerator counts a subset of
the denominator. Height goes to infinity before the window shrinks. -/
theorem dyadic_collision_shape_of_conditionIV {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Tendsto (fun t : ℝ => limUnder atTop fun T =>
      dyadicGapPairFraction T (Iic (t * u) ×ˢ Iic (t * v)) /
      dyadicGapPairFraction T (Iic t ×ˢ Iic t)) (𝓝[>] 0) (𝓝 (collisionShape u v)) := by
  have hD := jointGapCDF_equal_threshold_constant
  have hratio := (jointGapCDF_div_eighth_tendsto hu hv).div hD equal_coefficient_pos.ne'
  have hc : jointRepulsionCoefficient u v / (31 * Real.pi ^ 6 / 16200) = collisionShape u v := by
    unfold jointRepulsionCoefficient collisionShape
    field_simp [Real.pi_ne_zero] <;> ring
  rw [← hc]
  apply hratio.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_square_cdf_pos] with t ht hden
  have htp : 0 < t := ht
  have hn := (dyadic_joint_gap_law_of_conditionIV model hshift hIV
    (mul_nonneg htp.le hu) (mul_nonneg htp.le hv)).2
  have hd := (dyadic_joint_gap_law_of_conditionIV model hshift hIV htp.le htp.le).2
  have hinner : (limUnder atTop fun T => dyadicGapPairFraction T (Iic (t * u) ×ˢ Iic (t * v)) /
      dyadicGapPairFraction T (Iic t ×ˢ Iic t)) = jointGapCDF (t * u) (t * v) / jointGapCDF t t :=
    (hn.div hd hden.ne').limUnder_eq
  rw [hinner]
  change (jointGapCDF (t * u) (t * v) / t ^ 8) / (jointGapCDF t t / t ^ 8) = _
  field_simp [htp.ne', hden.ne']

/-- Integration of the normalized collision density recovers the whole
rectangular distribution function, including both axes. -/
theorem collisionShape_integral (u v : ℝ) :
    (∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v,
      (120 / 31 : ℝ) * x ^ 2 * y ^ 2 * (x + y) ^ 2) = collisionShape u v := by
  let g := fun x y : ℝ => ((40 * x ^ 4) * y ^ 3 + (60 * x ^ 3) * y ^ 4 +
    (24 * x ^ 2) * y ^ 5) / 31
  have hg (x y : ℝ) : HasDerivAt (g x) ((120 / 31 : ℝ) * x ^ 2 * y ^ 2 * (x + y)^2) y := by
    apply (((((hasDerivAt_pow 3 y).const_mul (40 * x ^ 4)).add
      ((hasDerivAt_pow 4 y).const_mul (60 * x ^ 3))).add
      ((hasDerivAt_pow 5 y).const_mul (24 * x ^ 2))).div_const 31).congr_deriv
    norm_num
    ring
  have hinner (x : ℝ) : (∫ y in (0 : ℝ)..v,
      (120 / 31 : ℝ) * x ^ 2 * y ^ 2 * (x + y)^2) = g x v := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hg x y) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [g]
  simp_rw [hinner]
  have houter (x : ℝ) : HasDerivAt (fun t => collisionShape t v) (g x v) x := by
    apply ((((((hasDerivAt_pow 5 x).const_mul 8).mul_const (v ^ 3)).add
      (((hasDerivAt_pow 4 x).const_mul 15).mul_const (v ^ 4))).add
      (((hasDerivAt_pow 3 x).const_mul 8).mul_const (v ^ 5))).div_const 31).congr_deriv
    dsimp [g]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => houter x)
    (by apply Continuous.intervalIntegrable; dsimp [g]; fun_prop)]
  simp [collisionShape]

open RiemannResearch.Probability

/-- On the unit-window Campbell construction the re-rooting invariance
used for forward spacing convergence follows from ordinary sine stationarity. -/
theorem sinePalmPositions_preserving (hSine : OrderedPalm.SineProcessExists) :
    MeasurePreserving (rerootPositions 1) (OrderedPalm.sinePalmPositions hSine : Measure _)
      (OrderedPalm.sinePalmPositions hSine : Measure _) := by
  let R := PrimePhasePassage.Chronological.orderedPositionRepresentation
    (OrderedPalm.ordinarySine hSine : Measure _) (OrderedPalm.ordinarySine_spec hSine).2
  exact R.measurePreserving (OrderedPalm.ordinarySine_ergodic hSine).toMeasurePreserving
    (continuous_rerootPositions 1).measurable

/-- Fixed-threshold law for the canonical Campbell Palm position measure
with its reduced-sine factorial moments. -/
theorem dyadic_joint_gap_law_of_sinePalmPositions (hSine : OrderedPalm.SineProcessExists)
    (model : TwoSidedSinePalm (OrderedPalm.sinePalmPositions hSine))
    (hIV : ConditionIV ((OrderedPalm.sinePalmPositions hSine).map
      continuous_forwardPositions.measurable.aemeasurable))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun T => dyadicGapPairFraction T (Ioi a ×ˢ Ioi b)) atTop (𝓝 (palmTwoGapVoid a b)) ∧
    Tendsto (fun T => dyadicGapPairFraction T (Iic a ×ˢ Iic b)) atTop (𝓝 (jointGapCDF a b)) :=
  dyadic_joint_gap_law_of_conditionIV model (sinePalmPositions_preserving hSine) hIV ha hb

#print axioms dyadic_tracyWidom_survival_of_conditionIV
#print axioms dyadic_collision_shape_of_conditionIV
#print axioms collisionShape_integral
#print axioms dyadic_joint_gap_law_of_conditionIV
#print axioms dyadic_joint_equal_threshold_of_conditionIV

end RiemannResearch.Analysis.SinePalmJointGap
