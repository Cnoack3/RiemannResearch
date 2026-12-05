import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.DyadicOrdinateFourthMoment
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # The physical random height in the zeta GUE conjecture

Theorem 2(i) of Arias de Reyna and Rodgers uses one continuous uniform
translation in a dyadic interval. It retains all ordered occurrences of
the zeros, including repeated ordinates. Corollary 35 concerns moments
under this same measure. Section 5.2 uses a different rooting operation
for Theorem 2(iv). The physical correlation limit below is a proposition.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AriasRodgersHeight
open ActualZeroOrdinate ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover

/-- Normalized Lebesgue measure on the physical interval (T,2T). -/
def heightMeasure (T : ℝ) : Measure ℝ :=
  ENNReal.ofReal T⁻¹ • volume.restrict (Ioo T (2 * T))

theorem heightMeasure_probability {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (heightMeasure T) := by
  constructor
  rw [heightMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, show 2 * T - T = T by ring, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le),
    inv_mul_cancel₀ hT.ne', ENNReal.ofReal_one]

theorem expected_eq_intervalMean {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    (∫ t, f t ∂heightMeasure T) = (∫ t in T..2 * T, f t) / T := by
  rw [heightMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le),
    intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T),
    setIntegral_congr_set (show Ioo T (2 * T) =ᵐ[volume] Ioc T (2 * T) from Ioo_ae_eq_Ioc)]
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Finite circle calculation in Proposition 23. Rooting the whole translated
period at each of its labels removes the common translation. The normalized
sum then gives each original label the same weight, including ties. -/
theorem periodized_root_test_average {m : ℕ} (L : ℝ) (c : Fin (m + 1) → AddCircle L)
    (F : (Fin (m + 1) → AddCircle L) → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ t : ℝ, (∑ j, F (fun i => (c i - (t : AddCircle L)) - (c j - (t : AddCircle L)))) /
      ((m : ℝ) + 1) ∂μ) = (∑ j, F (fun i => c i - c j)) / ((m : ℝ) + 1) := by
  simp only [sub_sub_sub_cancel_right, integral_const, probReal_univ, one_smul]

theorem ordinate_le_iff_count (j : ℕ) (t : ℝ) : ordinate j ≤ t ↔ j < Ncount 0 t := by
  obtain ⟨R, hR, _⟩ := exists_cutoff_ordinate j
  have hj := hR.trans_le (Ncount_mono le_rfl (le_max_left R t))
  rw [ordinate_eq_cutoff hj]
  simpa only [min_eq_right (le_max_right R t)] using
    (cutoffOrdinate_le_iff_lt_Ncount (b := t) hj)

/-- The chance that a uniform physical height falls in a specified consecutive
gap is the length of its intersection with the dyadic interval divided by T. -/
theorem height_count_cell_probability {T : ℝ} (hT : 0 < T) (j : ℕ) :
    (heightMeasure T).real {t : ℝ | Ncount 0 t = j + 1} =
      max (min (ordinate (j + 1)) (2 * T) - max (ordinate j) T) 0 / T := by
  have he : {t : ℝ | Ncount 0 t = j + 1} = Ico (ordinate j) (ordinate (j + 1)) := by
    ext t
    change Ncount 0 t = j + 1 ↔ ordinate j ≤ t ∧ t < ordinate (j + 1)
    rw [← not_le, ordinate_le_iff_count, ordinate_le_iff_count]
    omega
  rw [he, heightMeasure, Measure.restrict_congr_set
    (show Ioo T (2 * T) =ᵐ[volume] Ico T (2 * T) from Ioo_ae_eq_Ico),
    Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le), Measure.restrict_apply measurableSet_Ico]
  change T⁻¹ * volume.real (Ico (ordinate j) (ordinate (j + 1)) ∩ Ico T (2 * T)) = _
  rw [Ico_inter_Ico, Real.volume_real_Ico, div_eq_inv_mul]

/-- The positive sequence and its reflected negative sequence, both with multiplicity. -/
def signedOrdinate : ℤ → ℝ
  | Int.ofNat j => ordinate j
  | Int.negSucc j => -ordinate j

def scaledPosition (T t : ℝ) (j : ℤ) : ℝ :=
  unfoldingScale T * (signedOrdinate j - t)

private theorem ordinate_pos (j : ℕ) : 0 < ordinate j := by
  obtain ⟨T, h, he⟩ := exists_cutoff_ordinate j
  rw [he]
  exact (cutoffOrdinate_bounds h).1

private theorem ordinate_mono : Monotone ordinate := by
  intro i j hij
  exact (ordinate_le_iff_count i _).mpr (hij.trans_lt ((ordinate_le_iff_count j _).mp le_rfl))

theorem signedOrdinate_monotone : Monotone signedOrdinate := by
  intro i j hij
  cases i with
  | ofNat i =>
    cases j with
    | ofNat j => exact ordinate_mono (Int.ofNat_le.mp hij)
    | negSucc j =>
      exact (not_le_of_gt ((Int.negSucc_lt_zero j).trans_le (Int.natCast_nonneg i)) hij).elim
  | negSucc i =>
    cases j with
    | ofNat j => exact (neg_nonpos.mpr (ordinate_pos i).le).trans (ordinate_pos j).le
    | negSucc j => exact neg_le_neg (ordinate_mono (by omega))

/-- One common physical translation keeps every occurrence in chronological order. -/
theorem scaledPosition_monotone {T : ℝ} (hT : 1 < T) (t : ℝ) :
    Monotone (scaledPosition T t) := by
  intro i j hij
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (signedOrdinate_monotone hij) t) hL.le

/-- Ordered tuples of different occurrence labels. Positions may coincide. -/
def physicalTest {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ) (T t : ℝ) : ℝ :=
  ∑' e : Fin (k + 1) ↪ ℤ, f (fun i => scaledPosition T t (e i))

/-- Compact tests use one finite set of label tuples for the entire dyadic interval.
Labels in that set can lie outside the interval of sampling heights. -/
theorem physicalTest_eq_finite {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : HasCompactSupport f) {T : ℝ} (hT : 1 < T) :
    ∃ B : Finset (Fin (k + 1) ↪ ℤ), ∀ t ∈ Icc T (2 * T),
      physicalTest f T t = ∑ e ∈ B, f (fun i => scaledPosition T t (e i)) := by
  classical
  have hc : IsCompact (tsupport f) := hf
  obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  let b := 2 * T + C / unfoldingScale T
  let J := (Finset.range (Ncount 0 b)).image Int.ofNat ∪
    (Finset.range (Ncount 0 b)).image Int.negSucc
  let B : Set (Fin (k + 1) ↪ ℤ) := {e | ∀ i, e i ∈ J}
  have hb : B.Finite := by
    have hh := Set.Finite.pi (fun _ : Fin (k + 1) => J.finite_toSet)
    refine (hh.preimage (f := fun e : Fin (k + 1) ↪ ℤ => (e : Fin (k + 1) → ℤ))
      Function.Embedding.coe_injective.injOn).subset ?_
    intro e he i _
    exact he i
  refine ⟨hb.toFinset, fun t ht => ?_⟩
  unfold physicalTest
  apply tsum_eq_sum
  intro e he
  by_contra hne
  apply he
  apply hb.mem_toFinset.mpr
  intro i
  let x := fun i => scaledPosition T t (e i)
  have hx : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from hne)
  have hi : |x i| ≤ C := (show |x i| ≤ ‖x‖ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i).trans (hC x hx)
  have hd : |signedOrdinate (e i) - t| ≤ C / unfoldingScale T :=
    (le_div_iff₀ hL).mpr (by simpa [x, scaledPosition, abs_mul, abs_of_pos hL, mul_comm] using hi)
  have hj : |signedOrdinate (e i)| ≤ b := calc
    _ = |(signedOrdinate (e i) - t) + t| := by rw [sub_add_cancel]
    _ ≤ |signedOrdinate (e i) - t| + |t| := abs_add_le _ _
    _ ≤ b := by
      rw [abs_of_nonneg (le_trans (by linarith : 0 ≤ T) ht.1)]
      dsimp [b]
      linarith [ht.2]
  cases hz : e i with
  | ofNat j =>
    have hu : |ordinate j| ≤ b := by simpa [hz, signedOrdinate] using hj
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr ((ordinate_le_iff_count j b).mp ((le_abs_self _).trans hu)), rfl⟩)
  | negSucc j =>
    have hu : |ordinate j| ≤ b := by simpa [hz, signedOrdinate] using hj
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr ((ordinate_le_iff_count j b).mp ((le_abs_self _).trans hu)), rfl⟩)

/-- Every compact continuous test gives an integrable physical correlation statistic. -/
theorem physicalTest_intervalIntegrable {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) {T : ℝ} (hT : 1 < T) :
    IntervalIntegrable (physicalTest f T) volume T (2 * T) := by
  obtain ⟨B, hB⟩ := physicalTest_eq_finite hs hT
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
  have hf : Continuous (fun t : ℝ => ∑ e ∈ B, f (fun i => scaledPosition T t (e i))) := by
    apply continuous_finsetSum
    intro e _
    exact hc.comp (continuous_pi (fun i =>
      continuous_const.mul (continuous_const.sub continuous_id)))
  exact hf.continuousOn.congr (fun t ht => hB t ht)

def sineIntegral {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∫ x : Fin (k + 1) → ℝ, f x * Matrix.det (fun i j => Real.sinc (Real.pi * (x i - x j)))

/-- Theorem 2(i), full factorial correlation convergence for the physically translated zeros. -/
def ConditionI : Prop :=
  ∀ (k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ), Continuous f → HasCompactSupport f →
    Tendsto (fun T => ∫ t, physicalTest f T t ∂heightMeasure T) atTop (𝓝 (sineIntegral f))

theorem conditionI_iff_dyadic_integrals : ConditionI ↔
    ∀ (k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ), Continuous f → HasCompactSupport f →
      Tendsto (fun T => (∫ t in T..2 * T, physicalTest f T t) / T) atTop (𝓝 (sineIntegral f)) := by
  have he {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ) :
      (fun T => ∫ t, physicalTest f T t ∂heightMeasure T) =ᶠ[atTop]
        fun T => (∫ t in T..2 * T, physicalTest f T t) / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact expected_eq_intervalMean hT _
  exact ⟨fun h k f hc hs => (h k f hc hs).congr' (he f),
    fun h k f hc hs => (h k f hc hs).congr' (he f).symm⟩

/-- Corollary 35 written with a fixed order, width and bound. The published
existence of a suitable constant for each positive width and order is external. -/
def CountMomentBound (k : ℕ) (A C : ℝ) : Prop :=
  ∀ T : ℝ, 3 ≤ T → (∫ t in T..2 * T, (Ncount t (t + A / Real.log T) : ℝ)^k) ≤ C * T

theorem countMoment_iff_uniform_height (k : ℕ) (A C : ℝ) : CountMomentBound k A C ↔
    ∀ T : ℝ, 3 ≤ T → (∫ t, (Ncount t (t + A / Real.log T) : ℝ)^k ∂heightMeasure T) ≤ C := by
  constructor <;> intro h T hT
  · have hp : 0 < T := by linarith
    rw [expected_eq_intervalMean hp]
    exact (div_le_iff₀ hp).mpr (h T hT)
  · have hp : 0 < T := by linarith
    have he := h T hT
    rw [expected_eq_intervalMean hp] at he
    exact (div_le_iff₀ hp).mp he

/-- The existing fourth-moment input from §5.3 has exactly this random-height meaning. -/
theorem fourthMoment_iff_uniform_height (A C : ℝ) : DyadicOrdinateFourthMoment A C ↔
    ∀ T : ℝ, 3 ≤ T → (∫ t, (Ncount t (t + A / Real.log T) : ℝ)^4 ∂heightMeasure T) ≤ C :=
  countMoment_iff_uniform_height 4 A C

/-- info: 'RiemannResearch.Analysis.AriasRodgersHeight.height_count_cell_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms height_count_cell_probability

end RiemannResearch.Analysis.AriasRodgersHeight
