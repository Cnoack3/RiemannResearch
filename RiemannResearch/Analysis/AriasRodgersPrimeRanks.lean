import RiemannResearch.Analysis.AriasRodgersFirstGapDensity
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Prime count readings for the actual indexed spacing hypothesis

Theorem 2(iv) of Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441,
uses the unfolded forward positions of every occurrence at a uniform index.
The inverse of the complete signed prime contour at frequency zero gives
these ranks exactly. Errors below half an occurrence at two test heights
certify a bracket, including at ties. We give the corresponding joint
Fourier criterion and record why powers much smaller than log T lose even
the first gap statistic. The limiting arithmetic evaluations remain open.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AriasRodgersPrimeRanks
open ThreePrimeFirstGap AriasRodgersSpacing ActualZeroOrdinate ActualZeroDiscrepancy
open ActualInfinitePrimeTorus PrimeCountingWindow

/-- An absolute prefix error below half a count certifies exactly which
zero-based ranks have been reached, even across a multiple jump. -/
theorem rank_le_iff_approximate_prefix {A t w : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (j : ℕ) (hw : |w - primePrefix A t| < 1 / 2) :
    ordinate j ≤ t ↔ (j : ℝ) + 1 / 2 < w := by
  rw [primePrefix_eq_count hA hb] at hw
  rw [AriasRodgersHeight.ordinate_le_iff_count]
  have h := abs_lt.mp hw
  constructor
  · intro hj
    have hcount : (j : ℝ) + 1 ≤ (Ncount 0 t : ℝ) := by exact_mod_cast hj
    linarith
  · intro hj
    by_contra! hle
    have hcount : (Ncount 0 t : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
    linarith

/-- Two certified prefix readings give an open-left, closed-right bracket. -/
theorem bracket_from_prefix {A a b l r : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (j : ℕ) (hl : |l - primePrefix A a| < 1 / 2) (hr : |r - primePrefix A b| < 1 / 2)
    (hlo : l ≤ (j : ℝ) + 1 / 2) (hhi : (j : ℝ) + 1 / 2 < r) :
    a < ordinate j ∧ ordinate j ≤ b :=
  ⟨lt_of_not_ge (fun h => (not_lt_of_ge hlo) ((rank_le_iff_approximate_prefix hA hb j hl).mp h)),
    (rank_le_iff_approximate_prefix hA hb j hr).mpr hhi⟩

/-- Exact, inclusive inverse ranks in the complete signed contour. -/
def contourBlock (A : ℝ) (d j : ℕ) (i : Fin (d + 1)) : ℝ :=
  smoothCount (contourOrdinate A (j + i.val + 1)) - smoothCount (contourOrdinate A j)

theorem contourBlock_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (d j : ℕ) :
    contourBlock A d j = fun i => positions j i.val := by
  funext i
  simp only [contourBlock, contourOrdinate_eq hA hb, positions]

/-- View the finite coordinate vector in its Euclidean norm for characteristic functions. -/
def asEuclidean (d : ℕ) : (Fin (d + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) :=
  (PiLp.homeomorph 2 (fun _ : Fin (d + 1) => ℝ)).symm

private theorem continuousCoordinate_iff {d : ℕ} (V : ℕ → ProbabilityMeasure (Fin (d + 1) → ℝ))
    (Q : ProbabilityMeasure (Fin (d + 1) → ℝ)) :
    Tendsto (fun N => (V N).map (asEuclidean d).continuous.measurable.aemeasurable) atTop
      (𝓝 (Q.map (asEuclidean d).continuous.measurable.aemeasurable)) ↔
        Tendsto V atTop (𝓝 Q) := by
  let e := asEuclidean d
  have hback (v : ProbabilityMeasure (Fin (d + 1) → ℝ)) :
      (v.map e.continuous.measurable.aemeasurable).map e.symm.continuous.measurable.aemeasurable =
      v := by
    apply Subtype.ext
    change Measure.map e.symm (Measure.map e (v : Measure _)) = _
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp [Function.comp_def]
  constructor
  · intro h
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h e.symm.continuous
    simpa only [hback] using h'
  · intro h
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h e.continuous

def euclideanLaw (d : ℕ) (V : ProbabilityMeasure (Fin (d + 1) → ℝ)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 1))) :=
  V.map (asEuclidean d).continuous.measurable.aemeasurable

/-- Exact equivalence with all finite-dimensional characteristic functions
read at uniformly sampled inverse-count ranks. No limiting values for the
actual contour are assumed or asserted here. -/
theorem conditionIV_iff_contour_charFun {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔ ∀ d (ξ : EuclideanSpace ℝ (Fin (d + 1))),
      let Q := P.map (continuous_projectBlock d).measurable.aemeasurable
      Tendsto (fun N => charFun (euclideanLaw d (labelLaw N (contourBlock A d)) : Measure _) ξ)
        atTop (𝓝 (charFun (euclideanLaw d Q : Measure _) ξ)) := by
  rw [conditionIV_iff_blocks]
  apply forall_congr'
  intro d
  have he : contourBlock A d = fun j i => positions j i.val := funext (contourBlock_eq hA hb d)
  rw [he]
  let V : ℕ → ProbabilityMeasure (Fin (d + 1) → ℝ) :=
    fun N => labelLaw N (fun j i => positions j i.val)
  let Q : ProbabilityMeasure (Fin (d + 1) → ℝ) :=
    P.map (continuous_projectBlock d).measurable.aemeasurable
  have h₁ : Tendsto V atTop (𝓝 Q) ↔
      Tendsto (fun N => euclideanLaw d (V N)) atTop (𝓝 (euclideanLaw d Q)) :=
    (continuousCoordinate_iff V Q).symm
  have h₂ := ProbabilityMeasure.tendsto_iff_tendsto_charFun
    (μ := fun N => euclideanLaw d (V N)) (μ₀ := euclideanLaw d Q)
  exact h₁.trans h₂

/-- Rank-dependent approximations to unfolded locations preserve every finite
block law if their uniform error through all required successors tends to zero. -/
theorem conditionIV_iff_approximate_blocks {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (P : ProbabilityMeasure (ℕ → ℝ)) (Y : ℕ → ℕ → ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hpos : ∀ n, 0 ≤ ε n)
    (hY : ∀ d : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j, j ≤ N + d + 1 →
      |Y N j - smoothCount (contourOrdinate A j)| ≤ ε N) :
    ConditionIV P ↔ ∀ d, Tendsto (fun N =>
      labelLaw N (fun j (i : Fin (d + 1)) => Y N (j + i.val + 1) - Y N j))
      atTop (𝓝 (P.map (continuous_projectBlock d).measurable.aemeasurable)) := by
  rw [conditionIV_iff_blocks]
  apply forall_congr'
  intro d
  let X := fun (_ j : ℕ) (i : Fin (d + 1)) => positions j i.val
  let B := fun N j (i : Fin (d + 1)) => Y N (j + i.val + 1) - Y N j
  have herr : Tendsto (fun N : ℕ => (∑ j ∈ Finset.range (N + 1), dist (B N j) (X N j)) /
      ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun N => 2 * ε N) atTop (𝓝 0) by
      simpa using hε.const_mul 2)
    · filter_upwards with N; positivity
    · filter_upwards [hY d] with N hN
      apply (div_le_iff₀ (by positivity : 0 < ((N + 1 : ℕ) : ℝ))).mpr
      calc
        _ ≤ ∑ _j ∈ Finset.range (N + 1), 2 * ε N := by
          apply Finset.sum_le_sum
          intro j hj
          apply (dist_pi_le_iff (mul_nonneg (by norm_num) (hpos N))).mpr
          intro i
          have hj' := Finset.mem_range.mp hj
          have hi := i.isLt
          have h₁ := hN (j + i.val + 1) (by omega)
          have h₂ := hN j (by omega)
          simp only [contourOrdinate_eq hA hb] at h₁ h₂
          rw [Real.dist_eq, abs_le]
          dsimp [B, X, positions]
          constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
            (abs_le.mp h₂).1, (abs_le.mp h₂).2]
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hM : ∀ᶠ N : ℕ in atTop, 0 < N + 1 := .of_forall Nat.zero_lt_succ
  constructor
  · intro h
    simpa [UniformLabels.law, B] using UniformLabels.transfer B X hM herr
      (by simpa [UniformLabels.law, X] using h :
        Tendsto (fun N => UniformLabels.law (N + 1) (X N)) atTop _)
  · intro h
    simpa [UniformLabels.law, X] using UniformLabels.transfer X B hM
      (by simpa only [dist_comm] using herr)
      (by simpa [UniformLabels.law, B] using h :
        Tendsto (fun N => UniformLabels.law (N + 1) (B N)) atTop _)

/-- A sublogarithmic total order collapses every raw consecutive prime-gap
character to the trivial value, even for integer orders varying with height. -/
theorem primeGapBlock_subcritical_bound {T : ℝ} (hT : 0 ≤ T) (p : Nat.Primes)
    {d : ℕ} (k : Fin d → ℤ) :
    ‖primeGapBlock T p k - (validFraction T d : ℂ)‖ ≤
      (∑ r : Fin d, |(k r : ℝ)|) * Real.log (p : ℕ) * (T / (Ncount 0 T : ℝ)) := by
  have hp : 0 ≤ Real.log (p : ℕ) :=
    (Real.log_pos (by exact_mod_cast p.property.one_lt)).le
  have hz : gapBlockTransform T (fun _ : Fin d => (0 : ℝ)) = (validFraction T d : ℂ) := by
    simp [gapBlockTransform, OrdinateLagPhase.phase, validFraction, Complex.ofReal_div]
  rw [primeGapBlock_eq, ← hz]
  simpa only [sub_zero, abs_mul, abs_of_nonneg hp, ← Finset.sum_mul] using
    (gapBlockTransform_lipschitz hT (fun r : Fin d => (k r : ℝ) * Real.log (p : ℕ))
      (fun _ : Fin d => (0 : ℝ)))

theorem primeGapBlock_tendsto_one_of_subcritical (p : Nat.Primes) {d : ℕ}
    (k : ℝ → Fin d → ℤ)
    (hk : Tendsto (fun T : ℝ => (∑ r : Fin d, |(k T r : ℝ)|) / Real.log T)
      atTop (𝓝 0)) : Tendsto (fun T => primeGapBlock T p (k T)) atTop (𝓝 1) := by
  have hb := ((hk.div tendsto_count_div_mainTerm (by norm_num : (1 : ℝ) ≠ 0)).mul_const
    (2 * Real.pi * Real.log (p : ℕ)))
  simp only [zero_div, zero_mul] at hb
  have hdiff : Tendsto (fun T : ℝ => primeGapBlock T p (k T) - (validFraction T d : ℂ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
    have h0 : 0 < T := lt_trans zero_lt_one hT
    have hlog : 0 < Real.log T := Real.log_pos hT
    have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
    apply (primeGapBlock_subcritical_bound h0.le p (k T)).trans_eq
    dsimp only [Pi.div_apply, Pi.mul_apply]
    field_simp [h0.ne', hlog.ne', hn.ne', Real.pi_ne_zero]
  have hv := validFraction_tendsto (fun _ : ℝ => d)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hc : Tendsto (fun T : ℝ => (validFraction T d : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hv
  simpa only [sub_add_cancel, zero_add] using hdiff.add hc

/-- Some frequency distinguishes the sine Palm first gap from a gap that
is identically zero. Hence the preceding subcritical limits miss this law. -/
theorem exists_firstPalm_frequency_ne_one {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) :
    ∃ ξ : ℝ, charFun (firstPalmLaw P : Measure ℝ) ξ ≠ 1 := by
  have hsub : ({0} : Set ℝ) ⊆ Set.Iic (0 : ℝ) := by simp
  have h0 := measure_mono_null hsub (firstPalmLaw_Iic_zero hP)
  by_contra! h
  have he : (firstPalmLaw P : Measure ℝ) = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext ξ
    simp [h ξ]
  rw [he] at h0
  simp at h0

#print axioms conditionIV_iff_contour_charFun
#print axioms conditionIV_iff_approximate_blocks
#print axioms primeGapBlock_tendsto_one_of_subcritical
end RiemannResearch.Analysis.AriasRodgersPrimeRanks
