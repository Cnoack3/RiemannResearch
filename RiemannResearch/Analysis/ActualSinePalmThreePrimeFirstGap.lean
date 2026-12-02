import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.ConsecutiveRatioGapDecoder
import RiemannResearch.Analysis.SinePalmGapBlockSieve
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The first actual zero gap from a signed contour and the primes 2, 3, 5

The cumulative-spacing formulation of the GUE hypothesis in Arias de Reyna
and Rodgers, Theorem 2(iv) and §5.2, https://arxiv.org/abs/2311.13441,
uses a uniform occurrence label. Its first forward point is the sine-Palm
gap. We use the gamma-density primitive for the Riemann--Siegel unfolding.
The signed prime prefix uses the complete Landau rectangle. The two ratios
at the unfolded endpoints use only 2, 3 and 5 and have common denominator 3.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ThreePrimeFirstGap

open ActualZeroOrdinate ActualZeroDiscrepancy PrimeCountingWindow
open ActualInfinitePrimeTorus

/-- The zero-based inverse of the global occurrence count. -/
def ordinate (j : ℕ) : ℝ := sInf {t : ℝ | j < Ncount 0 t}

/-- At every finite cutoff containing the label this is the actual sorted ordinate. -/
theorem ordinate_eq_cutoff {j : ℕ} {T : ℝ} (hj : j < Ncount 0 T) :
    ordinate j = cutoffOrdinate T j := by
  have he : {t : ℝ | j < Ncount 0 t} = Ici (cutoffOrdinate T j) := by
    ext t
    change j < Ncount 0 t ↔ cutoffOrdinate T j ≤ t
    by_cases ht : t ≤ T
    · simpa [min_eq_right ht] using (cutoffOrdinate_le_iff_lt_Ncount (b := t) hj).symm
    · have hTt := le_of_not_ge ht
      exact iff_of_true (hj.trans_le (Ncount_mono le_rfl hTt)) ((cutoffOrdinate_le T j).trans hTt)
  rw [ordinate, he, csInf_Ici]

/-- Every global rank is attained by a genuine occurrence in a finite list. -/
theorem exists_cutoff_ordinate (j : ℕ) :
    ∃ T : ℝ, j < Ncount 0 T ∧ ordinate j = cutoffOrdinate T j := by
  obtain ⟨c, hc, hlarge⟩ := exists_count_normalization
  obtain ⟨T, hl, hT, hlog⟩ := (hlarge.and ((eventually_gt_atTop ((j : ℝ) / c)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 1))).exists
  have hj : (j : ℝ) < c * T := by simpa [mul_comm] using (div_lt_iff₀ hc).mp hT
  have hn : 0 ≤ c * T := (Nat.cast_nonneg j).trans hj.le
  have hlt : (j : ℝ) < Ncount 0 T :=
    hj.trans_le ((le_mul_of_one_le_right hn hlog).trans hl)
  have hcount : j < Ncount 0 T := by exact_mod_cast hlt
  exact ⟨T, hcount, ordinate_eq_cutoff hcount⟩

/-- Inverse of the right-continuous signed contour at the same label. -/
def contourOrdinate (A : ℝ) (j : ℕ) : ℝ :=
  sInf {t : ℝ | (j : ℝ) < primePrefix A t}

theorem contourOrdinate_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (j : ℕ) :
    contourOrdinate A j = ordinate j := by
  unfold contourOrdinate ordinate
  congr 1
  ext t
  change (j : ℝ) < primePrefix A t ↔ j < Ncount 0 t
  rw [primePrefix_eq_count hA hb]
  exact_mod_cast Iff.rfl

/-- At a real unfolded argument x these are (2/3)^(ix) and (5/3)^(ix). -/
def encode235 (x : ℝ) : Circle × Circle :=
  (backwardPhase ⟨2, by decide⟩ ⟨3, by decide⟩ x,
   backwardPhase ⟨5, by decide⟩ ⟨3, by decide⟩ x)

theorem continuous_encode235 : Continuous encode235 := by
  have hc (p q : Nat.Primes) : Continuous (backwardPhase p q) := by
    rw [funext (backwardPhase_eq_exp p q)]
    fun_prop
  exact (hc _ _).prodMk (hc _ _)

theorem encode235_sub (a b : ℝ) : encode235 (a - b) = encode235 a / encode235 b := by
  exact Prod.ext (backwardPhase_sub _ _ a b) (backwardPhase_sub _ _ a b)

/-- Exact theta/pi differences from one occurrence to each of its forward neighbors. -/
def positions (j k : ℕ) : ℝ :=
  smoothCount (ordinate (j + k + 1)) - smoothCount (ordinate j)

/-- Ratio of the two encoded unfolded contour endpoints, at consecutive labels. -/
def contourObservation (A : ℝ) (j : ℕ) : Circle × Circle :=
  encode235 (smoothCount (contourOrdinate A (j + 1))) /
    encode235 (smoothCount (contourOrdinate A j))

theorem contourObservation_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (j : ℕ) :
    contourObservation A j = encode235 (positions j 0) := by
  simp only [contourObservation, contourOrdinate_eq hA hb, positions, Nat.add_zero,
    encode235_sub]

/-- Consecutive labels at the same ordinate give the identity in both circle coordinates. -/
theorem contourObservation_of_tie {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {j : ℕ} (htie : ordinate (j + 1) = ordinate j) : contourObservation A j = 1 := by
  simp [contourObservation, contourOrdinate_eq hA hb, htie]

/-- Sample labels 0 through N, retaining the true successor of the final label. -/
def labelLaw {E : Type*} [MeasurableSpace E] (N : ℕ) (f : ℕ → E) : ProbabilityMeasure E :=
  ⟨((PMF.uniformOfFintype (Fin (N + 1))).map (fun j => f j.val)).toMeasure, inferInstance⟩

/-- Push forward a uniform occurrence law along a measurable observation. -/
theorem labelLaw_map {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]
    (N : ℕ) (f : ℕ → E) (g : E → D) (hg : Measurable g) :
    (labelLaw N f).map hg.aemeasurable = labelLaw N (fun j => g (f j)) := by
  apply Subtype.ext
  change Measure.map g (((PMF.uniformOfFintype (Fin (N + 1))).map (fun j => f j.val)).toMeasure) = _
  rw [PMF.toMeasure_map g _ hg]
  simp only [labelLaw, PMF.map_comp, Function.comp_def]

/-- The first d + 1 coordinates of an infinite forward position sequence. -/
def projectBlock (d : ℕ) (y : ℕ → ℝ) (i : Fin (d + 1)) : ℝ := y i.val

theorem continuous_projectBlock (d : ℕ) : Continuous (projectBlock d) :=
  continuous_pi fun i => continuous_apply i.val

/-- GUE in its joint cumulative-spacing formulation. Each upper threshold
lies below Q, the upper edge of the integration box. The first field
specifies the limiting law by its reduced-sine determinant series. -/
structure GUESpacings (P : ProbabilityMeasure (ℕ → ℝ)) : Prop where
  palm : ∀ (d : ℕ) (x : Fin (d + 1) → ℝ) (Q : ℝ), 0 ≤ Q → (∀ i, x i ≤ Q) →
    (P : Measure (ℕ → ℝ)).real {y | ∀ i : Fin (d + 1), y i.val ≤ x i} =
      SinePalmGapBlockSieve.palmBlockSeries Q x
  blocks : ∀ d : ℕ, Tendsto
    (fun N => labelLaw N (fun j (i : Fin (d + 1)) => positions j i.val)) atTop
    (𝓝 (P.map (continuous_projectBlock d).measurable.aemeasurable))

/-- First forward ordinate under the model Palm law. -/
def firstPalmLaw (P : ProbabilityMeasure (ℕ → ℝ)) : ProbabilityMeasure ℝ :=
  P.map (continuous_apply 0).measurable.aemeasurable

theorem firstPalmLaw_cdf {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P)
    (q : ℝ) (hq : 0 ≤ q) :
    (firstPalmLaw P : Measure ℝ).real (Iic q) =
      SinePalmGapBlockSieve.palmBlockSeries (d := 0) q (fun _ => q) := by
  unfold firstPalmLaw Measure.real
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_apply 0).measurable measurableSet_Iic]
  have he : (fun y : ℕ → ℝ => y 0) ⁻¹' Iic q = {y | ∀ i : Fin (0+1), y i.val ≤ q} := by
    ext y
    simp
  rw [he]
  exact h.palm 0 (fun _ => q) q hq (fun _ => le_rfl)

/-- The one-coordinate, K = 1 case of GUE formulation (iv). -/
theorem actual_firstGap_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P) :
    Tendsto (fun N => labelLaw N (fun j => positions j 0)) atTop (𝓝 (firstPalmLaw P)) := by
  have ev : Continuous (fun x : Fin 1 → ℝ => x 0) := continuous_apply 0
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h.blocks 0) ev
  have proj := continuous_projectBlock 0
  have he : (P.map proj.measurable.aemeasurable).map ev.measurable.aemeasurable =
      firstPalmLaw P := by
    apply Subtype.ext
    change Measure.map (fun x : Fin 1 → ℝ => x 0)
      (Measure.map (projectBlock 0) (P : Measure _)) =
      Measure.map (fun y : ℕ → ℝ => y 0) (P : Measure _)
    rw [Measure.map_map ev.measurable proj.measurable]
    rfl
  rw [he] at hm
  exact hm.congr (fun N => labelLaw_map N (fun j (i : Fin 1) => positions j i.val)
    (fun x : Fin 1 → ℝ => x 0) ev.measurable)

/-- Weak convergence for the actual encoded first gap. -/
theorem actual_encoded235_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P) :
    Tendsto (fun N => labelLaw N (fun j => encode235 (positions j 0))) atTop
      (𝓝 ((firstPalmLaw P).map continuous_encode235.measurable.aemeasurable)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actual_firstGap_tendsto h) continuous_encode235
  exact ht.congr (fun N => labelLaw_map N _ encode235 continuous_encode235.measurable)

/-- The same limiting law from the two signed-contour endpoints. -/
theorem contour235_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P)
    {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    Tendsto (fun N => labelLaw N (contourObservation A)) atTop
      (𝓝 ((firstPalmLaw P).map continuous_encode235.measurable.aemeasurable)) := by
  simpa only [funext (contourObservation_eq hA hb)] using actual_encoded235_tendsto h

/-- There exists a valid common lower endpoint for the complete contour. -/
theorem exists_contour235_tendsto {P : ProbabilityMeasure (ℕ → ℝ)} (h : GUESpacings P) :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧ cutoff A = ∅ ∧
      Tendsto (fun N => labelLaw N (contourObservation A)) atTop
        (𝓝 ((firstPalmLaw P).map continuous_encode235.measurable.aemeasurable)) := by
  obtain ⟨A, hA, hlt, hb⟩ := exists_empty_lower_landau_cutoff
  exact ⟨A, hA, hlt, hb, contour235_tendsto h hA hb⟩

/-- info: 'RiemannResearch.Analysis.ThreePrimeFirstGap.actual_encoded235_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_encoded235_tendsto

/-- info: 'RiemannResearch.Analysis.ThreePrimeFirstGap.contour235_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contour235_tendsto

end RiemannResearch.Analysis.ThreePrimeFirstGap
