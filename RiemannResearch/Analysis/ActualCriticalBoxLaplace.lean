/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDistinctLocalLaw
import RiemannResearch.Analysis.WeightedSineFactorialTest
import Mathlib.MeasureTheory.Function.Floor

/-!
# Factorial tests on actual distinct ordinates and critical-line Laplace laws

A retained unit mean tending to one supplies the density statement. At each
fixed order the arithmetic input is the mean of the elementary symmetric
coefficient in the actual translated-box marks. The resulting Laplace limit
holds for the critical-line occurrence labels, including multiplicities.
For a disjoint positive-weight step test the sine parameters are its total
mark mass Q and its normalized mark measure η. Zero weights and empty boxes
are allowed. For overlapping boxes the list counts a label once per box it
occupies, so its coefficient hypotheses correspond to that convention.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualDistinctWindowDensity
open ActualZeroOrdinate TranslatedZeroWindow WeightedFactorialTest DysonFourPoint

/-- Uniform-center measure on the unfolded observation interval at positive V. -/
def boxCenterMeasure (V : ℝ) : Measure ℝ :=
  ENNReal.ofReal V⁻¹ • volume.restrict (Icc 0 V)

theorem integral_boxCenterMeasure {V : ℝ} (hV : 0 < V) (f : ℝ → ℝ) :
    (∫ z, f z ∂boxCenterMeasure V) = centerMean V f := by
  rw [boxCenterMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hV.le)]
  simp [centerMean, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- A list has one test weight per occurrence in each observed box. -/
def boxLevels {m : ℕ} (t : Fin m → ℝ) (n : Fin m → ℕ) : List ℝ :=
  (List.ofFn (fun i => List.replicate (n i) (t i))).flatten

def boxMarks {m : ℕ} (t : Fin m → ℝ) (n : Fin m → ℕ) : List ℝ :=
  (boxLevels t n).map fun x => 1 - Real.exp (-x)

def boxLaplaceTest {m : ℕ} (t : Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  Real.exp (-(∑ i, t i * max (x i) 0))

theorem boxMarks_survival {m : ℕ} (t : Fin m → ℝ) (n : Fin m → ℕ) :
    survival (boxMarks t n) = boxLaplaceTest t (fun i => (n i : ℝ)) := by
  rw [boxMarks, survival_of_laplace_marks]
  simp [boxLevels, boxLaplaceTest, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    List.sum_replicate, nsmul_eq_mul, mul_comm]

theorem boxMarks_mem_unitInterval {m : ℕ} {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i)
    (n : Fin m → ℕ) {x : ℝ} (hx : x ∈ boxMarks t n) : x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  obtain ⟨l,hl,hw⟩ := List.mem_flatten.mp hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  have he := (List.mem_replicate.mp hw).2
  subst w
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht i))),
    sub_le_self _ (Real.exp_pos _).le⟩

/-- The integer counts underlying the joint real-valued box test. -/
def boxCounts {m : ℕ} (u : ℝ → ℝ) (T : ℝ) (K : Finset (Copies T))
    (a b : Fin m → ℝ) (z : ℝ) (i : Fin m) : ℕ :=
  (windowLabels (position u T) K (a i) (b i) z).card

theorem integrable_windowBoxFunction {ι : Type*} {m : ℕ} (p : ι → ℝ) (V : ℝ) (K : Finset ι)
    (a b : Fin m → ℝ) (F : (Fin m → ℕ) → ℝ) :
    Integrable (fun z => F (fun i => (windowLabels p K (a i) (b i) z).card)) (boxCenterMeasure V) := by
  classical
  have hm : Measurable (fun z i => (windowLabels p K (a i) (b i) z).card) := by
    apply measurable_pi_lambda _ (fun i => ?_)
    have h := (measurable_windowCount p K (a i) (b i)).nat_floor
    simpa only [windowCount_eq_card, Nat.floor_natCast] using h
  let obs (z : ℝ) (i : Fin m) : Fin (K.card+1) :=
    ⟨(windowLabels p K (a i) (b i) z).card,Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  let C := ∑ v : Fin m → Fin (K.card+1), ‖F (fun i => (v i : ℕ))‖
  have hb (z : ℝ) : ‖F (fun i => (windowLabels p K (a i) (b i) z).card)‖ ≤ C := by
    exact Finset.single_le_sum (f := fun v : Fin m → Fin (K.card+1) => ‖F (fun i => (v i : ℕ))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (obs z))
  have hi : IntegrableOn (fun z => F (fun i => (windowLabels p K (a i) (b i) z).card)) (Icc 0 V) :=
    IntegrableOn.of_bound (by simp) ((measurable_of_countable F).comp hm).aestronglyMeasurable C
      (ae_of_all _ hb)
  exact hi.smul_measure ENNReal.ofReal_ne_top

theorem coefficient_one_eq_sum (l : List ℝ) : coefficient l 1 = l.sum := by
  have h0 (v : List ℝ) : coefficient v 0 = 1 := by cases v <;> rfl
  induction l with
  | nil => rfl
  | cons w v ih =>
    change coefficient v 1 + w * coefficient v 0 = w + v.sum
    rw [ih, h0]
    ring

theorem singlePoint_windowMean (η : ProbabilityMeasure ℝ) : windowMean η 1 = 1 := by
  simp [windowMean, Matrix.det_fin_one, sineGram, S]

/-- The ordinary box-mark encoding at one interval of weight log 2. -/
theorem single_box_logTwo_marks (n : ℕ) :
    boxMarks (fun _ : Fin 1 => Real.log 2) (fun _ => n) = List.replicate n (1/2 : ℝ) := by
  have h : 1 - Real.exp (-Real.log 2) = (1/2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    norm_num
  simp [boxMarks, boxLevels, List.ofFn_succ, h]

/-- Taking constant test height log 2 gives one mark of value 1/2 per
unit-window occurrence. Its first factorial coefficient supplies unit mean. -/
theorem unitMean_of_halfMark_first_coefficient
    (s : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T) (η : ProbabilityMeasure ℝ)
    (hfirst : Tendsto (fun T => ∫ z, coefficient (boxMarks (fun _ : Fin 1 => Real.log 2)
      (fun _ => (windowLabels (position u T) (representatives T (s T)) 0 1 z).card)) 1
      ∂boxCenterMeasure (V T)) atTop (𝓝 ((1/2) * windowMean η 1))) :
    Tendsto (fun T => centerMean (V T)
      (windowCount (position u T) (representatives T (s T)) 0 1)) atTop (𝓝 1) := by
  have h := hfirst.const_mul 2
  rw [singlePoint_windowMean, mul_one, show (2 : ℝ)*(1/2) = 1 by norm_num] at h
  apply h.congr'
  filter_upwards [hV] with T hv
  rw [integral_boxCenterMeasure hv]
  simp only [single_box_logTwo_marks, coefficient_one_eq_sum, List.sum_replicate, nsmul_eq_mul,
    centerMean, windowCount_eq_card]
  rw [integral_mul_const]
  ring

/-- The unfolding map can vary with observation height. The retained distinct unit mean
and the fixed-order model comparisons are separate inputs. -/
theorem density_and_critical_laplace_with_unfolding {m : ℕ}
    (s : (T : ℝ) → Finset (Copies T)) (u : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (hu : Tendsto (fun T => centerMean (V T)
      (windowCount (position (u T) T) (representatives T (s T)) 0 1)) atTop (𝓝 1))
    (a b t : Fin m → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hla : ∀ i, l ≤ a i) (hbr : ∀ i, b i ≤ r) (ht : ∀ i, 0 ≤ t i)
    (η : ProbabilityMeasure ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hmatch : ∀ k, Tendsto (fun T => ∫ z, coefficient
      (boxMarks t (boxCounts (u T) T (representatives T (s T)) a b z)) k ∂boxCenterMeasure (V T))
      atTop (𝓝 (Q ^ k / k.factorial * windowMean η k))) :
    DensityLimits s V ∧ Tendsto (fun T => boxMean (u T) T (V T) (lineLabels T) a b (boxLaplaceTest t))
      atTop (𝓝 (windowSeries η Q)) := by
  have hd := density_of_distinct_unit_mean_with_unfolding s u V hV hn hu
  refine ⟨hd,critical_boxMean_tendsto_with_unfolding s u V hV hn hd a b hlr hla hbr (boxLaplaceTest t) ?_ ?_ ?_⟩
  · unfold boxLaplaceTest
    fun_prop
  · intro x
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (le_max_right _ _)))⟩
  · have h := laplace_product_tendsto_of_sine_coefficients
      (fun T => boxCenterMeasure (V T))
      (fun T z => boxMarks t (boxCounts (u T) T (representatives T (s T)) a b z))
      (fun T z _ hx => boxMarks_mem_unitInterval ht _ hx)
      (fun T k => integrable_windowBoxFunction (position (u T) T) (V T) _ a b (fun n => coefficient (boxMarks t n) k))
      (fun T => integrable_windowBoxFunction (position (u T) T) (V T) _ a b (fun n => survival (boxMarks t n)))
      η Q hQ hmatch
    apply h.congr'
    filter_upwards [hV] with T hv
    rw [integral_boxCenterMeasure hv]
    unfold boxMean
    congr 1
    funext z
    simp only [boxMarks_survival, boxCounts, windowCount_eq_card]

theorem density_and_critical_laplace_of_box_coefficients {m : ℕ}
    (s : (T : ℝ) → Finset (Copies T)) (u V : ℝ → ℝ)
    (hV : ∀ᶠ T : ℝ in atTop, 0 < V T)
    (hn : Tendsto (fun T => (Ncount 0 T : ℝ) / V T) atTop (𝓝 1))
    (ηunit : ProbabilityMeasure ℝ)
    (hfirst : Tendsto (fun T => ∫ z, coefficient (boxMarks (fun _ : Fin 1 => Real.log 2)
      (fun _ => (windowLabels (position u T) (representatives T (s T)) 0 1 z).card)) 1
      ∂boxCenterMeasure (V T)) atTop (𝓝 ((1/2) * windowMean ηunit 1)))
    (a b t : Fin m → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hla : ∀ i, l ≤ a i) (hbr : ∀ i, b i ≤ r) (ht : ∀ i, 0 ≤ t i)
    (η : ProbabilityMeasure ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hmatch : ∀ k, Tendsto (fun T => ∫ z, coefficient
      (boxMarks t (boxCounts u T (representatives T (s T)) a b z)) k ∂boxCenterMeasure (V T))
      atTop (𝓝 (Q ^ k / k.factorial * windowMean η k))) :
    DensityLimits s V ∧ Tendsto (fun T => boxMean u T (V T) (lineLabels T) a b (boxLaplaceTest t))
      atTop (𝓝 (windowSeries η Q)) :=
  density_and_critical_laplace_with_unfolding s (fun _ => u) V hV hn
    (unitMean_of_halfMark_first_coefficient s u V hV ηunit hfirst) a b t hlr hla hbr ht η Q hQ hmatch

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.density_and_critical_laplace_of_box_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_and_critical_laplace_of_box_coefficients

end RiemannResearch.Analysis.ActualDistinctWindowDensity
