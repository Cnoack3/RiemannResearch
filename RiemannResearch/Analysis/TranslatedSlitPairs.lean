import RiemannResearch.Analysis.OrdinateWindowVariance
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Push

/-!
# Translated slit factorial moment

A label at ordinate x belongs to (t,t+h] exactly when t belongs to [x-h,x).
The integral of the unordered-pair count is the sum of the overlap triangles.
Different labels are never identified when their ordinates agree.

Source: user-provided translated-slit argument, 2026-12-03.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.TranslatedSlitPairs

/-- Number of occurrence labels in the translated half-open slit. -/
def slitCount {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h t : ℝ) : ℕ :=
  (s.filter fun i => t < x i ∧ x i ≤ t+h).card

/-- The natural-valued occurrence count is measurable in the translating start. -/
theorem slitCount_measurable {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) :
    Measurable (slitCount s x h) := by
  classical
  have he : slitCount s x h = fun t =>
      ∑ i ∈ s, (Ico (x i-h) (x i)).indicator (fun _ => (1 : ℕ)) t := by
    funext t
    unfold slitCount
    calc
      _ = ∑ i ∈ s, if t < x i ∧ x i ≤ t+h then (1 : ℕ) else 0 := by
        simpa using (Finset.sum_boole (R := ℕ) (fun i => t < x i ∧ x i ≤ t+h) s).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Set.indicator, mem_Ico]
        congr 1
        apply propext
        constructor <;> intro ht <;> constructor <;> linarith
  rw [he]
  exact Finset.measurable_sum s fun i _ =>
    measurable_const.indicator measurableSet_Ico

/-- The corresponding pulse as a function of the start. -/
def slitPulse (h x t : ℝ) : ℝ :=
  (Ico (x-h) x).indicator (fun _ => 1) t

theorem slitPulse_eq (h x t : ℝ) :
    slitPulse h x t = if t < x ∧ x ≤ t+h then 1 else 0 := by
  simp only [slitPulse, Set.indicator, mem_Ico]
  congr 1
  apply propext
  constructor <;> intro ht <;> constructor <;> linarith

theorem slitCount_cast {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h t : ℝ) :
    (slitCount s x h t : ℝ) = ∑ i ∈ s, slitPulse h (x i) t := by
  classical
  simp only [slitCount, slitPulse_eq, ← Finset.sum_boole]

theorem choose_two_cast (n : ℕ) :
    (n.choose 2 : ℝ) = ((n : ℝ)^2 - n) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

theorem slitPulse_integrable (h x : ℝ) : Integrable (slitPulse h x) := by
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem integral_slitPulse (h x : ℝ) (hh : 0 ≤ h) :
    (∫ t : ℝ, slitPulse h x t) = h := by
  simp only [slitPulse, integral_indicator_const (1 : ℝ) measurableSet_Ico,
    Real.volume_real_Ico, smul_eq_mul, mul_one]
  rw [sub_sub_cancel, max_eq_left hh]

theorem slitPulse_mul (h x y t : ℝ) :
    slitPulse h x t * slitPulse h y t =
      (Ico (max (x-h) (y-h)) (min x y)).indicator (fun _ => 1) t := by
  have hs : Ico (x-h) x ∩ Ico (y-h) y =
      Ico (max (x-h) (y-h)) (min x y) := Ico_inter_Ico
  rw [← hs]
  simp only [slitPulse, Set.indicator, mem_inter_iff]
  split_ifs <;> simp_all

theorem slitPulse_mul_integrable (h x y : ℝ) :
    Integrable (fun t => slitPulse h x t * slitPulse h y t) := by
  simp_rw [slitPulse_mul]
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem integral_slitPulse_mul (h x y : ℝ) :
    (∫ t : ℝ, slitPulse h x t * slitPulse h y t) =
      max (h - |x-y|) 0 := by
  simp_rw [slitPulse_mul]
  simp only [integral_indicator_const (1 : ℝ) measurableSet_Ico,
    Real.volume_real_Ico, smul_eq_mul, mul_one,
    OrdinateWindowVariance.overlap_triangle]

theorem slitCount_integrable {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) :
    Integrable (fun t => (slitCount s x h t : ℝ)) := by
  simp_rw [slitCount_cast]
  exact integrable_finsetSum s fun i _ => slitPulse_integrable h (x i)

theorem slitCount_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h t : ℝ) :
    (slitCount s x h t : ℝ)^2 =
      ∑ i ∈ s, ∑ j ∈ s, slitPulse h (x i) t * slitPulse h (x j) t := by
  rw [slitCount_cast]
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem slitCount_sq_integrable {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) :
    Integrable (fun t => (slitCount s x h t : ℝ)^2) := by
  simp_rw [slitCount_sq]
  exact integrable_finsetSum s fun i _ =>
    integrable_finsetSum s fun j _ => slitPulse_mul_integrable h (x i) (x j)

theorem integral_slitCount {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h : ℝ) (hh : 0 ≤ h) :
    (∫ t : ℝ, (slitCount s x h t : ℝ)) = (s.card : ℝ) * h := by
  simp_rw [slitCount_cast]
  rw [integral_finsetSum s (fun i _ => slitPulse_integrable h (x i))]
  simp only [integral_slitPulse h _ hh, Finset.sum_const, nsmul_eq_mul]

theorem integral_slitCount_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) :
    (∫ t : ℝ, (slitCount s x h t : ℝ)^2) =
      ∑ i ∈ s, ∑ j ∈ s, max (h - |x i-x j|) 0 := by
  simp_rw [slitCount_sq]
  rw [integral_finsetSum s (fun i _ =>
    integrable_finsetSum s (fun j _ => slitPulse_mul_integrable h (x i) (x j)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum s (fun j _ => slitPulse_mul_integrable h (x i) (x j))]
  simp only [integral_slitPulse_mul]

theorem slitChoose_integrable {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) :
    Integrable (fun t => ((slitCount s x h t).choose 2 : ℝ)) := by
  simp_rw [choose_two_cast]
  exact ((slitCount_sq_integrable s x h).sub (slitCount_integrable s x h)).div_const 2

/-- The exact diagonal is subtracted; equal-ordinate pairs of different labels remain. -/
theorem integral_slitChoose_eq_allPairs {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h : ℝ) (hh : 0 ≤ h) :
    (∫ t : ℝ, ((slitCount s x h t).choose 2 : ℝ)) =
      ((∑ i ∈ s, ∑ j ∈ s, max (h - |x i-x j|) 0) - (s.card : ℝ)*h) / 2 := by
  simp_rw [choose_two_cast]
  rw [integral_div, integral_sub (slitCount_sq_integrable s x h) (slitCount_integrable s x h),
    integral_slitCount_sq, integral_slitCount s x h hh]

private theorem symmetric_sum {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (f : ι → ι → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) =
      (∑ i ∈ s, f i i) + 2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) := by
  have hpair (i j : ι) : f i j =
      (if i = j then f i i else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | he | hji
    · simp [hij, hij.ne, not_lt.mpr hij.le]
    · subst j
      simp
    · simp [hji, hji.ne', not_lt.mpr hji.le]
  have hd : (∑ i ∈ s, ∑ j ∈ s, if i = j then f i i else 0) = ∑ i ∈ s, f i i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  have hr : (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hf j i]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        ((if i = j then f i i else 0) + (if i < j then f i j else 0) +
          (if j < i then f i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_congr rfl fun j hj => hpair i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, hd, hr]
      ring

/-- Each unordered label pair appears once, even when the ordinates coincide. -/
theorem integral_slitChoose_eq_unorderedPairs {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (x : ι → ℝ) (h : ℝ) (hh : 0 ≤ h) :
    (∫ t : ℝ, ((slitCount s x h t).choose 2 : ℝ)) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then max (h - |x i-x j|) 0 else 0 := by
  rw [integral_slitChoose_eq_allPairs s x h hh,
    symmetric_sum s (fun i j => max (h - |x i-x j|) 0)
      (fun i j => by rw [abs_sub_comm])]
  simp only [sub_self, abs_zero, sub_zero, max_eq_left hh,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- A tied pair contributes its full slit length. -/
theorem tied_pair_triangle {h x y : ℝ} (hh : 0 ≤ h) (hxy : x = y) :
    max (h - |x-y|) 0 = h := by
  simp [hxy, max_eq_left hh]

/-- info: 'RiemannResearch.Analysis.TranslatedSlitPairs.integral_slitChoose_eq_allPairs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_slitChoose_eq_allPairs

/-- info: 'RiemannResearch.Analysis.TranslatedSlitPairs.integral_slitChoose_eq_unorderedPairs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_slitChoose_eq_unorderedPairs

end RiemannResearch.Analysis.TranslatedSlitPairs
