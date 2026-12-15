import RiemannResearch.Analysis.FZTaperSamples
import Mathlib.Tactic

/-!
# The periodization for the two ordinary logarithmic tapers

The comparison below uses the genuine mollified zeta product. It
accounts for the integer part of a common displacement, uniformly
throughout a bounded range. See Li–Radziwiłł, IMRN 2015, Theorem 3,
https://arxiv.org/abs/1208.2684, and RH/FZVerticalAssembly.md.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open InghamMollifier
open scoped ENNReal

theorem ordinary_taper_exact {K : ℕ} (hk : 1 < K) (s : ℂ) :
    flatMollifier 1 K s =
      ∑ n ∈ Finset.Icc 1 K, (↑(1 - Real.log n / Real.log K : ℝ) : ℂ) *
        ((ArithmeticFunction.moebius n : ℂ) * Complex.exp (-s * Real.log n)) := by
  let a := fun n : ℕ =>
    (ArithmeticFunction.moebius n : ℂ) * Complex.exp (-s * Real.log n)
  have e (k : ℕ) (h : k ∈ Finset.Ico 1 K) :
      mollifier k s = ∑ n ∈ Finset.Icc 1 K, if n ≤ k then a n else 0 := by
    rw [← Finset.sum_filter]
    have he : (Finset.Icc 1 K).filter (fun n => n ≤ k) = Finset.Icc 1 k := by
      have := Finset.mem_Ico.mp h
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [he]
    rfl
  unfold flatMollifier
  refine (Finset.sum_congr rfl fun k h => congrArg (fun z : ℂ => (taperWeight 1 K k : ℂ) * z)
    (e k h)).trans ?_
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have hf : (Finset.Ico 1 K).filter (fun k => n ≤ k) = Finset.Ico n K := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hf, ← Finset.sum_mul, ← Complex.ofReal_sum, taper_tail 1 K n hu]
  have hp : 0 < Real.log K := Real.log_pos (by exact_mod_cast hk)
  rw [Nat.cast_one, Real.log_one, sub_zero, sub_div, div_self hp.ne']

def ordinaryPoint (α : ℝ) (K : ℕ) (x : ℝ) :=
  ‖riemannZeta (linePoint (x / α)) * flatMollifier 1 K (linePoint (x / α))‖ ^ 2

def periodSum (α R : ℝ) (K : ℕ) (W : ℝ → ℝ) (v : ℝ) :=
  (∑ j ∈ Finset.Icc (0 : ℤ) ⌊2 * R⌋, W (j + v) * ordinaryPoint α K (j + v)) / R

def continuousMean (α R : ℝ) (K : ℕ) (W : ℝ → ℝ) :=
  (∫ x : ℝ, W x * ordinaryPoint α K x) / R

def deviation (α : ℝ) (K : ℕ → ℕ) (W : ℕ → ℝ → ℝ) (n : ℕ) (v : ℝ) :=
  periodSum α (shellRadius n) (K n) (W n) v -
    continuousMean α (shellRadius n) (K n) (W n)

def Plateau (α U R : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ W t) ∧ ∀ t ∈ Icc (R - α * U) (4 / 3 * R + α * U), 1 ≤ W t

theorem period_comparison {α U R u : ℝ} (ha : 0 < α) (hu : |u| ≤ U)
    (hr : 2 * (α * U + 1) ≤ R) {W : ℝ → ℝ} (hw : Plateau α U R W) (K : ℕ) :
    ordinaryEnergy α R u K ≤ periodSum α R K W (Int.fract (α * u)) * R := by
  let b := ⌊α * u⌋
  let v := Int.fract (α * u)
  have hr0 : 0 < R := by
    have hU := (abs_nonneg _).trans hu
    linarith [mul_nonneg ha.le hU]
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 ha.le
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 ha.le
  have hv (j : ℤ) : ((j + b : ℤ) : ℝ) + v = (j : ℝ) + α * u := by
    simp only [Int.cast_add, v, Int.fract, b]
    ring
  have hj {j : ℤ} (h : j ∈ heightShell R) : R ≤ (j : ℝ) ∧ (j : ℝ) < 4 / 3 * R :=
    ⟨Int.ceil_le.mp (Finset.mem_Ico.mp h).1, Int.lt_ceil.mp (Finset.mem_Ico.mp h).2⟩
  have hi : Function.Injective (fun j : ℤ => j + b) := fun _ _ h => add_right_cancel h
  have hsub : (heightShell R).image (fun j => j + b) ⊆ Finset.Icc (0 : ℤ) ⌊2 * R⌋ := by
    intro i h
    obtain ⟨j, hj', rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h1, h2⟩ := hj hj'
    have hb : (b : ℝ) ≤ α * u := Int.floor_le _
    have hb' : α * u < (b : ℝ) + 1 := Int.lt_floor_add_one _
    refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr ?_⟩
    · have hn : 0 ≤ ((j + b : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hn
    push_cast
    linarith
  let f := fun j : ℤ => W (j + v) * ordinaryPoint α K (j + v)
  rw [periodSum, div_mul_cancel₀ _ hr0.ne']
  refine le_trans (b := ∑ j ∈ (heightShell R).image (fun j => j + b), f j) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      mul_nonneg (hw.1 _) (sq_nonneg _)))
  rw [Finset.sum_image hi.injOn]
  refine Finset.sum_le_sum fun j h => ?_
  unfold f
  rw [hv]
  obtain ⟨h1, h2⟩ := hj h
  have hw' := hw.2 ((j : ℝ) + α * u) ⟨by linarith, by linarith⟩
  refine le_trans (b := ordinaryPoint α K ((j : ℝ) + α * u)) ?_
    (le_mul_of_one_le_left (sq_nonneg _) hw')
  rw [ordinaryPoint, add_div, mul_div_cancel_left₀ _ ha.ne']


/-- Scalar analytic inputs. All sampled products in deviation use the
one fixed shift v for the entire sequence of heights. -/
def PeriodInputs (α U : ℝ) (K : ℕ → ℕ) : Prop :=
  ∃ (W : ℕ → ℝ → ℝ) (D : ℝ) (P : ℕ → ℝ → ℝ) (r : ℕ → ℝ) (m : ℝ≥0∞),
    0 ≤ D ∧ m < volume (Icc (0 : ℝ) 1) ∧ Tendsto r atTop atTop ∧
    (∀ n, Measurable (P n)) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ n in atTop, |deviation α K W n v| ≤ 1 / (r n) ^ 2) ∧
    (∀ᶠ n in atTop, ∀ v ∈ Icc (0 : ℝ) 1, |deviation α K W n v - P n v| ≤ 1 / (r n) ^ 2) ∧
    (∀ᶠ n in atTop, Restriction (P n) m (r n)) ∧
    ∀ᶠ n in atTop, Plateau α U (shellRadius n) (W n) ∧
      continuousMean α (shellRadius n) (K n) (W n) ≤ D

theorem certificate_of_period {α U : ℝ} (ha : 0 < α) {K : ℕ → ℕ}
    (h : PeriodInputs α U K) : ShiftCertificate α U K := by
  obtain ⟨W, D, P, r, m, hD, hm, hr, hP, hf, ht, hb, hc⟩ := h
  refine ⟨D, deviation α K W, P, r, m, hD, hm, hr, hP, hf, ht, hb, ?_⟩
  have hR : Tendsto shellRadius atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
  filter_upwards [hc, hR.eventually (eventually_ge_atTop (2 * (α * U + 1)))] with n hn hl
  intro u hu
  refine ⟨Int.fract (α * u), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    (period_comparison ha hu hl hn.1 (K n)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by unfold deviation; linarith [hn.2])
    (zero_le_one.trans (shell_one n))

end RiemannResearch.Analysis.FZInterval
