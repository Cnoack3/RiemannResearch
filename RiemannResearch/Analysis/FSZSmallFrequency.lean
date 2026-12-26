import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The small-frequency obstruction in FSZ, Section 3

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, Conjectures 10–11,
provide the normalization and kernel. Here the index set retains multiplicity.
The finite estimates apply to every family in the height window. They concern
the all-x bound in Conjecture 11, outside the fixed-positive-power regime of 10.
-/

noncomputable section

namespace FSZSelberg

open Finset Filter

variable {ι : Type*}

/-- The real part of the unnormalized pair sum at x = exp u. -/
def pair (s : Finset ι) (γ : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, 4 * Real.cos ((γ i - γ j) * u) / (4 + (γ i - γ j) ^ 2)

/-- Width-two bins optimize the constant from the crude same-bin estimate. -/
theorem pair_zero (s : Finset ι) (γ : ι → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ i ∈ s, 0 ≤ γ i ∧ γ i ≤ T) :
    (s.card : ℝ) ^ 2 ≤ (T + 2) * pair s γ 0 := by
  let b (i : ι) := ⌊γ i / 2⌋₊
  let t := range (⌊T / 2⌋₊ + 1)
  let m (k : ℕ) : ℝ := ((s.filter (fun i => b i = k)).card : ℝ)
  have hb : ∀ i ∈ s, b i ∈ t := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hγ i hi).2 (by norm_num : (0 : ℝ) ≤ 2))))
  have hm : ∑ k ∈ t, m k = (s.card : ℝ) := by
    simpa [m] using sum_fiberwise_of_maps_to hb (fun _ => (1 : ℝ))
  have hm2 : ∑ k ∈ t, m k ^ 2 = ∑ i ∈ s, m (b i) := by
    simpa [m, sq] using sum_fiberwise_of_maps_to' hb m
  have hcs := sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) m
  have hcs' : (s.card : ℝ) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ s, m (b i) := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hm, hm2] using hcs
  have hr : ∑ i ∈ s, m (b i) ≤ 2 * pair s γ 0 := by
    simp only [pair, mul_zero, Real.cos_zero, mul_one, mul_sum]
    refine sum_le_sum fun i hi => ?_
    calc
      m (b i) = ∑ _j ∈ s with b _j = b i, (1 : ℝ) := by simp [m]
      _ ≤ ∑ j ∈ s with b j = b i, 2 * (4 / (4 + (γ i - γ j) ^ 2)) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj', he⟩ := mem_filter.mp hj
        have hi₀ := Nat.floor_le (show 0 ≤ γ i / 2 by linarith [(hγ i hi).1])
        have hj₀ := Nat.floor_le (show 0 ≤ γ j / 2 by linarith [(hγ j hj').1])
        have hi₁ := Nat.lt_floor_add_one (γ i / 2)
        have hj₁ := Nat.lt_floor_add_one (γ j / 2)
        change ⌊γ j / 2⌋₊ = ⌊γ i / 2⌋₊ at he
        rw [he] at hj₀ hj₁
        have h₁ : -2 ≤ γ i - γ j := by linarith
        have h₂ : γ i - γ j ≤ 2 := by linarith
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
      _ ≤ ∑ j ∈ s, 2 * (4 / (4 + (γ i - γ j) ^ 2)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have ht : (t.card : ℝ) ≤ T / 2 + 1 := by
    simp only [t, card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ T / 2)]
  have hp : 0 ≤ pair s γ 0 := by
    simp only [pair, mul_zero, Real.cos_zero]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ (t.card : ℝ) * (2 * pair s γ 0) :=
      hcs'.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    _ ≤ (T / 2 + 1) * (2 * pair s γ 0) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

/-- The kernel cancels the frequency loss from the quadratic cosine bound.
This controls a window of log-frequencies of order T^(-1/2). -/
theorem pair_loss (s : Finset ι) (γ : ι → ℝ) (u : ℝ) :
    pair s γ 0 ≤ pair s γ u + (s.card : ℝ) ^ 2 * (2 * u ^ 2) := by
  have hc : (s.card : ℝ) ^ 2 * (2 * u ^ 2) = ∑ _i ∈ s, ∑ _j ∈ s, 2 * u ^ 2 := by
    simp only [sum_const, nsmul_eq_mul]
    ring
  rw [hc]
  simp only [pair, mul_zero, Real.cos_zero, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := (γ i - γ j) * u), sq_nonneg u]

theorem normalized_near_one (s : Finset ι) (γ : ι → ℝ) {T u : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ i ∈ s, 0 ≤ γ i ∧ γ i ≤ T) (hu : 4 * u ^ 2 * (T + 2) ≤ 1) :
    (s.card : ℝ) / (2 * (T + 2)) ≤ pair s γ u / s.card := by
  by_cases hs : s.card = 0
  · simp [hs]
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  rw [div_le_div_iff₀ (by positivity) hs']
  have hw := (pair_zero s γ hT hγ).trans
    (mul_le_mul_of_nonneg_left (pair_loss s γ u) (by positivity))
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (s.card : ℝ))]

/-- An arbitrary superlinear family of height counts (in particular, one
satisfying (3.1) with positive degree) contradicts a uniform all-x bound. -/
theorem no_uniform_bound (s : ℝ → Finset ι) (γ : ι → ℝ)
    (hγ : ∀ T : ℝ, 0 ≤ T → ∀ i ∈ s T, 0 ≤ γ i ∧ γ i ≤ T)
    (hN : Tendsto (fun T : ℝ => ((s T).card : ℝ) / (T + 2)) atTop atTop)
    (u : ℝ → ℝ) (hu : ∀ᶠ T in atTop, 4 * (u T) ^ 2 * (T + 2) ≤ 1) :
    Tendsto (fun T : ℝ => pair (s T) γ (u T) / (s T).card) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [hN.eventually (eventually_ge_atTop (2 * a)), hu,
    eventually_ge_atTop (0 : ℝ)] with T h h' hT
  apply le_trans _ (normalized_near_one (s T) γ hT (hγ T hT) h')
  change 2 * a ≤ ((s T).card : ℝ) / (T + 2) at h
  rw [le_div_iff₀ (by positivity)] at h ⊢
  linarith

/-- The printed second difference of a bounded normalized form has an
absolute O(1) estimate, already stronger than o(T / log T). -/
theorem bounded_second_diff {a b c K : ℝ}
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K) :
    |a + b - 2 * c| ≤ 4 * K := by
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

end FSZSelberg

end
