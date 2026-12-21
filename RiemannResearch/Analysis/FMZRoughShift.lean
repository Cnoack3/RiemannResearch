import RiemannResearch.Analysis.FMZSignedDivisor

/-!
# The rough part of the signed divisor residual

On this subset only the positive shift-two weight can cause loss.
No sieve bound for the size of this subset is assumed.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.FMZArcMargin.Divisor

def RoughAt (b : ℝ) (m : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → b ≤ Real.log q

theorem RoughAt.short {b c : ℝ} {m : ℕ} (hr : RoughAt b m) (hm : 1 < m)
    (hc : 0 ≤ c) (hcb : c ≤ b) : shortSum c m = c := by
  unfold shortSum
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩)]
  · simp [ramp, max_eq_left hc]
  intro d hd hn
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hn
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hq.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd hd0 hqd))
  have he := hcb.trans ((hr q hq (hqd.trans (Nat.mem_divisors.mp hd).1)).trans hlog)
  rw [ramp, max_eq_right (sub_nonpos.mpr he), mul_zero]

theorem RoughAt.exact {a b : ℝ} {m : ℕ} (hr : RoughAt b m) (hm : 1 < m)
    (ha : 0 ≤ a) (hab : a < b) : residual a b m = Λ m - Real.log m := by
  have h := decompose (a := a) (b := b) hm
  rw [model, hr.short hm (ha.trans hab.le) le_rfl, hr.short hm ha hab.le,
    slope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at h
  linarith

theorem rough_shift_two {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p h : ι → ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hm : ∀ i ∈ s, 1 < p i + h i)
    (hr : ∀ i ∈ s, RoughAt b (p i + h i))
    (hw : ∀ i ∈ s, h i ≠ 2 → w i ≤ 0) :
    -(∑ i ∈ s.filter (fun i => h i = 2 ∧ ¬ (p i + h i).Prime),
      max (w i) 0 * Real.log (p i + h i : ℕ)) ≤ rows s w p h (residual a b) := by
  rw [sum_filter, ← sum_neg_distrib, rows]
  apply sum_le_sum
  intro i hi
  have h1 := hm i hi
  have he := hr i hi
  have hn := ArithmeticFunction.vonMangoldt_nonneg (n := p i + h i)
  have hu := ArithmeticFunction.vonMangoldt_le_log (n := p i + h i)
  by_cases hp : (p i + h i).Prime
  · simp [hp, he.exact h1 ha hab, ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [he.exact h1 ha hab]
  by_cases ht : h i = 2
  · rw [if_pos ⟨ht,hp⟩]
    calc
      _ ≤ max (w i) 0 * (Λ (p i + h i) - Real.log (p i + h i : ℕ)) := by
        nlinarith [mul_nonneg (le_max_right (w i) 0) hn]
      _ ≤ _ := mul_le_mul_of_nonpos_right (le_max_left _ _) (sub_nonpos.mpr hu)
  · rw [if_neg (fun v => ht v.1), neg_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (hw i hi ht) (sub_nonpos.mpr hu)

/--
info: 'RiemannResearch.Analysis.FMZArcMargin.Divisor.rough_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rough_shift_two
end RiemannResearch.Analysis.FMZArcMargin.Divisor
