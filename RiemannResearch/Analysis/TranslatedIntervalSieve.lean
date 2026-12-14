import RiemannResearch.Analysis.IntervalSelbergWeights
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translated interval upper sieve
Counting multiples of each lcm leaves the exact difference of the two
rounding errors. The divisor weights are those of IntervalSelbergWeights.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.IntervalSieve

/-- Multiples of a positive modulus in the half-open natural interval. -/
theorem count_multiples {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) :
    (∑ n ∈ Ioc a b, if d ∣ n then (1:ℝ) else 0) =
      ((b/d : ℕ):ℝ) - ((a/d : ℕ):ℝ) := by
  have hlt (m : ℕ) : a / d < m ↔ a < m * d := by
    rw [← not_le, Nat.le_div_iff_mul_le hd, not_le]
  have he : (Ioc a b).filter (fun n => d ∣ n) =
      (Ioc (a/d) (b/d)).image (fun i => i*d) := by
    ext n
    rw [mem_filter,mem_image,mem_Ioc]
    constructor
    · rintro ⟨⟨ha,hb⟩,⟨m,rfl⟩⟩
      rw [mul_comm d] at ha hb ⊢
      exact ⟨m,mem_Ioc.mpr ⟨(hlt m).mpr ha,(Nat.le_div_iff_mul_le hd).mpr hb⟩,rfl⟩
    · rintro ⟨m,hm,rfl⟩
      rw [mem_Ioc] at hm
      exact ⟨⟨(hlt m).mp hm.1,(Nat.le_div_iff_mul_le hd).mp hm.2⟩,dvd_mul_left d m⟩
  have hinj : Function.Injective (fun i : ℕ => i*d) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  rw [← sum_filter,he,sum_image hinj.injOn,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,
    Nat.cast_sub (Nat.div_le_div_right hab)]

/-- The signed difference of the endpoint rounding errors. -/
def rounding (a b d : ℕ) : ℝ :=
  ((b/d:ℕ):ℝ) - ((a/d:ℕ):ℝ) - ((b:ℝ)-a)/d

theorem rounding_abs_le (a b : ℕ) {d : ℕ} (hd : 0 < d) : |rounding a b d| ≤ 1 := by
  have hd0 : (0:ℝ) < d := by positivity
  have h (n : ℕ) : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d < ((n/d:ℕ):ℝ) + 1 := by
    constructor
    · rw [le_div_iff₀ hd0]
      exact_mod_cast Nat.div_mul_le_self n d
    · rw [div_lt_iff₀ hd0,mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [rounding,sub_div,abs_le]
  constructor <;> linarith [h a,h b]

/-- Before taking absolute values retain the full lcm remainder. -/
theorem interval_square_exact {a b : ℕ} (hab : a ≤ b) (z : ℕ) :
    (∑ n ∈ Ioc a b, (score z n)^2) =
      ((b:ℝ)-a)*mainTerm z + ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        weight z d * weight z e * rounding a b (Nat.lcm d e) := by
  let F := fun d n : ℕ => if d ∣ n then weight z d else (0:ℝ)
  calc
    _ = ∑ n ∈ Ioc a b, ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, F d n * F e n := by
      simp only [score,sq,sum_mul,mul_sum,F]
      all_goals exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, ∑ n ∈ Ioc a b, F d n * F e n := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [mainTerm,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro d hd
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro e he
      have hl0 := Nat.lcm_pos (show 0 < d from (mem_Icc.mp hd).1)
        (show 0 < e from (mem_Icc.mp he).1)
      have h (n) : F d n * F e n = weight z d * weight z e *
          (if Nat.lcm d e ∣ n then 1 else 0) := by
        by_cases h₁ : d ∣ n <;> by_cases h₂ : e ∣ n <;>
          simp [F,Nat.lcm_dvd_iff,h₁,h₂]
      simp_rw [h]
      rw [← mul_sum,count_multiples hab hl0,rounding]
      ring

theorem interval_square_bound {a b : ℕ} (hab : a ≤ b) (z : ℕ) :
    (∑ n ∈ Ioc a b, (score z n)^2) ≤ ((b:ℝ)-a)*mass z + (z:ℝ)^4 := by
  rw [interval_square_exact hab]
  apply add_le_add (mul_le_mul_of_nonneg_left (mainTerm_le z)
    (sub_nonneg.mpr (by exact_mod_cast hab)))
  calc
    _ ≤ ∑ _ ∈ Icc 1 z, ∑ _ ∈ Icc 1 z, (z:ℝ)^2 := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      have hl0 := Nat.lcm_pos (show 0 < d from (mem_Icc.mp hd).1)
        (show 0 < e from (mem_Icc.mp he).1)
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,sq]
      exact (mul_le_mul (mul_le_mul (weight_abs_le z d) (weight_abs_le z e)
        (abs_nonneg _) (by positivity)) (rounding_abs_le a b hl0)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    _ = _ := by simp [Nat.card_Icc];ring

end RiemannResearch.Analysis.IntervalSieve
