import RiemannResearch.Analysis.RunOddApprox
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Common divisors of a whole window of odd approximants

An integral determinant of absolute value below one vanishes. Thus
every observed fraction has the same reduced denominator. Excluding
exact odd ratios forces this denominator to escape each fixed bound.
-/

noncomputable section
namespace RiemannResearch.Analysis.PrimeRuns

private theorem odd_factor {a b : ℤ} (h : Odd (a * b)) : Odd a := by
  obtain ⟨n, hn⟩ := h
  by_cases ha : a % 2 = 1
  · exact ⟨a / 2, by omega⟩
  have he : a = 2 * (a / 2) := by omega
  have ht : a * b = 2 * ((a / 2) * b) := by rw [← mul_assoc, ← he]
  omega

private theorem odd_clearance (x : ℝ)
    (hx : ¬ ∃ q m : ℤ, Odd q ∧ Odd m ∧ x * q = (m : ℝ)) (B : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, d ≤ B → Odd (d : ℤ) →
      ∀ m : ℤ, Odd m → ε ≤ |(d : ℝ) * x - m| := by
  induction B with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    rintro d hd ⟨n, hn⟩
    omega
  | succ B ih =>
    obtain ⟨ε, hε, h⟩ := ih
    let a := ((B + 1 : ℕ) : ℝ) * x
    have hs : ∃ δ : ℝ, 0 < δ ∧ (Odd ((B + 1 : ℕ) : ℤ) →
        ∀ m : ℤ, Odd m → δ ≤ |a - m|) := by
      by_cases ht : ∃ m : ℤ, Odd m ∧ |a - m| < 1 / 2
      · obtain ⟨m, hm, hlt⟩ := ht
        by_cases hd : Odd ((B + 1 : ℕ) : ℤ)
        · have hne : a ≠ (m : ℝ) := by
            intro he
            exact hx ⟨((B + 1 : ℕ) : ℤ), m, hd, hm, by rw [Int.cast_natCast, mul_comm]; exact he⟩
          refine ⟨|a - m|, abs_pos.mpr (sub_ne_zero.mpr hne), ?_⟩
          intro _ n _
          by_contra! hn
          have hp : |((n - m : ℤ) : ℝ)| < 1 := by
            push_cast
            have hn' := hn.trans hlt
            rw [abs_lt] at hlt hn' ⊢
            constructor <;> linarith
          have hq : |n - m| < (1 : ℤ) := by exact_mod_cast hp
          rw [abs_lt] at hq
          obtain rfl : n = m := by omega
          exact lt_irrefl _ hn
        · exact ⟨1, one_pos, fun h => (hd h).elim⟩
      · exact ⟨1 / 2, by norm_num, fun _ m hm => le_of_not_gt fun hl => ht ⟨m, hm, hl⟩⟩
    obtain ⟨δ, hδ, hs⟩ := hs
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    intro d hd ho m hm
    rcases Nat.eq_or_lt_of_le hd with rfl | hl
    · exact (min_le_right _ _).trans (hs ho m hm)
    · exact (min_le_left _ _).trans (h d (by omega) ho m hm)

private theorem least_denominator {y : ℝ} {q : ℕ} (hq : 0 < q)
    {m : ℤ} (he : (q : ℝ) * y = m) :
    ∃ d : ℕ, 0 < d ∧ d ≤ q ∧ (∃ n : ℤ, (d : ℝ) * y = n) ∧
      ∀ b : ℕ, (∃ a : ℤ, (b : ℝ) * y = a) → d ∣ b := by
  classical
  let P (d : ℕ) := 0 < d ∧ ∃ n : ℤ, (d : ℝ) * y = n
  have ht : ∃ d, P d := ⟨q, hq, m, he⟩
  let d := Nat.find ht
  obtain ⟨hd, n, hn⟩ := Nat.find_spec ht
  refine ⟨d, hd, Nat.find_min' ht ⟨hq, m, he⟩, ⟨n, hn⟩, ?_⟩
  rintro b ⟨a, ha⟩
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  apply Nat.find_min ht (Nat.mod_lt b hd)
  refine ⟨Nat.pos_of_ne_zero hne, a - n * ((b / d : ℕ) : ℤ), ?_⟩
  have h : ((b % d : ℕ) : ℝ) + d * ((b / d : ℕ) : ℝ) = b := by
    exact_mod_cast Nat.mod_add_div b d
  change (d : ℝ) * y = n at hn
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← ha, ← hn, eq_sub_of_add_eq h]
  ring

theorem common_odd_divisor {x : ℝ}
    (hx : ¬ ∃ q m : ℤ, Odd q ∧ Odd m ∧ x * q = (m : ℝ)) (B : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : ℕ → Prop) (T : ℝ), 1 ≤ T →
      (∀ q, S q → 0 < q ∧ Odd (q : ℤ) ∧ (q : ℝ) ≤ T ∧
        ∃ m : ℤ, Odd m ∧ |(q : ℝ) * x - m| < ε ∧ |(q : ℝ) * x - m| * T < 1 / 4) →
      ∃ d : ℕ, B < d ∧ ∀ q, S q → d ∣ q := by
  obtain ⟨ε, hε, hs⟩ := odd_clearance x hx B
  refine ⟨ε, hε, ?_⟩
  intro S T _ h
  by_cases ha : ∃ q, S q
  · obtain ⟨q, hq⟩ := ha
    obtain ⟨hp, ho, hT, m, hm, hl, hu⟩ := h q hq
    let y := (m : ℝ) / q
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hp
    have hy : (q : ℝ) * y = m := by unfold y; field_simp
    obtain ⟨d, hd, hdq, ⟨n, hn⟩, hdv⟩ := least_denominator hp hy
    refine ⟨d, ?_, ?_⟩
    · by_contra! hb
      obtain ⟨t, ht⟩ := hdv q ⟨m, hy⟩
      have hm' : m = n * (t : ℤ) := by
        have he : (m : ℝ) = (n : ℝ) * t := by
          rw [← hy, ← hn, ht, Nat.cast_mul]
          ring
        exact_mod_cast he
      rw [ht, Nat.cast_mul] at ho
      rw [hm'] at hm
      apply (hs d hb (odd_factor ho) n (odd_factor hm)).not_gt
      rw [← hy, ← mul_sub, abs_mul, abs_of_pos hq'] at hl
      rw [← hn, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < d)]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdq) (abs_nonneg _)).trans_lt hl
    · intro b hS
      obtain ⟨hb, _, hbT, a, _, _, ha⟩ := h b hS
      have h1 := (mul_le_mul_of_nonneg_left hbT (abs_nonneg _)).trans_lt hu
      have h2 := (mul_le_mul_of_nonneg_left hT (abs_nonneg _)).trans_lt ha
      rw [← abs_of_pos (by positivity : (0:ℝ) < b), ← abs_mul] at h1
      rw [← abs_of_pos hq', ← abs_mul] at h2
      have hz : |((m * (b:ℤ) - a * (q:ℤ) : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith
      have he : |m * (b:ℤ) - a * (q:ℤ)| < (1 : ℤ) := by exact_mod_cast hz
      rw [abs_lt] at he
      have hab : (m : ℝ) * b = (a : ℝ) * q := by
        exact_mod_cast (show m * (b:ℤ) = a * (q:ℤ) by omega)
      apply hdv
      refine ⟨a, ?_⟩
      unfold y
      rw [← mul_div_assoc, mul_comm, div_eq_iff hq'.ne']
      exact hab
  · exact ⟨B + 1, by omega, fun q hq => (ha ⟨q, hq⟩).elim⟩

end RiemannResearch.Analysis.PrimeRuns
