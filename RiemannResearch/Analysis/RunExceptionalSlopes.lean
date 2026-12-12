import RiemannResearch.Analysis.RunBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large slopes are uniformly rare on long intervals

A slope greater than 3 + e forces divisibility by 2^(2^e - 1).
The spacing of these multiples costs at most one extra index
regardless of the starting point.
-/

noncomputable section
namespace RiemannResearch.Analysis.PrimeRuns

/-- At most one selected multiple per block of q consecutive indices. -/
theorem runCount_of_dvd {P : ℕ → Prop} {q : ℕ} (hq : 0 < q) (hd : ∀ n, P n → q ∣ n)
    (a L : ℕ) : runCount P a L ≤ L / q + 1 := by
  classical
  let S := (Finset.range (a + L)).filter (fun n => a ≤ n ∧ P n)
  let f := fun n => (n - a) / q
  have hs : S.image f ⊆ Finset.range (L / q + 1) := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    have hl := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (show n - a ≤ L by omega)))
  have hi : Set.InjOn f (S : Set ℕ) := by
    intro m hm n hn he
    obtain ⟨_, hm', hpm⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hn', hpn⟩ := Finset.mem_filter.mp hn
    have em := Nat.div_add_mod (m - a) q
    have en := Nat.div_add_mod (n - a) q
    change (m - a) / q = (n - a) / q at he
    rw [he] at em
    have rm := Nat.mod_lt (m - a) hq
    have rn := Nat.mod_lt (n - a) hq
    rcases lt_trichotomy m n with h | h | h
    · have := Nat.le_of_dvd (show 0 < n - m by omega) (Nat.dvd_sub (hd n hpn) (hd m hpm))
      omega
    · exact h
    · have := Nat.le_of_dvd (show 0 < m - n by omega) (Nat.dvd_sub (hd m hpm) (hd n hpn))
      omega
  have hb := Finset.card_le_card hs
  rw [Finset.card_image_iff.mpr hi, Finset.card_range] at hb
  exact hb

private theorem slope_pow_dvd {e n : ℕ} (he : e ≤ n.factorization 2) : 2 ^ e ∣ n := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hd : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by omega : m ≠ 0),
        Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same] at he
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 (ih (by omega : e ≤ m.factorization 2))
    · rw [Nat.factorization_eq_zero_of_not_dvd hd] at he
      omega

theorem largeSlope_dvd {e n : ℕ} (hn : 3 + e < runSlope n) :
    2 ^ (2 ^ e - 1) ∣ n := by
  unfold runSlope at hn
  have hd : 2 ^ e ∣ n.factorization 2 + 1 := slope_pow_dvd (by omega)
  have hv := Nat.le_of_dvd (Nat.succ_pos (n.factorization 2)) hd
  exact slope_pow_dvd (by omega)

theorem runCount_largeSlope (e a L : ℕ) :
    runCount (fun n => 3 + e < runSlope n) a L ≤ L / (2 ^ (2 ^ e - 1)) + 1 := by
  apply runCount_of_dvd (by positivity : 0 < (2 : ℕ) ^ (2 ^ e - 1))
  intro n hn
  exact largeSlope_dvd hn

private theorem slope_pow_gt (e : ℕ) : e < 2 ^ e := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ]; omega

theorem few_slopes (ε : ℝ) (hε : 0 < ε) :
    ∃ J N : ℕ, ∀ a L : ℕ, N ≤ L → runFraction (fun n => J < runSlope n) a L < ε := by
  obtain ⟨e, he⟩ := exists_nat_gt (2 / ε)
  let q : ℕ := 2 ^ (2 ^ e - 1)
  have heq : e < q := by
    have h₁ := slope_pow_gt e
    have h₂ := slope_pow_gt (2 ^ e - 1)
    unfold q
    omega
  have hq : 2 < (q : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (he.trans (by exact_mod_cast heq : (e : ℝ) < q))
  refine ⟨3 + e, q, ?_⟩
  intro a L hL
  have hc : runCount (fun n => 3 + e < runSlope n) a L * q ≤ 2 * L := by
    have hm := Nat.mul_le_mul_right q (runCount_largeSlope e a L)
    change _ ≤ (L / q + 1) * q at hm
    rw [Nat.add_mul, one_mul] at hm
    have := Nat.div_mul_le_self L q
    omega
  have hr : (runCount (fun n => 3 + e < runSlope n) a L : ℝ) * q ≤ 2 * (L : ℝ) := by
    exact_mod_cast hc
  have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [runFraction, div_lt_iff₀ hp]
  by_contra! h
  nlinarith only [hr, mul_lt_mul_of_pos_right hq hp,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg q)]

#print axioms runCount_largeSlope
#print axioms few_slopes

end RiemannResearch.Analysis.PrimeRuns
