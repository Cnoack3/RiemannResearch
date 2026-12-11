import RiemannResearch.NumberTheory.ChiFourCorrelation

/-!
# The exceptional prime two in conductor-four correlations

At a positive even shift, at most one even starting index contributes to the
von Mangoldt correlation. For every finite set the correction is exactly zero
or (log 2)^2. The shift-zero case is deliberately excluded.

The elementary power-of-two gap lemma is stated in the natural Nat namespace.
-/

open scoped BigOperators ArithmeticFunction
namespace Nat

theorem two_pow_sub_inj_left {a b c d : ℕ}
    (hab : a < b) (hcd : c < d)
    (heq : (2 : ℕ) ^ b - 2 ^ a = 2 ^ d - 2 ^ c) :
    a = c := by
  induction a generalizing b c d with
  | zero =>
      cases c with
      | zero => rfl
      | succ c =>
          cases b with
          | zero => omega
          | succ b =>
              cases d with
              | zero => omega
              | succ d =>
                  have hb : 0 < (2 : ℕ) ^ b := Nat.two_pow_pos b
                  simp only [pow_zero, pow_succ] at heq
                  omega
  | succ a ih =>
      cases c with
      | zero =>
          cases b with
          | zero => omega
          | succ b =>
              cases d with
              | zero => omega
              | succ d =>
                  have hd : 0 < (2 : ℕ) ^ d := Nat.two_pow_pos d
                  simp only [pow_zero, pow_succ] at heq
                  omega
      | succ c =>
          cases b with
          | zero => omega
          | succ b =>
              cases d with
              | zero => omega
              | succ d =>
                  have hs : (2 : ℕ) ^ b - 2 ^ a = 2 ^ d - 2 ^ c := by
                    simp only [pow_succ] at heq
                    omega
                  exact congrArg Nat.succ
                    (ih (by omega) (by omega) hs)

end Nat

namespace RiemannResearch.NumberTheory.ChiFourCorrelation

theorem even_mangoldt_support {n : ℕ}
    (hn : n % 2 = 0) (hΛ : Λ n ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ n = 2 ^ a := by
  have hp : IsPrimePow n := by
    by_contra hp
    apply hΛ
    simp [ArithmeticFunction.vonMangoldt_apply, hp]
  have hf : n.minFac = 2 :=
    (Nat.minFac_eq_two_iff n).2 (Nat.dvd_iff_mod_eq_zero.mpr hn)
  obtain ⟨a, _, ha, hna⟩ :=
    (isPrimePow_nat_iff_bounded_log_minFac n).mp hp
  exact ⟨a, ha, by simpa [hf] using hna⟩

theorem even_mangoldt_eq_log_two {n : ℕ}
    (hn : n % 2 = 0) (hΛ : Λ n ≠ 0) :
    Λ n = Real.log 2 := by
  obtain ⟨a, ha, hna⟩ := even_mangoldt_support hn hΛ
  rw [hna, ArithmeticFunction.vonMangoldt_apply_pow (Nat.ne_of_gt ha),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

theorem even_pair_nonzero_unique {h n m : ℕ}
    (hh : 0 < h) (hhEven : h % 2 = 0)
    (hn : n % 2 = 0) (hm : m % 2 = 0)
    (hnz : Λ n * Λ (n + h) ≠ 0)
    (hmz : Λ m * Λ (m + h) ≠ 0) : n = m := by
  have hn1 : Λ n ≠ 0 := fun hz => hnz (by rw [hz, zero_mul])
  have hn2 : Λ (n + h) ≠ 0 := fun hz => hnz (by rw [hz, mul_zero])
  have hm1 : Λ m ≠ 0 := fun hz => hmz (by rw [hz, zero_mul])
  have hm2 : Λ (m + h) ≠ 0 := fun hz => hmz (by rw [hz, mul_zero])
  obtain ⟨a, _, ha⟩ := even_mangoldt_support hn hn1
  obtain ⟨b, _, hb⟩ := even_mangoldt_support (show (n + h)%2=0 by omega) hn2
  obtain ⟨c, _, hc⟩ := even_mangoldt_support hm hm1
  obtain ⟨d, _, hd⟩ := even_mangoldt_support (show (m + h)%2=0 by omega) hm2
  have hab : a < b :=
    (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (by omega)
  have hcd : c < d :=
    (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (by omega)
  have hac : a = c := Nat.two_pow_sub_inj_left hab hcd (by omega)
  rw [ha, hc, hac]

theorem evenCorrection_eq_zero_or_log_sq (s : Finset ℕ) {h : ℕ}
    (hh : 0 < h) (hhEven : h % 2 = 0) :
    evenCorrection s h = 0 ∨ evenCorrection s h = (Real.log 2)^2 := by
  classical
  by_cases hex : ∃ n ∈ s.filter (fun n => n%2=0), Λ n * Λ (n + h) ≠ 0
  · obtain ⟨n, hn, hnz⟩ := hex
    right
    unfold evenCorrection
    rw [Finset.sum_eq_single_of_mem n hn]
    · have hnEven := (Finset.mem_filter.mp hn).2
      have hn1 : Λ n ≠ 0 := fun hz => hnz (by rw [hz, zero_mul])
      have hn2 : Λ (n + h) ≠ 0 := fun hz => hnz (by rw [hz, mul_zero])
      rw [even_mangoldt_eq_log_two hnEven hn1,
        even_mangoldt_eq_log_two (show (n + h)%2=0 by omega) hn2]
      ring
    · intro m hm hmn
      by_contra hmz
      exact hmn (even_pair_nonzero_unique hh hhEven
        (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hn).2 hmz hnz)
  · left
    unfold evenCorrection
    apply Finset.sum_eq_zero
    intro n hn
    by_contra hnz
    exact hex ⟨n, hn, hnz⟩

theorem evenCorrection_bounds (s : Finset ℕ) {h : ℕ}
    (hh : 0 < h) (hhEven : h % 2 = 0) :
    0 ≤ evenCorrection s h ∧ evenCorrection s h ≤ (Real.log 2)^2 := by
  rcases evenCorrection_eq_zero_or_log_sq s hh hhEven with he | he
  · rw [he]
    exact ⟨le_rfl, sq_nonneg _⟩
  · rw [he]
    exact ⟨sq_nonneg _, le_rfl⟩

end RiemannResearch.NumberTheory.ChiFourCorrelation
