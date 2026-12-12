import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the Gaussian prime run schedule

Fixing the exponent of two in an index fixes its slope and places the
centers in an arithmetic progression. Each target slope has arbitrarily
large choices of that exponent. A quadratic estimate for the slope gives
divergence of the bandwidth across the entire schedule.
-/

noncomputable section

open Filter

namespace RiemannResearch.Analysis.PrimeRuns

def runSlope (n : ℕ) : ℕ :=
  4 + (n.factorization 2 + 1).factorization 2

def runCenter (n : ℕ) : ℝ :=
  (n : ℝ) * (1 + Real.sqrt 2 / ((n.factorization 2 : ℝ) + 2))

def runBandwidth (n : ℕ) : ℝ :=
  runCenter n / (runSlope n : ℝ)

def stride (v : ℕ) : ℝ :=
  2 ^ (v + 1) * (1 + Real.sqrt 2 / ((v : ℝ) + 2))

def runIndex (v r : ℕ) : ℕ :=
  2 ^ v * (2 * r + 1)

theorem stride_pos (v : ℕ) : 0 < stride v := by
  unfold stride
  positivity

theorem runSlope_ge (n : ℕ) : 4 ≤ runSlope n :=
  Nat.le_add_right _ _

theorem runIndex_lower (v r : ℕ) : 2 * r + 1 ≤ runIndex v r := by
  have hp : 0 < (2 : ℕ) ^ v := by positivity
  exact le_mul_of_one_le_left (Nat.zero_le _) hp

theorem runIndex_pos (v r : ℕ) : 0 < runIndex v r := by
  unfold runIndex
  positivity

private theorem factorization_double {m : ℕ} (hm : 0 < m) :
    (2 * m).factorization 2 = m.factorization 2 + 1 := by
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hm.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same, add_comm]

theorem runIndex_factorization (v r : ℕ) :
    (runIndex v r).factorization 2 = v := by
  induction v with
  | zero =>
    rw [runIndex, pow_zero, one_mul]
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  | succ v ih =>
    have he : runIndex (v + 1) r = 2 * runIndex v r := by
      unfold runIndex
      rw [pow_succ]
      ring
    rw [he, factorization_double (runIndex_pos v r), ih]

theorem runSlope_on (v r : ℕ) :
    runSlope (runIndex v r) = 4 + (v + 1).factorization 2 := by
  rw [runSlope, runIndex_factorization]

theorem runCenter_on (v r : ℕ) :
    runCenter (runIndex v r) = stride v * ((r : ℝ) + 1 / 2) := by
  rw [runCenter, runIndex_factorization, runIndex, stride, pow_succ]
  push_cast
  ring

theorem frequent_slope (j : ℕ) (hj : 4 ≤ j) :
    ∃ᶠ v : ℕ in atTop, 4 + (v + 1).factorization 2 = j := by
  intro h
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  have hl := runIndex_lower (j - 4) a
  apply ha (runIndex (j - 4) a - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ runIndex (j - 4) a), runIndex_factorization]
  omega

theorem runIndex_add (v r t : ℕ) :
    runIndex v (r + t) = runIndex v r + 2 ^ (v + 1) * t := by
  unfold runIndex
  rw [pow_succ]
  ring

theorem runIndex_tendsto (v : ℕ) : Tendsto (runIndex v) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with r hr
  exact le_trans (by omega : b ≤ 2 * r + 1) (runIndex_lower v r)

/-- A block of M consecutive progression indices fits in every block of
length 2^(v+1) M of the original schedule. -/
theorem runIndex_block (v a M : ℕ) :
    ∃ r : ℕ, ∀ t : ℕ, t < M →
      a ≤ runIndex v (r + t) ∧ runIndex v (r + t) < a + 2 ^ (v + 1) * M := by
  have hex : ∃ r : ℕ, a ≤ runIndex v r :=
    ⟨a, le_trans (by omega : a ≤ 2 * a + 1) (runIndex_lower v a)⟩
  let r := Nat.find hex
  have hr : a ≤ runIndex v r := Nat.find_spec hex
  have hu : runIndex v r < a + 2 ^ (v + 1) := by
    by_cases h : r = 0
    · rw [h, runIndex, pow_succ]
      simp only [mul_zero, zero_add, mul_one]
      have hp : 0 < (2 : ℕ) ^ v := by positivity
      omega
    · have hp : runIndex v (r - 1) < a :=
        lt_of_not_ge (Nat.find_min hex (show r - 1 < r by omega))
      have he := runIndex_add v (r - 1) 1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r), mul_one] at he
      omega
  refine ⟨r, ?_⟩
  intro t ht
  rw [runIndex_add]
  have hmul := Nat.mul_le_mul_left (2 ^ (v + 1)) (show t + 1 ≤ M from ht)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  constructor <;> omega

theorem le_runCenter (n : ℕ) : (n : ℝ) ≤ runCenter n := by
  exact le_mul_of_one_le_right (Nat.cast_nonneg n)
    (le_add_of_nonneg_right (by positivity : 0 ≤ Real.sqrt 2 / ((n.factorization 2 : ℝ) + 2)))

theorem runCenter_tendsto : Tendsto runCenter atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn
  exact hn.trans (le_runCenter n)

private theorem factorization_growth (n : ℕ) (hn : 0 < n) :
    n.factorization 2 < n ∧ (n.factorization 2 + 5) ^ 2 ≤ 25 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := by omega
      obtain ⟨hl, hs⟩ := ih m (by omega) hm
      rw [factorization_double hm]
      constructor
      · omega
      · nlinarith only [hs, Nat.zero_le (m.factorization 2), sq_nonneg (m.factorization 2)]
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      refine ⟨hn, ?_⟩
      norm_num
      omega

theorem runSlope_sq_le {n : ℕ} (hn : 0 < n) : runSlope n ^ 2 ≤ 25 * n := by
  have hi := (factorization_growth n hn).2
  have ho := (factorization_growth (n.factorization 2 + 1) (Nat.succ_pos _)).1
  have hs : runSlope n ≤ n.factorization 2 + 5 := by
    unfold runSlope
    omega
  exact (Nat.pow_le_pow_left hs 2).trans hi

theorem runBandwidth_tendsto : Tendsto runBandwidth atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (25 * b ^ 2)] with n hn hb
  have hp : 0 < (runSlope n : ℝ) := by
    exact_mod_cast (show 0 < runSlope n from lt_of_lt_of_le (by decide) (runSlope_ge n))
  have hs : (runSlope n : ℝ) ^ 2 ≤ 25 * (n : ℝ) := by
    exact_mod_cast runSlope_sq_le hn
  apply (le_div_iff₀ hp).mpr
  linarith only [hb, hs, sq_nonneg ((runSlope n : ℝ) - 25 * b), le_runCenter n]

private theorem two_pow_dvd {e n : ℕ} (hn : 0 < n)
    (he : e ≤ n.factorization 2) : 2 ^ e ∣ n := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    by_cases hd : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := by omega
      rw [factorization_double hm] at he
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 (ih hm (by omega))
    · rw [Nat.factorization_eq_zero_of_not_dvd hd] at he
      omega

private theorem self_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Runs of any fixed length occur arbitrarily late while using only
slopes at most the length plus four. -/
theorem bounded_slopes_run (L N : ℕ) :
    ∃ a : ℕ, N ≤ a ∧ ∀ n : ℕ, a ≤ n → n < a + L → runSlope n ≤ L + 4 := by
  let Q : ℕ := 2 ^ (L + 1)
  have hQ : L + 1 < Q := self_lt_two_pow (L + 1)
  have hb : N + 1 ≤ Q * (N + 1) :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  refine ⟨Q * (N + 1) + 1, by omega, ?_⟩
  intro n hlo hhi
  have hn : 0 < n := by omega
  have hv : n.factorization 2 ≤ L := by
    by_contra! h
    have hd : Q ∣ n := two_pow_dvd hn h
    have hr : Q ∣ n - Q * (N + 1) := Nat.dvd_sub hd (dvd_mul_right _ _)
    have hs := Nat.le_of_dvd (show 0 < n - Q * (N + 1) by omega) hr
    omega
  have houter := (factorization_growth (n.factorization 2 + 1) (Nat.succ_pos _)).1
  unfold runSlope
  omega

#print axioms runCenter_on
#print axioms frequent_slope
#print axioms runIndex_block
#print axioms runBandwidth_tendsto
#print axioms bounded_slopes_run

end RiemannResearch.Analysis.PrimeRuns
