import RiemannResearch.Analysis.ParetoFourierTwins
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A finite signed Mellin test that detects sparse twin primes

Source: TP-02 paper 2769 and the fixed-interior Taylor argument developed
in Analysis/TwinMellinMargin.md. The unconditional test uses only actual
von Mangoldt values and an explicit correction for proper powers. The
replacement by two elementary terms has a separate analytic hypothesis.
-/

noncomputable section
open ArithmeticFunction Finset

namespace RiemannResearch.Analysis.TwinMellinMargin

def Twin (n : ℕ) : Prop := n.Prime ∧ (n + 2).Prime

instance (n : ℕ) : Decidable (Twin n) := by unfold Twin; infer_instance

def band (j : ℕ) := Ioc j (3 ^ (10 * j))

def weight (j n : ℕ) : ℝ :=
  (2 * Real.log n) ^ (2 * j) / (((2 * j).factorial : ℝ) * (n : ℝ) ^ 2)

def higher (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

def correction (n : ℕ) : ℝ :=
  higher n * vonMangoldt (n + 2) + (vonMangoldt n - higher n) * higher (n + 2)

def centered (n : ℕ) : ℝ :=
  (vonMangoldt n - 1) * (vonMangoldt (n + 2) - 1) - correction n

def linear (n : ℕ) : ℝ := vonMangoldt n + vonMangoldt (n + 2) - 1

def moment (j : ℕ) (f : ℕ → ℝ) : ℝ := ∑ n ∈ band j, weight j n * f n

def mass (n : ℕ) : ℝ :=
  if Twin n then Real.log n * Real.log (n + 2 : ℕ) else 0

def margin (j : ℕ) : ℝ := (2 : ℝ) ^ j / (9 * (9 : ℝ) ^ j)

def score (j : ℕ) : ℝ := moment j centered + (4 : ℝ) ^ j

def threshold (j : ℕ) : ℝ := 1 / (2 * (4 : ℝ) ^ j)

def deficit (j : ℕ) : ℝ := moment j linear - (4 : ℝ) ^ j + threshold j

theorem corrected (n : ℕ) : centered n + linear n = mass n := by
  unfold centered correction linear mass Twin higher
  by_cases hp : n.Prime <;> by_cases hq : (n + 2).Prime <;>
    simp [hp, hq, vonMangoldt_apply_prime] <;> ring

theorem moment_split (j : ℕ) : moment j centered + moment j linear = moment j mass := by
  unfold moment
  rw [← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rw [← mul_add, corrected]

theorem balance (j : ℕ) :
    score j - threshold j = moment j mass - deficit j := by
  rw [score, deficit, ← moment_split]
  ring

theorem mass_nonneg (j n : ℕ) : 0 ≤ weight j n * mass n := by
  unfold mass
  split_ifs with h
  · have h₁ : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)
    have h₂ : 0 ≤ Real.log (n + 2 : ℕ) := Real.log_nonneg (by exact_mod_cast h.2.one_lt.le)
    unfold weight
    positivity
  · simp

theorem witness {j : ℕ} (h : 0 < moment j mass) : ∃ n ∈ band j, Twin n := by
  by_contra! hn
  have hz : moment j mass = 0 := sum_eq_zero fun n hmem => by
    simp [mass, hn n hmem]
  exact (ne_of_gt h) hz

/-- An elementary factorial bound avoids a uniform Stirling expansion. -/
theorem factorial_bound (j : ℕ) :
    (2 : ℝ) ^ j * ((2 * j).factorial : ℝ) ≤ (2 * (j : ℝ)) ^ (2 * j) := by
  have hi : ((2 * j).factorial : ℝ) ≤ (j.factorial : ℝ) * (2 * (j : ℝ)) ^ j := by
    have h := Nat.mul_le_mul_left j.factorial (Nat.ascFactorial_le_pow_add j j)
    rw [Nat.factorial_mul_ascFactorial, ← two_mul] at h
    exact_mod_cast h
  have lo : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
  calc
    _ ≤ 2 ^ j * ((j : ℝ) ^ j * (2 * (j : ℝ)) ^ j) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hi.trans (mul_le_mul_of_nonneg_right lo (by positivity))
    _ = _ := by rw [two_mul j, pow_add, ← mul_assoc, ← mul_pow]

theorem log_band {j n : ℕ} (hj : 1 ≤ j) (h : Twin n)
    (ha : (j : ℝ) ≤ Real.log n) (hb : Real.log n < (j : ℝ) + 1) :
    n ∈ band j ∧ (n : ℝ) ^ 2 ≤ 9 * (9 : ℝ) ^ j := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast h.1.pos
  have low : j < n := by
    have := Real.log_le_sub_one_of_pos hn
    exact_mod_cast (show (j : ℝ) < n by linarith)
  have up : (n : ℝ) ≤ 3 ^ (j + 1) := by
    calc
      _ = Real.exp (Real.log n) := (Real.exp_log hn).symm
      _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) * 1) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = (Real.exp 1) ^ (j + 1) := Real.exp_nat_mul _ _
      _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]
  constructor
  · refine mem_Ioc.mpr ⟨low, ?_⟩
    have up' : n ≤ 3 ^ (j + 1) := by exact_mod_cast up
    exact up'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ ((3 : ℝ) ^ (j + 1)) ^ 2 := by gcongr
      _ = ((3 : ℝ) ^ 2) ^ (j + 1) := by rw [← pow_mul, mul_comm (j + 1), pow_mul]
      _ = _ := by norm_num [pow_succ, mul_comm]

theorem twin_contribution {j n : ℕ} (hj : 1 ≤ j) (h : Twin n)
    (ha : (j : ℝ) ≤ Real.log n) (hb : Real.log n < (j : ℝ) + 1) :
    margin j ≤ moment j mass := by
  obtain ⟨hmem, hsize⟩ := log_band hj h ha hb
  have h1 : 1 ≤ Real.log n := le_trans (by exact_mod_cast hj) ha
  have hn : 0 < (n : ℝ) := by exact_mod_cast h.1.pos
  have h2 : 1 ≤ Real.log (n + 2 : ℕ) :=
    h1.trans (Real.log_le_log hn (by push_cast; linarith))
  have hm : 1 ≤ mass n := by
    rw [mass, if_pos h]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hp : 2 ^ j * ((2 * j).factorial : ℝ) ≤ (2 * Real.log n) ^ (2 * j) := by
    refine (factorial_bound j).trans ?_
    gcongr
  have hw : margin j ≤ weight j n := by
    unfold margin weight
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    exact mul_le_mul hp hsize (by positivity) (by positivity)
  refine le_trans ?_ (single_le_sum (f := fun m => weight j m * mass m)
    (fun m _ => mass_nonneg j m) hmem)
  exact hw.trans (le_mul_of_one_le_right (le_trans (by unfold margin; positivity) hw) hm)

/-- An exact test with an arbitrary positive margin below the one-pair bound. -/
theorem infinite_iff (d : ℕ → ℝ) (J : ℕ)
    (hd : ∀ j ≥ J, 0 < d j ∧ d j ≤ margin j) :
    {n | Twin n}.Infinite ↔ ∀ B : ℕ, ∃ j > B, d j ≤ moment j mass := by
  constructor
  · intro h B
    let K := max J (B + 1)
    obtain ⟨p, hp, hgt⟩ := h.exists_gt ⌊Real.exp (K : ℝ)⌋₊
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (show Twin p from hp).1.pos
    have hlog : (K : ℝ) ≤ Real.log p := by
      have hh : Real.exp K < (p : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
      exact ((Real.lt_log_iff_exp_lt hpos).mpr hh).le
    let j := ⌊Real.log p⌋₊
    have hj : K ≤ j := Nat.le_floor hlog
    have hj' := le_trans (le_max_right J (B + 1)) hj
    refine ⟨j, hj', (hd j ((le_max_left _ _).trans hj)).2.trans ?_⟩
    exact twin_contribution (by omega) hp
      (Nat.floor_le ((Nat.cast_nonneg K).trans hlog)) (Nat.lt_floor_add_one _)
  · intro h
    apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨j, hj, he⟩ := h (max B J)
    obtain ⟨p, hp, ht⟩ := witness (lt_of_lt_of_le (hd j (by omega)).1 he)
    have := (mem_Ioc.mp hp).1
    exact ⟨p, ht, by omega⟩

/-- No analytic hypotheses are needed for the two finite centered rows. -/
theorem exact_test :
    {n | Twin n}.Infinite ↔ ∀ B : ℕ, ∃ j > B,
        margin j ≤ moment j centered + moment j linear := by
  simp only [moment_split]
  exact infinite_iff margin 0 fun j _ => ⟨by unfold margin; positivity, le_rfl⟩

/-- The elementary threshold needs just the one-body inequality in the note. -/
theorem endpoint (J : ℕ) (hd : ∀ j ≥ J, 0 < deficit j ∧ deficit j ≤ margin j) :
    {n | Twin n}.Infinite ↔ ∀ B : ℕ, ∃ j > B, threshold j ≤ score j := by
  rw [infinite_iff deficit J hd]
  have he (j : ℕ) : threshold j ≤ score j ↔ deficit j ≤ moment j mass := by
    rw [← sub_nonneg, balance, sub_nonneg]
  simp only [he]

/-- Each large successful index gives the actual location of a witness. -/
theorem locate {j : ℕ} (hd : 0 < deficit j) (hs : threshold j ≤ score j) :
    ∃ n ∈ Ioc j (3 ^ (10 * j)), n.Prime ∧ (n + 2).Prime := by
  apply witness (j := j)
  linarith [balance j]

/-- Both entries in the centered row are jumps of the same Pareto sum. -/
theorem from_jumps (j n : ℕ) (hn : n ∈ band j) :
    let N := 3 ^ (10 * j) + 2
    centered n = (ParetoFourierTwins.mangoldt N n - 1) *
      (ParetoFourierTwins.mangoldt N (n + 2) - 1) - correction n := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  dsimp only
  rw [ParetoFourierTwins.mangoldt_exact (by omega : 0 < n) (by omega),
    ParetoFourierTwins.mangoldt_exact (by omega : 0 < n + 2) (by omega)]
  rfl

end RiemannResearch.Analysis.TwinMellinMargin
