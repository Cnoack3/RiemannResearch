import RiemannResearch.Analysis.ReflectedPassageOrigin
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Ordinary-prime arrays with an integrated Chebyshev reward

This file proves the exact finite-prime expression for the integral, and the
continuous passage comparison for a run of ordinary primes in the actual
ranked array. The last theorem isolates two arithmetic inputs. It does not
assert Johnston's sign estimate or the existence of the positive prime runs.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.IntegratedThetaPrimePassage
open PrimePhasePassage ActualInfinitePrimeTorus

/-- Integration by parts for the actual Chebyshev theta staircase. -/
theorem integral_theta_eq_prime_sum {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, Chebyshev.theta t) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (x - (p : ℝ)) * Real.log (p : ℝ) := by
  let c : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
  have hsum (t : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊t⌋₊, c p) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hdiff (t : ℝ) (_ : t ∈ Set.Icc (2 : ℝ) x) :
      DifferentiableAt ℝ (fun v : ℝ => v) t := differentiableAt_id
  have hint : IntegrableOn (deriv (fun v : ℝ => v)) (Set.Icc (2 : ℝ) x) := by
    rw [deriv_id'']
    exact continuous_const.continuousOn.integrableOn_Icc
  have h := sum_mul_eq_sub_integral_mul₁ c (f := fun v : ℝ => v)
    (by simp [c]) (by simp [c]) x hdiff hint
  rw [← intervalIntegral.integral_of_le hx] at h
  simp only [deriv_id'', one_mul] at h
  simp_rw [hsum] at h
  rw [← hsum x] at h
  calc
    (∫ t in (2 : ℝ)..x, Chebyshev.theta t) =
        x * (∑ p ∈ Finset.Icc 0 ⌊x⌋₊, c p) -
          ∑ p ∈ Finset.Icc 0 ⌊x⌋₊, (p : ℝ) * c p := by linarith
    _ = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊, (x - (p : ℝ)) * c p := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = _ := by
      rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hprime : p.Prime <;> simp [c, hprime]

/-- The unnormalized error is a finite sum over ordinary primes alone. -/
theorem integral_theta_error_eq_prime_sum {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, Chebyshev.theta t - t) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (x - (p : ℝ)) * Real.log (p : ℝ)) -
        (x ^ 2 - 4) / 2 := by
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 2 x :=
    continuous_id.intervalIntegrable 2 x
  rw [intervalIntegral.integral_sub (μ := volume) (f := Chebyshev.theta)
    (g := fun t : ℝ => t) Chebyshev.theta_mono.intervalIntegrable hi,
    integral_theta_eq_prime_sum hx, integral_id]
  norm_num

/-- The ordinate and a cutoff height play no part in evaluating this reward. -/
def reward (x : ℝ) : ℝ :=
  (∫ t in (2 : ℝ)..x, Chebyshev.theta t - t) / x ^ (3 / 2 : ℝ)

theorem reward_eq_prime_sum {x : ℝ} (hx : 2 ≤ x) :
    reward x = ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (x - (p : ℝ)) * Real.log (p : ℝ)) -
      (x ^ 2 - 4) / 2) / x ^ (3 / 2 : ℝ) := by
  rw [reward, integral_theta_error_eq_prime_sum hx]

/-- Ordinary primes are numbered from zero, so rank zero is the prime two. -/
def primeValue (k : ℕ) : ℝ := ((orderedPrime k : ℕ) : ℝ)

theorem primeValue_two_le (k : ℕ) : 2 ≤ primeValue k := by
  unfold primeValue
  exact_mod_cast (orderedPrime k).property.two_le

theorem primeValue_mono : Monotone primeValue := by
  intro i j hij
  unfold primeValue
  exact_mod_cast orderedPrime_strictMono.monotone hij

/-- Proportion of the elementary cell at rank offset r already traversed. -/
def cell (m r : ℕ) (t : ℝ) : ℝ := max 0 (min 1 ((m : ℝ) * t - (r : ℝ)))

private theorem cell_mono (m r : ℕ) : Monotone (cell m r) := by
  intro x y hxy
  unfold cell
  gcongr

private theorem cell_zero (m r : ℕ) : cell m r 0 = 0 := by
  unfold cell
  rw [mul_zero]
  exact max_eq_left ((min_le_right _ _).trans (by simp))

private theorem cell_one {m r : ℕ} (hr : r < m) : cell m r 1 = 1 := by
  unfold cell
  have hh : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr
  rw [mul_one, min_eq_left (show (1 : ℝ) ≤ (m : ℝ) - (r : ℝ) by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]

/-- Primitive of the step slopes on [0,1]. The left third of each 3m-cell
row contributes the same additive constant at both switch times. -/
def row (a : ℕ → ℝ) (m j : ℕ) (t : ℝ) : ℝ :=
  (∑ r ∈ Finset.range m, a (j * (3 * m) + m + r) * cell m r t) / (m : ℝ)

theorem continuous_row (a : ℕ → ℝ) (m j : ℕ) : Continuous (row a m j) := by
  unfold row cell
  fun_prop

theorem row_zero (a : ℕ → ℝ) (m j : ℕ) : row a m j 0 = 0 := by
  simp [row, cell_zero]

theorem row_one (a : ℕ → ℝ) (m j : ℕ) :
    row a m j 1 = (∑ r ∈ Finset.range m, a (j * (3 * m) + m + r)) / (m : ℝ) := by
  unfold row
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [cell_one (Finset.mem_range.mp hr), mul_one]

theorem row_antitone {a : ℕ → ℝ} (m j : ℕ)
    (ha : ∀ r < m, a (j * (3 * m) + m + r) ≤ 0) : Antitone (row a m j) := by
  intro x y hxy
  unfold row
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro r hr
  exact mul_le_mul_of_nonpos_left (cell_mono m r hxy) (ha r (Finset.mem_range.mp hr))

/-- The rows are traversed in the order of decreasing ordinary-prime ranks. -/
def value (a : ℕ → ℝ) (n m : ℕ) : ℝ :=
  passage (fun i : Fin n => row a m i.rev.val) 0 1

theorem value_nonpos {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (m : ℕ)
    (ha : ∀ j < n, ∀ r < m, a (j * (3 * m) + m + r) ≤ 0) :
    value a n m ≤ 0 := by
  obtain ⟨s, hs, heq, _⟩ := exists_max_score hn (fun i : Fin n => row a m i.rev.val)
    (fun i => continuous_row a m i.rev.val) 0 1
  unfold value
  rw [heq]
  unfold score
  apply Finset.sum_nonpos
  intro i _
  apply sub_nonpos.mpr
  have hcut := hs.2.2 (show i.castSucc ≤ i.succ by change i.val ≤ i.val + 1; omega)
  apply row_antitone m i.rev.val (ha _ i.rev.isLt)
  simpa [cutTime] using (show (s i.castSucc : ℝ) ≤ (s i.succ : ℝ) from hcut)

/-- One legal path traverses a full central third of the specified physical row. -/
theorem value_ge_row {a : ℕ → ℝ} {n m : ℕ} (hm : 0 < m) (j : Fin n) {B : ℝ}
    (ha : ∀ r < m, B ≤ a (j.val * (3 * m) + m + r)) : B ≤ value a n m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have havg : B ≤ row a m j.val 1 := by
    rw [row_one, le_div_iff₀ hm']
    calc
      B * (m : ℝ) = ∑ _r ∈ Finset.range m, B := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun r hr => ha r (Finset.mem_range.mp hr)
  have hl := SharedArray.row_increment_le_passage (fun i : Fin n => row a m i.rev.val)
    (fun i => continuous_row a m i.rev.val) 0 1 j.rev
  have he : row a m j.val 1 ≤ value a n m := by
    simpa [value, row_zero] using hl
  exact havg.trans he

/-- Two consecutive physical row widths suffice to include one aligned row. -/
theorem align_run {n w k : ℕ} (hw : 0 < w) (hcap : k + 2 * w ≤ n * w) :
    ∃ j : Fin n, k ≤ j.val * w ∧ j.val * w + w ≤ k + 2 * w := by
  let j := k / w + 1
  have hdiv := Nat.div_add_mod k w
  rw [Nat.mul_comm w (k / w)] at hdiv
  have hmod := Nat.mod_lt k hw
  have hjw : j * w = k / w * w + w := by simp [j, Nat.add_mul]
  have hlo : k ≤ j * w := by omega
  have hhi : j * w + w ≤ k + 2 * w := by omega
  have hj : j < n := Nat.lt_of_mul_lt_mul_right
    (show j * w < n * w by omega)
  exact ⟨⟨j, hj⟩, hlo, hhi⟩

/-- A constant lower bound throughout a block of 6m ranked primes transfers
to the maximum over all continuous switching times. -/
theorem value_ge_of_run {a : ℕ → ℝ} {n m k : ℕ} (hm : 0 < m) {B : ℝ}
    (hcap : k + 2 * (3 * m) ≤ n * (3 * m))
    (hrun : ∀ l, k ≤ l → l < k + 2 * (3 * m) → B ≤ a l) :
    B ≤ value a n m := by
  obtain ⟨j, hlo, hhi⟩ := align_run (show 0 < 3 * m by omega) hcap
  apply value_ge_row hm j
  intro r hr
  apply hrun
  · omega
  · omega

/-- The array and the normalized reward used by the integrated-theta criterion. -/
def primePassage (n : ℕ) : ℝ := value (fun k => reward (primeValue k)) n (n ^ 3)

/-- This is the arithmetic sign implication needed from Johnston's theorem. -/
def JohnstonSign : Prop := RiemannHypothesis →
  ∀ x : ℝ, 2 ≤ x → (∫ t in (2 : ℝ)..x, Chebyshev.theta t - t) ≤ 0

/-- The off-line implication is a claim about actual prime ranks, with no
path maximum in its hypotheses. -/
def PositivePrimeRuns : Prop := ¬ RiemannHypothesis →
  ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, ∃ B : ℝ, 0 < B ∧
    k + 2 * (3 * n ^ 3) ≤ n * (3 * n ^ 3) ∧
    ∀ l, k ≤ l → l < k + 2 * (3 * n ^ 3) → B ≤ reward (primeValue l)

theorem primePassage_nonpos_of_sign (hsign : JohnstonSign) (hRH : RiemannHypothesis)
    {n : ℕ} (hn : 0 < n) : primePassage n ≤ 0 := by
  apply value_nonpos hn
  intro j _ r _
  apply div_nonpos_of_nonpos_of_nonneg (hsign hRH _ (primeValue_two_le _))
  exact Real.rpow_nonneg (by linarith [primeValue_two_le (j * (3 * n ^ 3) + n ^ 3 + r)]) _

theorem eventually_primePassage_pos (hruns : PositivePrimeRuns) (hRH : ¬ RiemannHypothesis) :
    ∀ᶠ n : ℕ in atTop, 0 < primePassage n := by
  filter_upwards [hruns hRH, eventually_gt_atTop (0 : ℕ)] with n h hn
  obtain ⟨k, B, hB, hcap, hrun⟩ := h
  exact hB.trans_le (value_ge_of_run (pow_pos hn 3) hcap hrun)

/-- With the two displayed arithmetic inputs, cofinal nonpositive passage is
equivalent to RH. Neither input is introduced as an axiom. -/
theorem frequently_primePassage_nonpos_iff (hsign : JohnstonSign) (hruns : PositivePrimeRuns) :
    (∃ᶠ n : ℕ in atTop, primePassage n ≤ 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    by_contra hRH
    exact h (by simpa only [not_le] using eventually_primePassage_pos hruns hRH)
  · intro h
    exact ((eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
      primePassage_nonpos_of_sign hsign h hn).frequently

end RiemannResearch.Analysis.IntegratedThetaPrimePassage
