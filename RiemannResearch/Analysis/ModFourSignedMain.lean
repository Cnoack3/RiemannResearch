import RiemannResearch.NumberTheory.ChiFourTriangular
import RiemannResearch.RH.AnnularPrimePairTargets
import RiemannResearch.RH.PrimePairSingularSeriesMean
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Nonpositive conductor-four singular-series contribution

Use the actual Euler product of AnnularPrimePairTargets at positive shifts.
The doubling identity holds with the diagonal deleted. Integer divisor counts
give a sign at every cutoff, which persists after both endpoint weights.
No prime-pair asymptotic enters this calculation.
-/

noncomputable section
open Finset
open RiemannResearch.RH.AnnularPrimePair
open RiemannResearch.NumberTheory.ChiFourCorrelation

namespace RiemannResearch.Analysis.ModFourPrimeVariance

def positiveSeries (d : ℕ) : ℝ := if d = 0 then 0 else singularSeries d

private theorem odd_zero (k : ℕ) (hk : k % 2 = 1) : positiveSeries k = 0 := by
  simp [positiveSeries, singularSeries_eq_zero_of_odd_gap k hk]

private theorem scale (k : ℕ) : positiveSeries (4 * k) = positiveSeries (2 * k) := by
  by_cases hk : k = 0
  · simp [hk]
  have he : (4 * k).primeFactors = (2 * k).primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 4 ≠ 0) hk,
      Nat.primeFactors_mul (by decide : 2 ≠ 0) hk,
      show Nat.primeFactors 4 = Nat.primeFactors 2 from Nat.primeFactors_pow_succ 2 1]
  simp only [positiveSeries, if_neg (show 4 * k ≠ 0 by omega),
    if_neg (show 2 * k ≠ 0 by omega), singularSeries, if_neg (show ¬ (4*k) % 2 = 1 by omega),
    if_neg (show ¬ (2*k) % 2 = 1 by omega), he]

theorem signed_triangle_actual (M : ℕ) :
    signedTriangularSum positiveSeries (2*M) =
      4 * triangularSum positiveSeries M - triangularSum positiveSeries (2*M) :=
  signedTriangularSum_double positiveSeries odd_zero scale M

private theorem prefix_interval (H : ℕ) :
    (∑ h ∈ range H, positiveSeries (h+1)) = ∑ d ∈ Ioc 0 H, singularSeries d := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, sum_Ioc_succ_top (by omega), ih]
    simp [positiveSeries]

/-- The first difference of the signed triangle is nonpositive, even at odd lengths. -/
theorem signed_prefix_nonpos (H : ℕ) :
    ∑ h ∈ range H, value (h+1+1) * positiveSeries (h+1) ≤ 0 := by
  have hp (M : ℕ) :
      (∑ h ∈ range (2*M), value (h+1+1) * positiveSeries (h+1)) +
        (∑ h ∈ range (2*M), positiveSeries (h+1)) =
        2 * ∑ h ∈ range M, positiveSeries (h+1) := by
    rw [← sum_add_distrib, sum_range_double_interleave, mul_sum]
    apply sum_congr rfl
    intro k _
    have ho := odd_zero (2*k+1) (by omega)
    rw [ho, show 2*k+1+1 = 2*(k+1) by omega]
    linear_combination paired_scale_factor positiveSeries odd_zero scale (k+1)
  have hn (M : ℕ) :
      ∑ h ∈ range (2*M), value (h+1+1) * positiveSeries (h+1) ≤ 0 := by
    have he := hp M
    rw [prefix_interval, prefix_interval] at he
    linarith only [he, twice_sum_singularSeries_le (M := M) (H := 2*M) le_rfl]
  obtain ⟨M, hm⟩ : ∃ M, H = 2*M ∨ H = 2*M+1 := ⟨H / 2, by omega⟩
  rcases hm with rfl | rfl
  · exact hn M
  · rw [sum_range_succ, odd_zero _ (by omega), mul_zero, add_zero]
    exact hn M

/-- One summation by parts, recording the terminal contribution. -/
private theorem endpoint_abel (f : ℕ → ℝ) (K H : ℕ) :
    (∑ i ∈ range H, ((K : ℝ) - ↑(i+1)) * f i) =
    ((K : ℝ) - H) * (∑ i ∈ range H, f i) +
      ∑ j ∈ range H, ∑ i ∈ range j, f i := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih]
    push_cast
    ring

private theorem endpoint_nonpos (f : ℕ → ℝ) {K H : ℕ} (hh : H ≤ K)
    (hp : ∀ j ≤ H, ∑ i ∈ range j, f i ≤ 0) :
    ∑ i ∈ range H, ((K : ℝ) - ↑(i+1)) * f i ≤ 0 := by
  rw [endpoint_abel]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (by exact_mod_cast hh)) (hp H le_rfl))
    (sum_nonpos fun j hj => hp j (mem_range.mp hj).le)

/-- The model retains N-d inside the signed sum. -/
def signedModel (N H : ℕ) : ℝ :=
  ∑ i ∈ range H, ((H : ℝ) - ↑(i+1)) * (((N : ℝ) - ↑(i+1)) *
    (value (i+1+1) * positiveSeries (i+1)))

theorem signedModel_nonpos {N H : ℕ} (h : H ≤ N) : signedModel N H ≤ 0 := by
  apply endpoint_nonpos _ le_rfl
  intro j hj
  exact endpoint_nonpos _ (hj.trans h) (fun k _ => signed_prefix_nonpos k)

end RiemannResearch.Analysis.ModFourPrimeVariance
