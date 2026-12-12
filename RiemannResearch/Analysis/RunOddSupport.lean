import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.HeatPrimeInversion
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact support of the remaining prime powers

The full square series contains the fourth, sixth and all higher even
prime powers. Removing that series and the prime tail leaves the von
Mangoldt weight on integers which are neither prime nor square. The cutoff
includes its endpoint, so the prime tail uses a strict logarithmic inequality.
-/

noncomputable section

open scoped BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

def oddSupport (n : ℕ) : Prop :=
  ¬ n.Prime ∧ ¬ IsSquare n

def oddWeight (h a : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if oddSupport n then (Λ n : ℝ) * heatWeight h a (Real.log n) else 0

private def fullSquareWeight (h a : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsSquare n then (Λ n : ℝ) * heatWeight h a (Real.log n) else 0

theorem oddWeight_nonneg (h a : ℝ) (n : ℕ) : 0 ≤ oddWeight h a n := by
  unfold oddWeight
  split
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _)
  · exact le_rfl

private theorem summable_restricted_heat (h : ℝ) {a : ℝ} (ha : 0 < a)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun n : ℕ =>
      if P n then (Λ n : ℝ) * heatWeight h a (Real.log n) else 0) := by
  have hnn (n : ℕ) : 0 ≤ (Λ n : ℝ) * heatWeight h a (Real.log n) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _)
  refine (summable_heatMangoldt h ha).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · split
    · exact hnn n
    · exact le_rfl
  · split
    · exact le_rfl
    · exact hnn n

theorem summable_oddWeight (h : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable (oddWeight h a) := by
  classical
  exact summable_restricted_heat h ha oddSupport

private theorem prime_not_square {p : ℕ} (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨r, hr⟩
  have hd : r ∣ p := by
    rw [hr]
    exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · rw [he, one_mul] at hr
    exact hp.ne_one hr
  · rw [he] at hr
    nlinarith [hp.two_le]

private theorem prime_in_heatPrimes {p : ℕ} (hp : p.Prime) (h : ℝ) :
    p ∈ heatPrimes h ↔ Real.log p ≤ 2 * h := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  simp only [heatPrimes, Finset.mem_filter, Finset.mem_Icc, hp, hp.two_le,
    true_and, and_true]
  rw [Nat.le_floor_iff (Real.exp_pos _).le, Real.log_le_iff_le_exp hp']

private theorem omitted_at (j : ℕ) (h : ℝ) (n : ℕ) :
    (if n ∈ heatPrimes h then 0 else (Λ n : ℝ) * heatWeight h (h / j) (Real.log n)) =
      runPrimeTailTerm j h n + fullSquareWeight h (h / j) n + oddWeight h (h / j) n := by
  classical
  by_cases hp : n.Prime
  · have hns := prime_not_square hp
    by_cases ht : 2 * h < Real.log n
    · simp [prime_in_heatPrimes hp, not_le.mpr ht, runPrimeTailTerm, hp, ht,
        fullSquareWeight, hns, oddWeight, oddSupport]
    · simp [prime_in_heatPrimes hp, le_of_not_gt ht, runPrimeTailTerm, hp, ht,
        fullSquareWeight, hns, oddWeight, oddSupport]
  · have hn : n ∉ heatPrimes h := fun hmem => hp (Finset.mem_filter.mp hmem).2
    by_cases hs : IsSquare n <;>
      simp [hn, runPrimeTailTerm, hp, fullSquareWeight, hs, oddWeight, oddSupport]

private theorem square_weight_tsum (h a : ℝ) :
    (∑' r : ℕ, (Λ r : ℝ) * heatWeight h a (2 * Real.log r)) =
      ∑' n : ℕ, fullSquareWeight h a n := by
  classical
  have hi : Function.Injective (fun r : ℕ => r ^ 2) := by
    intro r s he
    change r ^ 2 = s ^ 2 at he
    apply le_antisymm
    · by_contra! h
      have ht := Nat.pow_le_pow_left (show s + 1 ≤ r from h) 2
      linarith
    · by_contra! h
      have ht := Nat.pow_le_pow_left (show r + 1 ≤ s from h) 2
      linarith
  calc
    _ = ∑' r : ℕ, fullSquareWeight h a (r ^ 2) := by
      apply tsum_congr
      intro r
      have hl : (Λ (r ^ 2) : ℝ) = Λ r :=
        ArithmeticFunction.vonMangoldt_apply_pow (by decide)
      have hs : IsSquare (r ^ 2) := ⟨r, sq r⟩
      rw [fullSquareWeight, if_pos hs, hl, Nat.cast_pow, Real.log_pow]
      norm_num
    _ = _ := by
      apply hi.tsum_eq
      intro n hn
      change fullSquareWeight h a n ≠ 0 at hn
      have hs : IsSquare n := by
        by_contra hns
        exact hn (by rw [fullSquareWeight, if_neg hns])
      obtain ⟨r, hr⟩ := hs
      exact ⟨r, by simpa only [sq] using hr.symm⟩

private theorem heatOmitted_as_tsum (h a : ℝ) :
    heatOmitted h a =
      ∑' n : ℕ, if n ∈ heatPrimes h then 0 else (Λ n : ℝ) * heatWeight h a (Real.log n) := by
  let f (n : ℕ) := if n ∈ heatPrimes h then (0 : ℝ)
    else (Λ n : ℝ) * heatWeight h a (Real.log n)
  let e : {n : ℕ // n ∉ heatPrimes h} → ℕ := Subtype.val
  have hi : Function.Injective e := Subtype.val_injective
  change heatOmitted h a = ∑' n : ℕ, f n
  calc
    _ = ∑' n : {n : ℕ // n ∉ heatPrimes h}, f (e n) := by
      unfold heatOmitted
      refine tsum_congr fun n => ?_
      simp only [e, f, if_neg n.property]
    _ = _ := by
      apply hi.tsum_eq
      intro n hn
      change f n ≠ 0 at hn
      have hp : n ∉ heatPrimes h := fun hmem => hn (by simp only [f, if_pos hmem])
      exact ⟨⟨n, hp⟩, rfl⟩

/-- Removing the omitted primes and the full square series leaves exactly
the nonprime, nonsquare von Mangoldt contribution. -/
theorem runPowerError_eq {j : ℕ} (hj : 4 ≤ j) {h : ℝ} (hh : 0 < h) :
    runPowerError j h = (∑' n : ℕ, oddWeight h (h / j) n) / runScale j h := by
  classical
  have hjp : 0 < j := by omega
  have ha : 0 < h / (j : ℝ) := by positivity
  have ht : Summable (runPrimeTailTerm j h) :=
    summable_restricted_heat h ha (fun n => n.Prime ∧ 2 * h < Real.log n)
  have hs : Summable (fullSquareWeight h (h / j)) :=
    summable_restricted_heat h ha IsSquare
  have ho := summable_oddWeight h ha
  have he : heatOmitted h (h / j) =
      (∑' n : ℕ, runPrimeTailTerm j h n) + (∑' n : ℕ, fullSquareWeight h (h / j) n) +
        ∑' n : ℕ, oddWeight h (h / j) n := by
    rw [heatOmitted_as_tsum, ← ht.tsum_add hs, ← (ht.add hs).tsum_add ho]
    exact tsum_congr (omitted_at j h)
  rw [runPowerError, he, runPrimeTail, square_weight_tsum]
  ring

#print axioms square_weight_tsum
#print axioms runPowerError_eq

end RiemannResearch.Analysis.PrimeRuns
