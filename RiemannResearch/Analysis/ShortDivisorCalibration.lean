import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Mixed TP-01, paper-441. Exact divisor decomposition before progression estimates. -/
namespace RiemannResearch.Analysis.ShortDivisorCalibration
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem cutoff_identity (n : ℕ) (W : ℕ → ℝ) :
    (∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log n - Real.log d) * W d) +
    (∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log n - Real.log d) * (1 - W d)) =
    ArithmeticFunction.vonMangoldt n := by
  rw [← Finset.sum_add_distrib, ← moebius_mul_log_eq_vonMangoldt]
  simp only [ArithmeticFunction.mul_apply, log_apply, intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal fun i j => (μ i : ℝ) * Real.log j]
  refine Finset.sum_congr rfl ?_
  intro d hd
  obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)).ne'
  rw [Nat.cast_div hdn hd0, Real.log_div (Nat.cast_ne_zero.mpr hn) hd0]
  ring

theorem sharp_split (n : ℕ) (D : ℝ) :
    (∑ d ∈ n.divisors, if (d : ℝ) ≤ D then (μ d : ℝ) * (Real.log n - Real.log d) else 0) +
    (∑ d ∈ n.divisors, if D < (d : ℝ) then (μ d : ℝ) * (Real.log n - Real.log d) else 0) =
    ArithmeticFunction.vonMangoldt n := by
  rw [← Finset.sum_add_distrib, ← cutoff_identity n (fun _ => 1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d _
  rcases le_or_gt (d : ℝ) D with h | h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

/-- Both cutoffs may vary with the row, with the shift fixed at two. -/
theorem shifted_weighted_split (S : Finset ℕ) (w : ℕ → ℝ) (W : ℕ → ℕ → ℝ) :
    (∑ p ∈ S, w p * ∑ d ∈ (p+2).divisors,
      (μ d : ℝ) * (Real.log (p+2 : ℕ) - Real.log d) * W p d) +
    (∑ p ∈ S, w p * ∑ d ∈ (p+2).divisors,
      (μ d : ℝ) * (Real.log (p+2 : ℕ) - Real.log d) * (1 - W p d)) =
    ∑ p ∈ S, w p * ArithmeticFunction.vonMangoldt (p+2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← mul_add, cutoff_identity]

end RiemannResearch.Analysis.ShortDivisorCalibration

#print axioms RiemannResearch.Analysis.ShortDivisorCalibration.cutoff_identity
#print axioms RiemannResearch.Analysis.ShortDivisorCalibration.sharp_split
#print axioms RiemannResearch.Analysis.ShortDivisorCalibration.shifted_weighted_split
run_cmd do
  for decl in [``RiemannResearch.Analysis.ShortDivisorCalibration.cutoff_identity,
      ``RiemannResearch.Analysis.ShortDivisorCalibration.sharp_split,
      ``RiemannResearch.Analysis.ShortDivisorCalibration.shifted_weighted_split] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"
