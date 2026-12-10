import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZLatticeBlockTail

/-!
# Amplification in one nonconstant integer-base coordinate

A central line intersects the zero-frequency kernel only at the origin.
This supplies a shifted block bound even in the presence of exact relations
among the full vector of logarithms. All zero occurrences keep their weight.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

def axisLine {d : ℕ} (i : Fin d) : ℤ →+ Mode d where
  toFun b j := if j = i then b else 0
  map_zero' := by ext j; simp
  map_add' a b := by ext j; by_cases hj : j = i <;> simp [hj]

theorem axisLine_injective {d : ℕ} (i : Fin d) : Function.Injective (axisLine i) := by
  intro a b h
  simpa [axisLine] using congrFun h i

theorem norm_mem_axisLine {d h : ℕ} (i : Fin d) {k : Mode d}
    (hk : k ∈ lineSegment (axisLine i) h) : ‖k‖ ≤ (h : ℝ) := by
  obtain ⟨b, hbl, hbu, rfl⟩ := mem_lineSegment.mp hk
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg h)).2
  intro j
  by_cases hj : j = i
  · simp only [axisLine, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj, if_pos rfl, Int.norm_eq_abs]
    exact_mod_cast abs_le.mpr ⟨hbl, hbu⟩
  · simp [axisLine, hj]

def primeHom {d : ℕ} (p : Fin d → ℕ) : Mode d →+ ℝ :=
  angularHom (fun i => Real.log (p i : ℝ) / (2 * Real.pi))

theorem primeHom_axis {d : ℕ} (p : Fin d → ℕ) (i : Fin d) (b : ℤ) :
    primeHom p (axisLine i b) = (b : ℝ) * Real.log (p i : ℝ) := by
  classical
  change (2 * Real.pi) * (∑ j, ((if j = i then b else 0 : ℤ) : ℝ) *
    (Real.log (p j : ℝ) / (2 * Real.pi))) = _
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  field_simp [Real.pi_ne_zero] <;> ring

/-- A finite central line contains one count term. Every other coefficient
is bounded by the arithmetic bias plus the signed quadratic multiplier. -/
theorem prime_axis_block_bound {d h : ℕ} (p : Fin d → ℕ) (i : Fin d) (hi : 1 < p i)
    {T : ℝ} (hT : 0 < T) {H E : ℝ} (hH : ‖rawMode T 0‖ ≤ H) (hE : 0 ≤ E)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ E * (1 + ‖k‖) ^ 2)
    (q : Mode d) :
    let b := 1 / (Real.pi * Real.exp 1)
    ∑ j ∈ lineSegment (axisLine i) h, ‖rawMode T (primeHom p (q + j))‖ ^ 2 ≤
      2 * (H ^ 2 + (8 * (h : ℝ) + 1) * (b + E * (1 + 4 * (h : ℝ)) ^ 2) ^ 2) := by
  classical
  let b := 1 / (Real.pi * Real.exp 1)
  let U := b + E * (1 + 4 * (h : ℝ)) ^ 2
  let D := lineSegment (axisLine i) (4 * h)
  have hz : (0 : Mode d) ∈ D := mem_lineSegment.mpr ⟨0, by omega, by omega, map_zero _⟩
  have hs (j : Mode d) (hj : j ∈ D) :
      ‖rawMode T (primeHom p j)‖ ^ 2 ≤ (if j = 0 then H ^ 2 else 0) + U ^ 2 := by
    by_cases hj0 : j = 0
    · subst j
      rw [map_zero, if_pos rfl]
      exact (pow_le_pow_left₀ (norm_nonneg _) hH 2).trans (le_add_of_nonneg_right (sq_nonneg U))
    · rw [if_neg hj0, zero_add]
      apply pow_le_pow_left₀ (norm_nonneg _)
      have hv : primeHom p j ≠ 0 := by
        obtain ⟨n, hl, hu, rfl⟩ := mem_lineSegment.mp hj
        rw [primeHom_axis]
        have hn : n ≠ 0 := by
          intro h0
          subst n
          exact hj0 (map_zero _)
        exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (Real.log_pos (by exact_mod_cast hi)).ne'
      rw [rawMode_eq_of_ne hv T]
      have hrad : ‖j‖ ≤ 4 * (h : ℝ) := by simpa using norm_mem_axisLine i hj
      refine (norm_add_le _ _).trans ((add_le_add (herr j) (norm_mainMode_le _)).trans ?_)
      dsimp only [U, b]
      rw [add_comm]
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hE
  refine (actual_translated_line_bound hT (primeHom p) (axisLine i)
    (axisLine_injective i) h q).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hs).trans_eq ?_)
      (by norm_num))
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', hz, if_true, Finset.sum_const, nsmul_eq_mul, D,
    card_lineSegment _ (axisLine_injective i), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, U, b]
  ring

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
