import RiemannResearch.Analysis.FMZPrimeAxisBlock
import RiemannResearch.Analysis.FinitePrimeModeCoefficients
import RiemannResearch.Analysis.FinitePrimeModeArithmetic
import Mathlib.Data.Finset.Union

/-!
# Arithmetic support of a vector of distinct prime logarithms

Unique factorization makes the zero-frequency kernel trivial and puts the
nonzero FMZ bias on coordinate axes. A translated cube contains at most
d(2h+1) such modes. Prime multiplicity in the frequency vector is excluded
only for these arithmetic conclusions.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev PrimePhaseTorus

private def primeSet {d : ℕ} (p : Fin d → ℕ) : Finset ℕ := Finset.univ.image p
private def extendMode {d : ℕ} (p : Fin d → ℕ) (k : Mode d) : ℕ → ℤ :=
  Function.extend p k (fun _ => 0)

private theorem extendMode_at {d : ℕ} {p : Fin d → ℕ} (h : Function.Injective p)
    (k : Mode d) (i : Fin d) : extendMode p k (p i) = k i := h.extend_apply _ _ _

private theorem in_primeSet {d : ℕ} (p : Fin d → ℕ) (i : Fin d) : p i ∈ primeSet p :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

private theorem primeSet_prime {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) :
    ∀ n ∈ primeSet p, n.Prime := by
  intro n hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  exact hp i

private theorem primeHom_eq_primeFrequency {d : ℕ} (p : Fin d → ℕ) (hinj : Function.Injective p)
    (k : Mode d) : primeHom p k = primeFrequency (primeSet p) (extendMode p k) := by
  classical
  rw [primeFrequency, primeSet, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  change (2 * Real.pi) * (∑ i, (k i : ℝ) * (Real.log (p i : ℝ) / (2 * Real.pi))) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [extendMode_at hinj]
  field_simp [Real.pi_ne_zero] <;> ring

theorem primeHom_eq_zero_iff {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (k : Mode d) : primeHom p k = 0 ↔ k = 0 := by
  constructor
  · rw [primeHom_eq_primeFrequency p hinj, primeFrequency_eq_zero_iff _ _ (primeSet_prime hp)]
    intro h
    ext i
    simpa [extendMode_at hinj] using h (p i) (in_primeSet p i)
  · rintro rfl
    exact map_zero _

theorem mainMode_eq_zero_of_two_coordinates {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (k : Mode d) {i j : Fin d} (hij : i ≠ j)
    (hi : k i ≠ 0) (hj : k j ≠ 0) : mainMode (primeHom p k) = 0 := by
  let P := primeSet p
  let K := extendMode p k
  have hP := primeSet_prime hp
  rw [primeHom_eq_primeFrequency p hinj, ← prime_log_ratio_eq_frequency P K hP,
    mainMode_rational (n := primeNumerator P K) (m := primeDenominator P K)
      (primeProduct_pos P _ hP) (primeProduct_pos P _ hP)]
  exact rationalFMZMain_prime_eq_zero_of_two_nonzero _ _ hP (in_primeSet p i) (in_primeSet p j)
    (hinj.ne hij) (by simpa [K, extendMode_at hinj] using hi)
    (by simpa [K, extendMode_at hinj] using hj)

theorem exists_axis_of_mainMode_ne {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {k : Mode d} (hn : mainMode (primeHom p k) ≠ 0) :
    ∃ i, k = axisLine i (k i) := by
  classical
  have hk : k ≠ 0 := by rintro rfl; simp [mainMode, orient] at hn
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  refine ⟨i, ?_⟩
  ext j
  by_cases hj : j = i
  · subst j; simp [axisLine]
  · have h0 : k j = 0 := by
      by_contra hn0
      exact hn (mainMode_eq_zero_of_two_coordinates p hp hinj k hj hn0 hi)
    simp [axisLine, hj, h0]

/-- The arithmetic estimate also holds for cubes translated an arbitrary
distance away from the origin. -/
theorem prime_bias_cube_mass {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (q : Mode d) (h n : ℕ) (hn : n ≠ 0) :
    ∑ k ∈ latticeCube d h, ‖mainMode (primeHom p (q + k))‖ ^ n ≤
      (d : ℝ) * (2 * (h : ℝ) + 1) * (1 / (Real.pi * Real.exp 1)) ^ n := by
  classical
  let f := fun k => mainMode (primeHom p (q + k))
  let S := (latticeCube d h).filter (fun k => f k ≠ 0)
  let I := Finset.Icc (-(h : ℤ)) h
  let A := fun i : Fin d => I.image (fun b => axisLine i (q i + b) - q)
  have hsub : S ⊆ Finset.univ.biUnion A := by
    intro k hk
    obtain ⟨hc, hact⟩ := Finset.mem_filter.mp hk
    obtain ⟨i, he⟩ := exists_axis_of_mainMode_ne p hp hinj hact
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨k i, ?_, ?_⟩⟩
    · exact Fintype.mem_piFinset.mp hc i
    · change axisLine i ((q + k) i) - q = k
      rw [← he, add_sub_cancel_left]
  have hcard : S.card ≤ d * (2 * h + 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have hi : I.card = 2 * h + 1 := by dsimp only [I]; rw [Int.card_Icc]; omega
    calc
      _ ≤ ∑ _i : Fin d, (2 * h + 1) :=
        Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans_eq hi)
      _ = _ := by simp
  calc
    _ = ∑ k ∈ S, ‖f k‖ ^ n := by
      change (∑ k ∈ latticeCube d h, ‖f k‖ ^ n) = ∑ k ∈ (latticeCube d h).filter (fun k => f k ≠ 0), ‖f k‖ ^ n
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hz : f k = 0 <;> simp [hz, hn]
    _ ≤ ∑ _k ∈ S, (1 / (Real.pi * Real.exp 1)) ^ n :=
      Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_mainMode_le _) n)
    _ = (S.card : ℝ) * (1 / (Real.pi * Real.exp 1)) ^ n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
