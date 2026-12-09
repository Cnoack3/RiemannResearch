import RiemannResearch.Analysis.ParetoJacobiCoordinates
import RiemannResearch.RH.ParetoWeights
import Mathlib.Analysis.Complex.Basic

/-!
# The maximal weighted domain of the Pareto Jacobi expression

At physical site `n+1` the Hilbert-space term is
`paretoWeight n * ‖f n‖ ^ 2`. The general domain criterion below refines
the periodic calculation in §§5–6 of
`RiemannResearch/RH/MellinJacobiOperator20260928.md`: for an arbitrary
finite-energy sequence the additional condition is unweighted square
summability of the two-step differences.
-/

noncomputable section

namespace RiemannResearch.Analysis.ParetoJacobi

open Complex
open RiemannResearch.RH.Pareto (paretoWeight paretoWeight_pos paretoWeight_hasSum)
open scoped BigOperators

def HasFiniteEnergy (f : ℕ → ℂ) : Prop :=
  Summable (fun n => paretoWeight n * ‖f n‖ ^ 2)

private def TailEnergy (f : ℕ → ℂ) : Prop :=
  Summable (fun n => paretoWeight (n + 1) * ‖f n‖ ^ 2)

private theorem tailWeight_le (n : ℕ) : paretoWeight (n + 1) ≤ paretoWeight n := by
  unfold paretoWeight
  push_cast
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem TailEnergy.of_energy {f : ℕ → ℂ} (hf : HasFiniteEnergy f) : TailEnergy f := by
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (paretoWeight_pos _).le (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (tailWeight_le n) (sq_nonneg _)) hf

private theorem TailEnergy.smul {f : ℕ → ℂ} (hf : TailEnergy f) (z : ℂ) :
    TailEnergy (z • f) := by
  unfold TailEnergy at *
  refine (hf.mul_left (‖z‖ ^ 2)).congr (fun n => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ring

private theorem TailEnergy.sub {f g : ℕ → ℂ} (hf : TailEnergy f) (hg : TailEnergy g) :
    TailEnergy (f - g) := by
  unfold TailEnergy at *
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (paretoWeight_pos _).le (sq_nonneg _))
    (fun n => ?_) ((hf.add hg).mul_left (2 : ℝ))
  change paretoWeight (n + 1) * ‖f n - g n‖ ^ 2 ≤
    2 * (paretoWeight (n + 1) * ‖f n‖ ^ 2 + paretoWeight (n + 1) * ‖g n‖ ^ 2)
  have h : ‖f n - g n‖ ^ 2 ≤ (‖f n‖ + ‖g n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  have h' : ‖f n - g n‖ ^ 2 ≤ 2 * (‖f n‖ ^ 2 + ‖g n‖ ^ 2) := by
    nlinarith [sq_nonneg (‖f n‖ - ‖g n‖)]
  calc
    _ ≤ paretoWeight (n + 1) * (2 * (‖f n‖ ^ 2 + ‖g n‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left h' (paretoWeight_pos _).le
    _ = _ := by ring

private def scaledDifference (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((n : ℝ) + 2 : ℝ) : ℂ) * (f (n + 2) - f n)

/-- The exact coefficient left by the change from physical to counting energy. -/
private theorem scaledDifference_term (f : ℕ → ℂ) (n : ℕ) :
    paretoWeight (n + 1) * ‖scaledDifference f n‖ ^ 2 =
      (((n : ℝ) + 2) / ((n : ℝ) + 3)) * ‖f (n + 2) - f n‖ ^ 2 := by
  unfold scaledDifference
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  unfold paretoWeight
  push_cast
  have h₂ : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h₃ : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
  have h₃' : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h₂, h₃, h₃'] <;> ring

private theorem scaledDifference_iff (f : ℕ → ℂ) :
    TailEnergy (scaledDifference f) ↔ Summable (fun n : ℕ => ‖f (n + 2) - f n‖ ^ 2) := by
  unfold TailEnergy
  simp_rw [scaledDifference_term]
  constructor
  · intro h
    apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (h.mul_left 2)
    have hratio : 1 ≤ 2 * (((n : ℝ) + 2) / ((n : ℝ) + 3)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (n : ℝ) + 3)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖f (n + 2) - f n‖)
  · intro h
    apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
    have hratio : ((n : ℝ) + 2) / ((n : ℝ) + 3) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      linarith
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖f (n + 2) - f n‖)

private theorem B_tail_eq (f : ℕ → ℂ) :
    (fun n : ℕ => B f (n + 1)) = (I / 2) • (f - scaledDifference f) := by
  funext n
  simp only [B_apply_succ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, scaledDifference]
  push_cast
  ring

private theorem scaledDifference_eq (f : ℕ → ℂ) :
    scaledDifference f = f - (-2 * I) • (fun n : ℕ => B f (n + 1)) := by
  funext n
  simp only [B_apply_succ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, scaledDifference]
  push_cast
  ring_nf
  simp [Complex.I_sq] <;> ring

private theorem finiteEnergy_iff_shift (f : ℕ → ℂ) :
    HasFiniteEnergy f ↔ TailEnergy (fun n : ℕ => f (n + 1)) :=
  (summable_nat_add_iff 1).symm

/-- On finite-energy vectors, the maximal Jacobi domain is exactly the
unweighted square-summability condition for the two-step differences. -/
theorem finiteEnergy_B_iff {f : ℕ → ℂ} (hf : HasFiniteEnergy f) :
    HasFiniteEnergy (B f) ↔ Summable (fun n : ℕ => ‖f (n + 2) - f n‖ ^ 2) := by
  rw [finiteEnergy_iff_shift, ← scaledDifference_iff]
  constructor
  · intro h
    rw [scaledDifference_eq]
    exact (TailEnergy.of_energy hf).sub (h.smul _)
  · intro h
    rw [B_tail_eq]
    exact ((TailEnergy.of_energy hf).sub h).smul _

theorem maximalDomain_iff (f : ℕ → ℂ) :
    (HasFiniteEnergy f ∧ HasFiniteEnergy (B f)) ↔
      (HasFiniteEnergy f ∧ Summable (fun n : ℕ => ‖f (n + 2) - f n‖ ^ 2)) := by
  constructor
  · rintro ⟨h, hB⟩
    exact ⟨h, (finiteEnergy_B_iff h).mp hB⟩
  · rintro ⟨h, hΔ⟩
    exact ⟨h, (finiteEnergy_B_iff h).mpr hΔ⟩

theorem hasFiniteEnergy_of_bounded {f : ℕ → ℂ} {C : ℝ} (h : ∀ n, ‖f n‖ ≤ C) :
    HasFiniteEnergy f := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (paretoWeight_pos _).le (sq_nonneg _))
    (fun n => ?_) (paretoWeight_hasSum.summable.mul_right (C ^ 2))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h n) 2)
    (paretoWeight_pos n).le

private theorem EventuallyTwoPeriodic.bounded {f : ℕ → ℂ} (hf : EventuallyTwoPeriodic f) :
    ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C := by
  obtain ⟨N, h⟩ := hf
  refine ⟨∑ k ∈ Finset.range (N + 2), ‖f k‖, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N + 2
    · exact Finset.single_le_sum (fun i _ => norm_nonneg (f i)) (Finset.mem_range.mpr hn)
    · have he : f n = f (n - 2) := by
        calc
          f n = f ((n - 2) + 2) := congrArg f (by omega)
          _ = f (n - 2) := h (n - 2) (by omega)
      rw [he]
      exact ih (n - 2) (by omega)

theorem EventuallyTwoPeriodic.hasFiniteEnergy {f : ℕ → ℂ} (hf : EventuallyTwoPeriodic f) :
    HasFiniteEnergy f := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact hasFiniteEnergy_of_bounded hC

/-- Every iterate of an eventually two-periodic sequence and its successor
belong to the actual Pareto Hilbert space. -/
theorem EventuallyTwoPeriodic.iterateDomain {f : ℕ → ℂ} (hf : EventuallyTwoPeriodic f) (k : ℕ) :
    HasFiniteEnergy ((B^[k]) f) ∧ HasFiniteEnergy (B ((B^[k]) f)) := by
  have hp : EventuallyTwoPeriodic ((B^[k]) f) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.apply_B
  exact ⟨hp.hasFiniteEnergy, hp.apply_B.hasFiniteEnergy⟩

/-- Two-periodicity alone ensures finite energy of every Jacobi iterate and its image. -/
theorem iterateDomain_of_twoPeriodic {f : ℕ → ℂ} (h : ∀ n, f (n + 2) = f n) (k : ℕ) :
    HasFiniteEnergy ((B^[k]) f) ∧ HasFiniteEnergy (B ((B^[k]) f)) :=
  (show EventuallyTwoPeriodic f from ⟨0, fun n _ => h n⟩).iterateDomain k

theorem g2_iterateDomain (k : ℕ) :
    HasFiniteEnergy ((B^[k]) g2) ∧ HasFiniteEnergy (B ((B^[k]) g2)) :=
  iterateDomain_of_twoPeriodic g2_add_two k

theorem one_iterateDomain (k : ℕ) :
    HasFiniteEnergy ((B^[k]) (1 : ℕ → ℂ)) ∧
      HasFiniteEnergy (B ((B^[k]) (1 : ℕ → ℂ))) :=
  iterateDomain_of_twoPeriodic (fun _ => rfl) k

end RiemannResearch.Analysis.ParetoJacobi
