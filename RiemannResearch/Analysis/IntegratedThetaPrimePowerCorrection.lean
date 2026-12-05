import RiemannResearch.Analysis.IntegratedThetaPrimePassage

/-!
# Uniform loss when replacing the integrated prime-power count by ordinary primes

This bound is unconditional. It uses the actual Chebyshev functions from
Mathlib and retains a constant independent of the array and of x.
-/

noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.IntegratedThetaPrimePassage

/-- Normalized integrated error before discarding the higher prime powers. -/
def psiReward (x : ℝ) : ℝ :=
  (∫ t in (2 : ℝ)..x, Chebyshev.psi t - t) / x ^ (3 / 2 : ℝ)

theorem psiReward_sub_reward (x : ℝ) :
    psiReward x - reward x =
      (∫ t in (2 : ℝ)..x, Chebyshev.psi t - Chebyshev.theta t) / x ^ (3 / 2 : ℝ) := by
  have hi : IntervalIntegrable (fun t : ℝ => t) volume (2 : ℝ) x :=
    continuous_id.intervalIntegrable 2 x
  unfold psiReward reward
  rw [← sub_div, ← intervalIntegral.integral_sub
    (Chebyshev.psi_mono.intervalIntegrable.sub hi) (Chebyshev.theta_mono.intervalIntegrable.sub hi)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- Uniformly on the whole half-line x≥2, dropping the higher prime powers
costs a nonnegative bounded amount in the normalized integrated reward. -/
theorem exists_uniform_primePower_correction :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → 0 ≤ psiReward x - reward x ∧ psiReward x - reward x ≤ C := by
  obtain ⟨c, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := max 0 c
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hd : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  rw [psiReward_sub_reward]
  constructor
  · exact div_nonneg (intervalIntegral.integral_nonneg hx
       (fun t _ => sub_nonneg.mpr (Chebyshev.theta_le_psi t))) hd.le
  · apply (div_le_iff₀ hd).2
    have hint : IntervalIntegrable (fun t => Chebyshev.psi t - Chebyshev.theta t) volume 2 x :=
      Chebyshev.psi_mono.intervalIntegrable.sub Chebyshev.theta_mono.intervalIntegrable
    have hpow : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    calc
      (∫ t in (2 : ℝ)..x, Chebyshev.psi t - Chebyshev.theta t) ≤
          ∫ _t in (2 : ℝ)..x, C * Real.sqrt x := by
        apply intervalIntegral.integral_mono_on hx hint intervalIntegrable_const
        intro t ht
        exact (hc t).trans ((mul_le_mul_of_nonneg_right (le_max_right 0 c) (Real.sqrt_nonneg t)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hC))
      _ = (x - 2) * (C * Real.sqrt x) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ x * (C * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC (Real.sqrt_nonneg x))
      _ = C * x ^ (3 / 2 : ℝ) := by rw [hpow]; ring

/-- Consequently a bounded explicit-formula error for the normalized ψ
integral also gives a bounded error for the ordinary-prime reward. -/
theorem exists_uniform_reward_trace_error (F : ℝ → ℝ)
    (hF : ∃ E : ℝ, ∀ x : ℝ, 2 ≤ x → |psiReward x - F (Real.log x)| ≤ E) :
    ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x → |reward x - F (Real.log x)| ≤ A := by
  obtain ⟨C, _, hC⟩ := exists_uniform_primePower_correction
  obtain ⟨E, hE⟩ := hF
  refine ⟨C+E, ?_⟩
  intro x hx
  have h1 := hC x hx
  have h2 := abs_le.mp (hE x hx)
  apply abs_le.mpr
  constructor <;> linarith

end RiemannResearch.Analysis.IntegratedThetaPrimePassage
