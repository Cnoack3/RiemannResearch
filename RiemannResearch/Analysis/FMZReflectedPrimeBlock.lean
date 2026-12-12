import RiemannResearch.Analysis.FMZPrimeCubeRate
import RiemannResearch.Analysis.ReflectedFourierBessel
import RiemannResearch.Analysis.ActualSelbergCriticalExponentialMoment
import RiemannResearch.Analysis.FMZPrimeLandauBand

/-!
# Exponential moments for reflected prime-frequency blocks

The mass in the marked Bessel inequality is normalized by height. With a
positive-slope density input each strictly interior nonnegative tilt is of order log T.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate ActualMontgomeryExceptionalPairs FMZCriticalSobolev

theorem eventually_reflected_exp_mass {slope b : ℝ} (hb : 0 ≤ b) (hbs : b < slope)
    (hD : UniformSelbergDensity slope) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, Real.exp (b * mark T i)) ≤ C * T * Real.log T := by
  have hd : UniformLogLossDensity slope (1 + (0 : ℝ)) := by
    obtain ⟨D, H, hD0, hH, hd⟩ := hD
    rw [uniformLogLossDensity_iff_power]
    refine ⟨D, hD0, ?_⟩
    filter_upwards [eventually_ge_atTop H] with T hT σ hσ
    simpa [mul_assoc] using hd T hT σ hσ
  obtain ⟨K, hK, hm⟩ := exponential_moment_of_logLoss hd (b := b)
    hb hbs (le_refl 0)
  obtain ⟨A, hA, hc⟩ := exists_count_le_height_log
  refine ⟨(K + 1) * A, mul_pos (by linarith) hA, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (9 : ℝ)] with T hmass hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hcount : (Ncount 0 T : ℝ) ≤ (A * Real.log T) * T := by
    exact (hc T hT).trans_eq (by ring)
  rw [← Finset.mul_sum, Real.rpow_zero, mul_one] at hmass
  by_cases hN : Ncount 0 T = 0
  · have hc0 : Fintype.card (Copies T) = 0 := (card_copies T).trans hN
    haveI : IsEmpty (Copies T) := Fintype.card_eq_zero_iff.mp hc0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · have hn0 : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hm' := mul_le_mul_of_nonneg_left hmass hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at hm'
    calc
      _ ≤ (Ncount 0 T : ℝ) * K := hm'
      _ ≤ ((A * Real.log T) * T) * K := mul_le_mul_of_nonneg_right hcount hK
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hA.le hL) hT0.le]

/-- Finite-frequency reflected Bessel estimate for the actual zeros. Both
the Gram row and the marked mass use the height normalization. -/
theorem actual_reflected_block {ι : Type* } [Fintype ι] {T a q B M : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (u : ι → ℝ) (hu : ∀ i, |u i| ≤ q * a) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hrow : ∀ i, ∑ j, ‖rawMode T (u i - u j)‖ ≤ B)
    (hmass : (∑ c : Copies T, Real.exp (2 * a * copyDisplacement T c)) ≤ M * T) :
    (∑ i, ‖(landauSum T (u i) - ordinateSum T (u i)) / (T : ℂ)‖ ^ 2) ≤
      4 * q ^ 4 * B * M := by
  classical
  let F := fun (i : ι) (c : Copies T) => ZeroOrdinate.phase (u i) c.1.1.im
  let δ := fun c : Copies T => c.1.1.re - 1 / 2
  have hg (i j : ι) : ∑ c, F i c * star (F j c) = ordinateSum T (u i - u j) := by
    rw [ordinateSum, sum_eq_copies]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F]
    rw [← ZeroOrdinate.phase_neg]
    simp [ZeroOrdinate.phase, sub_eq_add_neg, add_mul, Complex.exp_add]
  have hnorm (v : ℝ) : ‖ordinateSum T v‖ = ‖rawMode T v‖ * T := by
    rw [rawMode, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT,
      div_mul_cancel₀ _ hT.ne']
  have hr (i : ι) : (∑ j, ‖∑ c, F i c * star (F j c)‖) ≤ B * T := by
    simp only [hg, hnorm, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) hT.le
  have hv (i : ι) : ∑ c, F i c * ((Real.cosh (u i * δ c) : ℂ) - 1) =
      landauSum T (u i) - ordinateSum T (u i) := by
    rw [landauSum_eq_cosh, ordinateSum, sum_eq_copies, sum_eq_copies, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F, δ]
    ring
  have h := reflected_fourier_bessel F u δ ha hq hq' hu
    (mul_nonneg hB hT.le) (mul_nonneg hM hT.le) hr hmass
  simp only [hv] at h
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, div_pow,
    ← Finset.sum_div]
  exact (div_le_iff₀ (pow_pos hT 2)).2 (h.trans_eq (by ring))

/-- Absolute rows of the actual sampled Gram. A translated cube contains only
linearly many arithmetic biases, and one count term lies on its diagonal. -/
theorem prime_fourier_gram_row {d h : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {T E : ℝ} (hE : 0 ≤ E)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ E * (1 + ‖k‖) ^ 2)
    {i : Mode d} (hi : i ∈ latticeCube d h) :
    (∑ j ∈ latticeCube d h, ‖rawMode T (primeHom p (i - j))‖) ≤
      ‖rawMode T 0‖ + d * (2 * (h : ℝ) + 1) * (1 / (Real.pi * Real.exp 1)) +
        ((latticeCube d h).card : ℝ) * (E * (1 + 2 * (h : ℝ)) ^ 2) := by
  classical
  let U := E * (1 + 2 * (h : ℝ)) ^ 2
  have hU : 0 ≤ U := mul_nonneg hE (sq_nonneg _)
  have he (j : Mode d) (hj : j ∈ latticeCube d h) :
      ‖rawMode T (primeHom p (i - j))‖ ≤ (if j = i then ‖rawMode T 0‖ else 0) +
      ‖mainMode (primeHom p (-i + j))‖ + U := by
    have hrev : ‖rawMode T (primeHom p (i - j))‖ = ‖rawMode T (primeHom p (-i + j))‖ := by
      rw [show i - j = -(-i + j) by abel, map_neg]
      simp only [rawMode, ordinateSum_neg, norm_div, norm_star]
    rw [hrev]
    by_cases hij : j = i
    · subst j
      simp only [neg_add_cancel, map_zero, if_true]
      linarith [norm_nonneg (mainMode 0)]
    · have hne : -i + j ≠ 0 := by
        intro h
        apply hij
        calc
          j = i + (-i + j) := by abel
          _ = i := by rw [h, add_zero]
      rw [if_neg hij, zero_add, rawMode_eq_of_ne (mt (primeHom_eq_zero_iff p hp hinj _).1 hne)]
      have hrad : ‖ - i + j‖ ≤ 2 * (h : ℝ) := by
        have hn := norm_add_le (-i) j
        rw [norm_neg] at hn
        linarith [norm_le_of_mem_latticeCube hi, norm_le_of_mem_latticeCube hj]
      have hu : ‖signedMode T (primeHom p (-i + j))‖ ≤ U := (herr _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hE)
      exact (norm_add_le _ _).trans (by linarith)
  refine (Finset.sum_le_sum he).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hi, if_true, Finset.sum_const,
    nsmul_eq_mul, U]
  have h := prime_bias_cube_mass p hp hinj (-i) h 1 (by decide)
  simp only [pow_one] at h
  linarith only [h]

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
