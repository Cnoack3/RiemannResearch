import RiemannResearch.Analysis.PrimePassageFejerMoment

/-!
# The normalized square of the Fejér kernel

For the period-one circle, the fourth power of the width-H Dirichlet sum
has Haar mass H(2H²+1)/3. Its normalized first geodesic moment is at most 1/H.
The proof uses the finite autocorrelation formula and the geometric-sum
identity. The circle density is the factor used by tensor Jackson smoothing.
-/

noncomputable section
open Finset MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.FractionalFejer

/-- Haar mass of the squared Fejér packet before normalization. -/
def jacksonMass (H : ℕ) : ℝ := ∫ t : Circle₁, ‖dirichlet H t‖ ^ 4 ∂haarAddCircle

/-- The normalized squared Fejér kernel on the circle of period one. -/
def jacksonDensity (H : ℕ) (t : Circle₁) : ℝ := ‖dirichlet H t‖ ^ 4 / jacksonMass H

private theorem range_correlation_one (H h : ℕ) :
    correlation (range H) (fun _ => 1) h = ((H - h : ℕ) : ℝ) := by
  classical
  have he : (range H).filter (fun n => n + h ∈ range H) = range (H - h) := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  simp only [correlation, ← sum_filter, he, sum_const, card_range, nsmul_eq_mul, mul_one]

private theorem range_squares (H : ℕ) :
    (∑ j ∈ range H, (j : ℝ) ^ 2) =
      ((H : ℝ) - 1) * H * (2 * (H : ℝ) - 1) / 6 := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- Exact fourth-power mass, including width one. -/
theorem jacksonMass_eq (H : ℕ) : jacksonMass H = (H : ℝ) * (2 * (H : ℝ) ^ 2 + 1) / 3 := by
  classical
  have henergy : jacksonMass H = energy H 0 (range H) (fun _ => 1) := by
    unfold jacksonMass energy
    apply integral_congr_ae
    filter_upwards with t
    simp only [kernel, sub_zero, one_mul, zero_mul, add_zero, polynomial, dirichlet,
      Complex.ofReal_one]
    ring
  have hreverse : (∑ h ∈ Ioc 0 H, ((H : ℝ) - h) * ((H - h : ℕ) : ℝ)) =
      ∑ j ∈ range H, (j : ℝ) ^ 2 := by
    apply sum_bij (fun h _ => H - h)
    · intro h hh
      obtain ⟨hp, hl⟩ := mem_Ioc.mp hh
      simp only [mem_range]
      omega
    · intro h hh k hk he
      have hh' := (mem_Ioc.mp hh).2
      have hk' := (mem_Ioc.mp hk).2
      omega
    · intro k hk
      have h := mem_range.mp hk
      exact ⟨H - k, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h hh
      rw [Nat.cast_sub (mem_Ioc.mp hh).2]
      ring
  rw [henergy, energy_eq]
  simp only [add_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, range_correlation_one]
  rw [hreverse, range_squares]
  ring

theorem jacksonMass_pos {H : ℕ} (hH : 0 < H) : 0 < jacksonMass H := by
  rw [jacksonMass_eq]
  positivity

theorem jacksonDensity_nonneg {H : ℕ} (hH : 0 < H) (t : Circle₁) :
    0 ≤ jacksonDensity H t :=
  div_nonneg (pow_nonneg (norm_nonneg (dirichlet H t)) 4) (jacksonMass_pos hH).le

theorem jacksonDensity_mass {H : ℕ} (hH : 0 < H) :
    ∫ t : Circle₁, jacksonDensity H t ∂haarAddCircle = 1 := by
  unfold jacksonDensity
  rw [integral_div]
  exact div_self (jacksonMass_pos hH).ne'

private theorem dirichlet_chord_le_two (H : ℕ) (t : Circle₁) :
    ‖dirichlet H t‖ * ‖fourier 1 t - 1‖ ≤ 2 := by
  rw [← norm_mul, dirichlet_mul_first_sub_one]
  calc
    _ ≤ ‖fourier (H : ℤ) t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [fourier_apply, Circle.norm_coe]

private theorem jackson_pointwise (H : ℕ) (t : Circle₁) :
    (4 * (H : ℝ)) * (‖dirichlet H t‖ ^ 4 * ‖t‖) ≤
      ‖dirichlet H t‖ ^ 4 + (H : ℝ) ^ 2 * ‖dirichlet H t‖ ^ 2 := by
  let d := ‖dirichlet H t‖
  have hd : 0 ≤ d := norm_nonneg _
  have hc : d * (4 * ‖t‖) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (four_mul_norm_le_chord t) hd).trans (dirichlet_chord_le_two H t)
  have hmul := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (H : ℝ) * d ^ 3 from mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd 3))
  have hsq := mul_nonneg (sq_nonneg d) (sq_nonneg (d - (H : ℝ)))
  change (4 * (H : ℝ)) * (d ^ 4 * ‖t‖) ≤ d ^ 4 + (H : ℝ) ^ 2 * d ^ 2
  nlinarith only [hmul, hsq]

/-- The period-one geodesic first moment loses no logarithm in the width. -/
theorem jacksonDensity_geodesicMoment_le {H : ℕ} (hH : 0 < H) :
    (∫ t : Circle₁, jacksonDensity H t * ‖t‖ ∂haarAddCircle) ≤ 1 / (H : ℝ) := by
  have hHp : 0 < (H : ℝ) := by exact_mod_cast hH
  have hMp := jacksonMass_pos hH
  have hc : Continuous (fun t : Circle₁ => ‖dirichlet H t‖) := by
    unfold dirichlet
    fun_prop
  have hi4 : Integrable (fun t : Circle₁ => ‖dirichlet H t‖ ^ 4) haarAddCircle :=
    (hc.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun t : Circle₁ => (H : ℝ) ^ 2 * ‖dirichlet H t‖ ^ 2) haarAddCircle :=
    (continuous_const.mul (hc.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hil : Integrable (fun t : Circle₁ => (4 * (H : ℝ)) * (‖dirichlet H t‖ ^ 4 * ‖t‖))
      haarAddCircle :=
    (continuous_const.mul ((hc.pow 4).mul continuous_norm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi := integral_mono hil (hi4.add hi2) (jackson_pointwise H)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hi4 hi2, integral_const_mul] at hi
  have hh : (∫ t : Circle₁, ‖dirichlet H t‖ ^ 2 ∂haarAddCircle) = H := by
    have hm := normalized_dirichlet_mass hH
    rw [integral_div, div_eq_iff hHp.ne'] at hm
    simpa only [one_mul] using hm
  rw [hh] at hi
  change (4 * (H : ℝ)) * (∫ t : Circle₁, ‖dirichlet H t‖ ^ 4 * ‖t‖ ∂haarAddCircle) ≤
    jacksonMass H + (H : ℝ) ^ 2 * H at hi
  have hmass := jacksonMass_eq H
  have hl : (H : ℝ) ^ 3 ≤ 3 * jacksonMass H := by nlinarith [pow_nonneg hHp.le 3]
  have hform (t : Circle₁) : jacksonDensity H t * ‖t‖ =
      (‖dirichlet H t‖ ^ 4 * ‖t‖) / jacksonMass H := by unfold jacksonDensity; ring
  simp_rw [hform]
  rw [integral_div]
  apply (div_le_div_iff₀ hMp hHp).2
  nlinarith only [hi, hl]

/-- Every term in the squared Fejér kernel has frequency in the doubled box. -/
def jacksonMode {H : ℕ} (i j k l : Fin H) : ℤ :=
  (l.val : ℤ) - (k.val : ℤ) + (j.val : ℤ) - (i.val : ℤ)

theorem jacksonMode_abs_le {H : ℕ} (i j k l : Fin H) :
    |jacksonMode i j k l| ≤ 2 * ((H - 1 : ℕ) : ℤ) := by
  rw [abs_le]
  unfold jacksonMode
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  omega

/-- Exact finite Fourier expansion of the density, valid pointwise at every phase. -/
theorem jacksonDensity_fourier_sum (H : ℕ) (t : Circle₁) :
    (jacksonDensity H t : ℂ) = (jacksonMass H : ℂ)⁻¹ *
      ∑ i : Fin H, ∑ j : Fin H, ∑ k : Fin H, ∑ l : Fin H,
        fourier (jacksonMode i j k l) t := by
  classical
  have hd : dirichlet H t = ∑ i : Fin H, fourier (i.val : ℤ) t :=
    (Fin.sum_univ_eq_sum_range (fun j => fourier (j : ℤ) t) H).symm
  have hpow : ((‖dirichlet H t‖ ^ 4 : ℝ) : ℂ) =
      (dirichlet H t * conj (dirichlet H t)) * (dirichlet H t * conj (dirichlet H t)) := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    ring
  have hsum : (dirichlet H t * conj (dirichlet H t)) * (dirichlet H t * conj (dirichlet H t)) =
      ∑ i : Fin H, ∑ j : Fin H, ∑ k : Fin H, ∑ l : Fin H, fourier (jacksonMode i j k l) t := by
    rw [hd]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [jacksonMode, sub_eq_add_neg, fourier_add, fourier_neg]
    ring
  rw [jacksonDensity, Complex.ofReal_div, hpow, hsum, div_eq_inv_mul]

/-- Degree n can use width floor(n/2)+1, giving at most 2/n geodesic error. -/
theorem jackson_degree_schedule {n : ℕ} (hn : 0 < n) :
    2 * (n / 2 + 1 - 1) ≤ n ∧
      (∫ t : Circle₁, jacksonDensity (n / 2 + 1) t * ‖t‖ ∂haarAddCircle) ≤ 2 / (n : ℝ) := by
  refine ⟨by omega, (jacksonDensity_geodesicMoment_le (Nat.succ_pos (n / 2))).trans ?_⟩
  apply (div_le_div_iff₀ (by positivity : 0 < ((n / 2 + 1 : ℕ) : ℝ))
    (by exact_mod_cast hn)).2
  norm_cast
  omega

/-- The normalized circle Fourier coefficient of the Jackson packet. -/
def jacksonCoefficient (H : ℕ) (k : ℤ) : ℂ :=
  ∫ t : Circle₁, fourier (-k) t * (jacksonDensity H t : ℂ) ∂haarAddCircle

theorem jacksonCoefficient_zero {H : ℕ} (hH : 0 < H) : jacksonCoefficient H 0 = 1 := by
  simp only [jacksonCoefficient, neg_zero, fourier_zero, one_mul, integral_complex_ofReal,
    jacksonDensity_mass hH, Complex.ofReal_one]

theorem jacksonCoefficient_norm_le_one {H : ℕ} (hH : 0 < H) (k : ℤ) :
    ‖jacksonCoefficient H k‖ ≤ 1 := by
  calc
    _ ≤ ∫ t : Circle₁, ‖fourier (-k) t * (jacksonDensity H t : ℂ)‖ ∂haarAddCircle :=
      norm_integral_le_integral_norm _
    _ = ∫ t : Circle₁, jacksonDensity H t ∂haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with t
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (jacksonDensity_nonneg hH t)]
    _ = 1 := jacksonDensity_mass hH

end RiemannResearch.Analysis.FractionalFejer
