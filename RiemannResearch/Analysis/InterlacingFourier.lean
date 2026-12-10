import RiemannResearch.Analysis.InterlacingAlternant

/-!
# Interlacing recursion for exponential determinants

The oscillatory factor for the first node depends on the difference of the
two row sums. This is the rank reduction in section 3 of
`PRIME_ORDINATE_GRAM_CURVATURE.md`.
-/
noncomputable section
open Matrix Finset Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

def fourierAlternant {n : ℕ} (c : ℝ) (x u : Fin n → ℝ) : ℂ :=
  (Matrix.of fun i j ↦ wave c (u j) (x i)).det

def alternantScale {n : ℕ} (c : ℝ) (u : Fin n → ℝ) : ℂ :=
  (∏ j : Fin n, (Complex.I*(c:ℂ))^j.val) * ((Matrix.vandermonde u).det:ℝ)

private theorem wave_add_node (c a b x : ℝ) :
    wave c (a+b) x = wave c a x * wave c b x := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem prod_wave {n : ℕ} (c a : ℝ) (x : Fin n → ℝ) :
    (∏ i, wave c a (x i)) = wave c a (∑ i, x i) := by
  unfold wave
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, mul_assoc]

theorem fourierAlternant_shift {n : ℕ} (c : ℝ) (x u : Fin n → ℝ) (a : ℝ) :
    fourierAlternant c x (fun j ↦ u j + a) =
      wave c a (∑ i, x i) * fourierAlternant c x u := by
  have hm : (Matrix.of fun i j ↦ wave c (u j + a) (x i)) =
      Matrix.diagonal (fun i ↦ wave c a (x i)) * (Matrix.of fun i j ↦ wave c (u j) (x i)) := by
    ext i j
    simp [Matrix.diagonal_mul, wave_add_node, mul_comm]
  rw [fourierAlternant, hm, Matrix.det_mul, Matrix.det_diagonal, prod_wave, fourierAlternant]

theorem fourierAlternant_swap {n : ℕ} (c : ℝ) (x u : Fin n → ℝ) :
    fourierAlternant c x u = fourierAlternant c u x := by
  have he : (Matrix.of fun i j ↦ wave c (u j) (x i)) =
      (Matrix.of fun i j ↦ wave c (x j) (u i)).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, wave]
    rw [mul_right_comm c (u j) (x i)]
  rw [fourierAlternant, he, Matrix.det_transpose, fourierAlternant]

def interlacingStepFactor {n : ℕ} (c : ℝ) (u : Fin (n+1) → ℝ) : ℂ :=
  ∏ j : Fin n, Complex.I * ((c*(u j.succ-u 0):ℝ):ℂ)

theorem interlacing_fourier_det {n : ℕ} (c : ℝ) (x u : Fin (n+1) → ℝ) (hx : Monotone x) :
    fourierAlternant c x u = interlacingStepFactor c u * ∫ y : Fin n → ℝ,
      wave c (u 0) ((∑ i, x i) - ∑ i, y i) * fourierAlternant c y (fun j ↦ u j.succ)
      ∂interlacingBox x := by
  classical
  let v := fun j : Fin (n+1) ↦ u j - u 0
  let d := fun j : Fin n ↦ Complex.I*((c*v j.succ:ℝ):ℂ)
  have h := interlacing_det_integral x hx (fun j ↦ wave c (v j))
    (fun j t ↦ d j * wave c (v j.succ) t) (by simp [v,wave])
    (fun j ↦ continuous_const.mul (wave_cont ..)) (fun j t ↦ wave_hasDerivAt ..)
  have hcol (y : Fin n → ℝ) :
      (Matrix.of fun i j ↦ d j * wave c (v j.succ) (y i)).det =
        interlacingStepFactor c u * fourierAlternant c y (fun j ↦ v j.succ) := by
    have hm : (Matrix.of fun i j ↦ d j * wave c (v j.succ) (y i)) =
        (Matrix.of fun i j ↦ wave c (v j.succ) (y i)) * diagonal d := by
      ext i j
      simp [Matrix.mul_diagonal, mul_comm]
    rw [hm, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    rfl
  have he : fourierAlternant c x u =
      wave c (u 0) (∑ i, x i) * fourierAlternant c x v := by
    simpa [v] using fourierAlternant_shift c x v (u 0)
  rw [he, fourierAlternant, h]
  simp_rw [hcol]
  rw [integral_const_mul, mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have hs := fourierAlternant_shift c y (fun j : Fin n ↦ u j.succ) (-u 0)
  change wave c (u 0) _ * fourierAlternant c y (fun j ↦ u j.succ - u 0) = _
  simp only [← sub_eq_add_neg] at hs
  rw [hs, ← mul_assoc]
  congr 1
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem vandermonde_tail {n : ℕ} (u : Fin (n+1) → ℝ) :
    (Matrix.vandermonde u).det =
      (∏ j : Fin n, (u j.succ-u 0)) * (Matrix.vandermonde fun j : Fin n ↦ u j.succ).det := by
  classical
  simp only [Matrix.det_vandermonde]
  have row {m : ℕ} (w : Fin m → ℝ) (i : Fin m) :
      (∏ j ∈ Finset.Ioi i, (w j-w i)) = ∏ j, if i<j then (w j-w i) else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  simp_rw [row]
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ (fun j : Fin (n+1) ↦ if 0 < j then _ else _),
    lt_irrefl, if_false, Fin.succ_pos, if_true, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  simp

theorem alternantScale_succ {n : ℕ} (c : ℝ) (u : Fin (n+1) → ℝ) :
    alternantScale c u = interlacingStepFactor c u * alternantScale c (fun j ↦ u j.succ) := by
  unfold alternantScale interlacingStepFactor
  rw [Fin.prod_univ_castSucc (fun j : Fin (n+1) ↦ (Complex.I*(c:ℂ))^j.val), vandermonde_tail]
  simp only [Fin.val_castSucc, Fin.val_last, Complex.ofReal_mul, Complex.ofReal_prod, ← mul_assoc]
  simp_rw [mul_assoc Complex.I, ← mul_assoc Complex.I (c:ℂ), Finset.prod_mul_distrib]
  simp [sub_eq_add_neg, mul_pow, mul_comm, mul_left_comm, mul_assoc]

theorem alternantScale_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) {u : Fin n → ℝ}
    (hu : Function.Injective u) : alternantScale c u ≠ 0 := by
  apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ pow_ne_zero _
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc))))
  exact Complex.ofReal_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hu)

end RiemannResearch.Analysis.PrimeGramCurvature
