import RiemannResearch.Analysis.GaussianPolynomialFourier
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Finite GUE Hermite projection

Hardy and Maïda, *Determinantal Point Processes*, EMS Newsletter (June 2019),
p. 11 and footnote 10, give the finite GUE correlation kernel. We use the
probabilists' Hermite polynomials, first in the coordinate of Gaussian weight
exp(-x²/2). Dilation by s = √n gives the semicircle normalization used there.
Orthogonality follows by iterated integration by parts. -/

noncomputable section
open MeasureTheory Polynomial
open scoped ComplexInnerProductSpace
namespace RiemannResearch.Analysis.GUEHermite

private def poly (k : ℕ) : Polynomial ℝ := (hermite k).map (Int.castRingHom ℝ)
private def weight (x : ℝ) := Real.exp (-(1/2 : ℝ)*x^2)

private theorem poly_succ (k : ℕ) : poly (k+1) = X * poly k - (poly k).derivative := by
  simp [poly, hermite_succ, derivative_map]

open GaussianPolynomialFourier in
private theorem integrable_weight (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x * weight x) := by
  have h := (integrable_polynomialFunction (show (0:ℝ) < 1/2 by norm_num) p).re
  change Integrable (fun x => (polynomialFunction (1/2) p x).re) at h
  have he (x : ℝ) : gaussian (1/2) x = (weight x : ℂ) := by
    simp [gaussian, weight]
  simpa only [polynomialFunction, he, ← Complex.ofReal_mul, Complex.ofReal_re] using h

private def pairing (p q : Polynomial ℝ) :=
  ∫ x : ℝ, p.eval x * (q.eval x * weight x)

private theorem pairing_succ (p : Polynomial ℝ) (k : ℕ) :
    pairing p (poly (k+1)) = pairing p.derivative (poly k) := by
  have hw (x : ℝ) : HasDerivAt weight (-x * weight x) x := by
    convert! (((hasDerivAt_id x).pow 2).const_mul (-(1/2 : ℝ))).exp using 1 <;>
      dsimp [weight] <;> ring
  have hd (x : ℝ) : HasDerivAt (fun t => (poly k).eval t * weight t)
      (-((poly (k+1)).eval x * weight x)) x := by
    convert! ((poly k).hasDerivAt x).mul (hw x) using 1
    rw [poly_succ]
    simp only [eval_sub, eval_mul, eval_X]; ring
  have hi (a b : Polynomial ℝ) :
      Integrable (fun x => a.eval x * (b.eval x * weight x)) := by
    simpa only [eval_mul, mul_assoc] using integrable_weight (a*b)
  have hn : Integrable (fun x => p.eval x * -((poly (k+1)).eval x * weight x)) := by
    simpa only [mul_neg, Pi.neg_def] using (hi p (poly (k+1))).neg
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => p.hasDerivAt x) (fun x _ => hd x) hn (hi p.derivative (poly k)) (hi p (poly k))
  simp only [mul_neg, integral_neg, neg_inj] at h
  exact h

private theorem pairing_hermite (p : Polynomial ℝ) (k : ℕ) :
    pairing p (poly k) = ∫ x : ℝ, ((derivative^[k]) p).eval x * weight x := by
  induction k generalizing p with
  | zero => simp [pairing, poly]
  | succ k ih => rw [pairing_succ, ih, Function.iterate_succ_apply]

private theorem diagonal_derivative (k : ℕ) :
    (derivative^[k]) (poly k) = C (k.factorial : ℝ) := by
  ext j
  cases j with
  | zero => simp [coeff_iterate_derivative, poly, Nat.descFactorial_self]
  | succ j =>
    have h : (hermite k).coeff (j+1+k) = 0 := coeff_hermite_of_lt (by omega)
    simp [coeff_iterate_derivative, poly, h]

private def mass (k : ℕ) : ℝ := (k.factorial:ℝ) * Real.sqrt (Real.pi / (1/2))

private theorem mass_pos (k : ℕ) : 0 < mass k := by
  unfold mass
  positivity

private theorem pairing_exact (i j : ℕ) :
    pairing (poly i) (poly j) = if i = j then mass i else 0 := by
  have off (a b : ℕ) (hab : a < b) : pairing (poly a) (poly b) = 0 := by
    have hd : (poly a).natDegree < b := lt_of_le_of_lt
      ((natDegree_map_le.trans_eq (natDegree_hermite (n := a)))) hab
    rw [pairing_hermite, iterate_derivative_eq_zero hd]
    simp
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.ne, off i j h]
  · simp only [pairing_hermite, diagonal_derivative, eval_C, integral_const_mul]
    change (i.factorial : ℝ) * (∫ x : ℝ, Real.exp (-(1/2 : ℝ)*x^2)) = mass i
    rw [integral_gaussian]
    rfl
  · rw [if_neg h.ne']
    calc
      pairing (poly i) (poly j) = pairing (poly j) (poly i) := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = 0 := off j i h

/-- Normalized real Hermite function in the unscaled Gaussian coordinate. -/
def mode (k : ℕ) (x : ℝ) : ℝ :=
  (poly k).eval x * Real.exp (-(1/4 : ℝ)*x^2) / Real.sqrt (mass k)

private theorem mode_product (i j : ℕ) (x : ℝ) :
    mode i x * mode j x =
      ((Real.sqrt (mass i)*Real.sqrt (mass j))⁻¹) *
        ((poly i).eval x * ((poly j).eval x * weight x)) := by
  have he : Real.exp (-(1/4 : ℝ)*x^2) * Real.exp (-(1/4 : ℝ)*x^2) = weight x := by
    rw [← Real.exp_add]; unfold weight; congr 1; ring
  simp only [mode, div_eq_mul_inv, mul_inv_rev]
  rw [← he]
  ring

theorem integral_mode_mul (i j : ℕ) :
    (∫ x : ℝ, mode i x * mode j x) = if i = j then 1 else 0 := by
  simp_rw [mode_product]
  rw [integral_const_mul]
  change _ * pairing (poly i) (poly j) = _
  rw [pairing_exact]
  split_ifs with h
  · subst j
    rw [Real.mul_self_sqrt (mass_pos i).le, inv_mul_cancel₀ (mass_pos i).ne']
  · simp

/-- s=√n corresponds to the GUE convention with eigenvalues on [-2,2]. -/
def scaledMode (s : ℝ) (k : ℕ) (x : ℝ) : ℝ := Real.sqrt s * mode k (s*x)

theorem integral_scaledMode_mul {s : ℝ} (hs : 0 < s) (i j : ℕ) :
    (∫ x : ℝ, scaledMode s i x * scaledMode s j x) = if i = j then 1 else 0 := by
  have he (x : ℝ) : scaledMode s i x * scaledMode s j x =
      s * (mode i (s*x) * mode j (s*x)) := by
    unfold scaledMode
    linear_combination mode i (s*x) * mode j (s*x) * Real.mul_self_sqrt hs.le
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => mode i x * mode j x) s,
    abs_of_pos (inv_pos.mpr hs), integral_mode_mul]
  simp [smul_eq_mul, hs.ne']

/-- A continuous representative of the finite GUE kernel at scale s. -/
def kernel (s : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, scaledMode s k x * scaledMode s k y

private theorem integrable_modes {s : ℝ} (hs : 0 < s) (i j : ℕ) :
    Integrable (fun x => scaledMode s i x * scaledMode s j x) := by
  have hi : Integrable (fun x => mode i x * mode j x) := by
    simp_rw [mode_product]
    apply Integrable.const_mul
    simpa only [eval_mul, mul_assoc] using integrable_weight (poly i * poly j)
  have h := (hi.comp_mul_left' hs.ne').const_mul s
  convert! h using 1
  funext x
  unfold scaledMode
  linear_combination mode i (s*x) * mode j (s*x) * Real.mul_self_sqrt hs.le

/-- The finite kernel fixes the retained modes and annihilates all higher modes. -/
theorem kernel_on_mode {s : ℝ} (hs : 0 < s) (n j : ℕ) (x : ℝ) :
    (∫ y : ℝ, kernel s n x y * scaledMode s j y) =
      if j < n then scaledMode s j x else 0 := by
  simp only [kernel, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (integrable_modes hs k j).const_mul _)]
  simp_rw [integral_const_mul, integral_scaledMode_mul hs]
  classical
  simp [mul_ite, Finset.mem_range]

/-- Composing the finite integral kernel with itself reproduces it pointwise. -/
theorem kernel_reproduces {s : ℝ} (hs : 0 < s) (n : ℕ) (x z : ℝ) :
    (∫ y : ℝ, kernel s n x y * kernel s n y z) = kernel s n x z := by
  have hi (j : ℕ) : Integrable (fun y => kernel s n x y * scaledMode s j y) := by
    simp only [kernel, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun k _ => (integrable_modes hs k j).const_mul _
  have he (y : ℝ) : kernel s n x y * kernel s n y z =
      ∑ j ∈ Finset.range n, (kernel s n x y * scaledMode s j y) * scaledMode s j z := by
    conv_lhs => rhs; unfold kernel
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (hi j).mul_const _)]
  simp_rw [integral_mul_const, kernel_on_mode hs]
  unfold kernel
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj]

abbrev Space := Lp ℂ 2 (volume : Measure ℝ)

private theorem memLp_mode {s : ℝ} (hs : 0 < s) (k : ℕ) :
    MemLp (fun x => (scaledMode s k x : ℂ)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm ?_).2
  · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [pow_two] using
      integrable_modes hs k k
  · apply Continuous.aestronglyMeasurable
    unfold scaledMode mode
    fun_prop

/-- The unscaled real Hermite modes, regarded as complex features. -/
theorem memLp_unscaled_mode (k : ℕ) :
    MemLp (fun x => (mode k x : ℂ)) 2 volume := by
  simpa [scaledMode] using memLp_mode (s := 1) zero_lt_one k

theorem integrable_mode_mul (i j : ℕ) :
    Integrable (fun x => mode i x * mode j x) := by
  simpa [scaledMode] using integrable_modes (s := 1) zero_lt_one i j

theorem mode_one_eq (x : ℝ) : mode 1 x = x * mode 0 x := by
  simp [mode, poly, mass, hermite_succ] <;> ring

theorem mode_zero_mul_self (x : ℝ) :
    mode 0 x * mode 0 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2:ℝ)*x^2) := by
  rw [mode_product, Real.mul_self_sqrt (mass_pos 0).le]
  norm_num [mass, poly, weight, show Real.pi / (1/2:ℝ) = 2 * Real.pi by ring]

def modeLp {s : ℝ} (hs : 0 < s) (k : ℕ) : Space := (memLp_mode hs k).toLp _

private theorem modeLp_ae {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ⇑(modeLp hs k) =ᵐ[volume] fun x => (scaledMode s k x : ℂ) := MemLp.coeFn_toLp _

theorem modeLp_orthonormal {s : ℝ} (hs : 0 < s) : Orthonormal ℂ (modeLp hs) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  calc
    _ = ∫ x : ℝ, ((scaledMode s i x * scaledMode s j x : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [modeLp_ae hs i, modeLp_ae hs j] with x hi hj
      rw [hi, hj]
      simp [RCLike.inner_apply, mul_comm]
    _ = _ := by
      have hc : (∫ x : ℝ, ((scaledMode s i x * scaledMode s j x : ℝ) : ℂ)) =
          ((∫ x : ℝ, scaledMode s i x * scaledMode s j x : ℝ) : ℂ) := integral_ofReal
      rw [hc, integral_scaledMode_mul hs]
      split_ifs <;> simp

open Classical in
/-- The integral kernel acts on every complex L² input by the orthogonal
projection onto exactly the first n Hermite functions, at any positive scale. -/
theorem orthogonalProjection_eq_integral {s : ℝ} (hs : 0 < s) (n : ℕ) (f : Space) :
    let V := Submodule.span ℂ (↑((Finset.range n).image (modeLp hs)) : Set Space)
    ⇑(V.starProjection f) =ᵐ[volume] fun x =>
      ∫ y : ℝ, (kernel s n x y : ℂ) * f y := by
  let b := OrthonormalBasis.span (modeLp_orthonormal hs) (Finset.range n)
  dsimp only
  rw [b.starProjection_eq_sum_rankOne]
  simp only [sum_apply, InnerProductSpace.rankOne_apply, b, OrthonormalBasis.span_apply]
  rw [Finset.sum_coe_sort (Finset.range n) (fun i => ⟪modeLp hs i, f⟫ • modeLp hs i)]
  have hc (k : ℕ) : ⟪modeLp hs k, f⟫ = ∫ y : ℝ, (scaledMode s k y : ℂ) * f y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [modeLp_ae hs k] with y hy
    simp [hy, RCLike.inner_apply, mul_comm]
  have hi (k : ℕ) : Integrable (fun y : ℝ => (scaledMode s k y : ℂ) * f y) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (modeLp hs k) f).congr
    filter_upwards [modeLp_ae hs k] with y hy
    simp [hy, RCLike.inner_apply, mul_comm]
  have ha (k : ℕ) : ⇑(⟪modeLp hs k, f⟫ • modeLp hs k) =ᵐ[volume]
      fun x => ⟪modeLp hs k, f⟫ * (scaledMode s k x : ℂ) := by
    filter_upwards [Lp.coeFn_smul ⟪modeLp hs k, f⟫ (modeLp hs k), modeLp_ae hs k]
      with x h₁ h₂
    simp [h₁, h₂, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) (fun k => ⟪modeLp hs k, f⟫ • modeLp hs k),
    ae_all_iff.2 ha] with x hx h
  rw [hx]
  simp_rw [h, hc]
  simp only [kernel, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul _)]
  simp_rw [integral_const_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

end RiemannResearch.Analysis.GUEHermite
