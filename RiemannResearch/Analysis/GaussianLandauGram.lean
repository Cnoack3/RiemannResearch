import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Gaussian energy of a finite complex exponential sum

With the frequency standardized to a real Gaussian of variance two, the
complex moment-generating function gives every signed Gram entry exactly.
At the least-gap bandwidth the diagonal gain from horizontal displacement
absorbs the possible losses from all different heights. Labels at the same
height, including repetitions, are retained throughout.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.GaussianLandauGram

variable {ι : Type*} [Fintype ι]

/-- The complete signed real part of the complex Gaussian Gram entry.
The two real marks add, while the frequency heights subtract. -/
def entry (x y q : ℝ) : ℝ :=
  Real.exp (-(q^2)) * (Real.exp ((x+y)^2) * Real.cos (2*(x+y)*q))

/-- Increase of a single diagonal entry above the projected diagonal. -/
def diagonalGain (x : ℝ) : ℝ := Real.exp (4*x^2) - 1

theorem diagonalGain_nonneg (x : ℝ) : 0 ≤ diagonalGain x := by
  unfold diagonalGain
  have h := Real.add_one_le_exp (4*x^2)
  nlinarith [sq_nonneg x]

private theorem integral_complex_tilt (z : ℂ) :
    (∫ t : ℝ, Complex.exp (z * (t : ℂ)) ∂gaussianReal 0 2) = Complex.exp (z^2) := by
  change complexMGF id (gaussianReal 0 2) z = _
  rw [complexMGF_id_gaussianReal]
  congr 1
  norm_num

private theorem integral_pair_eq_entry (z w : ℂ) :
    (Complex.exp ((z + conj w)^2)).re = entry z.re w.re (z.im - w.im) := by
  rw [Complex.exp_re]
  have hre : ((z + conj w)^2).re = (z.re+w.re)^2 - (z.im-w.im)^2 := by
    simp [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im]
    ring
  have him : ((z + conj w)^2).im = 2*(z.re+w.re)*(z.im-w.im) := by
    simp [pow_two, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  rw [hre, him, sub_eq_add_neg, Real.exp_add, entry]
  ring

/-- Exact Gaussian moment including all phases and multiplicities. -/
theorem integral_landau_gram (z : ι → ℂ) :
    (∫ t : ℝ, ‖∑ i, Complex.exp (z i * (t : ℂ))‖^2 ∂gaussianReal 0 2) =
      ∑ i, ∑ j, entry (z i).re (z j).re ((z i).im - (z j).im) := by
  classical
  have hi (b : ℂ) : Integrable (fun t : ℝ => Complex.exp (b * (t : ℂ))) (gaussianReal 0 2) :=
    by
      by_contra hn
      have h := integral_complex_tilt b
      rw [integral_undef hn] at h
      exact (Complex.exp_ne_zero _) h.symm
  have hp (t : ℝ) :
      ((‖∑ i, Complex.exp (z i * (t : ℂ))‖^2 : ℝ) : ℂ) =
        ∑ i, ∑ j, Complex.exp ((z i + conj (z j)) * (t : ℂ)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← Complex.exp_add, add_mul]
  have hc :
      ((∫ t : ℝ, ‖∑ i, Complex.exp (z i * (t : ℂ))‖^2 ∂gaussianReal 0 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, Complex.exp ((z i + conj (z j))^2) := by
    rw [← integral_complex_ofReal]
    simp_rw [hp]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi _))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi _)]
    simp_rw [integral_complex_tilt]
  have hr := congrArg Complex.re hc
  simpa only [Complex.ofReal_re, Complex.re_sum, integral_pair_eq_entry] using hr

private theorem mark_bound (x y : ℝ) :
    Real.exp ((x+y)^2) - 1 ≤ (diagonalGain x + diagonalGain y)/2 := by
  have e := Real.exp_le_exp.mpr (show (x+y)^2 ≤ 2*x^2 + 2*y^2 by nlinarith [sq_nonneg (x-y)])
  rw [Real.exp_add] at e
  have hsq (a : ℝ) : Real.exp (4*a^2) = Real.exp (2*a^2)^2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  unfold diagonalGain
  rw [hsq x, hsq y]
  nlinarith only [e, sq_nonneg (Real.exp (2*x^2) - Real.exp (2*y^2))]

/-- The possible loss of the real part against a pair of projected labels
is controlled by the excess of their own diagonal entries. -/
theorem projection_loss (x y q : ℝ) :
    Real.exp (-(q^2)) - entry x y q ≤
      (Real.exp (-(q^2)) * (1+2*q^2)) * ((diagonalGain x + diagonalGain y)/2) := by
  let p := x+y
  have he : p^2 ≤ Real.exp (p^2) - 1 := by linarith only [Real.add_one_le_exp (p^2)]
  have hd : 0 ≤ Real.exp (p^2) - 1 := le_trans (sq_nonneg p) he
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2*p*q)
  have hprod := mul_nonneg hd (show 0 ≤ Real.cos (2*p*q)+1 by linarith [Real.neg_one_le_cos (2*p*q)])
  have hmark := mul_le_mul_of_nonneg_right he (sq_nonneg q)
  have h : 1 - Real.exp (p^2)*Real.cos (2*p*q) ≤
      (1+2*q^2)*(Real.exp (p^2)-1) := by nlinarith only [hcos, hprod, hmark]
  have h' := h.trans (mul_le_mul_of_nonneg_left (mark_bound x y)
    (show 0 ≤ 1+2*q^2 by positivity))
  have hh := mul_le_mul_of_nonneg_left h' (Real.exp_pos (-(q^2))).le
  dsimp only [p] at hh
  unfold entry
  linarith only [hh]

private theorem gaussian_loss_coefficient {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s)
    (hgap : Real.exp (-s) ≤ (8*N^2)⁻¹) :
    Real.exp (-s) * (1+2*s) ≤ 3/(4*N) := by
  have hbase : 2 ≤ Real.exp (3/4) := by
    linarith only [Real.quadratic_le_exp_of_nonneg (x := 3/4) (by norm_num)]
  have hnon : 0 ≤ s/2-3/4+1 := by linarith
  have hline := mul_le_mul hbase (Real.add_one_le_exp (s/2-3/4)) hnon (Real.exp_pos _).le
  rw [← Real.exp_add, show 3/4+(s/2-3/4) = s/2 by ring] at hline
  have haux : Real.exp (-s) * (1+2*s) ≤ 2 * Real.exp (-s/2) := by
    have h := mul_le_mul_of_nonneg_left (show 1+2*s ≤ 2*Real.exp (s/2) by linarith only [hline])
      (Real.exp_pos (-s)).le
    calc
      _ ≤ Real.exp (-s) * (2 * Real.exp (s/2)) := h
      _ = 2 * Real.exp (-s/2) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2 <;> ring
  have heq : Real.exp (-s/2)^2 = Real.exp (-s) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsmall : Real.exp (-s) * (8*N^2) ≤ 1 := by
    apply (le_div_iff₀ (by positivity : 0 < 8*N^2)).mp
    simpa only [one_div] using hgap
  rw [← heq] at hsmall
  apply haux.trans
  apply (le_div_iff₀ (by positivity : 0 < 4*N)).mpr
  nlinarith only [hsmall, sq_nonneg (Real.exp (-s/2)*N - 3/8),
    mul_nonneg (Real.exp_pos (-s/2)).le hN.le]

/-- At the calibrated gap scale the raw Landau power exceeds the complete
projected Gaussian energy plus one quarter of the total horizontal diagonal gain. -/
theorem projected_energy_add_gain_le_raw (z : ι → ℂ)
    (hN : 0 < Fintype.card ι)
    (hgap : ∀ i j, (z i).im ≠ (z j).im →
      Real.exp (-((z i).im - (z j).im)^2) ≤ (8*(Fintype.card ι : ℝ)^2)⁻¹) :
    (∑ i, ∑ j, Real.exp (-((z i).im - (z j).im)^2)) +
        (∑ i, diagonalGain (z i).re)/4 ≤
      ∫ t : ℝ, ‖∑ i, Complex.exp (z i * (t : ℂ))‖^2 ∂gaussianReal 0 2 := by
  classical
  rw [integral_landau_gram]
  let N : ℝ := Fintype.card ι
  let D (i : ι) := diagonalGain (z i).re
  let c : ℝ := 3/(8*N)
  have hn : 0 < N := by
    dsimp only [N]
    exact_mod_cast hN
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h (i j : ι) :
      Real.exp (-((z i).im - (z j).im)^2) + (if i=j then D i else 0)
        - c*(D i + D j) ≤ entry (z i).re (z j).re ((z i).im - (z j).im) := by
    have hd : 0 ≤ c*(D i + D j) := mul_nonneg hc (add_nonneg (diagonalGain_nonneg _) (diagonalGain_nonneg _))
    by_cases hsame : i=j
    · subst j
      simp only [if_pos rfl, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, Real.exp_zero, entry, mul_zero, Real.cos_zero, mul_one, one_mul, if_true] at *
      dsimp only [D, diagonalGain]
      rw [show ((z i).re+(z i).re)^2 = 4*(z i).re^2 by ring]
      dsimp only [D, diagonalGain] at hd
      linarith
    rw [if_neg hsame, add_zero]
    by_cases hy : (z i).im = (z j).im
    · rw [hy, sub_self]
      simp only [entry, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        Real.exp_zero, mul_zero, Real.cos_zero, mul_one, one_mul]
      linarith [Real.add_one_le_exp (((z i).re+(z j).re)^2), sq_nonneg ((z i).re+(z j).re)]
    · have hq := gaussian_loss_coefficient hn (sq_nonneg ((z i).im-(z j).im)) (hgap i j hy)
      have havg : 0 ≤ (D i + D j) / 2 :=
        div_nonneg (add_nonneg (diagonalGain_nonneg _) (diagonalGain_nonneg _)) (by norm_num)
      have hm := mul_le_mul_of_nonneg_right hq havg
      have hL := projection_loss (z i).re (z j).re ((z i).im-(z j).im)
      change _ ≤ _ * ((D i+D j)/2) at hL
      have hval : 3/(4*N)*((D i+D j)/2) = c*(D i+D j) := by dsimp [c]; ring
      rw [hval] at hm
      linarith only [hL.trans hm]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => h i j
  have hrow : (∑ i, ∑ j, c*(D i+D j)) = 2*c*N*(∑ i, D i) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [N]
    ring
  have hbudget : 2*c*N = 3/4 := by dsimp only [c]; field_simp [hn.ne']; ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at hs
  change _ + (∑ i, D i)/4 ≤ _
  -- Sum the two copies of each diagonal budget before taking the inequality.
  rw [hrow, hbudget] at hs
  linarith only [hs]

end RiemannResearch.Analysis.GaussianLandauGram
