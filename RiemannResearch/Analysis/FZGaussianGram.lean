import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# Gaussian Gram identity for a finite sum of real frequencies

Equal frequencies are allowed. The full complex cross terms survive
with a real Gaussian of their difference.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval


open scoped ComplexConjugate

def planeWave (w x : ℝ) := Complex.exp ((w:ℂ) * x * Complex.I)

theorem planeWave_mul (u v x : ℝ) :
    planeWave u x * planeWave v x = planeWave (u+v) x := by
  rw [planeWave, planeWave, planeWave, ← Complex.exp_add]
  push_cast
  ring_nf

theorem planeWave_conj (u x : ℝ) : conj (planeWave u x) = planeWave (-u) x := by
  simp [planeWave, ← Complex.exp_conj]

theorem gaussian_planeWave {a : ℝ} (ha : 0 < a) (w : ℝ) :
    Integrable (fun x : ℝ => (↑(Real.exp (-a*x^2)) : ℂ) * planeWave w x) ∧
    (∫ x : ℝ, (↑(Real.exp (-a*x^2)) : ℂ) * planeWave w x) =
      ↑(Real.sqrt (π / a) * Real.exp (-(w^2/(4*a)))) := by
  have he (x : ℝ) : (↑(Real.exp (-a*x^2)) : ℂ) * planeWave w x =
      Complex.exp (-(a:ℂ) * (x:ℂ)^2 + (w * Complex.I) * x + 0) := by
    rw [planeWave, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have hh : (-(a:ℂ)).re < 0 := by simp [ha]
  simp_rw [he]
  refine ⟨integrable_cexp_quadratic' hh _ _, ?_⟩
  rw [integral_cexp_quadratic hh, neg_neg, Complex.ofReal_mul, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
  push_cast
  congr 2
  rw [mul_pow, Complex.I_sq]
  ring

structure FrequencyList (ι : Type) where
  support : Finset ι
  weight : ι → ℂ
  freq : ι → ℝ

namespace FrequencyList
variable {ι κ : Type}

def eval (p : FrequencyList ι) (x : ℝ) :=
  ∑ i ∈ p.support, p.weight i * planeWave (p.freq i) x

def product (p : FrequencyList ι) (q : FrequencyList κ) : FrequencyList (ι × κ) where
  support := p.support ×ˢ q.support
  weight i := p.weight i.1 * q.weight i.2
  freq i := p.freq i.1 + q.freq i.2

theorem eval_product (p : FrequencyList ι) (q : FrequencyList κ) (x : ℝ) :
    (p.product q).eval x = p.eval x * q.eval x := by
  simp only [eval, product, Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← planeWave_mul]
  ring

def gram (p : FrequencyList ι) (a : ℝ) : ℝ :=
  (∑ i ∈ p.support, ∑ j ∈ p.support, (p.weight i * conj (p.weight j)) *
    ↑(Real.exp (-((p.freq i - p.freq j)^2 / (4*a))))).re


theorem gaussian_gram (p : FrequencyList ι) {a : ℝ} (ha : 0 < a) :
    (∫ x, Real.exp (-a*x^2) * ‖p.eval x‖^2) = Real.sqrt (π/a) * p.gram a := by
  let D := p.support
  let b := fun i j => p.weight i * conj (p.weight j)
  let w := fun i j => p.freq i - p.freq j
  let f := fun i j x => b i j * (↑(Real.exp (-a*x^2)) * planeWave (w i j) x)
  have hi (i j : ι) : Integrable (f i j) :=
    (gaussian_planeWave ha (w i j)).1.const_mul _
  have hs (i : ι) : Integrable (fun x => ∑ j ∈ D, f i j x) :=
    integrable_finsetSum _ fun j _ => hi i j
  have hh : Integrable (fun x => ∑ i ∈ D, ∑ j ∈ D, f i j x) :=
    integrable_finsetSum _ fun i _ => hs i
  have he (x : ℝ) : (↑(Real.exp (-a*x^2) * ‖p.eval x‖^2) : ℂ) =
      ∑ i ∈ D, ∑ j ∈ D, f i j x := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, eval, map_sum,
      Finset.sum_mul_sum]
    simp only [Finset.mul_sum, map_mul, planeWave_conj, f, b, w, sub_eq_add_neg, ← planeWave_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he' : (∫ x, Real.exp (-a*x^2) * ‖p.eval x‖^2) =
      (∫ x, ∑ i ∈ D, ∑ j ∈ D, f i j x).re := by
    refine Eq.trans ?_ (integral_re hh)
    apply integral_congr_ae
    filter_upwards with x
    rw [← he]
    exact (Complex.ofReal_re _).symm
  rw [he', integral_finsetSum _ (fun i _ => hs i), Complex.re_sum, gram, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul, (gaussian_planeWave ha (w i j)).2, Complex.ofReal_mul,
    mul_left_comm, Complex.re_ofReal_mul]

end FrequencyList
#print axioms FrequencyList.gaussian_gram


end RiemannResearch.Analysis.FZInterval
