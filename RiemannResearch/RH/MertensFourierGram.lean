import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Finite Gram bounds for Mertens energy

Source: user-provided argument, extending the last section of
`THEOREM_CATALOG_MERTENS_SPARSE_20261226.md`. The identities work for any finite
family. The application assumes convergence of the exact convolution tests'
pairings and Gram entries. It needs no upper bound on the energy.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RiemannResearch.RH.MertensWeightedEnergy

variable {H ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Finite synthesis of the test vectors with prescribed coefficients. -/
def gramSynthesis (h : ι → H) (c : ι → ℂ) := ∑ i, c i • h i

theorem gram_pairing (h : ι → H) (c : ι → ℂ) (f : H) :
    ⟪gramSynthesis h c, f⟫_ℂ = ∑ i, conj (c i) * ⟪h i, f⟫_ℂ := by
  simp only [gramSynthesis, sum_inner, inner_smul_left]

theorem gram_quadratic (h : ι → H) (c : ι → ℂ) :
    (‖gramSynthesis h c‖ ^ 2 : ℝ) =
      (∑ i, ∑ j, conj (c i) * (c j * ⟪h i, h j⟫_ℂ)).re := by
  trans (⟪gramSynthesis h c, gramSynthesis h c⟫_ℂ).re
  · rw [inner_self_eq_norm_sq_to_K]
    change _ = ((‖gramSynthesis h c‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [gram_pairing]
    simp only [gramSynthesis, inner_sum, inner_smul_right, Finset.mul_sum]

/-- Real variational expression for an arbitrary choice of coefficients. -/
def gramValue (c b : ι → ℂ) (G : ι → ι → ℂ) : ℝ :=
  2 * (∑ i, conj (c i) * b i).re -
    (∑ i, ∑ j, conj (c i) * (c j * G i j)).re

/-- Exact signed expansion, retaining the full squared residual. -/
theorem gram_residual (h : ι → H) (c : ι → ℂ) (f : H) :
    ‖f‖ ^ 2 = gramValue c (fun i => ⟪h i, f⟫_ℂ) (fun i j => ⟪h i, h j⟫_ℂ) +
      ‖gramSynthesis h c - f‖ ^ 2 := by
  unfold gramValue
  rw [← gram_pairing, ← gram_quadratic, norm_sub_sq (𝕜 := ℂ)]
  change _ = 2 * _ - _ + (_ - 2 * Complex.re _ + _)
  ring

theorem gram_projection (h : ι → H) (c : ι → ℂ) (f : H) :
    gramValue c (fun i => ⟪h i, f⟫_ℂ) (fun i j => ⟪h i, h j⟫_ℂ) ≤ ‖f‖ ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (gram_residual h c f).symm

/-- Any solution of the finite Gram system gives the projection identity,
including the precise residual. No inverse is needed. -/
theorem gram_normal_equations (h : ι → H) (c : ι → ℂ) (f : H)
    (he : ∀ i, ∑ j, c j * ⟪h i, h j⟫_ℂ = ⟪h i, f⟫_ℂ) :
    ‖f‖ ^ 2 = (∑ i, conj (c i) * ⟪h i, f⟫_ℂ).re +
      ‖gramSynthesis h c - f‖ ^ 2 := by
  rw [gram_residual h c f]
  unfold gramValue
  simp only [← Finset.mul_sum, he]
  ring

theorem gramValue_tendsto (c : ι → ℂ) {l : Filter α}
    {b : α → ι → ℂ} {G : α → ι → ι → ℂ} {B : ι → ℂ} {D : ι → ι → ℂ}
    (hb : ∀ i, Tendsto (fun y => b y i) l (𝓝 (B i)))
    (hg : ∀ i j, Tendsto (fun y => G y i j) l (𝓝 (D i j))) :
    Tendsto (fun y => gramValue c (b y) (G y)) l (𝓝 (gramValue c B D)) := by
  unfold gramValue
  apply Tendsto.sub
  · apply Tendsto.const_mul
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    exact tendsto_finsetSum _ fun i _ => (hb i).const_mul _
  · refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hg i j).const_mul _).const_mul _

variable [DecidableEq ι]

theorem gramValue_diagonal (c : ι → ℂ) (d : ℝ) :
    gramValue c (fun i => c i * d) (fun i j => if i = j then (d : ℂ) else 0) =
      d * ∑ i, ‖c i‖ ^ 2 := by
  have h : ∑ i, conj (c i) * (c i * d) = ((d * ∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_comm (conj (c i)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, mul_comm, Complex.ofReal_mul]
  unfold gramValue
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, h, Complex.ofReal_re]
  ring

/-- Sharp finite-set lower bound in eventual form, valid even when the liminf
is infinite. Here `a i` stands for `1/(ρᵢ ζ^(m)(ρᵢ))`, the scaled tests have
limiting diagonal `1/(2m-1)`, and the scaled signal has squared norm
`E(exp Y) / Y^(2m-1)`. -/
theorem fourier_gram_lower {l : Filter α} (m : ℕ) (a : ι → ℂ)
    (h : α → ι → H) (f : α → H)
    (hb : ∀ i, Tendsto (fun y => ⟪h y i, f y⟫_ℂ) l
      (𝓝 ((m : ℂ) * a i * (((2 * (m : ℝ) - 1)⁻¹ : ℝ) : ℂ))))
    (hg : ∀ i j, Tendsto (fun y => ⟪h y i, h y j⟫_ℂ) l
      (𝓝 (if i = j then (((2 * (m : ℝ) - 1)⁻¹ : ℝ) : ℂ) else 0)))
    {r : ℝ} (hr : r < (m : ℝ) ^ 2 / (2 * m - 1) * ∑ i, ‖a i‖ ^ 2) :
    ∀ᶠ y in l, r < ‖f y‖ ^ 2 := by
  let c : ι → ℂ := fun i => (m : ℂ) * a i
  have ht := gramValue_tendsto c (b := fun y i => ⟪h y i, f y⟫_ℂ)
    (G := fun y i j => ⟪h y i, h y j⟫_ℂ) hb hg
  have he : gramValue c (fun i => (m : ℂ) * a i * (((2 * (m : ℝ) - 1)⁻¹ : ℝ) : ℂ))
      (fun i j => if i = j then (((2 * (m : ℝ) - 1)⁻¹ : ℝ) : ℂ) else 0) =
      (m : ℝ) ^ 2 / (2 * m - 1) * ∑ i, ‖a i‖ ^ 2 := by
    refine (gramValue_diagonal c (2 * (m : ℝ) - 1)⁻¹).trans ?_
    simp only [c, norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
    rw [div_eq_mul_inv]
    ring
  rw [he] at ht
  filter_upwards [ht.eventually_const_lt hr] with y hy
  exact hy.trans_le (gram_projection _ _ _)

end RiemannResearch.RH.MertensWeightedEnergy

end

/-!
# Application of the finite Gram bound to reciprocal zeta derivatives

Source: user-provided all-order Mertens argument. Convergence of the polynomial
wave Gram entries, norm convergence to the waves, and the finite convolution
pairing with its limiting numerator are hypotheses of the application theorem.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace RiemannResearch.RH.MertensWeightedEnergy

variable {H ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {l : Filter α}

private theorem inner_vanishes {u v : α → H} {a b : ℝ}
    (hu : Tendsto (fun y => ‖u y‖) l (𝓝 a)) (hv : Tendsto (fun y => ‖v y‖) l (𝓝 b))
    (h : a * b = 0) : Tendsto (fun y => ⟪u y, v y⟫_ℂ) l (𝓝 0) := by
  have ht := hu.mul hv
  rw [h] at ht
  exact squeeze_zero_norm (fun y => norm_inner_le_norm _ _) ht

/-- A perturbation tending to zero in norm preserves all limiting Gram entries.
The diagonal convergence of the reference family supplies bounded norms. -/
theorem gram_perturb {h p : α → ι → H} {D : ι → ι → ℂ}
    (he : ∀ i, Tendsto (fun y => ‖h y i - p y i‖) l (𝓝 0))
    (hp : ∀ i j, Tendsto (fun y => ⟪p y i, p y j⟫_ℂ) l (𝓝 (D i j))) :
    ∀ i j, Tendsto (fun y => ⟪h y i, h y j⟫_ℂ) l (𝓝 (D i j)) := by
  have hsq (u : H) : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖(‖u‖ : ℂ) ^ 2‖ = _
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hn (i : ι) : Tendsto (fun y => ‖p y i‖) l (𝓝 (Real.sqrt ‖D i i‖)) := by
    simpa only [hsq, Real.sqrt_sq (norm_nonneg _)] using
      (hp i i).norm.sqrt
  intro i j
  have h₁ := inner_vanishes (he i) (hn j) (zero_mul _)
  have h₂ := inner_vanishes (hn i) (he j) (mul_zero _)
  have h₃ := inner_vanishes (he i) (he j) (zero_mul _)
  have ht := (((hp i j).add h₁).add h₂).add h₃
  rw [add_zero, add_zero, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun y => ?_)
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- The surviving moment coefficient for the order-m polynomial. -/
def fourierMomentCoeff (m : ℕ) (ρ D : ℂ) : ℂ :=
  (((2 * (m : ℝ) - 1 : ℝ) : ℂ) / (m : ℂ)) * (D / ρ) * iteratedDeriv m riemannZeta ρ

theorem fourier_ratio (m : ℕ) (ρ D : ℂ) (hD : D ≠ 0) :
    (D / ρ ^ 2) / fourierMomentCoeff m ρ D =
      (m : ℂ) * (ρ * iteratedDeriv m riemannZeta ρ)⁻¹ *
        (((2 * (m : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by
  unfold fourierMomentCoeff
  rw [Complex.ofReal_inv]
  by_cases hρ : ρ = 0
  · simp [hρ]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have he : (ρ⁻¹) ^ 2 * ρ = ρ⁻¹ := by field_simp
  calc
    _ = (D * D⁻¹) * (ρ⁻¹ ^ 2 * ρ) * (m : ℂ) *
        (iteratedDeriv m riemannZeta ρ)⁻¹ * ((2 * (m : ℝ) - 1 : ℝ) : ℂ)⁻¹ := by ring
    _ = _ := by rw [he, mul_inv_cancel₀ hD]; ring

/-- The exact-test projection bound after cancellation of the nonzero floor
multiplier `D i`. The energy can be any function represented by the scaled
squared norm. The conclusion is the extended liminf inequality in eventual form. -/
theorem zeta_fourier_gram_lower [Fintype ι] [DecidableEq ι]
    (m : ℕ) (ρ D : ι → ℂ) (Q : α → ι → ℂ)
    (h p : α → ι → H) (f : α → H) (E : α → ℝ)
    (hD : ∀ i, D i ≠ 0)
    (hq : ∀ i, Tendsto (fun y => Q y i) l (𝓝 (D i / (ρ i) ^ 2)))
    (hb : ∀ i, ∀ᶠ y in l,
      ⟪h y i, f y⟫_ℂ = Q y i / fourierMomentCoeff m (ρ i) (D i))
    (he : ∀ i, Tendsto (fun y => ‖h y i - p y i‖) l (𝓝 0))
    (hp : ∀ i j, Tendsto (fun y => ⟪p y i, p y j⟫_ℂ) l
      (𝓝 (if i = j then (((2 * (m : ℝ) - 1)⁻¹ : ℝ) : ℂ) else 0)))
    (hf : ∀ᶠ y in l, E y = ‖f y‖ ^ 2)
    {r : ℝ} (hr : r < (m : ℝ) ^ 2 / (2 * m - 1) *
      ∑ i, 1 / ‖ρ i * iteratedDeriv m riemannZeta (ρ i)‖ ^ 2) :
    ∀ᶠ y in l, r < E y := by
  let a := fun i => (ρ i * iteratedDeriv m riemannZeta (ρ i))⁻¹
  have ha (i : ι) : Tendsto (fun y => ⟪h y i, f y⟫_ℂ) l
      (𝓝 ((m : ℂ) * a i * (((2 * (m : ℝ) - 1)⁻¹ : ℝ) : ℂ))) := by
    have ht := (hq i).div_const (fourierMomentCoeff m (ρ i) (D i))
    rw [fourier_ratio m (ρ i) (D i) (hD i)] at ht
    exact ht.congr' ((hb i).mono fun _ e => e.symm)
  have hr' : r < (m : ℝ) ^ 2 / (2 * m - 1) * ∑ i, ‖a i‖ ^ 2 := by
    simpa only [a, norm_inv, inv_pow, one_div] using hr
  filter_upwards [fourier_gram_lower m a h f ha (gram_perturb he hp) hr', hf] with y hy ey
  exact hy.trans_eq ey.symm

end RiemannResearch.RH.MertensWeightedEnergy
end
