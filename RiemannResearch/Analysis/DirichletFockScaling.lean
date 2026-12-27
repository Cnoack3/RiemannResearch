import RiemannResearch.Analysis.DirichletFockKernel
import RiemannResearch.Analysis.ZetaFockScaling
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Normalized Dirichlet Fock blocks at fixed levels

Source: user-provided Cauchy scaling question. The two original levels
and the level of the quotient are separate parameters. We use norms
of the diagonal L-values, which are real nonnegative by the Gram identity.
-/
noncomputable section
open Filter Topology DirichletCharacter
namespace RiemannResearch.Analysis.DirichletFockScaling
open ZetaFockScaling DirichletFockKernel

variable {m n q : ℕ}

def density (m : ℕ) : ℂ := ∏ p ∈ m.primeFactors, (1 - (p : ℂ)⁻¹)

lemma density_ne (m : ℕ) : density m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  simpa [sub_ne_zero] using (Nat.prime_of_mem_primeFactors hp).ne_one

def diag (m : ℕ) [NeZero m] (t : ℝ) : ℂ :=
  LFunctionTrivChar m (1 + (t : ℂ))

def normalized (m n : ℕ) [NeZero m] [NeZero n] [NeZero q]
    (θ : DirichletCharacter ℂ q) (t u : ℝ) : ℂ :=
  LFunction θ (1 + (t : ℂ) * z u) /
    (Real.sqrt (‖diag m t‖ * ‖diag n t‖) : ℂ)

def weight (m n : ℕ) : ℂ :=
  (Real.sqrt (‖density m‖ * ‖density n‖) : ℂ)

lemma weight_ne (m n : ℕ) : weight m n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
    (mul_pos (norm_pos_iff.mpr (density_ne _)) (norm_pos_iff.mpr (density_ne _))))

theorem normalized_inner [NeZero m] [NeZero n] [NeZero (Nat.lcm m n)]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    {t : ℝ} (ht : 0 < t) (a u v : ℝ) :
    inner ℂ (coherent χ (site t a u) (site_re ht a u))
      (coherent ψ (site t a v) (site_re ht a v)) /
      (Real.sqrt (‖diag m t‖ * ‖diag n t‖) : ℂ) =
        normalized m n (cross χ ψ) t (v - u) := by
  rw [coherent_L, normalized]
  congr 2
  simp [site, z]
  ring

variable {α : Type*} {l : Filter α} {t u : α → ℝ} {v : ℝ}

theorem principal_scaled (q : ℕ) [NeZero q] (ht : Tendsto t l (𝓝 0))
    (hp : ∀ᶠ a in l, 0 < t a) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun a => (t a : ℂ) * LFunctionTrivChar q (1 + (t a : ℂ) * z (u a)))
      l (𝓝 (density q / z v)) := by
  have hz : Tendsto (fun a => z (u a)) l (𝓝 (z v)) :=
    tendsto_const_nhds.add (hu.ofReal.mul tendsto_const_nhds)
  have h : Tendsto (fun a => 1 + (t a : ℂ) * z (u a)) l (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (ht.ofReal.mul hz)
    · filter_upwards [hp] with a ha
      change 1 + (t a : ℂ) * z (u a) ≠ 1
      simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (z_ne (u a))
  have hres := ((LFunctionTrivChar_residue_one (N := q)).comp h).div hz (z_ne v)
  apply hres.congr'
  filter_upwards with a
  change ((1 + (t a : ℂ) * z (u a) - 1) *
    LFunctionTrivChar q (1 + (t a : ℂ) * z (u a))) / z (u a) = _
  rw [add_sub_cancel_left, mul_right_comm, mul_div_cancel_right₀ _ (z_ne _)]

theorem diag_scaled (m : ℕ) [NeZero m] (ht : Tendsto t l (𝓝 0))
    (hp : ∀ᶠ a in l, 0 < t a) :
    Tendsto (fun a => (t a : ℂ) * diag m (t a)) l (𝓝 (density m)) := by
  simpa [z, diag] using principal_scaled m ht hp (tendsto_const_nhds (x := (0 : ℝ)))

theorem normalizer_scaled (m n : ℕ) [NeZero m] [NeZero n] (ht : Tendsto t l (𝓝 0))
    (hp : ∀ᶠ a in l, 0 < t a) :
    Tendsto (fun a => (t a : ℂ) *
      (Real.sqrt (‖diag m (t a)‖ * ‖diag n (t a)‖) : ℂ)) l (𝓝 (weight m n)) := by
  have h := ((diag_scaled m ht hp).norm.mul (diag_scaled n ht hp).norm).sqrt.ofReal
  apply h.congr'
  filter_upwards [hp] with a ha
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le,
    Complex.ofReal_mul]

theorem limit_of_scaled (m n : ℕ) [NeZero m] [NeZero n] [NeZero q]
    (θ : DirichletCharacter ℂ q) (ht : Tendsto t l (𝓝 0))
    (hp : ∀ᶠ a in l, 0 < t a) {b : ℂ}
    (hb : Tendsto (fun a => (t a : ℂ) * LFunction θ (1 + (t a : ℂ) * z (u a))) l (𝓝 b)) :
    Tendsto (fun a => normalized m n θ (t a) (u a)) l (𝓝 (b / weight m n)) := by
  apply (hb.div (normalizer_scaled m n ht hp) (weight_ne m n)).congr'
  filter_upwards [hp] with a ha
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha.ne')

open scoped Classical in
theorem block_limit (m n : ℕ) [NeZero m] [NeZero n] [NeZero q]
    (θ : DirichletCharacter ℂ q) (ht : Tendsto t l (𝓝 0))
    (hp : ∀ᶠ a in l, 0 < t a) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun a => normalized m n θ (t a) (u a)) l
      (𝓝 (if θ = 1 then density q / z v / weight m n else 0)) := by
  split
  · next h =>
    subst θ
    exact limit_of_scaled m n 1 ht hp (principal_scaled q ht hp hu)
  · next h =>
    have hz : Tendsto (fun a => z (u a)) l (𝓝 (z v)) :=
      tendsto_const_nhds.add (hu.ofReal.mul tendsto_const_nhds)
    have h1 : Tendsto (fun a => 1 + (t a : ℂ) * z (u a)) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (ht.ofReal.mul hz)
    have hL := (differentiableAt_LFunction θ 1 (.inr h)).continuousAt.tendsto.comp h1
    have h0 := ht.ofReal.mul hL
    simp only [Complex.ofReal_zero, zero_mul, Function.comp_def] at h0
    simpa using limit_of_scaled m n θ ht hp h0

theorem diag_inner [NeZero m] (χ : DirichletCharacter ℂ m)
    {t : ℝ} (ht : 0 < t) (a u : ℝ) :
    diag m t = inner ℂ (coherent χ (site t a u) (site_re ht a u))
      (coherent χ (site t a u) (site_re ht a u)) := by
  rw [same_level, inv_mul_cancel, diag, LFunctionTrivChar]
  congr 1
  simp [site]
  ring

theorem diag_norm [NeZero m] (χ : DirichletCharacter ℂ m)
    {t : ℝ} (ht : 0 < t) (a u : ℝ) :
    ‖diag m t‖ = ‖coherent χ (site t a u) (site_re ht a u)‖ ^ 2 := by
  rw [diag_inner χ ht a u, ← inner_self_re_eq_norm, ← norm_sq_eq_re_inner]

variable {k : ℕ}

def gram {ι : Type*} (q : ι → ℕ) [∀ i, NeZero (q i)]
    [∀ i j, NeZero (Nat.lcm (q i) (q j))]
    (χ : ∀ i, DirichletCharacter ℂ (q i)) (t : ℝ) (x : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => normalized (q i) (q j) (cross (χ i) (χ j)) t (x j - x i)

open scoped Classical in
def model {ι : Type*} (q : ι → ℕ) (χ : ∀ i, DirichletCharacter ℂ (q i))
    (y : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    if cross (χ i) (χ j) = 1 then
      density (Nat.lcm (q i) (q j)) / z (y j - y i) / weight (q i) (q j)
    else 0

theorem det_limit (q : Fin k → ℕ) [∀ i, NeZero (q i)]
    [∀ i j, NeZero (Nat.lcm (q i) (q j))]
    (χ : ∀ i, DirichletCharacter ℂ (q i))
    {x : α → Fin k → ℝ} {y : Fin k → ℝ}
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ a in l, 0 < t a)
    (hx : ∀ i, Tendsto (fun a => x a i) l (𝓝 (y i))) :
    Tendsto (fun a => (gram q χ (t a) (x a)).det) l (𝓝 (model q χ y).det) := by
  have h : Tendsto (fun a => gram q χ (t a) (x a)) l (𝓝 (model q χ y)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact block_limit (q i) (q j) (cross (χ i) (χ j)) ht hp ((hx j).sub (hx i))
  exact (continuous_id.matrix_det.tendsto _).comp h

end RiemannResearch.Analysis.DirichletFockScaling
