import RiemannResearch.Analysis.JacobiFixedCapture
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.ExponentialBounds
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Uniform prime discrepancy on reduced classes for Jacobi major arcs

Source: JacobiFixedCapture.md and the generalization of ShortDivisorGRH.remove_powers
to all reduced classes. The Abel formula keeps both endpoints and all floor errors.
-/
noncomputable section
open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.JacobiGap
open RiemannResearch.NumberTheory.GRHProgressions

def thetaTerm (q a n : ℕ) : ℝ :=
  if n % q = a % q then (if n.Prime then Real.log n else 0) else 0

def thetaBudget (C : ℝ) (q X : ℕ) :=
  C * Real.sqrt (3 * (X : ℝ)) * (1 + Real.log (2 * (q : ℝ) * (3*X)) ^ 2) + 1

private theorem remove_higher (q a N : ℕ) :
    |(∑ n ∈ (range (N+1)).filter (fun n => n % q = a % q), Λ n) -
      ∑ n ∈ range (N+1), thetaTerm q a n| ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  have hr : range (N+1) = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_insert,mem_range,mem_Ioc]
    omega
  rw [sum_filter, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter, hr,
    sum_insert (by simp),sum_insert (by simp)]
  simp only [thetaTerm, show Λ 0 = 0 by simp, ite_self, Nat.not_prime_zero,
    if_false, zero_add, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  by_cases hp : n.Prime
  · simp [hp,vonMangoldt_apply_prime hp]
  · by_cases h : n % q = a % q <;>
      simp [hp,h,abs_of_nonneg vonMangoldt_nonneg,vonMangoldt_nonneg]

theorem theta_real_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → a.Coprime q → 2 ≤ X →
      ∀ x ∈ Set.Icc (X : ℝ) (3*X),
        |(∑ n ∈ Icc 0 ⌊x⌋₊, thetaTerm q a n) - x / q.totient| ≤ thetaBudget C q X := by
  obtain ⟨c,hc,ap⟩ := progression_error grh
  obtain ⟨b,hb⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨c + |b|, by positivity, ?_⟩
  intro q a X hq ha hx x hxx
  let N := ⌊x⌋₊
  have hN : 2 ≤ N := hx.trans (Nat.le_floor hxx.1)
  have hx0 : 0 ≤ x := (Nat.cast_nonneg X).trans hxx.1
  have hnx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hnu : (N : ℝ) ≤ 3 * X := hnx.trans hxx.2
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hn0 : 0 < N := by omega
  have he := ap q a N hq ha hN
  have hrem := (remove_higher q a N).trans ((hb N).trans
    (mul_le_mul_of_nonneg_right (le_abs_self b) (Real.sqrt_nonneg _)))
  have hs : |(∑ n ∈ range (N+1), thetaTerm q a n) - (N:ℝ)/q.totient| ≤
      (c + |b|) * Real.sqrt N * (1 + Real.log (2 * (q:ℝ) * N)^2) := by
    refine (abs_sub_le _ (∑ n ∈ (range (N+1)).filter (fun n => n % q = a % q), Λ n) _).trans ?_
    rw [abs_sub_comm (∑ n ∈ range (N+1), thetaTerm q a n)]
    refine (add_le_add hrem he).trans ?_
    nlinarith only [show 0 ≤ c * Real.sqrt N by positivity,
      show 0 ≤ |b| * Real.sqrt N * Real.log (2 * (q : ℝ) * N) ^ 2 by positivity]
  have hphi : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht : |(N:ℝ)/q.totient - x/q.totient| ≤ 1 := by
    rw [abs_sub_comm, ← sub_div, abs_of_nonneg (by
      exact div_nonneg (sub_nonneg.mpr hnx) (Nat.cast_nonneg _))]
    apply (div_le_iff₀ (by linarith : 0 < (q.totient : ℝ))).mpr
    have hxl : x < (N:ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hr : Icc 0 ⌊x⌋₊ = range (N+1) := by
    ext n
    simp [N]
  rw [hr]
  have hlo : 0 ≤ Real.log (2*(q:ℝ)*N) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ 2*q*N from Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hlog : Real.log (2*(q:ℝ)*N) ≤ Real.log (2*(q:ℝ)*(3*X)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hnu (by positivity))
  refine (abs_sub_le _ ((N:ℝ)/q.totient) _).trans ((add_le_add hs ht).trans ?_)
  unfold thetaBudget
  gcongr

/-- Exact discrepancy against the continuous density, including both boundary terms. -/
theorem abel_density {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (c : ℕ → ℂ) (z : ℂ) {f : ℝ → ℂ}
    (hd : ∀ x ∈ Set.Icc u v, DifferentiableAt ℝ f x)
    (hi : IntegrableOn (deriv f) (Set.Icc u v)) :
    (∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, f n * c n) - (∫ x in Set.Ioc u v, f x * z) =
      f v * ((∑ n ∈ Icc 0 ⌊v⌋₊, c n) - v*z) -
      f u * ((∑ n ∈ Icc 0 ⌊u⌋₊, c n) - u*z) -
      ∫ x in Set.Ioc u v, deriv f x * ((∑ n ∈ Icc 0 ⌊x⌋₊, c n) - x * z) := by
  have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y:ℂ)*z) z x := fun x => by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const z :
      HasDerivAt (fun y => Complex.ofRealCLM y * z) _ x)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := u) (b := v) (u := f) (u' := deriv f) (v := fun x => (x:ℂ)*z)
    (v' := fun _ => z) (fun x hx => (hd x (by rwa [Set.uIcc_of_le huv] at hx)).hasDerivAt)
    (fun x _ => hv x) (by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      exact hi.mono_set Set.Ioc_subset_Icc_self) intervalIntegrable_const
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv] at hparts
  have h₁ : IntegrableOn (fun x => deriv f x * ∑ n ∈ Icc 0 ⌊x⌋₊, c n) (Set.Ioc u v) :=
    (integrableOn_mul_sum_Icc c hu hi).mono_set Set.Ioc_subset_Icc_self
  have h₂ : IntegrableOn (fun x => deriv f x * ((x:ℂ)*z)) (Set.Ioc u v) :=
    (hi.mul_continuousOn (by fun_prop) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [sum_mul_eq_sub_sub_integral_mul c hu huv hd hi, hparts]
  simp_rw [mul_sub]
  rw [integral_sub h₁ h₂]
  ring

theorem abel_density_bound {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (c : ℕ → ℂ) (z : ℂ) {f : ℝ → ℂ} {A B D : ℝ}
    (hd : ∀ x ∈ Set.Icc u v, DifferentiableAt ℝ f x)
    (hi : IntegrableOn (deriv f) (Set.Icc u v))
    (hf : ∀ x ∈ Set.Icc u v, ‖f x‖ ≤ A)
    (hD : ∀ x ∈ Set.Icc u v, ‖deriv f x‖ ≤ D)
    (hB : ∀ x ∈ Set.Icc u v, ‖(∑ n ∈ Icc 0 ⌊x⌋₊, c n) - x * z‖ ≤ B) :
    ‖(∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, f n * c n) - (∫ x in Set.Ioc u v, f x * z)‖ ≤
      (2*A + (v-u)*D)*B := by
  rw [abel_density hu huv c z hd hi]
  have h (x : ℝ) (hx : x ∈ Set.Icc u v) :
      ‖f x * ((∑ n ∈ Icc 0 ⌊x⌋₊, c n) - x * z)‖ ≤ A*B := by
    rw [norm_mul]
    exact mul_le_mul (hf x hx) (hB x hx) (norm_nonneg _) ((norm_nonneg _).trans (hf x hx))
  have ht : ‖∫ x in Set.Ioc u v, deriv f x *
      ((∑ n ∈ Icc 0 ⌊x⌋₊, c n) - x * z)‖ ≤ D*B*(v-u) := by
    rw [← max_eq_left (sub_nonneg.mpr huv), ← Real.volume_real_Ioc]
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun x hx => ?_
    rw [norm_mul]
    have hm := Set.Ioc_subset_Icc_self hx
    exact mul_le_mul (hD x hm) (hB x hm) (norm_nonneg _) ((norm_nonneg _).trans (hD x hm))
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h v ⟨huv, le_rfl⟩) (h u ⟨le_rfl, huv⟩))) ht).trans ?_)
  exact le_of_eq (by ring)

def bandPhase (X t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * t * ((Real.log x : ℂ) - Real.log X))

def bandWeight (X t x : ℝ) : ℂ :=
  bandPhase X t x * ((Real.log x)⁻¹ : ℝ)

theorem bandPhase_norm (X t x : ℝ) : ‖bandPhase X t x‖ = 1 := by
  simp [bandPhase, Complex.norm_exp]

private def bandDeriv (X t x : ℝ) : ℂ :=
  bandPhase X t x * (Complex.I * t * (x⁻¹ : ℝ)) * ((Real.log x)⁻¹ : ℝ) +
    bandPhase X t x * ((-x⁻¹ / (Real.log x)^2) : ℝ)

private theorem band_hasDerivAt (X t x : ℝ) (hx : 1 < x) :
    HasDerivAt (bandWeight X t) (bandDeriv X t x) x := by
  have h := Real.hasDerivAt_log (by linarith : x ≠ 0)
  have hp := ((h.ofReal_comp.sub_const (Real.log X : ℂ)).const_mul (Complex.I * t)).cexp
  exact hp.mul (h.inv (Real.log_pos hx).ne').ofReal_comp

private theorem band_deriv_bound (X t x : ℝ) (hX : 1 < X) (h : X ≤ x) :
    ‖deriv (bandWeight X t) x‖ ≤
      |t| * X⁻¹ * (Real.log X)⁻¹ + X⁻¹ / (Real.log X)^2 := by
  have hx : 1 < x := hX.trans_le h
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hL := Real.log_pos hX
  have hm := Real.log_le_log hX0 h
  rw [(band_hasDerivAt X t x hx).deriv, bandDeriv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, bandPhase_norm, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_div, abs_neg, abs_of_pos hx0, abs_of_pos hl, abs_pow]
  gcongr

private theorem band_deriv_integrable {X y : ℝ} (t : ℝ) (hX : 1 < X) :
    IntegrableOn (deriv (bandWeight X t)) (Set.Icc X y) := by
  have hcont : ContinuousOn (deriv (bandWeight X t)) (Set.Icc X y) := by
    have hx : ∀ x ∈ Set.Icc X y, x ≠ 0 := fun x h => ne_of_gt (by linarith [h.1])
    have hl : ∀ x ∈ Set.Icc X y, Real.log x ≠ 0 :=
      fun x h => (Real.log_pos (hX.trans_le h.1)).ne'
    have hp : ∀ x ∈ Set.Icc X y, Real.log x ^ 2 ≠ 0 :=
      fun x h => pow_ne_zero _ (hl x h)
    refine ContinuousOn.congr (f := bandDeriv X t) ?_ fun x h =>
      (band_hasDerivAt X t x (hX.trans_le h.1)).deriv
    refine continuousOn_of_forall_continuousAt fun x h => ?_
    have h0 := hx x h
    have h1 := hl x h
    have h2 := hp x h
    unfold bandDeriv bandPhase
    fun_prop (disch := first | assumption | aesop)
  exact hcont.integrableOn_compact isCompact_Icc

/-- Uniform in the reduced class, modulus, real upper endpoint and Mellin parameter.
On X ≤ y ≤ 3X with q ≤ X the right hand side is O_t(√X log X). -/
theorem band_prime_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → a.Coprime q → 2 ≤ X →
      ∀ y ∈ Set.Icc (X : ℝ) (3*X), ∀ t : ℝ,
      ‖(∑ n ∈ (Ioc X ⌊y⌋₊).filter (fun n => n.Prime ∧ n % q = a % q),
          Complex.exp (Complex.I * t * Real.log ((n:ℝ)/X))) -
        (∫ x in Set.Ioc (X : ℝ) y, bandWeight X t x * (q.totient : ℂ)⁻¹)‖ ≤
      (2*(Real.log X)⁻¹ + (y-X) *
        (|t| * (X : ℝ)⁻¹ * (Real.log X)⁻¹ + (X : ℝ)⁻¹ / (Real.log X)^2)) * thetaBudget C q X := by
  obtain ⟨C,hC,h⟩ := theta_real_of_GRH grh
  refine ⟨C,hC,?_⟩
  intro q a X hq ha hx y hy t
  have hX : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hX0 : 0 < (X : ℝ) := by linarith
  have hL := Real.log_pos hX
  have he (x : ℝ) (hxx : x ∈ Set.Icc (X : ℝ) y) :
      ‖(∑ n ∈ Icc 0 ⌊x⌋₊, (thetaTerm q a n : ℂ)) - (x:ℂ)*(q.totient : ℂ)⁻¹‖ ≤
        thetaBudget C q X := by
    have hh := h q a X hq ha hx x ⟨hxx.1,hxx.2.trans hy.2⟩
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv] at hh
    exact hh
  have hf (x : ℝ) (hxx : x ∈ Set.Icc (X : ℝ) y) :
      ‖bandWeight X t x‖ ≤ (Real.log X)⁻¹ := by
    have hl := Real.log_pos (hX.trans_le hxx.1)
    rw [bandWeight, norm_mul, bandPhase_norm, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos hl]
    exact inv_anti₀ hL (Real.log_le_log hX0 hxx.1)
  have hh := abel_density_bound hX0.le hy.1 (fun n => (thetaTerm q a n : ℂ))
    (q.totient : ℂ)⁻¹
    (fun x hxx => (band_hasDerivAt X t x (hX.trans_le hxx.1)).differentiableAt)
    (band_deriv_integrable t hX) hf (fun x hxx => band_deriv_bound X t x hX hxx.1) he
  rw [Nat.floor_natCast] at hh
  have hsum : (∑ n ∈ (Ioc X ⌊y⌋₊).filter (fun n => n.Prime ∧ n % q = a % q),
          Complex.exp (Complex.I * t * Real.log ((n:ℝ)/X))) =
      ∑ n ∈ Ioc X ⌊y⌋₊, bandWeight X t n * (thetaTerm q a n : ℂ) := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have hn' : 1 < (n:ℝ) := hX.trans (by exact_mod_cast (mem_Ioc.mp hn).1)
    have hn0 : 0 < (n:ℝ) := by linarith
    have hl : (Real.log n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hn').ne'
    rw [Complex.ofReal_log hn0.le, Complex.ofReal_natCast] at hl
    by_cases hnp : n.Prime <;> by_cases hr : n % q = a % q <;>
      simp [hnp,hr,thetaTerm,bandWeight,bandPhase,Real.log_div hn0.ne' hX0.ne',
        mul_assoc,hl]
  rwa [hsum]



private theorem band_factor_bound {X y t : ℝ} (hX : 0 < X) (hL : 1 ≤ Real.log X)
    (hy : y ≤ 3 * X) :
    2*(Real.log X)⁻¹ + (y-X)*(|t| * X⁻¹ * (Real.log X)⁻¹ + X⁻¹ / (Real.log X)^2) ≤
      (4+2*|t|) / Real.log X := by
  have hl : 0 < Real.log X := by linarith
  have hle : y - X ≤ 2 * X := by linarith
  calc
    _ ≤ 2*(Real.log X)⁻¹ + (2*X)*(|t| * X⁻¹ * (Real.log X)⁻¹ + X⁻¹ / (Real.log X)^2) := by
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith

private theorem thetaBudget_bound {C : ℝ} (hC : 0 < C) {q X : ℕ} (hq : 0 < q)
    (hqX : q ≤ X) (hX : 6 ≤ (X : ℝ)) (hL : 1 ≤ Real.log X) :
    thetaBudget C q X ≤ (20*C+1)*Real.sqrt X*(Real.log X)^2 := by
  have hx : 0 < (X : ℝ) := by linarith
  have hq0 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hxq : (q:ℝ) ≤ X := by exact_mod_cast hqX
  have hs : Real.sqrt (3 * (X : ℝ)) ≤ 2*Real.sqrt X := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx.le]⟩
  have hs1 : 1 ≤ Real.sqrt X := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1:ℝ) ≤ X)
  have hsq : 1 ≤ Real.log X ^ 2 := one_le_pow₀ hL
  have h0 : 0 ≤ Real.log (2 * (q:ℝ) * (3*X)) := by
    apply Real.log_nonneg
    nlinarith
  have hlog : Real.log (2 * (q:ℝ) * (3*X)) ≤ 3 * Real.log X := by
    have h : 2 * (q:ℝ) * (3*X) ≤ (X : ℝ)^3 := by
      calc
        _ ≤ 2 * (X : ℝ) * (3*X) := by gcongr
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hX (sq_nonneg (X : ℝ))]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h
  have hle : 1 + Real.log (2 * (q:ℝ) * (3*X)) ^ 2 ≤ 10 * Real.log X ^ 2 := by
    nlinarith only [hsq,pow_le_pow_left₀ h0 hlog 2]
  unfold thetaBudget
  calc
    _ ≤ C * (2*Real.sqrt X) * (10 * Real.log X ^ 2) + 1 := by gcongr
    _ ≤ _ := by
      nlinarith only [one_le_mul_of_one_le_of_one_le hs1 hsq]

/-- The raw prime discrepancy bound with one power of log X, uniform for
all reduced classes with q ≤ X and real endpoints through the padding. -/
theorem reduced_mellin_GRH (grh : Goldbach.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ q a X : ℕ, 0 < q → a.Coprime q → q ≤ X → 6 ≤ X →
      ∀ y ∈ Set.Icc (X : ℝ) (3*X), ∀ t : ℝ,
      ‖(∑ n ∈ (Ioc X ⌊y⌋₊).filter (fun n => n.Prime ∧ n % q = a % q),
          Complex.exp (Complex.I * t * Real.log ((n:ℝ)/X))) -
        (∫ x in Set.Ioc (X : ℝ) y, bandWeight X t x * (q.totient : ℂ)⁻¹)‖ ≤
        K * (4 + 2*|t|) * Real.sqrt X * Real.log X := by
  obtain ⟨C,hC,h⟩ := band_prime_of_GRH grh
  refine ⟨20*C+1, by positivity, ?_⟩
  intro q a X hq ha hqX hx y hy t
  have hX : 6 ≤ (X : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hL : 1 ≤ Real.log X := by
    have hl := Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_three] : Real.exp 1 ≤ (X : ℝ))
    rwa [Real.log_exp] at hl
  have hl : 0 < Real.log X := by linarith
  refine (h q a X hq ha (by omega) y hy t).trans ?_
  have hbudget : 0 ≤ thetaBudget C q X := by unfold thetaBudget; positivity
  refine (mul_le_mul (band_factor_bound (t := t) hx0 hL hy.2)
    (thetaBudget_bound hC hq hqX hX hL)
    hbudget (by positivity)).trans ?_
  exact le_of_eq (by field_simp)
run_cmd do
  for decl in [``theta_real_of_GRH, ``abel_density, ``abel_density_bound,
      ``band_prime_of_GRH, ``reduced_mellin_GRH] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

open FourierTransform

def negTone (v x : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I)

private def toneSlope (v : ℝ) : ℂ := ↑(-2 * Real.pi * v) * Complex.I

private theorem negTone_deriv (v x : ℝ) :
    HasDerivAt (negTone v) (toneSlope v * negTone v x) x := by
  have h := (((hasDerivAt_id' x).const_mul (-2 * Real.pi)).mul_const v).ofReal_comp
  unfold negTone toneSlope
  simpa [mul_comm] using (h.mul_const Complex.I).cexp

theorem negTone_norm (v x : ℝ) : ‖negTone v x‖ = 1 := by
  simp [negTone,Complex.norm_exp]

def residueTwist (X : ℕ) (Y : ℝ) (c : ℕ → ℂ) (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  (∑ n ∈ Ioc X ⌊Y⌋₊, negTone v n * c n) -
    ∫ x in Set.Ioc (X : ℝ) Y, negTone v x * f x

/-- Continuous Abel summation against an arbitrary density followed by
Plancherel. The bound only uses the uniform error on the partial intervals. -/
theorem residueTwist_bound {X : ℕ} {Y B A : ℝ} (c : ℕ → ℂ) (f : ℝ → ℂ)
    (hXY : (X : ℝ) ≤ Y) (hB : 0 ≤ B) (hmeas : Measurable f)
    (hc : ∀ x ∈ Set.Icc (X : ℝ) Y, ContinuousAt f x)
    (herr : ∀ x ∈ Set.Icc (X : ℝ) Y, ‖(∑ n ∈ Ioc X ⌊x⌋₊, c n) -
      (∫ u in Set.Ioc (X : ℝ) x, f u)‖ ≤ A) :
    (∫ v in Set.Icc (-B) B, ‖residueTwist X Y c f v‖^2) ≤
      4*B*A^2 + 8*Real.pi^2*B^2 * (A^2*(Y-X)) := by
  let W := fun x : ℝ => (∑ n ∈ Icc 0 X, c n) + ∫ u in (X : ℝ)..x, f u
  let E := fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, c n) - W x
  let D := (Set.Ioc (X : ℝ) Y).indicator E
  have hi : ContinuousOn f (Set.Icc (X : ℝ) Y) := continuousOn_of_forall_continuousAt hc
  have hW (x : ℝ) (hx : x ∈ Set.Icc (X : ℝ) Y) : HasDerivAt W (f x) x := by
    have hfi : IntervalIntegrable f volume (X : ℝ) x := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx.1]
      exact hi.mono (Set.Icc_subset_Icc le_rfl hx.2)
    exact (intervalIntegral.integral_hasDerivAt_right hfi
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (hc x hx)).const_add _
  have hw : ContinuousOn W (Set.Icc (X : ℝ) Y) :=
    continuousOn_of_forall_continuousAt fun x hx => (hW x hx).continuousAt
  have he (x : ℝ) (hx : x ∈ Set.Icc (X : ℝ) Y) : ‖E x‖ ≤ A := by
    have heq : (∑ n ∈ Icc 0 ⌊x⌋₊, c n) = (∑ n ∈ Icc 0 X, c n) + ∑ n ∈ Ioc X ⌊x⌋₊, c n := by
      have hle := Nat.le_floor hx.1
      have hu : Icc 0 ⌊x⌋₊ = Icc 0 X ∪ Ioc X ⌊x⌋₊ := by
        ext n
        simp only [mem_Icc,mem_union,mem_Ioc]
        omega
      rw [hu, sum_union]
      exact disjoint_left.mpr fun n hn hm => (mem_Ioc.mp hm).1.not_ge (mem_Icc.mp hn).2
    dsimp only [E,W]
    rw [heq, intervalIntegral.integral_of_le hx.1, add_sub_add_left_eq_sub]
    exact herr x hx
  have hme : AEStronglyMeasurable E (volume.restrict (Set.Ioc (X : ℝ) Y)) := by
    have hs : Measurable (fun x : ℝ => ∑ n ∈ Icc 0 ⌊x⌋₊, c n) :=
      (measurable_of_countable (fun m : ℕ => ∑ n ∈ Icc 0 m, c n)).comp (by fun_prop)
    exact hs.aestronglyMeasurable.sub
      ((hw.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have h2 : MemLp D 2 := by
    apply (memLp_indicator_iff_restrict measurableSet_Ioc).mpr
    refine MemLp.of_bound hme A ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact he x (Set.Ioc_subset_Icc_self hx)
  have h1 : Integrable D := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact ((memLp_indicator_iff_restrict measurableSet_Ioc).mp h2).integrable (by norm_num)
  have hs : (∫ x, ‖D x‖^2) ≤ A^2*(Y-X) := by
    have hid : (fun x => ‖D x‖^2) =
        (Set.Ioc (X : ℝ) Y).indicator (fun x => ‖E x‖^2) := by
      ext x
      by_cases hx : x ∈ Set.Ioc (X : ℝ) Y <;> simp [D,hx]
    rw [hid, integral_indicator measurableSet_Ioc, ← max_eq_left (sub_nonneg.mpr hXY),
      ← Real.volume_real_Ioc]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (he x (Set.Ioc_subset_Icc_self hx)) 2
  refine (integrated_residue hB h1 h2 ?_).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (by positivity)))
  intro v _
  let g := fun x => toneSlope v * negTone v x
  have hg : Continuous g :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (negTone_deriv v x).continuousAt)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (X : ℝ)) (b := Y) (u := negTone v) (u' := g) (v := W) (v' := f)
    (fun x _ => negTone_deriv v x)
    (fun x hx => hW x (by rwa [Set.uIcc_of_le hXY] at hx))
    (hg.intervalIntegrable _ _) (by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le hXY])
  rw [intervalIntegral.integral_of_le hXY, intervalIntegral.integral_of_le hXY] at hparts
  have hab := sum_mul_eq_sub_sub_integral_mul c (Nat.cast_nonneg X) hXY
    (f := negTone v) (fun x _ => (negTone_deriv v x).differentiableAt) (by
      have hg' : deriv (negTone v) = g := funext fun x => (negTone_deriv v x).deriv
      rw [hg']
      exact hg.integrableOn_Icc)
  have hg' : deriv (negTone v) = g := funext fun x => (negTone_deriv v x).deriv
  rw [hg', Nat.floor_natCast] at hab
  have hs₁ : IntegrableOn (fun x => g x * ∑ n ∈ Icc 0 ⌊x⌋₊, c n) (Set.Ioc (X : ℝ) Y) :=
    (integrableOn_mul_sum_Icc c (Nat.cast_nonneg X)
      (hg.integrableOn_Icc (b := Y))).mono_set Set.Ioc_subset_Icc_self
  have hs₂ : IntegrableOn (fun x => g x * W x) (Set.Ioc (X : ℝ) Y) :=
    ((hg.continuousOn.mul hw).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hc₁ : (∫ x in Set.Ioc (X : ℝ) Y, g x * E x) = toneSlope v * 𝓕 D v := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hm : x ∈ Set.Ioc (X : ℝ) Y <;> simp [D,hm,g,negTone, mul_assoc]
  have hc₂ : W X = ∑ n ∈ Icc 0 X, c n := by simp [W]
  have heq : residueTwist X Y c f v = negTone v Y * E Y - toneSlope v * 𝓕 D v := by
    rw [residueTwist, hab, hparts, ← hc₁, hc₂]
    simp only [E,mul_sub]
    rw [integral_sub hs₁ hs₂]
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  have hsl : ‖toneSlope v‖ = 2 * Real.pi * |v| := by
    simp [toneSlope, Real.pi_pos.le]
  rw [norm_mul,norm_mul,negTone_norm,one_mul,hsl]
  exact add_le_add (he Y ⟨hXY,le_rfl⟩) le_rfl

theorem integrated_twist_GRH (grh : Goldbach.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ q a X : ℕ, 0 < q → a.Coprime q → q ≤ X → 6 ≤ X →
      ∀ Y ∈ Set.Icc (X : ℝ) (3*X), ∀ (t B : ℝ), 0 ≤ B →
      let A := K * (4 + 2*|t|) * Real.sqrt X * Real.log X
      (∫ v in Set.Icc (-B) B, ‖residueTwist X Y
        (fun n => if n.Prime ∧ n % q = a % q then
          Complex.exp (Complex.I * t * Real.log ((n:ℝ)/X)) else 0)
        (fun x => bandWeight X t x * (q.totient : ℂ)⁻¹) v‖^2) ≤
          4*B*A^2 + 8*Real.pi^2*B^2 * (A^2*(Y-X)) := by
  obtain ⟨K,hK,h⟩ := reduced_mellin_GRH grh
  refine ⟨K,hK,?_⟩
  intro q a X hq ha hqX hx Y hY t B hB
  have hX : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  apply residueTwist_bound _ _ hY.1 hB
  · unfold bandWeight bandPhase
    fun_prop
  · intro x hxx
    exact (band_hasDerivAt X t x (hX.trans_le hxx.1)).continuousAt.mul continuousAt_const
  · intro x hxx
    rw [← sum_filter]
    exact h q a X hq ha hqX hx x ⟨hxx.1,hxx.2.trans hY.2⟩ t

run_cmd do
  for decl in [``residueTwist_bound, ``integrated_twist_GRH] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
