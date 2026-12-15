/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeOnlySineKernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import RiemannResearch.RH.MertensPrimeDiscrepancy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving determinants of the prime-only Mellin kernel

Source: the prime-only Mertens bound in PrimeOnlySineKernel, the Leibniz
formula, and finite matrix computations. No empirical zero law is assumed.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open RiemannResearch.RH

variable {ι : Type*}

private theorem product_error (a b : ι → ℂ) (s : Finset ι) {K e : ℝ}
    (hk : 1 ≤ K) (he : 0 ≤ e) (ha : ∀ i, ‖a i‖ ≤ K) (hb : ∀ i, ‖b i‖ ≤ K)
    (hd : ∀ i, ‖a i - b i‖ ≤ e) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ s.card * e * K^s.card := by
  classical
  have h0 : 0 ≤ K := zero_le_one.trans hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hprod : ‖∏ j ∈ s, a j‖ ≤ K^s.card := by
      rw [norm_prod]
      simpa using prod_le_prod (fun j (_ : j ∈ s) => norm_nonneg (a j))
        (fun j _ => ha j)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,pow_succ]
    rw [show a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
      (a i - b i) * (∏ j ∈ s, a j) +
        b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hd i) hprod (norm_nonneg _) he)
      (mul_le_mul (hb i) ih (norm_nonneg _) h0)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ e * K^s.card by positivity)]

/-- Explicit perturbation estimate that also applies to changing matrix order. -/
theorem determinant_entry_error [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    {e : ℝ} (he : 0 ≤ e) (hb : ∀ i j, ‖B i j‖ ≤ 1)
    (hd : ∀ i j, ‖A i j - B i j‖ ≤ e) :
    ‖A.det - B.det‖ ≤ (Fintype.card (Equiv.Perm ι) : ℝ) *
      (Fintype.card ι * e * (1+e)^Fintype.card ι) := by
  have ha (i j) : ‖A i j‖ ≤ 1 + e := by
    have hx := norm_add_le (A i j - B i j) (B i j)
    rw [sub_add_cancel] at hx
    linarith only [hx,hd i j,hb i j]
  have hk : 1 ≤ 1 + e := le_add_of_nonneg_right he
  rw [Matrix.det_apply,Matrix.det_apply,← sum_sub_distrib]
  apply (_root_.norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, (Fintype.card ι * e * (1+e)^Fintype.card ι) := by
      apply sum_le_sum
      intro σ _
      have hx := product_error (fun i => A (σ i) i) (fun i => B (σ i) i)
        univ hk he (fun i => ha _ _) (fun i => (hb _ _).trans hk) (fun i => hd _ _)
      rw [← smul_sub]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
      · simpa [h] using hx
      · rw [norm_sub_rev] at hx
        simpa [h] using hx
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- A bound uniform in the locations, including collisions. -/
theorem primeOnly_det_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type*) [Fintype ι] [DecidableEq ι]
      (T D : ℝ), 1 < T → 0 ≤ D → ∀ x : ι → ℝ, (∀ i j, |x i - x j| ≤ D) →
      let e := C * (1 + D) / Real.log T
      ‖Matrix.det (fun i j => primeOnlyKernel T (x i - x j)) -
        Matrix.det (fun i j => (Real.sinc (Real.pi*(x i-x j)) : ℂ))‖ ≤
        (Fintype.card (Equiv.Perm ι) : ℝ) *
          (Fintype.card ι * e * (1+e)^Fintype.card ι) := by
  obtain ⟨C,hc,h⟩ := exists_primeOnlyKernel_sine_bound
  refine ⟨C,hc,?_⟩
  intro ι _ _ T D ht hD x hx
  have hl := Real.log_pos ht
  refine determinant_entry_error _ _ (by positivity) ?_ ?_
  · intro i j
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_sinc_le_one _
  intro i j
  exact (h T ht _).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hx i j)) hc.le) hl.le)

/-- Translations may be arbitrary. Only the diameter has to be sublogarithmic. -/
theorem primeOnly_moving_det [Fintype ι] [DecidableEq ι]
    (x : ℝ → ι → ℝ) (D : ℝ → ℝ) (hd : Tendsto (fun T => D T / Real.log T) atTop (𝓝 0))
    (hx : ∀ᶠ T : ℝ in atTop, 0 ≤ D T ∧ ∀ i j, |x T i - x T j| ≤ D T) :
    Tendsto (fun T =>
      Matrix.det (fun i j => primeOnlyKernel T (x T i - x T j)) -
      Matrix.det (fun i j => (Real.sinc (Real.pi*(x T i-x T j)) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := primeOnly_det_error
  let e := fun T => C * (1 + D T) / Real.log T
  have he : Tendsto e atTop (𝓝 0) := by
    simp only [e,mul_div_assoc,add_div]
    simpa only [zero_add,mul_zero] using
      ((Real.tendsto_log_atTop.const_div_atTop 1).add hd).const_mul C
  have hb := ((he.const_mul (Fintype.card ι : ℝ)).mul
    (((tendsto_const_nhds (x := (1:ℝ))).add he).pow (Fintype.card ι))).const_mul
      (Fintype.card (Equiv.Perm ι) : ℝ)
  simp only [mul_zero,zero_mul] at hb
  apply squeeze_zero_norm' _ hb
  filter_upwards [hx,eventually_gt_atTop (1:ℝ)] with T hT ht
  exact h ι T (D T) ht hT.1 (x T) hT.2

theorem primeOnlyKernel_neg (T h : ℝ) :
    primeOnlyKernel T (-h) = conj (primeOnlyKernel T h) := by
  simp only [primeOnlyKernel, map_sum, map_mul, Complex.conj_ofReal]
  apply sum_congr rfl
  intro n _
  rw [centeredLogPhase, centeredLogPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  simp only [mul_neg,neg_mul,Complex.ofReal_neg]

theorem primeOnlyKernel_modulus {T : ℝ} (ht : 1 < T) (h : ℝ) :
    ‖primeOnlyKernel T h‖ ≤ primeReciprocalLogSum T / Real.log T := by
  have hz := congrArg Complex.re (primeOnlyKernel_zero T)
  rw [Complex.ofReal_re] at hz
  rw [← hz, primeOnlyKernel, primeOnlyKernel, Complex.re_sum]
  apply (_root_.norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  have hw : 0 ≤ primeSquareWeight n := by
    unfold primeSquareWeight
    split
    · rename_i hp
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)
    · exact le_rfl
  rw [norm_mul,centeredLogPhase,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (div_nonneg hw (Real.log_pos ht).le)]
  simp [centeredLogPhase]

/-- At finite height the diagonal equals the actual total mass.
The determinant subtracts the squared modulus of the off-diagonal entry. -/
theorem primeOnly_two_point_exact (T h : ℝ) :
    Matrix.det (fun i j : Fin 2 => primeOnlyKernel T (![0,h] i - ![0,h] j)) =
      (((primeReciprocalLogSum T / Real.log T)^2 - ‖primeOnlyKernel T h‖^2 : ℝ) : ℂ) := by
  change (Matrix.of (fun i j : Fin 2 =>
    primeOnlyKernel T (![0,h] i - ![0,h] j))).det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,sub_self,
    zero_sub, sub_zero,primeOnlyKernel_neg,primeOnlyKernel_zero,Complex.ofReal_sub,
    Complex.ofReal_pow]
  rw [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,pow_two,pow_two]

theorem primeOnly_two_point_nonneg {T : ℝ} (ht : 1 < T) (h : ℝ) :
    0 ≤ (Matrix.det (fun i j : Fin 2 =>
      primeOnlyKernel T (![0,h] i - ![0,h] j))).re := by
  rw [primeOnly_two_point_exact,Complex.ofReal_re]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (primeOnlyKernel_modulus ht h) 2)

/-- The two-point error tends to zero even for an oscillating separation. -/
theorem primeOnly_moving_two_point (h : ℝ → ℝ)
    (hh : Tendsto (fun T => |h T| / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => Matrix.det (fun i j : Fin 2 =>
      primeOnlyKernel T (![0,h T] i - ![0,h T] j)) -
      (1 - (Real.sinc (Real.pi*h T) : ℂ)^2)) atTop (𝓝 0) := by
  have e (y : ℝ) : Matrix.det (fun i j : Fin 2 =>
      (Real.sinc (Real.pi*(![0,y] i - ![0,y] j)) : ℂ)) = 1 - (Real.sinc (Real.pi*y) : ℂ)^2 := by
    change (Matrix.of (fun i j : Fin 2 => (Real.sinc (Real.pi*(![0,y] i - ![0,y] j)) : ℂ))).det = _
    rw [Matrix.det_fin_two]
    simp [pow_two]
  have hx : ∀ᶠ T : ℝ in atTop, 0 ≤ |h T| ∧
      ∀ i j : Fin 2, |![0,h T] i - ![0,h T] j| ≤ |h T| := by
    refine Eventually.of_forall fun T => ⟨abs_nonneg _,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  simpa only [e] using primeOnly_moving_det (fun T => ![0,h T]) _ hh hx

/-- The order and the configuration can both vary. A sufficient condition
is that n! n (1 + D) / log T tend to zero. -/
theorem primeOnly_growing_det (n : ℝ → ℕ) (x : ∀ T, Fin (n T) → ℝ) (D : ℝ → ℝ)
    (hd : Tendsto (fun T => (Nat.factorial (n T) : ℝ) * n T *
      ((1 + D T) / Real.log T)) atTop (𝓝 0))
    (hx : ∀ᶠ T : ℝ in atTop, 0 ≤ D T ∧ ∀ i j, |x T i - x T j| ≤ D T) :
    Tendsto (fun T =>
      Matrix.det (fun i j => primeOnlyKernel T (x T i - x T j)) -
      Matrix.det (fun i j => (Real.sinc (Real.pi*(x T i-x T j)) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := primeOnly_det_error
  have hz := hd.const_mul C
  have hb := hz.mul hz.rexp
  simp only [mul_zero,zero_mul] at hb
  apply squeeze_zero_norm' _ hb
  filter_upwards [hx,eventually_gt_atTop (1:ℝ)] with T hT ht
  have hu := h (Fin (n T)) T (D T) ht hT.1 (x T) hT.2
  simp only [Fintype.card_perm, Fintype.card_fin] at hu
  refine hu.trans ?_
  let e := C * (1 + D T) / Real.log T
  have hD := hT.1
  have hl := Real.log_pos ht
  have he : 0 ≤ e := by unfold e; positivity
  have hf : (1:ℝ) ≤ (Nat.factorial (n T) : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.factorial (n T) from Nat.factorial_pos _)
  rw [← mul_assoc,← mul_assoc]
  have hid : C * ((Nat.factorial (n T) : ℝ) * n T * ((1 + D T) / Real.log T)) =
      (Nat.factorial (n T) : ℝ) * n T * e := by unfold e; ring
  rw [hid]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (1 + e)^(n T) ≤ (Real.exp e)^(n T) := pow_le_pow_left₀ (by positivity)
      (by simpa [add_comm] using Real.add_one_le_exp e) _
    _ = Real.exp ((n T : ℝ) * e) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [mul_assoc (Nat.factorial (n T) : ℝ)]
      exact le_mul_of_one_le_left (by positivity) hf

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeOnly_growing_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeOnly_growing_det

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.determinant_entry_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms determinant_entry_error

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeOnly_det_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeOnly_det_error

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeOnly_moving_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeOnly_moving_det

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeOnly_two_point_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeOnly_two_point_exact

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeOnly_two_point_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeOnly_two_point_nonneg

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeOnly_moving_two_point'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeOnly_moving_two_point

end RiemannResearch.Analysis.MontgomeryPrimeTrace
