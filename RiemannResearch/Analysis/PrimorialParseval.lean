/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import RiemannResearch.NumberTheory.GRHProgressions.Smoothing
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Character energy of the translated empirical projection

Source: user-provided argument. Keep the actual class sizes in the norm.
Character orthogonality is applied to the translated unit classes only.
See PrimorialParseval.md for schedules and the signed crossing problem.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ComplexConjugate

namespace RiemannResearch.Analysis.PrimorialProjection
open TwinPowerTransfer RiemannResearch.NumberTheory.GRHProgressions
open GoldbachProgression

variable {q : ℕ} [NeZero q]

def charSum (f : ZMod q → ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ b : ZMod q, χ b * (f b : ℂ)

omit [NeZero q] in
private theorem unit_conj (χ : DirichletCharacter ℂ q) {a : ZMod q} (ha : IsUnit a) :
    conj (χ a) = χ a⁻¹ := by
  have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one ha.unit
  apply mul_right_cancel₀ (show χ a ≠ 0 from norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  rw [← map_mul, ZMod.inv_mul_of_unit _ ha, map_one, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hn]
  norm_num

private theorem char_kernel (f : ZMod q → ℝ) (a : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, conj (χ a) * charSum f χ =
      if IsUnit a then (q.totient : ℂ) * f a else 0 := by
  by_cases ha : IsUnit a
  · rw [if_pos ha]
    simp only [charSum, unit_conj _ ha, Finset.mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    simp
  · simp [ha, MulChar.map_nonunit _ ha]

/-- The transform discards all nonunit coordinates, even when they are nonzero. -/
theorem char_parseval (f : ZMod q → ℝ) :
    ∑ χ : DirichletCharacter ℂ q, ‖charSum f χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ a : ZMod q, if IsUnit a then f a ^ 2 else 0 := by
  have expand (χ : DirichletCharacter ℂ q) :
      ((‖charSum f χ‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : ZMod q, (f a : ℂ) * (conj (χ a) * charSum f χ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    conv_lhs => lhs; unfold charSum
    rw [map_sum, Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [expand]
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, char_kernel]
  by_cases ha : IsUnit a
  · simp only [if_pos ha, Complex.ofReal_pow]
    ring
  · simp [ha]

private theorem char_psi (χ : DirichletCharacter ℂ q) (N : ℕ) :
    charSum (fun b => psiClass b N) χ = twistedVonMangoldt χ N := by
  unfold charSum twistedVonMangoldt
  rw [← sum_fiberwise (range (N+1)) (fun n => (n : ZMod q))
    (fun k => χ (k : ZMod q) * (Λ k : ℂ))]
  refine sum_congr rfl fun b _ => ?_
  change χ b * (psiClass b N : ℂ) = _
  rw [psiClass, Complex.ofReal_sum, Finset.mul_sum]
  exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]

private theorem char_main (χ : DirichletCharacter ℂ q) (N : ℕ) :
    charSum (fun _ : ZMod q => (N : ℝ) / q.totient) χ = principalMainTerm χ N := by
  classical
  rw [charSum, ← Finset.sum_mul, principalMainTerm]
  by_cases hc : χ = 1
  · rw [if_pos hc, hc, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    have ht : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    field_simp
  · rw [if_neg hc, MulChar.sum_eq_zero_of_ne_one hc, zero_mul]

/-- Difference of the two centered endpoint errors. -/
def twistInterval (X h : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  (twistedVonMangoldt χ (2*X+h) - principalMainTerm χ (2*X+h)) -
  (twistedVonMangoldt χ (X+h) - principalMainTerm χ (X+h))

def classError (X h : ℕ) (a : ZMod q) : ℝ :=
  (∑ n ∈ fiber X q a, Λ (n+h)) - (X:ℝ) / q * profile q (a+h)

/-- Translation acts on the unit test too. No period divisibility hypothesis. -/
theorem shifted_parseval (X h q : ℕ) [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q, ‖twistInterval X h χ‖ ^ 2) =
    (q.totient : ℝ) * ∑ a : ZMod q,
      if IsUnit (a+h) then classError X h a ^ 2 else 0 := by
  let f (b : ZMod q) := psiClass b (2*X+h) - psiClass b (X+h) - (X:ℝ) / q.totient
  have hf (χ : DirichletCharacter ℂ q) : twistInterval X h χ = charSum f χ := by
    rw [twistInterval, ← char_psi, ← char_psi, ← char_main, ← char_main]
    simp only [charSum, f, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, mul_sub, sum_sub_distrib, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    simp only [← Finset.sum_mul]
    push_cast
    ring
  simp_rw [hf]
  rw [char_parseval, ← Equiv.sum_comp (Equiv.addRight (h : ZMod q))
    (fun b : ZMod q => if IsUnit b then f b ^ 2 else 0)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  change (if IsUnit (a+h) then f (a+h) ^ 2 else 0) = _
  by_cases ha : IsUnit (a+h)
  · have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    rw [if_pos ha, if_pos ha, classError, fiber_shift_exact, profile, if_pos ha,
      ← mul_div_assoc, div_mul_cancel₀ _ hq]
  · rw [if_neg ha, if_neg ha]

theorem twisted_interval_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q], 2 ≤ X → ∀ h : ℕ, h ≤ X →
      ∀ χ : DirichletCharacter ℂ q,
        ‖twistInterval X h χ‖ ≤ C * Real.sqrt X * Real.log (6 * (q:ℝ) * X) ^ 2 := by
  obtain ⟨C,hC,estimate⟩ := twisted_error grh
  refine ⟨4*C, by positivity, ?_⟩
  intro X q inst hx h hh χ
  have hx0 : 0 < X := by omega
  have hq : 0 < q := NeZero.pos q
  have hq' : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have bound (N : ℕ) (hN : 2 ≤ N) (hu : N ≤ 3*X) :
      ‖twistedVonMangoldt χ N - principalMainTerm χ N‖ ≤
        C * (2 * Real.sqrt X) * Real.log (6 * (q:ℝ) * X) ^ 2 := by
    have hN0 : 0 < N := by omega
    have he := estimate q χ N hN
    have hu' : (N:ℝ) ≤ 3*(X:ℝ) := by exact_mod_cast hu
    have hrt : Real.sqrt N ≤ 2 * Real.sqrt X := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith [Real.sq_sqrt (show 0 ≤ (X:ℝ) by positivity)]⟩
    have hlo : 0 ≤ Real.log (2*(q:ℝ)*N) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ 2*q*N from Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hle : Real.log (2*(q:ℝ)*N) ≤ Real.log (6*(q:ℝ)*X) := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hu' hq'.le]
    exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrt hC.le)
      (pow_le_pow_left₀ hlo hle 2) (sq_nonneg _) (by positivity))
  rw [twistInterval]
  refine (norm_sub_le _ _).trans ((add_le_add (bound (2*X+h) (by omega) (by omega))
    (bound (X+h) (by omega) (by omega))).trans (le_of_eq ?_))
  ring

/-- A separate allowance for the nonunit classes. -/
theorem all_class_energy (X h : ℕ) {B : ℝ}
    (hb : ∀ χ : DirichletCharacter ℂ q, ‖twistInterval X h χ‖ ≤ B) :
    ∑ a : ZMod q, classError X h a ^ 2 ≤ B ^ 2 +
      q * Real.log (2 * (X:ℝ) + h) ^ 2 := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hu : (∑ a : ZMod q, if IsUnit (a+h) then classError X h a ^ 2 else 0) ≤ B ^ 2 := by
    apply le_of_mul_le_mul_left _ ht
    rw [← shifted_parseval]
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, B ^ 2 :=
        sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (hb χ) 2
      _ = _ := by rw [sum_const, card_univ, hc, nsmul_eq_mul]
  calc
    _ ≤ ∑ a : ZMod q, ((if IsUnit (a+h) then classError X h a ^ 2 else 0) +
        Real.log (2 * (X:ℝ) + h) ^ 2) := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : IsUnit (a+h)
      · rw [if_pos ha]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [if_neg ha, zero_add, classError, profile, if_neg ha, mul_zero, sub_zero,
          ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (nonunit_shift_bound X h a ha) 2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      exact add_le_add_left hu _

/-- Exact empirical squared norm, prior to estimating incomplete periods. -/
def projectionEnergy (X q h : ℕ) [NeZero q] : ℝ :=
  (∑ n ∈ block X, (P X q (fun k => Λ (k+h)) n - profile q ((n : ZMod q)+h)) ^ 2) / X

theorem energy_fibers (X q h : ℕ) [NeZero q] :
    projectionEnergy X q h =
      (∑ a : ZMod q, ((fiber X q a).card : ℝ) *
        (classMean X q (fun k => Λ (k+h)) a - profile q (a+h)) ^ 2) / X := by
  unfold projectionEnergy
  rw [← total X q]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun n hn => ?_
  rw [P, (mem_filter.mp hn).2]

private theorem fiber_energy_bound {N T F x r : ℝ} (hr : 0 < r)
    (hx : 2 * r ≤ x) (hs : |N - x / r| ≤ 1) :
    N * (T / N - F) ^ 2 ≤ 4 * r / x * ((T - x / r * F) ^ 2 + F ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hl : x ≤ 2*r*N := by
    have h : x / r ≤ N + 1 := by linarith [(abs_le.mp hs).1]
    linarith [(div_le_iff₀ hr).mp h]
  have hn : 0 < N := pos_of_mul_pos_right (lt_of_lt_of_le hx0 hl) (by positivity)
  have ht : ((N - x / r) * F) ^ 2 ≤ F ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hs 2)
  rw [show N * (T / N - F) ^ 2 = (T - N * F) ^ 2 / N by field_simp]
  calc
    _ ≤ (2 * ((T - x / r * F) ^ 2 + F ^ 2)) / N := by
      apply div_le_div_of_nonneg_right _ hn.le
      nlinarith only [ht, sq_nonneg ((T - x / r * F) + (N - x / r) * F)]
    _ = 2 / N * ((T - x / r * F) ^ 2 + F ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hn hx0).mpr
      (by linarith only [hl])) (by positivity)

theorem profile_square_sum (q h : ℕ) [NeZero q] :
    ∑ a : ZMod q, profile q (a+h) ^ 2 = (q:ℝ) / q.totient * q := by
  have hm : (∑ a : ZMod q, profile q (a+h)) = (q:ℝ) :=
    (Equiv.sum_comp (Equiv.addRight (h : ZMod q)) (profile q)).trans (profile_mass q)
  calc
    _ = ∑ a : ZMod q, ((q:ℝ) / q.totient) * profile q (a+h) := by
      refine sum_congr rfl fun a _ => ?_
      unfold profile
      split <;> ring
    _ = _ := by rw [← mul_sum, hm]

def energyBudget (C : ℝ) (X q h : ℕ) : ℝ :=
  4 * (q:ℝ) / X * ((C * Real.sqrt X * Real.log (6 * (q:ℝ) * X) ^ 2) ^ 2 +
    q * Real.log (2 * (X:ℝ) + h) ^ 2 + (q:ℝ) / q.totient * q) / X

/-- Linear modulus cost from Parseval, with the class-size correction displayed. -/
theorem projection_energy_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q], 2 ≤ X → 2*q ≤ X →
      ∀ h : ℕ, h ≤ X → projectionEnergy X q h ≤ energyBudget C X q h := by
  obtain ⟨C,hC,he⟩ := twisted_interval_of_GRH grh
  refine ⟨C,hC,?_⟩
  intro X q inst hx hq h hh
  have hr : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hx' : 2 * (q:ℝ) ≤ X := by exact_mod_cast hq
  rw [energy_fibers, energyBudget]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ a : ZMod q, 4 * (q:ℝ) / X * (classError X h a ^ 2 + profile q (a+h) ^ 2) :=
      sum_le_sum fun a _ => fiber_energy_bound hr hx' (size_error X q a)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, profile_square_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (all_class_energy X h (he X q hx h hh)) _) (by positivity)

/-- The mixed quadratic remainder has the same order as the squared row budget. -/
def mixedRemainder (X q : ℕ) [NeZero q] : ℝ :=
  (∑ n ∈ block X, (P X q left n - model₀ q n) * (P X q right n - model₂ q n)) / X

theorem mixed_energy_le (X q : ℕ) [NeZero q] :
    2 * |mixedRemainder X q| ≤ projectionEnergy X q 0 + projectionEnergy X q 2 := by
  unfold mixedRemainder projectionEnergy
  simp only [Nat.cast_zero, add_zero, Nat.cast_ofNat, ← add_div,
    abs_div, abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X), ← mul_div_assoc,
    ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  change 2 * |(P X q left n - model₀ q n) * (P X q right n - model₂ q n)| ≤
    (P X q left n - model₀ q n) ^ 2 + (P X q right n - model₂ q n) ^ 2
  generalize P X q left n - model₀ q n = a
  generalize P X q right n - model₂ q n = b
  rcases le_total 0 (a*b) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (a-b)]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (a+b)]

theorem mixed_remainder_of_GRH (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q], 2 ≤ X → 2*q ≤ X →
      2 * |mixedRemainder X q| ≤ energyBudget C X q 0 + energyBudget C X q 2 := by
  obtain ⟨C,hC,he⟩ := projection_energy_of_GRH grh
  exact ⟨C,hC,fun X q _ hx hq => (mixed_energy_le X q).trans
    (add_le_add (he X q hx hq 0 (Nat.zero_le _)) (he X q hx hq 2 hx))⟩

open TwinPrimorialResidual CalibratedTwins

private theorem pair_profile (X q : ℕ) [NeZero q] (f : ℕ → ℝ) (g : ZMod q → ℝ) :
    pair (block X) (P X q f) (fun n => g n) = pair (block X) f (fun n => g n) := by
  unfold pair
  rw [← total X q, ← total X q (fun n => f n * g n)]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = (∑ n ∈ fiber X q a, P X q f n) * g a := by
      rw [sum_mul]
      refine sum_congr rfl fun n hn => ?_
      exact congrArg (fun z => P X q f n * g z) (mem_filter.mp hn).2
    _ = _ := by
      rw [sum_P, sum_mul]
      refine sum_congr rfl fun n hn => ?_
      rw [(mem_filter.mp hn).2]

/-- Keep both marginal terms and the entire signed quadratic term. -/
theorem projected_expansion (X q : ℕ) [NeZero q] :
    pair (block X) (P X q left) (P X q right) / X =
      pair (block X) left (model₂ q) / X + pair (block X) (model₀ q) right / X -
      pair (block X) (model₀ q) (model₂ q) / X + mixedRemainder X q := by
  have h0 : pair (block X) (P X q left) (model₂ q) = pair (block X) left (model₂ q) :=
    pair_profile X q left (fun a => profile q (a+2))
  have h2 : pair (block X) (model₀ q) (P X q right) = pair (block X) (model₀ q) right := by
    simpa only [pair, model₀, mul_comm] using pair_profile X q right (profile q)
  rw [← h0, ← h2, mixedRemainder]
  unfold pair
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  ring

/-- Signed correction with the actual empirical baseline and the full leakage. -/
def corrected (X q : ℕ) [NeZero q] (b : ℕ → ℝ) : ℝ :=
  residual X q b (fun n => b (n+2)) +
    pair (block X) (P X q left) (P X q right) / X - leakage X / X

def rowCost (X : ℕ) (e : ℝ) : ℝ :=
  e * ((∑ n ∈ block X, left n) + (∑ n ∈ block X, right n) + X * e) / X

/-- No approximation to the signed proper-power term is needed. -/
theorem corrected_error (X q : ℕ) [NeZero q] {b : ℕ → ℝ} {e : ℝ}
    (he : 0 ≤ e) (hb : RowError X b e) :
    |corrected X q b - W X| ≤ 2 * rowCost X e := by
  let c := fun n => b (n+2)
  have hh (i : ℕ) (hi : X < i) (hj : i ≤ 2 * X + 2) : |1 - b i - Λ i| ≤ e := by
    rw [show 1 - b i - Λ i = -(b i - (1 - Λ i)) by ring, abs_neg]
    exact hb i hi hj
  have h0 : Close X (complement b) left e := by
    intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    exact hh n hl (by omega)
  have h2 : Close X (complement c) right e := by
    intro n hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    exact hh (n+2) (by omega) (by omega)
  have hp (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ P X q f n :=
    div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)
  have hl : ∀ n, 0 ≤ left n := fun _ => vonMangoldt_nonneg
  have hr : ∀ n, 0 ≤ right n := fun _ => vonMangoldt_nonneg
  have hraw := pair_error X he hl hr h0 h2
  have hproj := pair_error X he (hp left hl) (hp right hr) (contract X q h0) (contract X q h2)
  rw [projected_mass, projected_mass] at hproj
  have heq : corrected X q b - W X =
      ((pair (block X) (complement b) (complement c) - pair (block X) left right) -
       (pair (block X) (P X q (complement b)) (P X q (complement c)) -
        pair (block X) (P X q left) (P X q right))) / X := by
    unfold corrected
    have t := exact_error X q b c (P X q left) (P X q right) 0
    unfold c at t ⊢
    linear_combination t
  rw [heq, abs_div, abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X), rowCost, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add hraw hproj)

/-- A strict one-pair test, even for an incomplete final period. -/
theorem corrected_hit_iff {X q : ℕ} [NeZero q] {b : ℕ → ℝ} {e : ℝ} (hx : 1 < X)
    (he : 0 ≤ e) (hb : RowError X b e) (hs : 2 * rowCost X e < onePair X / 2) :
    onePair X / 2 < corrected X q b ↔ 0 < count (block X) := by
  have hd := abs_lt.mp ((corrected_error X q he hb).trans_lt hs)
  obtain ⟨hl,hu⟩ := primeOnly_count_squeeze hx
  change onePair X * _ ≤ W X at hl
  change W X ≤ _ at hu
  constructor
  · intro h
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero, mul_zero] at hu
    linarith only [hd.2, hu, h]
  · intro h
    have hc : (1:ℝ) ≤ count (block X) := by
      exact_mod_cast (show 1 ≤ count (block X) from h)
    linarith only [hd.1, hl, mul_le_mul_of_nonneg_left hc (onePair_pos hx).le]

open Filter

private theorem rowCost_small {X : ℕ} {C : ℝ} (hx : 16 ≤ X) (hc : 0 ≤ C)
    (hl : 32 * (C+1) ≤ Real.log X) : 2 * rowCost X (C/X) < onePair X / 2 := by
  have hx' : (16:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hb (k : ℕ) (hk : X < k) (hu : k ≤ 2*X+2) : Λ k ≤ 2 * Real.log X := by
    have hk' : 0 < k := by omega
    have hu' : (k:ℝ) ≤ 2*(X:ℝ)+2 := by exact_mod_cast hu
    refine vonMangoldt_le_log.trans ?_
    rw [two_mul, ← Real.log_mul hx0.ne' hx0.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hm (h : ℕ) (hh : h ≤ 2) : ∑ n ∈ block X, Λ (n+h) ≤ X * (2 * Real.log X) := by
    calc
      _ ≤ ∑ _n ∈ block X, 2 * Real.log X := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨ha,hu⟩ := mem_Ioc.mp hn
        exact hb (n+h) (by omega) (by omega)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_block]
  have hm0 : ∑ n ∈ block X, left n ≤ X * (2 * Real.log X) := hm 0 (by decide)
  have hm2 : ∑ n ∈ block X, right n ≤ X * (2 * Real.log X) := hm 2 (by decide)
  have hlog : 0 < Real.log X := by linarith
  have htotal : (∑ n ∈ block X, left n) + (∑ n ∈ block X, right n) + X * (C/X) ≤
      X * (5 * Real.log X) := by
    rw [show (X:ℝ) * (C/X) = C by field_simp]
    linarith only [hm0, hm2, hl, hc, hlog, mul_le_mul_of_nonneg_right hx' hlog.le]
  rw [rowCost, onePair, ← mul_div_assoc, div_right_comm, div_lt_div_iff_of_pos_right hx0]
  calc
    _ ≤ 2 * (C/X * (X * (5 * Real.log X))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htotal (by positivity)) (by norm_num)
    _ = 10 * C * Real.log X := by
      rw [← mul_assoc (C / (X:ℝ)), div_mul_cancel₀ _ hx0.ne']
      ring
    _ < Real.log X ^ 2 / 2 := by
      nlinarith only [mul_pos (show 0 < Real.log X - 20*C by linarith) hlog]

/-- The arithmetic correction makes the band a one-pair test uniformly in q. -/
theorem band_hit_eventually :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
      onePair X / 2 < corrected X q (band X) ↔ 0 < count (block X) := by
  obtain ⟨C,hC,hb⟩ := band_error
  have hg : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, hg.eventually (eventually_ge_atTop (32*(C+1)))]
    with X hx hl
  intro q inst
  exact corrected_hit_iff (by omega) (by positivity) (hb X hx) (rowCost_small hx hC hl)

/-- The remaining assertion is cofinal positivity with this exact correction. -/
theorem twins_iff_band (Q : ℕ → ℕ) [∀ X, NeZero (Q X)] :
    Twins ↔ ∃ᶠ X : ℕ in atTop, onePair X / 2 < corrected X (Q X) (band X) := by
  rw [← count_iff block_covers]
  constructor
  · intro h
    exact (h.and_eventually band_hit_eventually).mono fun X hX => (hX.2 (Q X)).mpr hX.1
  · intro h
    exact (h.and_eventually band_hit_eventually).mono fun X hX => (hX.2 (Q X)).mp hX.1

#print axioms band_hit_eventually
#print axioms twins_iff_band
#print axioms projected_expansion
#print axioms corrected_hit_iff
#print axioms mixed_remainder_of_GRH
#print axioms twisted_error
#print axioms char_parseval
#print axioms shifted_parseval
#print axioms all_class_energy
#print axioms projection_energy_of_GRH

end RiemannResearch.Analysis.PrimorialProjection
