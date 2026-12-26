/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoPrimitiveGap
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Analysis.Fourier.ZMod
import RiemannResearch.Analysis.LargeSieve.Multiplicative

/-!
# Character inversion and parity in the fixed-height gap-two trace

The row here is unnormalised. Divide by φ(h) for the transform in paper-2471.
Reflection uses a conjugation condition on the input, proved below for finite
real-weighted Mangoldt moments. No zero-sum estimate is assumed in the inversion.
-/

open Finset
open scoped ComplexConjugate

noncomputable section
namespace RiemannResearch.Analysis.ParetoCharacterTrace
open ParetoFourierTwins

variable {h : ℕ} [NeZero h]

abbrev Char (h : ℕ) := DirichletCharacter ℂ h

def tau (χ : Char h) : ℂ := gaussSum χ⁻¹ ZMod.stdAddChar

def row (c : Char h → ℂ) (a : ZMod h) : ℂ :=
  ∑ χ : Char h, χ a * tau χ * c χ

theorem orth {x : ZMod h} (hx : IsUnit x) (y : ZMod h) :
    ∑ χ : Char h, χ⁻¹ x * χ y = if x = y then (h.totient:ℂ) else 0 := by
  obtain ⟨u,rfl⟩ := hx
  simpa [MulChar.inv_apply] using
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit y

theorem recover (a : (ZMod h)ˣ) {b : ZMod h} (hb : IsUnit b) :
    row (fun χ => χ b) a = (h.totient : ℂ) * ZMod.stdAddChar ((a:ZMod h)*b) := by
  have ht (χ : Char h) :
      χ (a:ZMod h) * tau χ = ∑ r : ZMod h, χ⁻¹ r * ZMod.stdAddChar ((a:ZMod h)*r) := by
    simpa [gaussSum, tau, AddChar.mulShift_apply, mul_comm] using
      (gaussSum_mulShift_eq χ⁻¹ ZMod.stdAddChar a).symm
  have hi (r : ZMod h) :
      ∑ χ : Char h, χ⁻¹ r * χ b = if r = b then (h.totient:ℂ) else 0 := by
    by_cases hr : IsUnit r
    · exact orth hr b
    · have hne : r ≠ b := fun he => hr (he.symm ▸ hb)
      simp [MulChar.map_nonunit, hr, hne]
  unfold row
  simp_rw [ht, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ r : ZMod h, (if r = b then (h.totient:ℂ) else 0) *
        ZMod.stdAddChar ((a:ZMod h)*r) := by
      refine sum_congr rfl fun r _ => ?_
      rw [← hi r, sum_mul]
      refine sum_congr rfl fun χ _ => ?_
      ring
    _ = _ := by simp [ite_mul]

def moments (I : Finset ℕ) (w : ℕ → ℝ) (χ : Char h) :=
  ∑ n ∈ I, χ n * ((w n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

theorem pareto_recover (a : (ZMod h)ˣ) {I : Finset ℕ} {N : ℕ}
    (w : ℕ → ℝ) (hi : ∀ n ∈ I, 0 < n ∧ n ≤ N ∧ n.Coprime h) :
    row (moments (h := h) I w) (a : ZMod h) =
      (h.totient : ℂ) * ∑ n ∈ I,
        ZMod.stdAddChar ((a:ZMod h)*(n:ZMod h)) * ((w n * mangoldt N n : ℝ) : ℂ) := by
  simp only [row, moments, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu,hc⟩ := hi n hn
  have hr := recover a ((ZMod.isUnit_iff_coprime n h).mpr hc)
  rw [mangoldt_exact hl hu, ← mul_assoc, ← hr, row, sum_mul]
  exact sum_congr rfl fun χ _ => (mul_assoc _ _ _).symm

theorem inv_conj (χ : Char h) (r : ZMod h) : χ⁻¹ r = conj (χ r) := by
  by_cases hr : IsUnit r
  · obtain ⟨u,rfl⟩ := hr
    have hv : ‖χ (u:ZMod h)‖ = 1 := by simp
    have hm : χ (u:ZMod h) * conj (χ (u:ZMod h)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
      norm_num
    rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]
    exact inv_eq_of_mul_eq_one_right hm
  · rw [MulChar.map_nonunit _ hr, MulChar.map_nonunit _ hr, map_zero]

theorem add_conj (r : ZMod h) :
    conj (ZMod.stdAddChar r) = ZMod.stdAddChar (-r) := by
  change conj (ZMod.toCircle r : ℂ) = (ZMod.toCircle (-r) : ℂ)
  rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

theorem tau_conj (χ : Char h) : conj (tau χ) = χ⁻¹ (-1) * tau χ⁻¹ := by
  have ht := gaussSum_mulShift_eq χ ZMod.stdAddChar (-1 : (ZMod h)ˣ)
  have hh (r : ZMod h) : conj (χ⁻¹ r) = χ r := by rw [← inv_conj, inv_inv]
  simp only [tau, inv_inv, gaussSum, map_sum, map_mul, add_conj, hh]
  simpa [gaussSum, AddChar.mulShift_apply] using ht

theorem reflect (c : Char h → ℂ) (hc : ∀ χ, c χ⁻¹ = conj (c χ)) (a : ZMod h) :
    row c (-a) = conj (row c a) := by
  rw [row, row, map_sum]
  refine Fintype.sum_equiv (Equiv.inv (Char h)) _ _ fun χ => ?_
  change χ (-a) * tau χ * c χ = conj (χ⁻¹ a * tau χ⁻¹ * c χ⁻¹)
  rw [map_mul, map_mul, ← inv_conj, tau_conj, ← hc, inv_inv,
    show -a = (-1:ZMod h)*a by simp, map_mul]
  ring


/-- +1 and −1 restrictions on the actual characters. -/
def sector (c : Char h → ℂ) (s : ℂ) (a : ZMod h) : ℂ :=
  ∑ χ : Char h, ((1 + s * χ (-1)) / 2) * (χ a * tau χ * c χ)

theorem parity_projection (c : Char h → ℂ) (s : ℂ) (a : ZMod h) :
    sector c s a = (row c a + s * row c (-a))/2 := by
  rw [sector, row, row, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun χ _ => ?_
  rw [show -a = (-1 : ZMod h)*a by simp, map_mul]
  ring

omit [NeZero h] in
theorem sign_square (χ : Char h) : χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hh : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by
    have hh' : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    linear_combination hh'
  exact (mul_eq_zero.mp hh).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

open Classical in
theorem signed_sector (c : Char h → ℂ) {s : ℂ} (hs : s = 1 ∨ s = -1) (a : ZMod h) :
    sector c s a =
      ∑ χ : Char h, if χ (-1) = s then χ a * tau χ * c χ else 0 := by
  classical
  refine sum_congr rfl fun χ _ => ?_
  rcases hs with rfl|rfl <;> rcases sign_square χ with e|e <;> norm_num [e]

theorem mixed_cancel (c : Char h → ℂ) (hc : ∀ χ, c χ⁻¹ = conj (c χ)) (a : ZMod h) :
    sector c 1 a * conj (sector c (-1) a) +
      sector c (-1) a * conj (sector c 1 a) = 0 := by
  rw [parity_projection, parity_projection, reflect c hc]
  simp only [map_div₀, map_add, map_mul, map_neg, map_one, map_ofNat, starRingEnd_self_apply]
  ring

theorem even_recovery (c : Char h → ℂ) (hc : ∀ χ, c χ⁻¹ = conj (c χ)) (a : ZMod h) :
    2 * (sector c 1 a * conj (sector c 1 a)) =
      row c a * conj (row c a) + ((row c a)^2 + (row c (-a))^2)/2 := by
  rw [parity_projection, reflect c hc]
  simp only [map_div₀, map_add, map_mul, map_one, map_ofNat, starRingEnd_self_apply]
  ring

theorem odd_recovery (c : Char h → ℂ) (hc : ∀ χ, c χ⁻¹ = conj (c χ)) (a : ZMod h) :
    2 * (sector c (-1) a * conj (sector c (-1) a)) =
      row c a * conj (row c a) - ((row c a)^2 + (row c (-a))^2)/2 := by
  rw [parity_projection, reflect c hc]
  simp only [map_div₀, map_add, map_mul, map_one, map_neg, map_ofNat, starRingEnd_self_apply]
  ring

theorem moments_conj (I : Finset ℕ) (w : ℕ → ℝ) (χ : Char h) :
    moments I w χ⁻¹ = conj (moments I w χ) := by
  simp only [moments, map_sum, map_mul, inv_conj, Complex.conj_ofReal]

theorem tau_energy :
    (∑ χ : Char h, ‖tau χ‖^2) = (h.totient:ℝ)^2 := by
  have ht := Erdos768LS.orthogonality_sum h (fun x => ZMod.stdAddChar x)
  have hn (x : ZMod h) : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    have hy : (ZMod.toCircle x : ℂ) ∈ Metric.sphere (0:ℂ) 1 :=
      (ZMod.toCircle x).property
    simpa only [Metric.mem_sphere, dist_zero_right] using hy
  simpa [tau, gaussSum, hn, ZMod.card_units_eq_totient, pow_two] using ht

open Classical in
theorem char_dot (χ ψ : Char h) :
    (∑ a : (ZMod h)ˣ, χ a * conj (ψ a)) =
      if χ = ψ then (h.totient:ℂ) else 0 := by
  classical
  split
  next he =>
    subst ψ
    have hh (a : (ZMod h)ˣ) : χ a * conj (χ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp
    simp [hh, ZMod.card_units_eq_totient]
  next he =>
    have ht : χ * ψ⁻¹ ≠ 1 := fun e => he (mul_inv_eq_one.mp e)
    calc
      _ = ∑ a : (ZMod h)ˣ, (χ * ψ⁻¹) a := by simp only [MulChar.mul_apply, inv_conj]
      _ = ∑ a : ZMod h, (χ * ψ⁻¹) a := by
        rw [← sum_subset (subset_univ (univ.image (fun a : (ZMod h)ˣ => (a : ZMod h))))]
        · rw [sum_image]
          exact fun x _ y _ hxy => Units.ext hxy
        · intro a _ ha
          apply MulChar.map_nonunit
          rintro ⟨u,rfl⟩
          exact ha (mem_image.mpr ⟨u,mem_univ _,rfl⟩)
      _ = 0 := MulChar.sum_eq_zero_of_ne_one ht


theorem row_parseval (c : Char h → ℂ) :
    ∑ a : (ZMod h)ˣ, ‖row c a‖^2 =
      (h.totient : ℝ) * ∑ χ : Char h, ‖tau χ * c χ‖^2 := by
  classical
  let v : Char h → ℂ := fun χ => tau χ * c χ
  have hrow (a : (ZMod h)ˣ) : row c a = ∑ χ : Char h, χ a * v χ := by
    simp only [row, v, mul_assoc]
  have hh : (∑ a : (ZMod h)ˣ, row c a * conj (row c a)) =
      (h.totient:ℂ) * ∑ χ : Char h, v χ * conj (v χ) := by
    simp only [hrow, map_sum, map_mul, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [sum_comm]
    calc
      _ = ∑ ψ : Char h, (∑ a : (ZMod h)ˣ, χ a * conj (ψ a)) *
          (v χ * conj (v ψ)) := by
        refine sum_congr rfl fun ψ _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun a _ => by ring
      _ = _ := by simp [char_dot, ite_mul]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, v] using hh

/-- A uniform error on the character side controls the mean square
of the normalised additive transform without a loss of dimension. -/
theorem row_error (c d : Char h → ℂ) (ε : ℝ)
    (hb : ∀ χ, ‖c χ - d χ‖ ≤ ε) :
    (∑ a : (ZMod h)ˣ, ‖row c a - row d a‖^2) ≤ (h.totient : ℝ)^3 * ε^2 := by
  have he (a : (ZMod h)ˣ) :
      row c a - row d a = row (fun χ => c χ - d χ) a := by
    simp only [row, mul_sub, sum_sub_distrib]
  simp_rw [he]
  rw [row_parseval]
  calc
    _ ≤ (h.totient : ℝ) * ∑ χ : Char h, ‖tau χ‖^2 * ε^2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb χ) 2) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, tau_energy]; ring

/--
info: 'RiemannResearch.Analysis.ParetoCharacterTrace.pareto_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pareto_recover

/--
info: 'RiemannResearch.Analysis.ParetoCharacterTrace.mixed_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixed_cancel

/--
info: 'RiemannResearch.Analysis.ParetoCharacterTrace.even_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms even_recovery

/--
info: 'RiemannResearch.Analysis.ParetoCharacterTrace.odd_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms odd_recovery

/--
info: 'RiemannResearch.Analysis.ParetoCharacterTrace.row_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_error

end RiemannResearch.Analysis.ParetoCharacterTrace
end
