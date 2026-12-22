import RiemannResearch.Analysis.DyadicTentMultiplier
import RiemannResearch.Analysis.LogarithmicFejerKernel

/-!
# Exact circle mass for the dyadic tent multiplier

The normalized d-fold box convolution has d(M-1)+1 slots including
both endpoints. Its pairwise square differences retain the full surplus
in the mass bound of DyadicTentMultiplier.normalized_bounds.
-/

noncomputable section

open Finset MeasureTheory AddCircle
open RiemannResearch.Analysis.FractionalFejer (Circle₁ polynomial correlation integral_cosine_power)

namespace RiemannResearch.Analysis.DyadicCircleMass

def slots (M d : ℕ) := range (d * (M - 1) + 1)

def weight (M : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | d + 1 => fun k => ∑ i ∈ slots M d, ∑ j ∈ range M,
      if i + j = k then weight M d i / (M : ℝ) else 0

def phase (t : Circle₁) : ℂ := fourier 1 t

theorem weight_nonneg (M d k : ℕ) : 0 ≤ weight M d k := by
  induction d generalizing k with
  | zero => by_cases h : k = 0 <;> simp [weight, h]
  | succ d ih =>
    rw [weight]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      by split <;> first | exact div_nonneg (ih i) (Nat.cast_nonneg M) | exact le_rfl

theorem phase_pow (t : Circle₁) (j : ℕ) : phase t ^ j = fourier (j : ℤ) t := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add, phase]

theorem synthesis (M d : ℕ) (t : Circle₁) :
    polynomial (slots M d) (weight M d) t =
      ((∑ j ∈ range M, phase t ^ j) / (M : ℂ)) ^ d := by
  induction d with
  | zero => simp [polynomial, weight, slots]
  | succ d ih =>
    rw [pow_succ, ← ih]
    have hmem (i : ℕ) (hi : i ∈ slots M d) (j : ℕ) (hj : j ∈ range M) :
        i + j ∈ slots M (d+1) := by
      simp only [slots, mem_range, Nat.succ_mul] at hi hj ⊢
      omega
    unfold polynomial
    simp only [weight, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
      Complex.ofReal_div, Complex.ofReal_natCast, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm, Finset.sum_div, mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [sum_ite_eq, if_pos (hmem i hi j hj), Nat.cast_add, fourier_add, phase_pow]
    ring

theorem weight_sum {M : ℕ} (hM : 0 < M) (d : ℕ) :
    ∑ i ∈ slots M d, weight M d i = 1 := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := synthesis M d 0
  apply Complex.ofReal_injective
  simpa [polynomial, phase, hm] using h

theorem kernel_eq (M d : ℕ) (t : Circle₁) :
    DyadicTentMultiplier.kernel phase M d t =
      ‖polynomial (slots M d) (weight M d) t‖ ^ 2 := by
  rw [DyadicTentMultiplier.kernel, synthesis, norm_pow, norm_div,
    Complex.norm_natCast, ← pow_mul, Nat.mul_comm d]

theorem mode (M d h : ℕ) :
    (∫ t : Circle₁, (fourier (h : ℤ) t).re * DyadicTentMultiplier.kernel phase M d t
      ∂haarAddCircle) = correlation (slots M d) (weight M d) h := by
  simp_rw [kernel_eq]
  exact integral_cosine_power _ _ _

theorem mode_nonneg (M d h : ℕ) :
    0 ≤ ∫ t : Circle₁, (fourier (h : ℤ) t).re * DyadicTentMultiplier.kernel phase M d t
      ∂haarAddCircle := by
  rw [mode, correlation]
  apply sum_nonneg
  intro i _
  split
  · exact mul_nonneg (weight_nonneg _ _ _) (weight_nonneg _ _ _)
  · exact le_rfl

theorem mode_vanish {M d h : ℕ} (hh : d * (M - 1) < h) :
    (∫ t : Circle₁, (fourier (h : ℤ) t).re * DyadicTentMultiplier.kernel phase M d t
      ∂haarAddCircle) = 0 := by
  rw [mode, correlation]
  apply sum_eq_zero
  intro i _
  exact if_neg (by simp only [slots, mem_range]; omega)

theorem mass (M d : ℕ) :
    (∫ t : Circle₁, DyadicTentMultiplier.kernel phase M d t ∂haarAddCircle) =
      ∑ i ∈ slots M d, weight M d i ^ 2 := by
  have h : (∫ t : Circle₁, DyadicTentMultiplier.kernel phase M d t ∂haarAddCircle) =
      correlation (slots M d) (weight M d) 0 := by simpa using mode M d 0
  rw [h, correlation]
  exact sum_congr rfl fun i hi => by simp [hi, sq]

theorem mass_surplus {M : ℕ} (hM : 0 < M) (d : ℕ) :
    2 * (((d * (M - 1) + 1 : ℕ) : ℝ) *
      (∫ t : Circle₁, DyadicTentMultiplier.kernel phase M d t ∂haarAddCircle) - 1) =
      ∑ i ∈ slots M d, ∑ j ∈ slots M d, (weight M d i - weight M d j) ^ 2 := by
  rw [mass]
  have hs := weight_sum hM d
  let a := weight M d
  let S := slots M d
  have row (i : ℕ) : ∑ j ∈ S, (a i - a j) ^ 2 =
      (S.card : ℝ) * a i ^ 2 - 2 * a i + ∑ j ∈ S, a j ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum]
    rw [show ∑ j ∈ S, a j = 1 from hs, mul_one]
  change 2 * (((d * (M - 1) + 1 : ℕ) : ℝ) * (∑ i ∈ S, a i ^ 2) - 1) =
    ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2
  simp_rw [row]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul,
    show ∑ j ∈ S, a j = 1 from hs, show S.card = d * (M - 1) + 1 from card_range _]
  ring

theorem mass_lower {M : ℕ} (hM : 0 < M) (d : ℕ) :
    1 ≤ ((d * (M - 1) + 1 : ℕ) : ℝ) *
      ∫ t : Circle₁, DyadicTentMultiplier.kernel phase M d t ∂haarAddCircle := by
  have h := mass_surplus hM d
  have hn : 0 ≤ ∑ i ∈ slots M d, ∑ j ∈ slots M d,
      (weight M d i - weight M d j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.mode_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mode_nonneg

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.mode_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mode_vanish

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weight_nonneg

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.phase_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms phase_pow

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.synthesis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms synthesis

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weight_sum

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.kernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_eq

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mode

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.mass_surplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass_surplus

/--
info: 'RiemannResearch.Analysis.DyadicCircleMass.mass_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass_lower

end RiemannResearch.Analysis.DyadicCircleMass
