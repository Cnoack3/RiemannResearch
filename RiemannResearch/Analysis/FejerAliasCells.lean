/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alias-cell control of finite Fejér quadrature

Source: user-provided argument, December 3, 2026.
Differences are assigned to half-open cells centered at integer multiples of
`2*pi/h`. A uniform Cauchy row bound controls every translated cell. The
finite family may repeat ordinates, so analytic multiplicity is preserved.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.FejerAliasCells

open MontgomeryPoisson MontgomeryLocalMass FejerFrequencyGrid

/-- The half-open cell convention includes the left endpoint and excludes
the right endpoint. -/
def aliasIndex (h d : ℝ) : ℤ := Int.floor (h*d/(2*Real.pi) + 1/2)

/-- Difference from the center of the assigned alias cell. -/
def aliasResidual (h d : ℝ) : ℝ :=
  d - 2*Real.pi*(aliasIndex h d : ℝ)/h

theorem alias_half_angle (h d : ℝ) :
    |h*d/2 - (aliasIndex h d : ℝ)*Real.pi| ≤ Real.pi/2 := by
  have hl := Int.floor_le (h*d/(2*Real.pi) + (1:ℝ)/2)
  have hu := Int.lt_floor_add_one (h*d/(2*Real.pi) + (1:ℝ)/2)
  change (aliasIndex h d : ℝ) ≤ _ at hl
  change _ < (aliasIndex h d : ℝ) + 1 at hu
  have hlo := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2*Real.pi)
  have hup := mul_lt_mul_of_pos_right hu (by positivity : 0 < 2*Real.pi)
  have he : (h*d/(2*Real.pi) + (1:ℝ)/2)*(2*Real.pi) = h*d+Real.pi := by
    field_simp
  rw [he] at hlo hup
  apply abs_le.mpr
  constructor <;> linarith only [hlo, hup]

theorem alias_residual_angle {h : ℝ} (hh : h ≠ 0) (d : ℝ) :
    h * aliasResidual h d / 2 =
      h*d/2 - (aliasIndex h d : ℝ)*Real.pi := by
  unfold aliasResidual
  field_simp [hh]

theorem alias_residual_mem {h : ℝ} (hh : 0 < h) (d : ℝ) :
    |aliasResidual h d| ≤ Real.pi/h := by
  have ha := alias_half_angle h d
  rw [← alias_residual_angle hh.ne' d, abs_div, abs_mul,
    abs_of_pos hh, abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
  apply (le_div_iff₀ hh).mpr
  linarith only [ha]

theorem alias_separation {h d : ℝ} (hk : aliasIndex h d ≠ 0) :
    Real.pi^2 * (aliasIndex h d : ℝ)^2 ≤ h^2*d^2 := by
  let k := aliasIndex h d
  have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by
    rcases lt_or_gt_of_ne hk with hn | hp
    · have hz : k ≤ -1 := by dsimp [k]; omega
      have hr : (k:ℝ) ≤ -1 := by exact_mod_cast hz
      rw [abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)]
      linarith
    · have hz : 1 ≤ k := by dsimp [k]; omega
      have hr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hz
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (k:ℝ))]
      exact hr
  have ha := alias_half_angle h d
  have hc : |(k:ℝ)*Real.pi| ≤ |h*d/2| + Real.pi/2 := by
    have ht := abs_add_le (h*d/2) (-(h*d/2 - (k:ℝ)*Real.pi))
    rw [show h*d/2 + -(h*d/2 - (k:ℝ)*Real.pi) = (k:ℝ)*Real.pi by ring,
      abs_neg] at ht
    exact ht.trans (add_le_add le_rfl ha)
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hc
  have hd : Real.pi*|(k:ℝ)| ≤ |h*d| := by
    have hp := mul_le_mul_of_nonneg_left hk1 Real.pi_pos.le
    nlinarith only [hc, hp]
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ Real.pi*|(k:ℝ)|) hd
  simpa only [← sq, mul_pow, sq_abs, k] using hs

/-- The original Cauchy factor suppresses the noncentral aliases. -/
theorem cauchyWeight_alias_le {h d : ℝ} (hh : 0 < h)
    (hk : aliasIndex h d ≠ 0) :
    cauchyWeight d ≤
      4*h^2/(Real.pi^2*(aliasIndex h d : ℝ)^2) := by
  have hkr : (aliasIndex h d : ℝ) ≠ 0 := by exact_mod_cast hk
  have hs := alias_separation hk
  unfold cauchyWeight
  apply (div_le_div_iff₀ (by positivity)
    (by positivity : 0 < Real.pi^2*(aliasIndex h d : ℝ)^2)).mpr
  nlinarith only [hs, sq_nonneg h]

/-- A convenient summable majorant; its finite sum costs at most sixteen. -/
theorem inv_sq_le_half_envelope (k : ℤ) (hk : k ≠ 0) :
    1/(k:ℝ)^2 ≤ inverseSquareEnvelope k / 2 := by
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hn : 1 ≤ k.natAbs := by
    have hn0 : k.natAbs ≠ 0 := by simpa using hk
    omega
  have hnr : (1:ℝ) ≤ (k.natAbs:ℝ) := by exact_mod_cast hn
  have hs : (k.natAbs:ℝ)^2 = (k:ℝ)^2 := by
    cases k <;> simp <;> ring
  unfold inverseSquareEnvelope
  rw [show (8:ℝ)/(1+(k.natAbs:ℝ))^2/2 =
    4/(1+(k.natAbs:ℝ))^2 by ring]
  apply (div_le_div_iff₀ (by positivity : 0<(k:ℝ)^2) (by positivity)).mpr
  nlinarith only [hs, hnr, sq_nonneg ((k.natAbs:ℝ)-1)]

theorem finite_envelope_sum_le (s : Finset ℤ) :
    (∑ k ∈ s, inverseSquareEnvelope k) ≤ 32 := by
  exact (summable_inverseSquareEnvelope.sum_le_tsum s
    (fun k _ => inverseSquareEnvelope_nonneg k)).trans tsum_inverseSquareEnvelope_le

/-- Each translated alias kernel is dominated by a uniform Cauchy row.
The condition W ≥ 1 is the only bandwidth restriction. -/
theorem gridKernel_le_cauchy_residual {M : ℕ} (hM : 0 < M)
    {W : ℝ} (hW : 1 ≤ W) (r : ℝ)
    (hr : |W/(M:ℝ)*r/2| ≤ Real.pi/2) :
    gridKernel M (W/(M:ℝ)*r/2) ≤
      (1 + Real.pi^2/4)*cauchyWeight r := by
  have hk := gridKernel_mem_unit M hM (W/(M:ℝ)*r/2)
  have hs := gridKernel_mul_sq_le M hM W r hr
  have hw2 : 1 ≤ W^2 := by nlinarith only [hW, sq_nonneg (W-1)]
  have hm := mul_le_mul_of_nonneg_right hw2
    (mul_nonneg (sq_nonneg r) hk.1)
  have hs' : r^2*gridKernel M (W/(M:ℝ)*r/2) ≤ Real.pi^2 := by
    nlinarith only [hm, hs]
  unfold cauchyWeight
  rw [show (1+Real.pi^2/4)*(4/(4+r^2)) =
    (4+Real.pi^2)/(4+r^2) by ring]
  apply (le_div_iff₀ (by positivity : 0<4+r^2)).mpr
  nlinarith only [hk.2, hs']

/-- Pointwise decomposition into a central surplus and a summable
noncentral alias envelope. -/
theorem grid_surplus_pointwise_le {M : ℕ} (hM : 0 < M)
    {W : ℝ} (hW : 1 ≤ W) (d : ℝ) :
    cauchyWeight d *
        (gridKernel M (W/(M:ℝ)*d/2)-Real.sinc (W*d/2)^2) ≤
      (Real.pi^2/(12*(M:ℝ)^2))*cauchyWeight d +
      ((4+Real.pi^2)/(2*Real.pi^2))*(W/(M:ℝ))^2 *
        inverseSquareEnvelope (aliasIndex (W/(M:ℝ)) d) *
          cauchyWeight (aliasResidual (W/(M:ℝ)) d) := by
  let h : ℝ := W/(M:ℝ)
  let k := aliasIndex h d
  let r := aliasResidual h d
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hh : 0 < h := div_pos hw hm
  have hc0 : 0 ≤ cauchyWeight d := by unfold cauchyWeight; positivity
  have hr0 : 0 ≤ cauchyWeight r := by unfold cauchyWeight; positivity
  have he0 := inverseSquareEnvelope_nonneg k
  have hangle : |h*r/2| ≤ Real.pi/2 := by
    dsimp [r]
    rw [alias_residual_angle hh.ne']
    exact alias_half_angle h d
  have hphase : (M:ℝ)*(W/(M:ℝ)*d/2)=W*d/2 := by field_simp [hm.ne']
  by_cases hk0 : k = 0
  · have ha : |h*d/2| ≤ Real.pi/2 := by
      have ha := alias_half_angle h d
      change |h*d/2-(k:ℝ)*Real.pi| ≤ Real.pi/2 at ha
      simpa only [hk0, Int.cast_zero, zero_mul, sub_zero] using ha
    have hs := (gridKernel_sub_sinc_sq_half_pi_bounds M hM
      (W/(M:ℝ)*d/2) ha).2
    rw [hphase] at hs
    have he := mul_le_mul_of_nonneg_left hs hc0
    change _ ≤ _ + ((4+Real.pi^2)/(2*Real.pi^2))*h^2*
      inverseSquareEnvelope k*cauchyWeight r
    have hnon : 0 ≤ ((4+Real.pi^2)/(2*Real.pi^2))*h^2*
        inverseSquareEnvelope k*cauchyWeight r := by positivity
    nlinarith only [he, hnon]
  · have hweight := cauchyWeight_alias_le hh hk0
    have hkernel := gridKernel_le_cauchy_residual hM hW r hangle
    have hperiod : gridKernel M (h*d/2) = gridKernel M (h*r/2) := by
      rw [show h*d/2 = h*r/2+(k:ℝ)*Real.pi by
        dsimp [r, k]
        rw [alias_residual_angle hh.ne']
        ring]
      exact gridKernel_add_int_mul_pi M (h*r/2) k
    have hinv := inv_sq_le_half_envelope k hk0
    have hkn : 0 ≤ gridKernel M (h*r/2) := (gridKernel_mem_unit M hM _).1
    change _ ≤ _ + ((4+Real.pi^2)/(2*Real.pi^2))*h^2*
      inverseSquareEnvelope k*cauchyWeight r
    calc
      _ ≤ cauchyWeight d * gridKernel M (h*d/2) := by
        dsimp [h]
        nlinarith only [mul_nonneg hc0 (sq_nonneg (Real.sinc (W*d/2)))]
      _ = cauchyWeight d * gridKernel M (h*r/2) := by rw [hperiod]
      _ ≤ (4*h^2/(Real.pi^2*(k:ℝ)^2)) *
          ((1+Real.pi^2/4)*cauchyWeight r) :=
        mul_le_mul hweight hkernel hkn (by positivity)
      _ = (4*h^2/Real.pi^2*(1+Real.pi^2/4)*cauchyWeight r) *
          (1/(k:ℝ)^2) := by ring
      _ ≤ (4*h^2/Real.pi^2*(1+Real.pi^2/4)*cauchyWeight r) *
          (inverseSquareEnvelope k/2) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((4+Real.pi^2)/(2*Real.pi^2))*h^2*
          inverseSquareEnvelope k*cauchyWeight r := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- A finite selection of translated aliases is bounded by the complete
summable envelope. No separation or injectivity of t is required. -/
theorem alias_row_sum_le {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (h y L : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ z : ℝ, (∑ j, cauchyWeight (z-t j)) ≤ L) :
    (∑ j, inverseSquareEnvelope (aliasIndex h (y-t j)) *
      cauchyWeight (aliasResidual h (y-t j))) ≤ 32*L := by
  classical
  let keys := Finset.univ.image (fun j : ι => aliasIndex h (y-t j))
  have hkey (j : ι) : aliasIndex h (y-t j) ∈ keys :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hp (j : ι) :
      inverseSquareEnvelope (aliasIndex h (y-t j)) *
        cauchyWeight (aliasResidual h (y-t j)) ≤
      ∑ k ∈ keys, inverseSquareEnvelope k *
        cauchyWeight (y-2*Real.pi*(k:ℝ)/h-t j) := by
    have he : aliasResidual h (y-t j) =
        y-2*Real.pi*(aliasIndex h (y-t j):ℝ)/h-t j := by
      unfold aliasResidual
      ring
    rw [he]
    exact Finset.single_le_sum
      (f := fun k : ℤ => inverseSquareEnvelope k *
        cauchyWeight (y-2*Real.pi*(k:ℝ)/h-t j))
      (fun k _ => mul_nonneg (inverseSquareEnvelope_nonneg k)
        (by unfold cauchyWeight; positivity)) (hkey j)
  calc
    _ ≤ ∑ j : ι, ∑ k ∈ keys, inverseSquareEnvelope k *
        cauchyWeight (y-2*Real.pi*(k:ℝ)/h-t j) :=
      Finset.sum_le_sum (fun j _ => hp j)
    _ = ∑ k ∈ keys, inverseSquareEnvelope k *
        (∑ j : ι, cauchyWeight (y-2*Real.pi*(k:ℝ)/h-t j)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ k ∈ keys, inverseSquareEnvelope k * L :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
        (hrow (y-2*Real.pi*(k:ℝ)/h)) (inverseSquareEnvelope_nonneg k))
    _ = (∑ k ∈ keys, inverseSquareEnvelope k)*L := by rw [Finset.sum_mul]
    _ ≤ 32*L := mul_le_mul_of_nonneg_right (finite_envelope_sum_le keys) hL

/-- Diameter-free finite Fejér surplus from a uniform Cauchy row bound. -/
theorem grid_surplus_sum_le {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {M : ℕ} (hM : 0 < M) {W : ℝ} (hW : 1 ≤ W)
    (L : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ y, (∑ j, cauchyWeight (y-t j)) ≤ L) :
    (∑ i, ∑ j, cauchyWeight (t i-t j) *
      (gridKernel M (W/(M:ℝ)*(t i-t j)/2) -
        Real.sinc (W*(t i-t j)/2)^2)) ≤
      (Fintype.card ι:ℝ)*L/(M:ℝ)^2 *
        (Real.pi^2/12 + 16*(4+Real.pi^2)/Real.pi^2*W^2) := by
  classical
  let a : ℝ := Real.pi^2/(12*(M:ℝ)^2)
  let b : ℝ := (4+Real.pi^2)/(2*Real.pi^2)*(W/(M:ℝ))^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hrow' (i : ι) :
      (∑ j, cauchyWeight (t i-t j) *
        (gridKernel M (W/(M:ℝ)*(t i-t j)/2) -
          Real.sinc (W*(t i-t j)/2)^2)) ≤ a*L+b*(32*L) := by
    calc
      _ ≤ ∑ j, (a*cauchyWeight (t i-t j) +
          b*(inverseSquareEnvelope (aliasIndex (W/(M:ℝ)) (t i-t j)) *
            cauchyWeight (aliasResidual (W/(M:ℝ)) (t i-t j)))) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [a, b, mul_assoc] using grid_surplus_pointwise_le hM hW (t i-t j)
      _ = a*(∑ j, cauchyWeight (t i-t j)) +
          b*(∑ j, inverseSquareEnvelope (aliasIndex (W/(M:ℝ)) (t i-t j)) *
            cauchyWeight (aliasResidual (W/(M:ℝ)) (t i-t j))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a*L+b*(32*L) := add_le_add
        (mul_le_mul_of_nonneg_left (hrow (t i)) ha)
        (mul_le_mul_of_nonneg_left
          (alias_row_sum_le t (W/(M:ℝ)) (t i) L hL hrow) hb)
  calc
    _ ≤ ∑ _i : ι, (a*L+b*(32*L)) := Finset.sum_le_sum (fun i _ => hrow' i)
    _ = (Fintype.card ι:ℝ)*(a*L+b*(32*L)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by dsimp [a, b]; ring


/-- Central-cell contribution, bounded by the complete zero-frequency
Cauchy energy. Analytic multiplicities may be represented by repeated indices. -/
theorem central_surplus_sum_le {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {M : ℕ} (hM : 0 < M) (W : ℝ) :
    (∑ i, ∑ j, if aliasIndex (W/(M:ℝ)) (t i-t j) = 0 then
      cauchyWeight (t i-t j) *
        (gridKernel M (W/(M:ℝ)*(t i-t j)/2) -
          Real.sinc (W*(t i-t j)/2)^2) else 0) ≤
      Real.pi^2/(12*(M:ℝ)^2) * (∑ i, ∑ j, cauchyWeight (t i-t j)) := by
  classical
  have hm : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ cauchyWeight (t i-t j) := by unfold cauchyWeight; positivity
  split_ifs with hk
  · have ha := alias_half_angle (W/(M:ℝ)) (t i-t j)
    rw [hk, Int.cast_zero, zero_mul, sub_zero] at ha
    have hs := (gridKernel_sub_sinc_sq_half_pi_bounds M hM
      (W/(M:ℝ)*(t i-t j)/2) ha).2
    rw [show (M:ℝ)*(W/(M:ℝ)*(t i-t j)/2) = W*(t i-t j)/2 by
      field_simp [hm]] at hs
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hs hw
  · positivity

/--
info: 'RiemannResearch.Analysis.FejerAliasCells.central_surplus_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms central_surplus_sum_le

/--
info: 'RiemannResearch.Analysis.FejerAliasCells.grid_surplus_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grid_surplus_sum_le

end RiemannResearch.Analysis.FejerAliasCells
