/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CauchyRowTail
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging finite Fejér quadrature over a bandwidth interval

Source: user-provided bandwidth averaging argument, December 3, 2026.
The period integral keeps exactly the diagonal of the finite cosine expansion.
The bandwidth average and rational discretization are for indexed occurrences.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval

namespace RiemannResearch.Analysis.FejerFrequencyGrid

@[fun_prop] theorem continuous_gridKernel (M : ℕ) : Continuous (gridKernel M) := by
  have h : gridKernel M = fun x => (∑ j : Fin M, ∑ k : Fin M,
      Real.cos ((((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (2 * x))) / (M : ℝ) ^ 2 :=
    funext (gridKernel_eq_cosAverage M)
  rw [h]
  fun_prop

theorem gridKernel_even (M : ℕ) (x : ℝ) : gridKernel M (-x) = gridKernel M x := by
  simp only [gridKernel_eq_cosAverage, mul_neg, Real.cos_neg]

/-- Only equal bin indices survive integration over one phase period. -/
theorem gridKernel_period_integral {M : ℕ} (hM : 0 < M) (a : ℝ) :
    (∫ x in a..a + Real.pi, gridKernel M x) = Real.pi / (M : ℝ) := by
  classical
  have periodic : Function.Periodic (gridKernel M) Real.pi := fun x => by
    simpa using gridKernel_add_int_mul_pi M x 1
  rw [periodic.intervalIntegral_add_eq a 0, zero_add]
  let mode (j k : Fin M) (x : ℝ) :=
    Real.cos ((((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (2 * x))
  have hint (j k : Fin M) :
      (∫ x in (0 : ℝ)..Real.pi, mode j k x) = if j = k then Real.pi else 0 := by
    by_cases he : j = k
    · subst k
      simp [mode]
    · let z : ℤ := (j : ℕ) - (k : ℤ)
      have hz : z ≠ 0 := by
        intro h
        apply he
        apply Fin.ext
        dsimp [z] at h
        omega
      have hc : (2 * (z : ℝ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hz)
      have hm : mode j k = fun x => Real.cos ((2 * (z : ℝ)) * x) := by
        funext x
        dsimp [mode, z]
        push_cast
        ring_nf
      rw [if_neg he, hm, intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
      rw [show 2 * (z : ℝ) * Real.pi = (z : ℝ) * (2 * Real.pi) by ring,
        show Real.sin ((z : ℝ) * (2 * Real.pi)) = 0 by
          simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 z]
      simp
  have hi (j k : Fin M) : Continuous (mode j k) := by dsimp [mode]; fun_prop
  have hrow (j : Fin M) : Continuous (fun x => ∑ k, mode j k x) :=
    continuous_finsetSum _ (fun k _ => hi j k)
  simp_rw [gridKernel_eq_cosAverage]
  change (∫ x in (0 : ℝ)..Real.pi, (∑ j, ∑ k, mode j k x) / (M : ℝ) ^ 2) = _
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun j _ => (hrow j).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_finsetSum (fun k _ => (hi _ k).intervalIntegrable ..),
    hint]
  simp [Finset.sum_ite_eq, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hM.ne']

/-- A positive periodic kernel on an interval of length at least a quarter
period has average at most five times the period mean. Extend to a whole number of periods. -/
theorem gridKernel_integral_le_five_mean {M : ℕ} (hM : 0 < M) (a : ℝ)
    {s : ℝ} (hs : Real.pi / 4 ≤ s) :
    (∫ x in a..a + s, gridKernel M x) ≤ 5 * s / (M : ℝ) := by
  let n : ℤ := ⌈s / Real.pi⌉
  have hlo : s ≤ (n : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil _)
  have hhi : (n : ℝ) < s / Real.pi + 1 := Int.ceil_lt_add_one _
  have hn : (n : ℝ) * Real.pi ≤ s + Real.pi := by
    have h := mul_lt_mul_of_pos_right hhi Real.pi_pos
    rw [add_mul, div_mul_cancel₀ _ Real.pi_ne_zero, one_mul] at h
    exact h.le
  have hp : Function.Periodic (gridKernel M) Real.pi := fun x => by
    simpa using gridKernel_add_int_mul_pi M x 1
  have hi := hp.intervalIntegral_add_zsmul_eq n a
    (fun u v => (continuous_gridKernel M).intervalIntegrable u v)
  simp only [zsmul_eq_mul, gridKernel_period_integral hM] at hi
  have hnon : 0 ≤ s := by linarith [Real.pi_pos]
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) (f := gridKernel M)
    (c := a) (a := a) (b := a + s) (d := a + (n : ℝ) * Real.pi)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun x => (gridKernel_mem_unit M hM x).1))
    ((continuous_gridKernel M).intervalIntegrable ..)
  rw [hi] at hmono
  calc
    _ ≤ (n : ℝ) * (Real.pi / (M : ℝ)) := hmono
    _ = ((n : ℝ) * Real.pi) / (M : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hn, hs]) (Nat.cast_nonneg M)

/-- The far phase sweeps at least one quarter of a period. -/
theorem bandwidth_average_gridKernel_le {M : ℕ} (hM : 0 < M) {W d : ℝ}
    (hW : 0 < W) (hd : Real.pi * (M : ℝ) / (2 * W) < |d|) :
    (∫ v in W..2 * W, gridKernel M (v / (M : ℝ) * d / 2)) / W ≤ 5 / (M : ℝ) := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let c := |d| / (2 * (M : ℝ))
  have hd0 : 0 < |d| := lt_trans (by positivity) hd
  have hc : 0 < c := div_pos hd0 (by positivity)
  have hphase (v : ℝ) : gridKernel M (v / (M : ℝ) * d / 2) = gridKernel M (v * c) := by
    rcases le_or_gt 0 d with h | h
    · dsimp [c]
      rw [abs_of_nonneg h]
      congr 1
      ring
    · dsimp [c]
      rw [abs_of_neg h, show v * (-d / (2 * (M : ℝ))) =
        -(v / (M : ℝ) * d / 2) by ring, gridKernel_even]
  simp_rw [hphase]
  have hlen : Real.pi / 4 ≤ W * c := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * W)).mp hd
    dsimp [c]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * (M : ℝ))]
    linarith only [hh]
  have hi := gridKernel_integral_le_five_mean hM (W * c) hlen
  rw [show W * c + W * c = 2 * W * c by ring] at hi
  rw [intervalIntegral.integral_comp_mul_right (gridKernel M) hc.ne', smul_eq_mul,
    inv_mul_eq_div, div_le_iff₀ hW, div_le_iff₀ hc]
  exact hi.trans_eq (by ring)

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.gridKernel_period_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gridKernel_period_integral

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.bandwidth_average_gridKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandwidth_average_gridKernel_le

end RiemannResearch.Analysis.FejerFrequencyGrid

namespace RiemannResearch.Analysis.FejerBandwidthAverage
open FejerFrequencyGrid MontgomeryLocalMass MontgomeryPoisson

/-- Normalized Lebesgue average in the physical bandwidth. -/
def bandwidthMean (W : ℝ) (f : ℝ → ℝ) : ℝ := (∫ v in W..2 * W, f v) / W

/-- Signed quadrature defect for one unweighted difference. -/
def bandwidthDefect (M : ℕ) (d v : ℝ) : ℝ :=
  gridKernel M (v / (M : ℝ) * d / 2) - Real.sinc (v * d / 2) ^ 2

/-- Complete signed surplus of the indexed family at physical bandwidth `v`. -/
def bandwidthSurplus {ι : Type*} [Fintype ι] (t : ι → ℝ) (M : ℕ) (v : ℝ) : ℝ :=
  ∑ i, ∑ j, cauchyWeight (t i - t j) * bandwidthDefect M (t i - t j) v

@[fun_prop] theorem continuous_bandwidthDefect (M : ℕ) (d : ℝ) :
    Continuous (bandwidthDefect M d) := by unfold bandwidthDefect; fun_prop

@[fun_prop] theorem continuous_bandwidthSurplus {ι : Type*} [Fintype ι] (t : ι → ℝ) (M : ℕ) :
    Continuous (bandwidthSurplus t M) := by unfold bandwidthSurplus; fun_prop

theorem bandwidthSurplus_nonneg {ι : Type*} [Fintype ι] (t : ι → ℝ) {M : ℕ}
    (hM : 0 < M) (v : ℝ) : 0 ≤ bandwidthSurplus t M v := by
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hp (d : ℝ) : 0 ≤ bandwidthDefect M d v := by
    have h := (gridKernel_sub_sinc_sq_bounds M hM (v / (M : ℝ) * d / 2)).1
    have he : (M : ℝ) * (v / (M : ℝ) * d / 2) = v * d / 2 := by field_simp [hm]
    simpa only [bandwidthDefect, he] using h
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_nonneg (cauchyWeight_nonneg _) (hp _)))

private theorem mean_const {W : ℝ} (hW : W ≠ 0) (b : ℝ) :
    bandwidthMean W (fun _ => b) = b := by
  rw [bandwidthMean, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hW]
  ring

private theorem mean_mono {W : ℝ} (hW : 0 < W) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ v ∈ Icc W (2 * W), f v ≤ g v) :
    bandwidthMean W f ≤ bandwidthMean W g := by
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on (by linarith : W ≤ 2 * W)
      (hf.intervalIntegrable ..) (hg.intervalIntegrable ..) h) hW.le

private theorem mean_sum {ι : Type*} [Fintype ι] (W : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    bandwidthMean W (fun v => ∑ i, f i v) = ∑ i, bandwidthMean W (f i) := by
  simp only [bandwidthMean, intervalIntegral.integral_finsetSum
    (fun i _ => (hf i).intervalIntegrable ..), div_eq_mul_inv, Finset.sum_mul]

/-- Interchanging the bandwidth integral with the full ordered-pair sum. -/
theorem bandwidthMean_surplus_eq {ι : Type*} [Fintype ι] (t : ι → ℝ) (M : ℕ) (W : ℝ) :
    bandwidthMean W (bandwidthSurplus t M) =
      ∑ i, ∑ j, cauchyWeight (t i - t j) * bandwidthMean W (bandwidthDefect M (t i - t j)) := by
  let f (i j : ι) (v : ℝ) := cauchyWeight (t i - t j) * bandwidthDefect M (t i - t j) v
  have hc (i j : ι) : Continuous (f i j) := continuous_const.mul (continuous_bandwidthDefect ..)
  change bandwidthMean W (fun v => ∑ i, ∑ j, f i j v) = _
  rw [mean_sum W _ (fun i => continuous_finsetSum _ fun j _ => hc i j)]
  simp_rw [mean_sum W _ (hc _)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [bandwidthMean, f, intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem mean_defect_le {M : ℕ} (hM : 0 < M) {W : ℝ} (hW : 0 < W) (d : ℝ) :
    bandwidthMean W (bandwidthDefect M d) ≤
      Real.pi ^ 2 / (12 * (M : ℝ) ^ 2) +
        (if Real.pi * (M : ℝ) / (2 * W) < |d| then 5 / (M : ℝ) else 0) := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases hd : Real.pi * (M : ℝ) / (2 * W) < |d|
  · rw [if_pos hd]
    have h := mean_mono hW (continuous_bandwidthDefect M d)
      (g := fun v => gridKernel M (v / (M : ℝ) * d / 2)) (by fun_prop)
      (fun v _ => sub_le_self _ (sq_nonneg _))
    exact h.trans ((bandwidth_average_gridKernel_le hM hW hd).trans
      (le_add_of_nonneg_left (by positivity)))
  · rw [if_neg hd, add_zero, ← mean_const hW.ne' (Real.pi ^ 2 / (12 * (M : ℝ) ^ 2))]
    apply mean_mono hW (continuous_bandwidthDefect M d) continuous_const
    intro v hv
    have hbd := (le_div_iff₀ (by positivity : 0 < 2 * W)).mp (le_of_not_gt hd)
    have hv0 : 0 ≤ v := hW.le.trans hv.1
    have hprod := mul_le_mul_of_nonneg_right hv.2 (abs_nonneg d)
    have hangle : |v / (M : ℝ) * d / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_mul, abs_div, abs_of_nonneg hv0, abs_of_pos hm]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div, div_div,
        div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith only [hbd, hprod]
    have hs := (gridKernel_sub_sinc_sq_half_pi_bounds M hM _ hangle).2
    have he : (M : ℝ) * (v / (M : ℝ) * d / 2) = v * d / 2 := by field_simp [hm.ne']
    simpa only [bandwidthDefect, he] using hs

/-- The averaged surplus has an explicit coefficient linear in the starting bandwidth. -/
theorem bandwidthMean_surplus_le {ι : Type*} [Fintype ι] (t : ι → ℝ) {M : ℕ}
    (hM : 0 < M) {W : ℝ} (hW : 1 ≤ W) {L : ℝ}
    (hrow : ∀ y, (∑ j, cauchyWeight (y - t j)) ≤ L) :
    bandwidthMean W (bandwidthSurplus t M) ≤
      (Fintype.card ι : ℝ) * L / (M : ℝ) ^ 2 * (Real.pi ^ 2 / 12 + (200 / Real.pi) * W) := by
  classical
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let a := Real.pi ^ 2 / (12 * (M : ℝ) ^ 2)
  let b := 5 / (M : ℝ)
  let D := Real.pi * (M : ℝ) / (2 * W)
  have hD : 0 < D := by dsimp [D]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have row (i : ι) :
      (∑ j, cauchyWeight (t i - t j) * bandwidthMean W (bandwidthDefect M (t i - t j))) ≤
        a * L + b * (20 * L / D) := by
    calc
      _ ≤ ∑ j, (a * cauchyWeight (t i - t j) +
          b * (if D < |t i - t j| then cauchyWeight (t i - t j) else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        have h := mul_le_mul_of_nonneg_left (mean_defect_le hM hW0 (t i - t j))
          (cauchyWeight_nonneg (t i - t j))
        change _ ≤ cauchyWeight (t i - t j) * (a + (if D < |t i - t j| then b else 0)) at h
        apply h.trans_eq
        split_ifs <;> ring
      _ = a * (∑ j, cauchyWeight (t i - t j)) +
          b * (∑ j, if D < |t i - t j| then cauchyWeight (t i - t j) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hrow (t i)) ha)
        (mul_le_mul_of_nonneg_left
          ((cauchy_row_tail_le t hrow (t i) hD).trans (min_le_right ..)) hb)
  rw [bandwidthMean_surplus_eq]
  calc
    _ ≤ ∑ _i : ι, (a * L + b * (20 * L / D)) := Finset.sum_le_sum (fun i _ => row i)
    _ = (Fintype.card ι : ℝ) * (a * L + b * (20 * L / D)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
      dsimp [a, b, D]
      field_simp [hm.ne', Real.pi_ne_zero, hW0.ne']
      ring

/-- One bandwidth attains the average bound, including the equality case. -/
theorem exists_bandwidth_surplus_le {ι : Type*} [Fintype ι] (t : ι → ℝ) {M : ℕ}
    (hM : 0 < M) {W : ℝ} (hW : 1 ≤ W) {L : ℝ}
    (hrow : ∀ y, (∑ j, cauchyWeight (y - t j)) ≤ L) :
    ∃ v ∈ Icc W (2 * W), bandwidthSurplus t M v ≤
      (Fintype.card ι : ℝ) * L / (M : ℝ) ^ 2 * (Real.pi ^ 2 / 12 + (200 / Real.pi) * W) := by
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith : W ≤ 2 * W))
    (continuous_bandwidthSurplus t M).continuousOn
  refine ⟨v, hv, le_trans ?_ (bandwidthMean_surplus_le t hM hW hrow)⟩
  rw [← mean_const hW0.ne' (bandwidthSurplus t M v)]
  exact mean_mono hW0 continuous_const (continuous_bandwidthSurplus t M) (fun u hu => hmin hu)

private theorem abs_pair_sum_le {ι : Type*} [Fintype ι] (f : ι → ι → ℝ)
    {b : ℝ} (h : ∀ i j, |f i j| ≤ b) :
    |∑ i, ∑ j, f i j| ≤ (Fintype.card ι : ℝ) ^ 2 * b := by
  calc
    _ ≤ ∑ i, |∑ j, f i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ _j : ι, b := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

private theorem gridKernel_bandwidth_lipschitz {M : ℕ} (hM : 0 < M) (u v d : ℝ) :
    |gridKernel M (u / (M : ℝ) * d / 2) - gridKernel M (v / (M : ℝ) * d / 2)| ≤ |u - v| * |d| := by
  let tap (j k : Fin M) (s : ℝ) := Real.cos
    ((((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (2 * (s / (M : ℝ) * d / 2)))
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have h (j k : Fin M) : |tap j k u - tap j k v| ≤ |u - v| * |d| := by
    have hj : ((j : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
    have hk : ((k : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast k.isLt
    have hj0 : 0 ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk0 : 0 ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdiff : |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| ≤ (M : ℝ) :=
      abs_le.mpr ⟨by linarith only [hk, hj0], by linarith only [hj, hk0]⟩
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [show (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (2 * (u / (M : ℝ) * d / 2)) -
          (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (2 * (v / (M : ℝ) * d / 2)) =
          ((((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) / (M : ℝ)) * ((u - v) * d) by ring,
      abs_mul, abs_div, abs_of_pos hm, abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one hm).mpr hdiff)
      (mul_nonneg (abs_nonneg (u - v)) (abs_nonneg d))
  simp only [gridKernel_eq_cosAverage]
  change |(∑ j, ∑ k, tap j k u) / (M : ℝ) ^ 2 - (∑ j, ∑ k, tap j k v) / (M : ℝ) ^ 2| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (M : ℝ)), div_le_iff₀ (by positivity)]
  have H := abs_pair_sum_le (fun j k : Fin M => tap j k u - tap j k v) h
  simpa only [Finset.sum_sub_distrib, Fintype.card_fin, mul_comm ((M : ℝ) ^ 2)] using H

private theorem sinc_unit_integral (x : ℝ) :
    Real.sinc x = ∫ s in (0 : ℝ)..1, Real.cos (x * s) := by
  by_cases hx : x = 0
  · subst x
    simp
  · rw [Real.sinc_of_ne_zero hx, intervalIntegral.integral_comp_mul_left Real.cos hx,
      integral_cos, mul_one, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
    ring

private theorem sinc_abs_sub_le (x y : ℝ) : |Real.sinc x - Real.sinc y| ≤ |x - y| := by
  have hc (v : ℝ) : Continuous (fun s => Real.cos (v * s)) := by fun_prop
  rw [sinc_unit_integral x, sinc_unit_integral y, ← intervalIntegral.integral_sub
    ((hc x).intervalIntegrable ..) ((hc y).intervalIntegrable ..)]
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0 : ℝ) ≤ 1)).trans
  calc
    _ ≤ ∫ _s in (0 : ℝ)..1, |x - y| := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (((hc x).sub (hc y)).abs.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      intro s hs
      apply (Real.abs_cos_sub_cos_le _ _).trans
      rw [← sub_mul, abs_mul, abs_of_nonneg hs.1]
      simpa using mul_le_mul_of_nonneg_left hs.2 (abs_nonneg (x - y))
    _ = _ := by simp

/-- A global modulus in physical bandwidth independent of the ordinate diameter. -/
theorem bandwidthSurplus_abs_sub_le {ι : Type*} [Fintype ι] (t : ι → ℝ) {M : ℕ}
    (hM : 0 < M) (u v : ℝ) :
    |bandwidthSurplus t M u - bandwidthSurplus t M v| ≤ 2 * (Fintype.card ι : ℝ) ^ 2 * |u - v| := by
  have hsinc (d : ℝ) :
      |Real.sinc (u * d / 2) ^ 2 - Real.sinc (v * d / 2) ^ 2| ≤ |u - v| * |d| := by
    let x := u * d / 2
    let y := v * d / 2
    have hs : |Real.sinc x + Real.sinc y| ≤ 2 :=
      (abs_add_le ..).trans ((add_le_add (Real.abs_sinc_le_one x) (Real.abs_sinc_le_one y)).trans_eq
        (by norm_num))
    have H := mul_le_mul (sinc_abs_sub_le x y) hs (abs_nonneg _) (abs_nonneg _)
    calc
      _ = |(Real.sinc x - Real.sinc y) * (Real.sinc x + Real.sinc y)| := by dsimp [x,y]; ring_nf
      _ ≤ |x - y| * 2 := by simpa only [abs_mul] using H
      _ = _ := by
        rw [show x - y = (u - v) * d / 2 by dsimp [x,y]; ring, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
  have hp (d : ℝ) :
      |cauchyWeight d * bandwidthDefect M d u - cauchyWeight d * bandwidthDefect M d v| ≤
        2 * |u - v| := by
    have hw := cauchyWeight_nonneg d
    have hwd : cauchyWeight d * |d| ≤ 1 := by
      rw [cauchyWeight, div_mul_eq_mul_div, div_le_one (by positivity : 0 < 4 + d ^ 2)]
      nlinarith only [sq_nonneg (|d| - 2), sq_abs d]
    have hdef : |bandwidthDefect M d u - bandwidthDefect M d v| ≤ 2 * (|u - v| * |d|) := by
      unfold bandwidthDefect
      rw [show gridKernel M (u / (M : ℝ) * d / 2) - Real.sinc (u * d / 2) ^ 2 -
          (gridKernel M (v / (M : ℝ) * d / 2) - Real.sinc (v * d / 2) ^ 2) =
          (gridKernel M (u / (M : ℝ) * d / 2) - gridKernel M (v / (M : ℝ) * d / 2)) -
          (Real.sinc (u * d / 2) ^ 2 - Real.sinc (v * d / 2) ^ 2) by ring]
      rw [sub_eq_add_neg (gridKernel M (u / (M : ℝ) * d / 2) - gridKernel M (v / (M : ℝ) * d / 2))]
      apply (abs_add_le ..).trans
      rw [abs_neg]
      exact (add_le_add (gridKernel_bandwidth_lipschitz hM u v d) (hsinc d)).trans_eq (by ring)
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ cauchyWeight d * (2 * (|u - v| * |d|)) := mul_le_mul_of_nonneg_left hdef hw
      _ = (2 * |u - v|) * (cauchyWeight d * |d|) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hwd (by positivity : 0 ≤ 2 * |u - v|)
  have h := abs_pair_sum_le (fun i j => cauchyWeight (t i - t j) * bandwidthDefect M (t i - t j) u -
      cauchyWeight (t i - t j) * bandwidthDefect M (t i - t j) v) (fun i j => hp (t i - t j))
  simp only [Finset.sum_sub_distrib] at h
  change |bandwidthSurplus t M u - bandwidthSurplus t M v| ≤ _ at h
  exact h.trans_eq (by ring)

/-- Integer numerators whose denominator-`q` bandwidth lies in the closed interval. -/
def rationalBandwidthGrid (W : ℝ) (q : ℕ) : Finset ℤ :=
  Finset.Icc ⌈W * (q : ℝ)⌉ ⌊(2 * W) * (q : ℝ)⌋

theorem mem_rationalBandwidthGrid_iff {W : ℝ} {q : ℕ} (hq : 0 < q) (k : ℤ) :
    k ∈ rationalBandwidthGrid W q ↔ (k : ℝ) / (q : ℝ) ∈ Icc W (2 * W) := by
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  simp only [rationalBandwidthGrid, Finset.mem_Icc, Int.ceil_le, Int.le_floor, Set.mem_Icc,
    le_div_iff₀ hqr, div_le_iff₀ hqr]

/-- Round down at the upper boundary and clamp to the first admissible numerator
at the lower boundary. Both endpoints may be irrational. -/
theorem exists_mem_rationalBandwidthGrid_near {W v : ℝ} (hW : 1 ≤ W)
    (hv : v ∈ Icc W (2 * W)) {q : ℕ} (hq : 0 < q) :
    ∃ k ∈ rationalBandwidthGrid W q, |(k : ℝ) / (q : ℝ) - v| ≤ 1 / (q : ℝ) := by
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hlen : 1 ≤ W * (q : ℝ) := by
    simpa using mul_le_mul hW hq1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ W)
  have hl := mul_le_mul_of_nonneg_right hv.1 hq0.le
  have hr := mul_le_mul_of_nonneg_right hv.2 hq0.le
  let k := max ⌈W * (q : ℝ)⌉ ⌊v * (q : ℝ)⌋
  have hcap : (⌈W * (q : ℝ)⌉ : ℝ) ≤ (2 * W) * (q : ℝ) := by
    linarith only [Int.ceil_lt_add_one (W * (q : ℝ)), hlen]
  refine ⟨k, ?_, ?_⟩
  · apply Finset.mem_Icc.mpr
    refine ⟨le_max_left .., max_le (Int.le_floor.mpr hcap) (Int.floor_le_floor hr)⟩
  · have hlow : v * (q : ℝ) - 1 ≤ (k : ℝ) := by
      have H : (⌊v * (q : ℝ)⌋ : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (le_max_right .. : ⌊v * (q : ℝ)⌋ ≤ k)
      linarith only [H, Int.lt_floor_add_one (v * (q : ℝ))]
    have hhigh : (k : ℝ) ≤ v * (q : ℝ) + 1 := by
      dsimp [k]
      rw [Int.cast_max]
      exact max_le (by linarith only [hl, Int.ceil_lt_add_one (W * (q : ℝ))])
        (by linarith only [Int.floor_le (v * (q : ℝ))])
    rw [show (k : ℝ) / (q : ℝ) - v = ((k : ℝ) - v * (q : ℝ)) / (q : ℝ) by field_simp [hq0.ne'],
      abs_div, abs_of_pos hq0]
    apply div_le_div_of_nonneg_right _ hq0.le
    exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hhigh]⟩

/-- Finite rational selection with a diameter-independent additive allowance. -/
theorem exists_rational_bandwidth_surplus_le {ι : Type*} [Fintype ι] (t : ι → ℝ) {M q : ℕ}
    (hM : 0 < M) (hq : 0 < q) {W : ℝ} (hW : 1 ≤ W) {L : ℝ}
    (hrow : ∀ y, (∑ j, cauchyWeight (y - t j)) ≤ L) :
    ∃ k ∈ rationalBandwidthGrid W q, bandwidthSurplus t M ((k : ℝ) / (q : ℝ)) ≤
      (Fintype.card ι : ℝ) * L / (M : ℝ) ^ 2 * (Real.pi ^ 2 / 12 + (200 / Real.pi) * W) +
        2 * (Fintype.card ι : ℝ) ^ 2 / (q : ℝ) := by
  obtain ⟨v, hv, hbound⟩ := exists_bandwidth_surplus_le t hM hW hrow
  obtain ⟨k, hk, hdist⟩ := exists_mem_rationalBandwidthGrid_near hW hv hq
  have h := (le_abs_self _).trans (bandwidthSurplus_abs_sub_le t hM ((k : ℝ) / (q : ℝ)) v)
  have hslack := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * (Fintype.card ι : ℝ) ^ 2)
  rw [mul_one_div] at hslack
  refine ⟨k, hk, ?_⟩
  linarith only [h, hslack, hbound]

/--
info: 'RiemannResearch.Analysis.FejerBandwidthAverage.bandwidthMean_surplus_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandwidthMean_surplus_le

/--
info: 'RiemannResearch.Analysis.FejerBandwidthAverage.exists_rational_bandwidth_surplus_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_rational_bandwidth_surplus_le

end RiemannResearch.Analysis.FejerBandwidthAverage
