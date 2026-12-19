/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiProbeSum
import RiemannResearch.Analysis.SuzukiEntropy
import RiemannResearch.Analysis.SuzukiTailMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete densities for the logarithmic probes

The coefficient motivating the probes is Suzuki's γ, see
https://arxiv.org/html/2612.17242v1 (2.13) and §7.2. Here the model
is a exp(2t), with arbitrary nonnegative amplitude a. We derive both
pieces of the density, including the contribution of the last unit
interval, and sum tests of a common positive function. The logarithmic
lower bounds still need analytic input for the actual coefficient.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.SuzukiTailMass

def probeModel (a t : ℝ) : ℝ := a * Real.exp (2 * t)

def probeRadius (a T t : ℝ) : ℝ :=
  Real.sqrt (Real.exp T ^ 2 + probeModel a t ^ 2)

def probeWeight (a T t : ℝ) : ℝ := (1 - probeModel a t / probeRadius a T t) / 2

def probeCore (a T t : ℝ) : ℝ :=
  probeModel a t * Real.exp T ^ 2 / probeRadius a T t ^ 3

def probeEnd (a T t : ℝ) : ℝ := (T - t) * probeCore a T t + probeWeight a T t

/-- On the positive half-line, the negative derivative of the tapered weight,
up to the two corners. Values after the terminal time are zero. -/
def probeDensity (a T t : ℝ) : ℝ :=
  if t ≤ T - 1 then probeCore a T t else if t ≤ T then probeEnd a T t else 0

theorem radius_pos (a T t : ℝ) : 0 < probeRadius a T t := by
  unfold probeRadius
  positivity

theorem radius_sq (a T t : ℝ) :
    probeRadius a T t ^ 2 = Real.exp T ^ 2 + probeModel a t ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem weight_derivative (a T t : ℝ) :
    HasDerivAt (probeWeight a T) (-probeCore a T t) t := by
  have hg : HasDerivAt (probeModel a) (2 * probeModel a t) t := by
    unfold probeModel
    apply (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp.const_mul a).congr_deriv
    ring
  have hd : HasDerivAt (probeRadius a T)
      ((2 * probeModel a t ^ 2) / probeRadius a T t) t := by
    have h := ((hg.fun_pow 2).const_add (Real.exp T ^ 2)).sqrt (by positivity)
    unfold probeRadius
    apply h.congr_deriv
    norm_num
    <;> ring
  have hpos := radius_pos a T t
  have h := ((hg.fun_div hd hpos.ne').const_sub (1 : ℝ)).div_const (2 : ℝ)
  unfold probeWeight probeCore
  apply h.congr_deriv
  field_simp
  have hs := radius_sq a T t
  grind

theorem end_derivative (a T t : ℝ) :
    HasDerivAt (fun u => (T - u) * probeWeight a T u) (-probeEnd a T t) t := by
  apply (((hasDerivAt_id' t).const_sub T).mul (weight_derivative a T t)).congr_deriv
  unfold probeEnd
  ring

private theorem piece_integral {u v : ℝ} {w m : ℝ → ℝ} (hu : u ≤ v)
    (h : ∀ t, HasDerivAt w (-m t) t) (hc : Continuous m) :
    IntegrableOn m (Set.Ioc u v) ∧ (∫ t in Set.Ioc u v, m t) = w u - w v := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
    (hc.intervalIntegrable _ _), ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := w) (f' := fun t => -m t) (a := u) (b := v)
    (fun t _ => h t) (hc.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hu, integral_neg] at he
  linarith

theorem density_mass {T X : ℝ} (a : ℝ) (ht : 1 ≤ T) (hx : T ≤ X) :
    IntegrableOn (probeDensity a T) (Set.Ioc 0 X) ∧
    (∫ t in Set.Ioc 0 X, probeDensity a T t) = probeWeight a T 0 := by
  have hg : Continuous (probeModel a) := by unfold probeModel; fun_prop
  have hd : Continuous (probeRadius a T) :=
    (continuous_const.add (hg.pow 2)).sqrt
  have hc : Continuous (probeCore a T) :=
    (hg.mul continuous_const).div (hd.pow 3) (fun t => pow_ne_zero _ (radius_pos a T t).ne')
  have hw : Continuous (probeWeight a T) :=
    (continuous_const.sub (hg.div hd (fun t => (radius_pos a T t).ne'))).div_const _
  have he : Continuous (probeEnd a T) :=
    ((continuous_const.sub continuous_id').mul hc).add hw
  have h0 : 0 ≤ T - 1 := by linarith
  have h1 : T - 1 ≤ T := by linarith
  obtain ⟨il, el⟩ := piece_integral h0 (weight_derivative a T) hc
  obtain ⟨ir, er⟩ := piece_integral h1 (end_derivative a T) he
  have hl : Set.EqOn (probeDensity a T) (probeCore a T) (Set.Ioc 0 (T - 1)) :=
    fun t h => if_pos h.2
  have hr : Set.EqOn (probeDensity a T) (probeEnd a T) (Set.Ioc (T - 1) T) := by
    intro t h
    simp only [probeDensity, if_neg (not_le.mpr h.1), if_pos h.2]
  have hz : Set.EqOn (probeDensity a T) (fun _ => 0) (Set.Ioc T X) := by
    intro t h
    simp only [probeDensity, if_neg (not_le.mpr (h1.trans_lt h.1)), if_neg (not_le.mpr h.1)]
  have i1 := il.congr_fun hl.symm measurableSet_Ioc
  have i2 := ir.congr_fun hr.symm measurableSet_Ioc
  have i3 : IntegrableOn (probeDensity a T) (Set.Ioc T X) :=
    (integrableOn_zero).congr_fun hz.symm measurableSet_Ioc
  rw [← Set.Ioc_union_Ioc_eq_Ioc (h0.trans h1) hx, ← Set.Ioc_union_Ioc_eq_Ioc h0 h1]
  refine ⟨(i1.union i2).union i3, ?_⟩
  have hdis : Disjoint (Set.Ioc 0 (T - 1) ∪ Set.Ioc (T - 1) T) (Set.Ioc T X) := by
    rw [Set.Ioc_union_Ioc_eq_Ioc h0 h1]
    exact Set.disjoint_left.mpr fun _ h k => k.1.not_ge h.2
  rw [setIntegral_union hdis
      measurableSet_Ioc (i1.union i2) i3,
    setIntegral_union (Set.disjoint_left.mpr fun _ h k => k.1.not_ge h.2) measurableSet_Ioc i1 i2,
    setIntegral_congr_fun measurableSet_Ioc hl, setIntegral_congr_fun measurableSet_Ioc hr,
    setIntegral_congr_fun measurableSet_Ioc hz, el, er, integral_zero]
  ring

theorem density_bounds {a : ℝ} (ha : 0 ≤ a) (T t : ℝ) :
    0 ≤ probeDensity a T t ∧
    probeDensity a T t ≤ probeCore a T t + (if T < t + 1 ∧ t ≤ T then 1 else 0) := by
  have hd := radius_pos a T t
  have hg : 0 ≤ probeModel a t := mul_nonneg ha (Real.exp_pos _).le
  have hgd : probeModel a t ≤ probeRadius a T t := by
    nlinarith only [radius_sq a T t, sq_nonneg (Real.exp T), hd, hg]
  have hw : 0 ≤ probeWeight a T t ∧ probeWeight a T t ≤ 1 := by
    unfold probeWeight
    constructor <;> linarith [(div_le_one hd).mpr hgd, div_nonneg hg hd.le]
  have hc : 0 ≤ probeCore a T t := by unfold probeCore; positivity
  unfold probeDensity
  split
  · exact ⟨hc, le_add_of_nonneg_right (by split <;> norm_num)⟩
  next h =>
    split
    next k =>
      rw [if_pos (show T < t + 1 ∧ t ≤ T from ⟨by linarith, k⟩)]
      unfold probeEnd
      exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr k) hc) hw.1,
        add_le_add (mul_le_of_le_one_left hc (by linarith)) hw.2⟩
    next k =>
      rw [if_neg (fun z => k z.2), add_zero]
      exact ⟨le_rfl, hc⟩

theorem density_overlap {a : ℝ} (ha : 0 ≤ a) (K t : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, probeDensity a (K + i) t ≤ 5 :=
  probe_overlap (t := t) (K := K) (D := fun i => probeRadius a (K+i) t)
    (mul_nonneg ha (Real.exp_pos (2*t)).le : 0 ≤ probeModel a t)
    (fun _ _ => radius_pos _ _ _) (fun _ _ => radius_sq _ _ _)
    (fun i _ => (density_bounds ha (K+i) t).2)

theorem density_deficit {a T X : ℝ} (ht : 2 ≤ T)
    (hat : 2 * a ≤ T) (hx : T ≤ X) :
    1 / 4 ≤ (∫ t in Set.Ioc 0 X, probeDensity a T t) ∧
    1 / 2 - (∫ t in Set.Ioc 0 X, probeDensity a T t) ≤ 1 / T := by
  rw [(density_mass a (by linarith : 1 ≤ T) hx).2]
  have hp := radius_pos a T 0
  have hy : Real.exp T ≤ probeRadius a T 0 := by
    nlinarith [radius_sq a T 0, sq_nonneg (probeModel a 0), Real.exp_pos T]
  have he : (1 + T/2)^2 ≤ Real.exp T := by
    rw [show Real.exp T = Real.exp (T/2) ^ 2 by
      rw [sq, ← Real.exp_add]; ring_nf]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (T/2)]) 2
  unfold probeWeight
  rw [show probeModel a 0 = a by simp [probeModel]]
  have h1 : a / probeRadius a T 0 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp (by norm_num)]
    nlinarith
  have h2 : a / probeRadius a T 0 ≤ 2 / T := by
    rw [div_le_div_iff₀ hp (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hat (show 0 ≤ T by linarith)]
  constructor <;> linarith [show 2 / T = 2 * (1 / T) by ring]

/-- Only the logarithmic lower estimates and integrability of the
weighted data remain to be supplied. The density conditions are derived. -/
theorem density_sum_floor {a K X B : ℝ} {N : ℕ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hK : 2 ≤ K) (hak : 2 * a ≤ K) (hx : K + N ≤ X) (hb : 0 ≤ B)
    (hf : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 X), 0 < f t)
    (hi : IntegrableOn f (Set.Ioc 0 X))
    (hj : ∀ i : ℕ, i < N → IntegrableOn
      (fun t => probeDensity a (K+i) t * Real.log (f t)) (Set.Ioc 0 X))
    (hk : ∀ i : ℕ, i < N → IntegrableOn
      (fun t => probeDensity a (K+i) t * f t) (Set.Ioc 0 X))
    (hl : ∀ i : ℕ, i < N → -Real.log (K+i) / 2 - B ≤
      ∫ t in Set.Ioc 0 X, probeDensity a (K+i) t * Real.log (f t)) :
    Real.exp (-(4*(B+1))) / 20 * (Real.log (K+N) - Real.log K) ≤
      ∫ t in Set.Ioc 0 X, f t := by
  have ht (i : ℕ) : 2 ≤ K + i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hat (i : ℕ) : 2 * a ≤ K + i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hu (i : ℕ) (h : i < N) : K + i ≤ X :=
    (add_le_add_right (Nat.cast_le.mpr h.le) K).trans hx
  have hd (i : ℕ) (h : i < N) := density_deficit (ht i) (hat i) (hu i h)
  apply probe_sum_floor (w := fun i => probeDensity a (K+i)) (by linarith) hf hi
    (fun i _ => Filter.Eventually.of_forall fun t => (density_bounds ha (K+i) t).1)
    (fun i h => (density_mass a (by linarith [ht i]) (hu i h)).1) hj hk
    (fun i h => (hd i h).1)
  · exact fun i h => normalize_probe (by linarith [ht i]) (hd i h).1 (hd i h).2 hb (hl i h)
  · exact Filter.Eventually.of_forall fun t => density_overlap ha K t N

open Zeta23 ActualZeroOrdinate

theorem density_mul {a T X : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a) (ht : 1 ≤ T) (hx : T ≤ X)
    (hf : IntegrableOn f (Set.Ioc 0 X)) :
    IntegrableOn (fun t => probeDensity a T t * f t) (Set.Ioc 0 X) := by
  apply Integrable.bdd_mul (c := 5) hf (density_mass a ht hx).1.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (density_bounds ha T t).1]
  simpa using density_overlap ha T t 1

theorem density_restrict {a T X : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a) (ht : 1 ≤ T) (hx : T ≤ X)
    (hf : IntegrableOn f (Set.Ioc 0 X)) :
    (∫ t in Set.Ioc 0 X, probeDensity a T t * f t) =
      ∫ t in Set.Ioc 0 T, probeDensity a T t * f t := by
  have hi := density_mul ha ht hx hf
  have h0 : 0 ≤ T := by linarith
  have hz : Set.EqOn (fun t => probeDensity a T t * f t) (fun _ => 0) (Set.Ioc T X) := by
    intro t h
    simp only [probeDensity, if_neg (show ¬ t ≤ T - 1 by linarith [h.1]),
      if_neg (not_le.mpr h.1), zero_mul]
  rw [← Set.Ioc_union_Ioc_eq_Ioc h0 hx, setIntegral_union
    (Set.disjoint_left.mpr fun _ h k => k.1.not_ge h.2) measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc le_rfl hx)) (hi.mono_set (Set.Ioc_subset_Ioc h0 le_rfl)),
    setIntegral_congr_fun measurableSet_Ioc hz, integral_zero, add_zero]

/-- Finite inputs at one scale. The calibration uses only the initial
potential and the model integral. -/
structure DensityTest (a T B H : ℝ) (γ c d w r : ℝ → ℝ) : Prop where
  flow : WeightedProbe (Real.exp T) 0 T c d γ w (probeDensity a T) (probeModel a) r
  comparison : repeatedProduct H (Real.exp T) ≤ c T
  finite : IntegrableOn (fun t =>
    probeDensity a T t * t - (Real.exp T * r t - 2 * w t * probeModel a t)) (Set.Ioc 0 T)
  calibration : potential c d w (probeModel a) 0 +
    (∫ t in Set.Ioc 0 T, probeDensity a T t * t -
      (Real.exp T * r t - 2 * w t * probeModel a t)) ≤ 2 * T + Real.log T / 2 + B

/-- Keep the same zero, cutoff and coefficient at every scale. -/
theorem collision_density_floor {a K X B H : ℝ} {N : ℕ} {ρ : ℂ} {γ : ℝ → ℝ}
    (ha : 0 ≤ a) (hK : 2 ≤ K) (hak : 2 * a ≤ K) (hx : K + N ≤ X)
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (tests : ∀ i : ℕ, i < N → ∃ c d w r, DensityTest a (K+i) B H γ c d w r)
    (hg : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 X), 0 < γ t)
    (hi : IntegrableOn (fun t => γ t * Real.exp (-probeModel a t - t)) (Set.Ioc 0 X))
    (hl : IntegrableOn (fun t => Real.log (γ t * Real.exp (-probeModel a t - t)))
      (Set.Ioc 0 X)) :
    Real.exp (-(4 * (max 0 (B + Real.log (ρ.im ^ 2)) + 1))) / 20 *
      (Real.log (K+N) - Real.log K) ≤
      ∫ t in Set.Ioc 0 X, γ t * Real.exp (-probeModel a t - t) := by
  have ht (i : ℕ) : 1 ≤ K + i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hu (i : ℕ) (h : i < N) : K + i ≤ X :=
    (add_le_add_right (Nat.cast_le.mpr h.le) K).trans hx
  apply density_sum_floor ha hK hak hx (le_max_left _ _) (hg.mono fun _ h =>
    mul_pos h (Real.exp_pos _)) hi
    (fun i h => density_mul ha (ht i) (hu i h) hl)
    (fun i h => density_mul ha (ht i) (hu i h) hi)
  intro i h
  obtain ⟨c, d, w, r, p⟩ := tests i h
  rw [density_restrict ha (ht i) (hu i h) hl]
  exact le_trans (sub_le_sub_left (le_max_right _ _) _)
    (p.flow.single_log hρ hm p.comparison p.finite p.calibration)

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.weight_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weight_derivative

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.end_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms end_derivative

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.density_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_mass

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.density_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_overlap

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.density_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_deficit

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.density_sum_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_sum_floor

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.collision_density_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_density_floor

end RiemannResearch.Analysis.SuzukiTailMass
