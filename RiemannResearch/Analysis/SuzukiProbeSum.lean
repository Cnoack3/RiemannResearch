/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiEntropy
import RiemannResearch.Analysis.SuzukiTailMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the weighted logarithmic tests

Companion to SuzukiEntropy.lean. The motivating coefficient and its
primitive are from M. Suzuki, https://arxiv.org/html/2612.17242v1,
(2.13) and §7.2. The finite estimates here apply to any positive density.
A rational increment controls the main weight and a step increment
controls the cutoff derivative. No smoothness of the density is required.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Zeta23
namespace RiemannResearch.Analysis.SuzukiTailMass

/-- A rational primitive for the overlap estimate at fixed g. -/
def probeRamp (g y : ℝ) : ℝ := y / (g + y)

theorem ramp_step {g y u D : ℝ} (hg : 0 ≤ g) (hy : 0 < y)
    (hu : 2 * y ≤ u) (hd : 0 < D) (hs : D ^ 2 = y ^ 2 + g ^ 2) :
    g * y ^ 2 / D ^ 3 ≤ 4 * (probeRamp g u - probeRamp g y) := by
  have hu' : 0 < u := by linarith
  have hdy : y ≤ D := by nlinarith [sq_nonneg g]
  have hsq : (g + y) ^ 2 ≤ 2 * D ^ 2 := by nlinarith [sq_nonneg (g - y)]
  have h1 : y * (g + y) ^ 2 ≤ 2 * D ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsq hy.le,
      mul_le_mul_of_nonneg_right hdy (sq_nonneg D)]
  have h2 : y * (g + u) ≤ 2 * (u - y) * (g + y) := by
    linarith only [mul_nonneg hg hy.le, mul_le_mul_of_nonneg_right hu hg,
      mul_le_mul_of_nonneg_right hu hy.le]
  calc
    _ ≤ 2 * g * y / (g + y) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hg hy.le)]
    _ ≤ _ := by
      unfold probeRamp
      have he : u / (g + u) - y / (g + y) =
          g * (u - y) / ((g + u)*(g + y)) := by field_simp; ring
      rw [he, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h2 (mul_nonneg hg
        (show 0 ≤ g + y by positivity))]

/-- The last unit interval contributes at most one over all probes. -/
def probeStep (T t : ℝ) : ℝ := if t + 1 ≤ T then 1 else 0

def probeEnvelope (g t T : ℝ) : ℝ :=
  4 * probeRamp g (Real.exp T) + probeStep T t

theorem envelope_bounds {g : ℝ} (hg : 0 ≤ g) (t T : ℝ) :
    0 ≤ probeEnvelope g t T ∧ probeEnvelope g t T ≤ 5 := by
  have h : Real.exp T / (g + Real.exp T) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  unfold probeEnvelope probeRamp probeStep
  split <;> constructor <;> first | positivity | linarith

theorem envelope_step {g t T D v : ℝ} (hg : 0 ≤ g) (hd : 0 < D)
    (hs : D ^ 2 = Real.exp T ^ 2 + g ^ 2)
    (hv : v ≤ g * Real.exp T ^ 2 / D ^ 3 + (if T < t + 1 ∧ t ≤ T then 1 else 0)) :
    v ≤ probeEnvelope g t (T + 1) - probeEnvelope g t T := by
  have hu : 2 * Real.exp T ≤ Real.exp (T + 1) := by
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  have he := ramp_step hg (Real.exp_pos T) hu hd hs
  have hcut : (if T < t + 1 ∧ t ≤ T then (1 : ℝ) else 0) =
      probeStep (T + 1) t - probeStep T t := by
    unfold probeStep
    split_ifs <;> grind
  unfold probeEnvelope
  linarith only [hv, hcut, he]

theorem probe_overlap {g t K : ℝ} {v D : ℕ → ℝ} {N : ℕ}
    (hg : 0 ≤ g) (hd : ∀ i < N, 0 < D i)
    (hs : ∀ i < N, (D i) ^ 2 = Real.exp (K + i) ^ 2 + g ^ 2)
    (hv : ∀ i < N, v i ≤ g * Real.exp (K + i) ^ 2 / (D i) ^ 3 +
      (if K + i < t + 1 ∧ t ≤ K + i then 1 else 0)) :
    ∑ i ∈ Finset.range N, v i ≤ 5 := by
  let p (i : ℕ) := probeEnvelope g t (K + i)
  have h : ∑ i ∈ Finset.range N, v i ≤ ∑ i ∈ Finset.range N, (p (i + 1) - p i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simpa only [p, Nat.cast_add, Nat.cast_one, add_assoc] using
      envelope_step hg (hd i hi') (hs i hi') (hv i hi')
  rw [Finset.sum_range_sub] at h
  exact h.trans ((sub_le_self _ (envelope_bounds hg t (K+(0 : ℕ))).1).trans
    (envelope_bounds hg t (K + N)).2)

/-- Tangent estimate at exp L. -/
theorem weighted_tangent {s : Set ℝ} {f w : ℝ → ℝ} (L : ℝ)
    (hf : ∀ᵐ t ∂volume.restrict s, 0 < f t)
    (hw : ∀ᵐ t ∂volume.restrict s, 0 ≤ w t)
    (hi : IntegrableOn w s) (hj : IntegrableOn (fun t => w t * Real.log (f t)) s)
    (hk : IntegrableOn (fun t => w t * f t) s) :
    Real.exp L * ((∫ t in s, w t * Real.log (f t)) +
      (1 - L) * ∫ t in s, w t) ≤ ∫ t in s, w t * f t := by
  rw [← integral_const_mul, ← integral_add hj (hi.const_mul _), ← integral_const_mul]
  apply integral_mono_ae ((hj.add (hi.const_mul _)).const_mul _) hk
  filter_upwards [hf, hw] with t ht ht'
  have he := Real.log_le_sub_one_of_pos (div_pos ht (Real.exp_pos L))
  rw [Real.log_div ht.ne' (Real.exp_pos L).ne', Real.log_exp] at he
  have ha : Real.log (f t) + (1 - L) ≤ f t / Real.exp L := by linarith
  have hb := (le_div_iff₀ (Real.exp_pos L)).mp ha
  change Real.exp L * (w t * Real.log (f t) + (1 - L) * w t) ≤ w t * f t
  linarith only [mul_le_mul_of_nonneg_left hb ht']

theorem weighted_mass_floor {s : Set ℝ} {f w : ℝ → ℝ} {C T : ℝ}
    (hT : 0 < T) (hf : ∀ᵐ t ∂volume.restrict s, 0 < f t)
    (hw : ∀ᵐ t ∂volume.restrict s, 0 ≤ w t)
    (hi : IntegrableOn w s) (hj : IntegrableOn (fun t => w t * Real.log (f t)) s)
    (hk : IntegrableOn (fun t => w t * f t) s)
    (hm : 1 / 4 ≤ ∫ t in s, w t)
    (hl : (-C - Real.log T) * (∫ t in s, w t) ≤ ∫ t in s, w t * Real.log (f t)) :
    Real.exp (-C) / 4 * (1 / T) ≤ ∫ t in s, w t * f t := by
  apply le_trans _ (weighted_tangent (-C - Real.log T) hf hw hi hj hk)
  have he : Real.exp (-C) / 4 * (1 / T) = Real.exp (-C - Real.log T) * (1 / 4) := by
    rw [Real.exp_sub, Real.exp_log hT]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (by linarith only [hm, hl]) (Real.exp_pos _).le

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.probe_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probe_overlap

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.weighted_mass_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_mass_floor

/-- Convert the half-log lower bound to the weighted one. The mass
deficit is allowed to be as large as the reciprocal probe index. -/
theorem normalize_probe {T W L B : ℝ} (ht : 1 ≤ T) (hw : 1 / 4 ≤ W)
    (hd : 1 / 2 - W ≤ 1 / T) (hb : 0 ≤ B) (hl : -(Real.log T) / 2 - B ≤ L) :
    (- (4 * (B + 1)) - Real.log T) * W ≤ L := by
  have hp : 0 < T := by linarith
  have hm := mul_le_mul_of_nonneg_right hd (Real.log_nonneg ht)
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
    (by positivity : 0 ≤ 1 / T)
  have he : 1 / T * (T - 1) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hp]
    linarith
  linarith only [hm, hu, he, hl, mul_le_mul_of_nonneg_right hw (show 0 ≤ B + 1 by linarith)]

/-- A finite harmonic sum, with no integer restriction on the first scale. -/
theorem probe_harmonic {K : ℝ} (hK : 0 < K) (N : ℕ) :
    Real.log (K + N) - Real.log K ≤ ∑ i ∈ Finset.range N, 1 / (K + i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have ht : 0 < K + n := by positivity
    have hu : 0 < K + n + 1 := by positivity
    have he := Real.log_le_sub_one_of_pos (div_pos hu ht)
    rw [Real.log_div hu.ne' ht.ne', add_div, div_self ht.ne'] at he
    linarith only [ih, he]

/-- Sum the lower bounds over a common domain. Each weight can be
extended by zero outside its own initial interval. -/
theorem probe_sum_floor {s : Set ℝ} {N : ℕ} {K C : ℝ}
    {f : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hK : 0 < K) (hf : ∀ᵐ t ∂volume.restrict s, 0 < f t) (hfi : IntegrableOn f s)
    (hw : ∀ i < N, ∀ᵐ t ∂volume.restrict s, 0 ≤ w i t)
    (hi : ∀ i < N, IntegrableOn (w i) s)
    (hj : ∀ i < N, IntegrableOn (fun t => w i t * Real.log (f t)) s)
    (hk : ∀ i < N, IntegrableOn (fun t => w i t * f t) s)
    (hm : ∀ i < N, 1 / 4 ≤ ∫ t in s, w i t)
    (hl : ∀ i < N, (-C - Real.log (K + i)) * (∫ t in s, w i t) ≤
      ∫ t in s, w i t * Real.log (f t))
    (ho : ∀ᵐ t ∂volume.restrict s, ∑ i ∈ Finset.range N, w i t ≤ 5) :
    Real.exp (-C) / 20 * (Real.log (K + N) - Real.log K) ≤ ∫ t in s, f t := by
  have ha := mul_le_mul_of_nonneg_left (probe_harmonic hK N)
    (by positivity : 0 ≤ Real.exp (-C) / 4)
  rw [Finset.mul_sum] at ha
  have hb : ∑ i ∈ Finset.range N, Real.exp (-C) / 4 * (1 / (K + i)) ≤
      ∑ i ∈ Finset.range N, ∫ t in s, w i t * f t := by
    apply Finset.sum_le_sum
    intro i hi'
    have h := Finset.mem_range.mp hi'
    exact weighted_mass_floor (by positivity) hf (hw i h) (hi i h) (hj i h) (hk i h)
      (hm i h) (hl i h)
  have hu : ∀ i ∈ Finset.range N, Integrable (fun t => w i t * f t) (volume.restrict s) :=
    fun i h => hk i (Finset.mem_range.mp h)
  have hc : (∫ t in s, ∑ i ∈ Finset.range N, w i t * f t) ≤
      ∫ t in s, 5 * f t := by
    apply integral_mono_ae (integrable_finsetSum _ hu) (hfi.const_mul 5)
    filter_upwards [ho, hf] with t ht ht'
    change ∑ i ∈ Finset.range N, w i t * f t ≤ 5 * f t
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ht ht'.le
  rw [integral_finsetSum _ hu, integral_const_mul] at hc
  linarith only [ha, hb, hc]

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.normalize_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalize_probe

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.probe_sum_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probe_sum_floor

open ActualZeroOrdinate

/-- Removing the coefficient from the calibration leaves a bound involving
only initial values, the model and the weight. One repeated zero supplies
the lost logarithm on every probe. -/
theorem WeightedProbe.single_log {T B H : ℝ} {ρ : ℂ} {c d γ w m G r : ℝ → ℝ}
    (h : WeightedProbe (Real.exp T) 0 T c d γ w m G r)
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (link : repeatedProduct H (Real.exp T) ≤ c T)
    (hi : IntegrableOn (fun t => m t * t - (Real.exp T * r t - 2 * w t * G t))
      (Set.Ioc 0 T))
    (cal : potential c d w G 0 +
      (∫ t in Set.Ioc 0 T, m t * t - (Real.exp T * r t - 2 * w t * G t)) ≤
        2 * T + Real.log T / 2 + B) :
    -(Real.log T) / 2 - (B + Real.log (ρ.im ^ 2)) ≤
      ∫ t in Set.Ioc 0 T, m t * Real.log (γ t * Real.exp (-G t - t)) := by
  have he : (∫ t in Set.Ioc 0 T, m t * Real.log (γ t * Real.exp (-G t - t))) =
      ∫ t in Set.Ioc 0 T, charge (Real.exp T) γ w m G r t -
        (m t * t - (Real.exp T * r t - 2 * w t * G t)) := by
    apply integral_congr_ae
    filter_upwards [h.flow] with t ht
    rw [Real.log_mul ht.gp.ne' (Real.exp_pos _).ne', Real.log_exp]
    unfold charge
    ring
  rw [he, integral_sub h.finite hi]
  obtain ⟨_,hp,_⟩ := mem_cutoff.mp hρ
  have hu := Real.log_le_log (by positivity : 0 < Real.exp T ^ 2 / ρ.im ^ 2)
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hu
  rw [Real.log_pow]
  norm_num at hu ⊢
  linarith only [hu, cal, h.collision_floor hρ hm link]

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.WeightedProbe.single_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeightedProbe.single_log

/-- Transfer the accumulated lower bound to the weighted primitive.
A final interval on which β drops by half absorbs the boundary term.
No growth bound on the primitive is used. -/
theorem primitive_transfer {X Z : ℝ} {β M : ℝ → ℝ}
    (hx : 0 ≤ X) (hz : X ≤ Z)
    (hb : AbsolutelyContinuousOnInterval β 0 X)
    (hm : AbsolutelyContinuousOnInterval M 0 X)
    (ht : AbsolutelyContinuousOnInterval β X Z)
    (h0 : M 0 = 0) (hp : Monotone M)
    (hd : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 Z), deriv β t ≤ 0)
    (hi : IntegrableOn (fun t => -(deriv β t) * M t) (Set.Ioc 0 Z))
    (half : 2 * β Z ≤ β X) :
    (∫ t in Set.Ioc 0 X, β t * deriv M t) ≤
      2 * ∫ t in Set.Ioc 0 Z, -(deriv β t) * M t := by
  have he := hb.integral_mul_deriv_eq_deriv_mul hm
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
    h0, mul_zero, sub_zero] at he
  have ht' := ht.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hz] at ht'
  have htint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mp
    ht.intervalIntegrable_deriv
  have hleft : Set.Ioc 0 X ⊆ Set.Ioc 0 Z := Set.Ioc_subset_Ioc le_rfl hz
  have hright : Set.Ioc X Z ⊆ Set.Ioc 0 Z := Set.Ioc_subset_Ioc hx le_rfl
  have hpos : 0 ≤ ∫ t in Set.Ioc 0 X, -(deriv β t) * M t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hleft hd,
      ae_restrict_mem measurableSet_Ioc] with t hdt hmt
    exact mul_nonneg (neg_nonneg.mpr hdt) (h0.symm.le.trans (hp hmt.1.le))
  have hl : (∫ t in Set.Ioc X Z, -(deriv β t) * M X) ≤
      ∫ t in Set.Ioc X Z, -(deriv β t) * M t := by
    apply integral_mono_ae (htint.neg.mul_const _) (hi.mono_set hright)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hright hd,
      ae_restrict_mem measurableSet_Ioc] with t hdt hmt
    exact mul_le_mul_of_nonneg_left (hp hmt.1.le) (neg_nonneg.mpr hdt)
  rw [integral_mul_const, integral_neg, ht'] at hl
  have hs : (∫ t in Set.Ioc 0 X, -(deriv β t) * M t) +
      (∫ t in Set.Ioc X Z, -(deriv β t) * M t) =
      ∫ t in Set.Ioc 0 Z, -(deriv β t) * M t := by
    rw [← intervalIntegral.integral_of_le hx, ← intervalIntegral.integral_of_le hz,
      ← intervalIntegral.integral_of_le (hx.trans hz)]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hi.mono_set hleft))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mpr (hi.mono_set hright))
  have hn : (∫ t in Set.Ioc 0 X, -(deriv β t) * M t) =
      -(∫ t in Set.Ioc 0 X, deriv β t * M t) := by
    simp only [neg_mul, integral_neg]
  have hm0 : 0 ≤ M X := h0.symm.le.trans (hp hx)
  linarith only [hs, hn, hl, he, hpos, mul_le_mul_of_nonneg_right half hm0]

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.primitive_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primitive_transfer

end RiemannResearch.Analysis.SuzukiTailMass
