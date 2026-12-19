/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiTailMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Weighted logarithmic comparison for one persistent collision

Source for the equations and multiplicity factor: M. Suzuki,
https://arxiv.org/html/2612.17242v1, (1.14), (1.15), Theorem 4.4 and §7.2.
Use the complementary components directly. The correction w(1-log w)
absorbs the change of weight, without differentiating the Hamiltonian.
The weighted coefficient estimate remains an analytic input.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Zeta23
namespace RiemannResearch.Analysis.SuzukiTailMass
open ActualZeroOrdinate

/-- A comparison functional with a regular terminal value at w = 0. -/
def potential (c d w G : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (c t) + w t * (Real.log (d t) - Real.log (c t) + 1 - Real.log (w t) + G t)

/-- The coefficient contribution minus the deterministic gain. -/
def charge (Y : ℝ) (γ w m G r : ℝ → ℝ) (t : ℝ) : ℝ :=
  m t * (Real.log (γ t) - G t) - (Y * r t - 2 * w t * G t)

/-- All three remainders are retained. x = γd/c and m = -w'. -/
def dissipation (Y w m r x : ℝ) : ℝ :=
  (Y - m) * ((1 - w) * x + w / x - r) +
  m * ((1 - w) * x + (1 - r)) +
  m * (w / x - 1 - Real.log (w / x))

theorem dissipation_nonneg {Y w m r x : ℝ} (hx : 0 < x) (hw : 0 < w) (hw' : w < 1)
    (hm : 0 ≤ m) (hy : m ≤ Y) (hr : r ^ 2 ≤ 4 * w * (1 - w)) :
    0 ≤ dissipation Y w m r x := by
  have h1 : r ≤ 1 := by nlinarith [sq_nonneg (2*w-1)]
  have h2 : r ≤ (1 - w)*x + w/x := by
    have hu : 0 < (1 - w)*x := mul_pos (sub_pos.mpr hw') hx
    have hv : 0 < w/x := div_pos hw hx
    have he : (1 - w)*x * (w/x) = w*(1 - w) := by field_simp
    nlinarith only [hu, hv, hr, he, sq_nonneg ((1 - w)*x - w/x)]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h2))
    (mul_nonneg hm (add_nonneg (mul_nonneg (sub_nonneg.mpr hw'.le) hx.le)
      (sub_nonneg.mpr h1))))
    (mul_nonneg hm (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hw hx))))

variable {Y a b : ℝ} {c d γ w m G r : ℝ → ℝ}

/-- Pointwise data. The coefficient needs no derivative. -/
structure AtProbe (Y : ℝ) (c d γ w m G r : ℝ → ℝ) (t : ℝ) : Prop where
  cp : 0 < c t
  dp : 0 < d t
  gp : 0 < γ t
  wp : 0 < w t
  wu : w t < 1
  mp : 0 ≤ m t
  cap : m t ≤ Y
  rate : (r t) ^ 2 ≤ 4 * w t * (1 - w t)
  dc : HasDerivAt c (-Y * γ t * d t) t
  dd : HasDerivAt d (-Y / γ t * c t) t
  dw : HasDerivAt w (-m t) t
  model : HasDerivAt G (2 * G t) t

theorem AtProbe.exact_drop {t : ℝ} (h : AtProbe Y c d γ w m G r t) :
    deriv (potential c d w G) t + dissipation Y (w t) (m t) (r t) (γ t * d t / c t) =
      charge Y γ w m G r t := by
  have hc := h.dc.log h.cp.ne'
  have hd := h.dd.log h.dp.ne'
  have hw := h.dw.log h.wp.ne'
  have hh := hc.add (h.dw.mul ((((hd.sub hc).add_const 1).sub hw).add h.model))
  have he : Real.log (w t / (γ t * d t / c t)) =
      Real.log (w t) - (Real.log (γ t) + Real.log (d t) - Real.log (c t)) := by
    rw [Real.log_div h.wp.ne' (div_pos (mul_pos h.gp h.dp) h.cp).ne',
      Real.log_div (mul_pos h.gp h.dp).ne' h.cp.ne', Real.log_mul h.gp.ne' h.dp.ne']
  have hu : -Y / γ t * c t / d t = -Y / (γ t * d t / c t) := by
    have hp := h.cp
    have hq := h.dp
    have hg := h.gp
    field_simp
  have hv : -m t / w t * w t = -m t := div_mul_cancel₀ _ h.wp.ne'
  have ha : -Y * γ t * d t / c t = -Y * (γ t * d t / c t) := by ring
  have hder := hh.deriv
  change deriv (potential c d w G) t = _ at hder
  rw [hder]
  unfold charge dissipation
  simp only [Pi.add_apply, Pi.sub_apply, he, hu, ha]
  linear_combination -hv

theorem AtProbe.bound {t : ℝ} (h : AtProbe Y c d γ w m G r t) :
    deriv (potential c d w G) t ≤ charge Y γ w m G r t :=
  (le_add_of_nonneg_right (dissipation_nonneg (div_pos (mul_pos h.gp h.dp) h.cp)
    h.wp h.wu h.mp h.cap h.rate)).trans_eq h.exact_drop

/-- The endpoint where w vanishes is excluded from pointwise assumptions
up to a null set. Absolute continuity is required for the potential. -/
structure WeightedProbe (Y a b : ℝ) (c d γ w m G r : ℝ → ℝ) : Prop where
  ordered : a ≤ b
  endWeight : w b = 0
  positive : 0 < c b
  ac : AbsolutelyContinuousOnInterval (potential c d w G) a b
  finite : IntegrableOn (charge Y γ w m G r) (Set.Ioc a b)
  flow : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), AtProbe Y c d γ w m G r t

theorem WeightedProbe.log_bound (h : WeightedProbe Y a b c d γ w m G r) :
    Real.log (c b) ≤ potential c d w G a + ∫ t in Set.Ioc a b, charge Y γ w m G r t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.ordered).mp
    h.ac.intervalIntegrable_deriv
  have he := h.ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le h.ordered] at he
  have ht : potential c d w G b = Real.log (c b) := by simp [potential, h.endWeight]
  rw [ht] at he
  have hl := integral_mono_ae hi h.finite (h.flow.mono fun _ ht' => ht'.bound)
  linarith only [he, hl]

theorem WeightedProbe.collision_floor (h : WeightedProbe Y a b c d γ w m G r)
    {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (link : repeatedProduct H Y ≤ c b) :
    Real.log (1 + Y ^ 2 / ρ.im ^ 2) ≤
      potential c d w G a + ∫ t in Set.Ioc a b, charge Y γ w m G r t :=
  (Real.log_le_log (by positivity) ((repeated_floor hρ hm Y).trans link)).trans h.log_bound

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.AtProbe.exact_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AtProbe.exact_drop

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.WeightedProbe.collision_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeightedProbe.collision_floor

/-- Exact integral remainder, including the moving weight. -/
theorem WeightedProbe.balance (h : WeightedProbe Y a b c d γ w m G r) :
    Real.log (c b) + (∫ t in Set.Ioc a b,
      dissipation Y (w t) (m t) (r t) (γ t * d t / c t)) =
      potential c d w G a + ∫ t in Set.Ioc a b, charge Y γ w m G r t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.ordered).mp
    h.ac.intervalIntegrable_deriv
  have he := h.ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le h.ordered] at he
  have ht : potential c d w G b = Real.log (c b) := by simp [potential, h.endWeight]
  rw [ht] at he
  have hh : (∫ t in Set.Ioc a b,
      dissipation Y (w t) (m t) (r t) (γ t * d t / c t)) =
      ∫ t in Set.Ioc a b, charge Y γ w m G r t - deriv (potential c d w G) t := by
    apply integral_congr_ae
    filter_upwards [h.flow] with t ht'
    linarith only [ht'.exact_drop]
  rw [hh, integral_sub h.finite hi]
  linarith only [he]

/-- D = √(Y² + g²). A cutoff z in (0,1] reduces the comparison
gain linearly while preserving the admissible rate. -/
theorem model_weight {g D z : ℝ} (hg : 0 ≤ g) (hd : g < D)
    (hs : D ^ 2 = Y ^ 2 + g ^ 2) (hz : 0 < z) (hz' : z ≤ 1) :
    let W := z * (D - g) / (2 * D)
    let R := z * Y / D
    0 < W ∧ W < 1 ∧ R ^ 2 ≤ 4 * W * (1-W) ∧
    Y * R - 2 * W * g = z * (D-g) := by
  have hp := hg.trans_lt hd
  have hu := sub_pos.mpr hd
  let W := z * (D - g) / (2 * D)
  let R := z * Y / D
  have hw : 0 < W := by unfold W; positivity
  have hl : W < 1 := by
    unfold W
    rw [div_lt_iff₀ (by positivity : 0 < 2 * D)]
    linarith only [hg, hp, mul_le_mul_of_nonneg_right hz' hu.le]
  have he : R ^ 2 = 4 * W * (z-W) := by
    have hw' : W * (2 * D) = z * (D - g) := div_mul_cancel₀ _ (by positivity)
    have hr : R * D = z * Y := div_mul_cancel₀ _ hp.ne'
    have hw'' : (z-W)*(2*D) = z * (D+g) := by linarith only [hw']
    apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      R ^ 2 * D ^ 2 = (R*D) ^ 2 := (mul_pow _ _ _).symm
      _ = z ^ 2 * (D ^ 2-g ^ 2) := by rw [hr, hs]; ring
      _ = (W*(2*D)) * ((z-W)*(2*D)) := by rw [hw', hw'']; ring
      _ = _ := by ring
  refine ⟨hw, hl, he.trans_le (mul_le_mul_of_nonneg_left
    (show z-W ≤ 1-W by linarith) (by positivity)), ?_⟩
  change Y * R - 2 * W * g = z * (D-g)
  have hw' : W * (2 * D) = z * (D - g) := div_mul_cancel₀ _ (by positivity)
  have hr : R * D = z * Y := div_mul_cancel₀ _ hp.ne'
  apply mul_right_cancel₀ hp.ne'
  linear_combination Y * hr - g * hw' - z * hs

/-- Only the weighted log excess over G remains after subtracting
the explicit integral of the tapered model gain. -/
theorem WeightedProbe.model_bound (h : WeightedProbe Y a b c d γ w m G r)
    (D z : ℝ → ℝ)
    (form : ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
      0 ≤ G t ∧ G t < D t ∧ (D t) ^ 2 = Y ^ 2 + (G t) ^ 2 ∧ 0 < z t ∧ z t ≤ 1 ∧
      w t = z t * (D t - G t) / (2 * D t) ∧ r t = z t * Y / D t)
    (hi : IntegrableOn (fun t => m t * (Real.log (γ t) - G t)) (Set.Ioc a b))
    (hj : IntegrableOn (fun t => z t * (D t - G t)) (Set.Ioc a b)) :
    Real.log (c b) + (∫ t in Set.Ioc a b, z t * (D t - G t)) ≤
      potential c d w G a + ∫ t in Set.Ioc a b, m t * (Real.log (γ t) - G t) := by
  have he : (∫ t in Set.Ioc a b, charge Y γ w m G r t) =
      ∫ t in Set.Ioc a b, m t * (Real.log (γ t) - G t) - z t * (D t - G t) := by
    apply integral_congr_ae
    filter_upwards [form] with t ht
    obtain ⟨hg, hd, hs, hz, hz', hw, hr⟩ := ht
    unfold charge
    rw [hw, hr, (model_weight hg hd hs hz hz').2.2.2]
  rw [integral_sub hi hj] at he
  linarith only [he, h.log_bound]

/-- Conditional reduction. The test uses only initial and coefficient data.
The family, comparison with the full finite multiplicity product, and
independent strict bound must each be supplied. -/
theorem simple_of_weighted (rh : RiemannHypothesis)
    {ι : Type*} (Y a b : ι → ℝ) (c d γ w m G r : ι → ℝ → ℝ)
    (system : ∀ j, WeightedProbe (Y j) (a j) (b j) (c j) (d j) (γ j) (w j) (m j) (G j) (r j))
    (link : ∀ j H, repeatedProduct H (Y j) ≤ c j (b j))
    (budget : ∀ K : ℝ, 0 < K → ∃ j, potential (c j) (d j) (w j) (G j) (a j) +
      (∫ t in Set.Ioc (a j) (b j), charge (Y j) (γ j) (w j) (m j) (G j) (r j) t) <
        Real.log (1 + (Y j) ^ 2 / K)) :
    ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  suffices ∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 from
    (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp this).2
  intro H ρ hρ
  obtain ⟨hz,hpos,_⟩ := mem_cutoff.mp hρ
  refine ⟨RH_implies_on_line rh hz, ?_⟩
  by_contra hne
  have hmul := multiplicity_pos hρ
  obtain ⟨j,hgt⟩ := budget (ρ.im ^ 2) (by positivity)
  exact (not_lt_of_ge ((system j).collision_floor hρ (by omega) (link j H))) hgt

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.WeightedProbe.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeightedProbe.balance

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.WeightedProbe.model_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeightedProbe.model_bound

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.simple_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_weighted

/-- The integrating factor for the primitive M of γ. With L(t)=κt the
new hypothesis can be an upper envelope for M instead of γ itself. -/
theorem primitive_rate {M L : ℝ → ℝ} {κ t : ℝ} (hM : HasDerivAt M (γ t) t)
    (hG : HasDerivAt G (2 * G t) t) (hL : HasDerivAt L κ t) :
    HasDerivAt (fun s => M s * Real.exp (-(G s + L s)))
      (γ t * Real.exp (-(G t + L t)) -
        (2 * G t + κ) * (M t * Real.exp (-(G t + L t)))) t := by
  have hh := hM.mul (hG.add hL).neg.exp
  rw [show γ t * Real.exp (-(G t + L t)) -
      (2 * G t + κ) * (M t * Real.exp (-(G t + L t))) =
      γ t * Real.exp (-(G t + L t)) + M t *
        (Real.exp (-(G t + L t)) * -(2 * G t + κ)) by ring]
  exact hh

/-- Tangent remainder in the logarithm plus the unused weight. -/
theorem primitive_tangent {g u v p : ℝ} (hg : 0 < g) (hp : 0 ≤ p) (hu : p ≤ 2) :
    p * (Real.log g - u) ≤ p * (v - 1) + 2 * (g * Real.exp (-(u + v))) := by
  have hx := mul_pos hg (Real.exp_pos (-(u+v)))
  have h := Real.log_le_sub_one_of_pos hx
  rw [Real.log_mul hg.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith only [mul_le_mul_of_nonneg_left h hp, mul_le_mul_of_nonneg_right hu hx.le]

/-- Control the signed logarithmic integral by the normalized cumulative mass.
The endpoint difference is retained, including its negative initial term. -/
theorem WeightedProbe.cumulative (h : WeightedProbe Y a b c d γ w m G r)
    (F L : ℝ → ℝ) (κ : ℝ)
    (hac : AbsolutelyContinuousOnInterval F a b)
    (hf : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), m t ≤ 2 ∧
      HasDerivAt F (γ t * Real.exp (-(G t + L t)) - (2 * G t + κ) * F t) t)
    (hi : IntegrableOn (fun t => m t * (L t - 1) + 2 * ((2 * G t + κ) * F t) -
      (Y * r t - 2 * w t * G t)) (Set.Ioc a b)) :
    Real.log (c b) ≤ potential c d w G a + 2 * (F b - F a) +
      ∫ t in Set.Ioc a b, m t * (L t - 1) + 2 * ((2 * G t + κ) * F t) -
        (Y * r t - 2 * w t * G t) := by
  have hd := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.ordered).mp
    hac.intervalIntegrable_deriv
  have he := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le h.ordered] at he
  have hle : (∫ t in Set.Ioc a b, charge Y γ w m G r t - 2 * deriv F t) ≤
      ∫ t in Set.Ioc a b, m t * (L t - 1) + 2 * ((2 * G t + κ) * F t) -
        (Y * r t - 2 * w t * G t) := by
    apply integral_mono_ae (h.finite.sub (hd.const_mul 2)) hi
    filter_upwards [h.flow, hf] with t ht ht'
    change charge Y γ w m G r t - 2 * deriv F t ≤ _
    rw [ht'.2.deriv]
    unfold charge
    linarith only [primitive_tangent (u := G t) (v := L t) ht.gp ht.mp ht'.1]
  rw [integral_sub h.finite (hd.const_mul 2), integral_const_mul, he] at hle
  linarith only [h.log_bound, hle]

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.primitive_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primitive_rate

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.WeightedProbe.cumulative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeightedProbe.cumulative

end RiemannResearch.Analysis.SuzukiTailMass
