/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoJointPhase
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic Mellin averaging of the ordered Dirichlet zero pairs

Source: the TP-02 scale average (B) and the two complex-linear projections in
THEOREM_CATALOG_PARETO_JOINT_PHASE.md. The modulus and spacing test are fixed
during the integration. Multiplicities are analytic orders of the L-functions.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMellinScale
open ParetoJointPhase ParetoCharacterTrace

def slope (u : ℝ) : ℂ := 1 + Complex.I * u

theorem slope_ne (u : ℝ) : slope u ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp [slope] at hh

def multiplier (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.log 2, Complex.exp (slope u * t)

theorem multiplier_eq (u : ℝ) :
    multiplier u = (Complex.exp (slope u * Real.log 2) - 1) / slope u := by
  rw [multiplier, integral_exp_mul_complex (slope_ne u)]
  simp

theorem multiplier_zero : multiplier 0 = 1 := by
  rw [multiplier_eq]
  rw [show slope 0 = 1 by simp [slope], one_mul, ← Complex.ofReal_exp,
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem multiplier_bounds (u : ℝ) :
    1 ≤ ‖multiplier u‖ * ‖slope u‖ ∧ ‖multiplier u‖ * ‖slope u‖ ≤ 3 := by
  have hn : ‖Complex.exp (slope u * Real.log 2)‖ = 2 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      show (slope u).re = 1 by simp [slope], mul_zero, sub_zero, one_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [multiplier_eq, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (slope_ne u))]
  constructor
  · have hh := norm_sub_norm_le (Complex.exp (slope u * Real.log 2)) (1:ℂ)
    rw [hn, norm_one] at hh
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [hn, norm_one]
    norm_num

theorem multiplier_ne (u : ℝ) : multiplier u ≠ 0 := by
  intro hu
  have hh := (multiplier_bounds u).1
  norm_num [hu] at hh

variable {h : ℕ} [NeZero h] {M : ℝ}

/-- The zero window lists distinct heights. Weight each by its analytic order. -/
def atom (G : ℝ → ℂ) (L : ℝ) (v : Char h → ℂ) (χ : Char h) (x : ℝ) : ℂ :=
  (analyticOrderNatAt (DirichletCharacter.LFunction χ)
    ((1 : ℂ)/2 + Complex.I * x) : ℂ) * v χ * G x * osc L x

/-- K acts on the difference, J on the sum. Use v = coeff ω a b c for
the linear projection on a triple in the even Gauss row. -/
def pairs (W : Window h M) (G : ℝ → ℂ) (L : ℝ) (v : Char h → ℂ)
    (K J : ℝ → ℂ) :=
  ∑ χ, ∑ η, ∑ x ∈ W.ords χ, ∑ y ∈ W.ords η,
    atom G L v χ x * atom G L v η y * K (x-y) * J (x+y)

theorem atom_shift (G : ℝ → ℂ) (L t : ℝ) (v : Char h → ℂ) (χ : Char h) (x : ℝ) :
    atom G (L+t) v χ x = atom G L v χ x * osc t x := by
  have he : osc (L+t) x = osc L x * osc t x := by
    rw [osc, osc, osc, ← Complex.exp_add, Complex.ofReal_add]
    congr 1
    ring
  rw [atom, atom, he, ← mul_assoc]

theorem scale_phase (t x y : ℝ) :
    (Real.exp t : ℂ) * osc t x * osc t y = Complex.exp (slope (x+y) * t) := by
  rw [osc, osc, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    slope, Complex.ofReal_add]
  congr 1
  ring

/-- Exact change of the logarithmic phase for each ordered pair, with
the spacing scale and all modulus data held fixed. -/
theorem scale_shift (W : Window h M) (G : ℝ → ℂ) (L t : ℝ) (v : Char h → ℂ)
    (K : ℝ → ℂ) :
    (Real.exp t : ℂ) * pairs W G (L+t) v K (fun _ => 1) =
      pairs W G L v K (fun u => Complex.exp (slope u * t)) := by
  simp only [pairs, mul_sum, atom_shift, mul_one]
  refine sum_congr rfl fun χ _ => sum_congr rfl fun η _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← scale_phase]
  ring

theorem frozen_average (W : Window h M) (G : ℝ → ℂ) (L : ℝ) (v : Char h → ℂ)
    (K : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..Real.log 2,
      (Real.exp t : ℂ) * pairs W G (L+t) v K (fun _ => 1)) =
      pairs W G L v K multiplier := by
  simp_rw [scale_shift, pairs]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun χ _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun η _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun x _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine sum_congr rfl fun y _ => ?_
          rw [intervalIntegral.integral_const_mul, multiplier]
        · intro y _
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro x _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro η _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro χ _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Exact inverse on finite windows, including all multiplicity weights. -/
theorem undo_average (W : Window h M) (G : ℝ → ℂ) (L : ℝ) (v : Char h → ℂ)
    (K J : ℝ → ℂ) :
    pairs W G L v K (fun u => multiplier u * (J u / multiplier u)) =
      pairs W G L v K J := by
  have he : (fun u => multiplier u * (J u / multiplier u)) = J := by
    funext u
    exact mul_div_cancel₀ _ (multiplier_ne u)
  rw [he]

/-- A bounded normalized primitive whose dyadic increment tends to zero
itself tends to zero. The contraction uses all large real scales. -/
theorem dyadic_contraction (p : ℝ → ℝ) {C : ℝ}
    (hb : ∀ᶠ x in atTop, |p x| ≤ C)
    (hd : Tendsto (fun x => 2 * p (2*x) - p x) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hd ⊢
  intro ε hε
  have he := hd (ε/2) (by linarith)
  simp only [Real.dist_eq, sub_zero] at he ⊢
  have step (n : ℕ) : ∀ᶠ x in atTop, |p x| ≤ ε/2 + C * (1/2:ℝ)^n := by
    induction n with
    | zero =>
      filter_upwards [hb] with x hx
      rw [pow_zero, mul_one]
      linarith
    | succ n ih =>
      have hh : Tendsto (fun x : ℝ => x/2) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
      filter_upwards [hh.eventually ih, hh.eventually he] with x hx hy
      rw [show 2*(x/2) = x by ring] at hy
      rw [pow_succ, abs_le]
      rw [abs_le] at hx
      rw [abs_lt] at hy
      constructor <;> linarith
  have ht : Tendsto (fun n : ℕ => C * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul C
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/2))).exists
  filter_upwards [step n] with x hx
  change C * (1/2:ℝ)^n < ε/2 at hn
  linarith

def primitiveMean (D : ℝ → ℝ) (x : ℝ) := (∫ y in (0:ℝ)..x, D y) / x

theorem difference (D : ℝ → ℝ) (hc : Continuous D) (x c : ℝ)
    (hx : 0 < x) (hc' : 0 < c) :
    c * primitiveMean D (c * x) - primitiveMean D x =
      (∫ y in x..c*x, D y) / x := by
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (c * x))
  unfold primitiveMean
  rw [← ha]
  field_simp
  <;> ring

theorem mean_bound (D : ℝ → ℝ) (C : ℝ) (hb : ∀ y : ℝ, 0 ≤ y → |D y| ≤ C) :
    ∀ᶠ x in atTop, |primitiveMean D x| ≤ C := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [primitiveMean, abs_div, abs_of_pos hx, div_le_iff₀ hx]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := x) (C := C) (f := D) (by
      intro y hy
      rw [Set.uIoc_of_le hx.le] at hy
      exact (Real.norm_eq_abs _).trans_le (hb y hy.1.le))
  simpa [Real.norm_eq_abs, abs_of_pos hx, mul_comm] using h

/-- Local oscillation transfers the primitive estimate to the original function. -/
theorem local_bound (D : ℝ → ℝ) (hc : Continuous D) (x c r : ℝ)
    (hx : 0 < x) (h1 : 1 < c)
    (ho : ∀ y ∈ Set.Ioc x (c * x), |D y - D x| ≤ r) :
    |D x - (c * primitiveMean D (c * x) - primitiveMean D x) / (c-1)| ≤ r := by
  have hh : x < c*x := by nlinarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := c*x) (C := r) (f := fun y => D y - D x) (by
      intro y hy
      rw [Set.uIoc_of_le hh.le] at hy
      exact (Real.norm_eq_abs _).trans_le (ho y hy))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hc.intervalIntegrable x (c * x))
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    abs_of_pos (sub_pos.mpr hh)] at h
  rw [difference D hc x c hx (by linarith), abs_sub_comm]
  have idiv (a : ℝ) : a / x / (c-1) - D x =
      (a - (c*x-x)*D x) / (c*x-x) := by
    have h1' : 0 < c-1 := by linarith
    have h2' : 0 < c*x-x := by linarith
    field_simp
  rw [idiv, abs_div, abs_of_pos (sub_pos.mpr hh), div_le_iff₀ (sub_pos.mpr hh)]
  simpa only [mul_comm r] using h

/-- Conditional reverse implication used for (B). The local modulus is
satisfied, for example, by a bounded derivative in logarithmic scale. -/
theorem dyadic_rigidity (D : ℝ → ℝ) (hc : Continuous D) {C : ℝ}
    (hb : ∀ y : ℝ, 0 ≤ y → |D y| ≤ C)
    (ho : ∀ r : ℝ, 0 < r → ∃ c : ℝ, 1 < c ∧
      ∀ᶠ x in atTop, ∀ y ∈ Set.Ioc x (c * x), |D y - D x| ≤ r)
    (ha : Tendsto (fun x => (∫ y in x..2*x, D y) / x) atTop (𝓝 0)) :
    Tendsto D atTop (𝓝 0) := by
  have hp : Tendsto (primitiveMean D) atTop (𝓝 0) := by
    apply dyadic_contraction _ (mean_bound D C hb)
    refine ha.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (difference D hc x 2 hx (by norm_num)).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, h1, hosc⟩ := ho (ε/2) (by linarith)
  have ht : Tendsto (fun x : ℝ => c*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith : 0 < c)
  have hs : Tendsto (fun x : ℝ =>
      (c * primitiveMean D (c * x) - primitiveMean D x) / (c-1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((hp.comp ht).const_mul c).sub hp).div_const (c-1)
  filter_upwards [eventually_gt_atTop (0:ℝ), hosc,
    (Metric.tendsto_nhds.mp hs) (ε/2) (by linarith)] with x hx hox hsx
  have hu := local_bound D hc x c (ε/2) hx h1 hox
  rw [Real.dist_eq, sub_zero] at hsx ⊢
  rw [abs_lt] at hsx ⊢
  rw [abs_le] at hu
  constructor <;> linarith


/-- Average an error that tends to zero. The diagonal interval has length x. -/
theorem average_error (E : ℝ → ℝ) (he : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun x => (∫ y in x..2*x, E y) / x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at he ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he (ε/2) (by linarith))
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop N] with x hx hxN
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx, div_lt_iff₀ hx]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := 2*x) (C := ε/2) (f := E) (by
      intro y hy
      rw [Set.uIoc_of_le (by linarith : x ≤ 2*x)] at hy
      have hn := hN y (hxN.trans hy.1.le)
      rw [Real.dist_eq, sub_zero] at hn
      exact (Real.norm_eq_abs _).trans_le hn.le)
  rw [Real.norm_eq_abs, show 2*x-x = x by ring, abs_of_pos hx] at h
  nlinarith

/-- Apply to K(y) = log(y) Re(K_y(1,0)) and D equal to the Gaussian
discrepancy times the nonzero real comparison constant. Values below the
large-scale range can be extended arbitrarily subject to regularity. -/
theorem transfer_B (K D : ℝ → ℝ)
    (hi : ∀ x : ℝ, 0 < x → IntervalIntegrable K volume x (2*x))
    (hc : Continuous D) {C : ℝ} (hb : ∀ y : ℝ, 0 ≤ y → |D y| ≤ C)
    (ho : ∀ r : ℝ, 0 < r → ∃ c : ℝ, 1 < c ∧
      ∀ᶠ x in atTop, ∀ y ∈ Set.Ioc x (c * x), |D y - D x| ≤ r)
    (hcomp : Tendsto (fun y => K y - D y) atTop (𝓝 0))
    (hB : Tendsto (fun x => (∫ y in x..2*x, K y) / x) atTop (𝓝 0)) :
    Tendsto D atTop (𝓝 0) := by
  apply dyadic_rigidity D hc hb ho
  have h := hB.sub (average_error _ hcomp)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [intervalIntegral.integral_sub (hi x hx) (hc.intervalIntegrable x (2*x))]
  ring


/-- Normal limits of the Gaussian scale profiles are determined by samples
on a set accumulating at a finite point. The compactness premise includes
convergence along a selected sequence of evaluation points. -/
theorem sample_rigidity (F : ℕ → ℂ → ℂ) (S T : Set ℂ) {z₀ : ℂ}
    (hacc : ∃ᶠ z in 𝓝[≠] z₀, z ∈ S)
    (hs : ∀ z ∈ S, Tendsto (fun n => F n z) atTop (𝓝 0))
    (hnorm : ∀ (n : ℕ → ℕ) (w : ℕ → ℂ), Tendsto n atTop atTop → (∀ i, w i ∈ T) →
      ∃ (k : ℕ → ℕ) (f : ℂ → ℂ) (z : ℂ), Tendsto k atTop atTop ∧
        AnalyticOnNhd ℂ f Set.univ ∧
        (∀ u ∈ S, Tendsto (fun i => F (n (k i)) u) atTop (𝓝 (f u))) ∧
        Tendsto (fun i => F (n (k i)) (w (k i))) atTop (𝓝 (f z))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ T, ‖F n w‖ < ε := by
  intro ε hε
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  have hex : ∀ b : ℕ, ∃ m : ℕ, ∃ u : ℂ, b ≤ m ∧ u ∈ T ∧ ε ≤ ‖F m u‖ := by
    intro b
    obtain ⟨m, hm, u, hu, hmu⟩ := hbad b
    exact ⟨m, u, hm, hu, hmu⟩
  choose n w hw using hex
  have ht : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans (hw i).1
  obtain ⟨k, f, z, hk, hf, hlim, he⟩ := hnorm n w ht (fun i => (hw i).2.1)
  have hz : f = fun _ => 0 := by
    have heq : ∃ᶠ u in 𝓝[≠] z₀, f u = (0:ℂ) :=
      hacc.mono fun u hu => tendsto_nhds_unique (hlim u hu) ((hs u hu).comp (ht.comp hk))
    exact hf.eq_of_frequently_eq analyticOnNhd_const heq
  rw [hz] at he
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  rw [dist_zero_right] at hi
  exact (not_lt.mpr (hw (k i)).2.2) hi

/-- info: 'RiemannResearch.Analysis.ParetoMellinScale.multiplier_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplier_bounds

/-- info: 'RiemannResearch.Analysis.ParetoMellinScale.frozen_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozen_average

/-- info: 'RiemannResearch.Analysis.ParetoMellinScale.undo_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms undo_average

/-- info: 'RiemannResearch.Analysis.ParetoMellinScale.dyadic_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_rigidity

/-- info: 'RiemannResearch.Analysis.ParetoMellinScale.transfer_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transfer_B

/-- info: 'RiemannResearch.Analysis.ParetoMellinScale.sample_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_rigidity

end RiemannResearch.Analysis.ParetoMellinScale
end
