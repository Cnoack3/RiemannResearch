/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FinitePrimeMomentCriterion
import RiemannResearch.Analysis.FactorialPrimeMoments
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Signed blocks of finite prime moments

The Taylor coefficients use the pole subtraction in FactorialPrimeMoments.
On a closed disk inside the positive half-plane we remove every xi pole of
the logarithmic derivative with its full residue. The remaining coefficients
obey a common Cauchy bound. A finite cover of the torus gives simultaneous
phase returns with bounded gaps, even after an arbitrary fixed stride.

The local factor calculation follows the approach in ReciprocalLogDerivOrder.
The last criterion uses only ordinary primes. A zero on the boundary is
allowed and contributes a bounded oscillation.
-/

noncomputable section
open Set Metric Filter Zeta23 Zeta23.XiPrime
open scoped Topology BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeMomentBlocks
open FactorialPrimeMoments FactorialPrimeMomentTail FinitePrimeMomentCriterion

private theorem xi_order_finite (z : ℂ) : analyticOrderAt xi z ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  have han : AnalyticOnNhd ℂ xi univ := fun w _ => xi_analyticAt w
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) h
  have hzero := hall (mem_univ (1 : ℂ))
  rw [xi_one] at hzero
  norm_num at hzero

def order (z : ℂ) : ℕ := (analyticOrderAt xi z).toNat

private theorem local_factor (z : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      xi =ᶠ[𝓝 z] fun w => (w - z) ^ order z * g w :=
  (xi_analyticAt z).analyticOrderAt_ne_top.mp (xi_order_finite z)

private def unitFactor (z : ℂ) := (local_factor z).choose

private theorem log_split (z : ℂ) :
    ∀ᶠ w in 𝓝 z, w ≠ z →
      logDeriv xi w = (order z : ℂ) / (w - z) + logDeriv (unitFactor z) w := by
  obtain ⟨hg, hg₀, hfac⟩ := (local_factor z).choose_spec
  let g := unitFactor z
  filter_upwards [hfac.eventually_nhds, hg.continuousAt.eventually_ne hg₀,
    hg.eventually_analyticAt] with s hfs hgs hgas hne
  have hsr := sub_ne_zero.mpr hne
  have hh : xi =ᶠ[𝓝 s] (fun u : ℂ => (u - z) ^ order z * g u) := hfs
  have he : logDeriv xi s = logDeriv (fun u : ℂ => (u - z) ^ order z * g u) s := by
    simp only [logDeriv_apply, hh.deriv_eq, hh.self_of_nhds]
  have hw : logDeriv (fun u : ℂ => (u - z) ^ order z) s = (order z : ℂ) / (s - z) := by
    rw [show (fun u : ℂ => (u - z) ^ order z) =
        (fun u : ℂ => u ^ order z) ∘ (fun u => u - z) from rfl,
      logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
    simp
  rw [he, logDeriv_mul (f := fun u : ℂ => (u - z) ^ order z) (g := g) s
    (pow_ne_zero _ hsr) hgs (by fun_prop) hgas.differentiableAt, hw]

private theorem order_pos {z : ℂ} (hz : IsNontrivialZero z) : 0 < order z := by
  have h0 := (ZeroFree.xi_eq_zero_iff z).mpr hz
  obtain ⟨g, _, hg, hfac⟩ := local_factor z
  by_contra! h
  have he := hfac.self_of_nhds
  simp only [Nat.eq_zero_of_le_zero h, pow_zero, one_mul, h0] at he
  exact hg he.symm

def poles (s : ℕ) (R : ℝ) : Finset ℂ :=
  (zerosIn_finite (-R - 1) R).toFinset.filter (fun z => dist z (s : ℂ) ≤ R)

theorem mem_poles (s : ℕ) (R : ℝ) (z : ℂ) :
    z ∈ poles s R ↔ IsNontrivialZero z ∧ dist z (s : ℂ) ≤ R := by
  rw [poles, Finset.mem_filter, Set.Finite.mem_toFinset]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hz, hd⟩
    have hi := Complex.abs_im_le_norm (z - (s : ℂ))
    simp only [Complex.sub_im, Complex.natCast_im, sub_zero] at hi
    have hdist := hd
    rw [dist_eq_norm] at hd
    exact ⟨⟨hz, by linarith [(abs_le.mp (hi.trans hd)).1], (abs_le.mp (hi.trans hd)).2⟩, hdist⟩

private def principal (z w : ℂ) := (order z : ℂ) / (w - z)

private def corrected (S : Finset ℂ) (w : ℂ) :=
  (if w ∈ S then logDeriv (unitFactor w) w else logDeriv xi w) - arch w -
    ∑ z ∈ S, principal z w

private theorem away {z : ℂ} {S : Finset ℂ} (h : z ∉ S) :
    ∀ᶠ w in 𝓝 z, w ∉ S := S.finite_toSet.isClosed.isOpen_compl.mem_nhds h

private theorem principal_analytic {w z : ℂ} (h : w ≠ z) :
    AnalyticAt ℂ (principal z) w :=
  analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)

private theorem principal_analytic_sum {w : ℂ} {S : Finset ℂ}
    (h : w ∉ S) : AnalyticAt ℂ (fun u => ∑ z ∈ S, principal z u) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert a S ha ih =>
    simp only [Finset.mem_insert, not_or] at h
    simp_rw [Finset.sum_insert ha]
    exact (principal_analytic h.1).add (ih h.2)

private theorem corrected_analytic {w : ℂ} {S : Finset ℂ} (hw : 0 < w.re)
    (hS : IsNontrivialZero w → w ∈ S) : AnalyticAt ℂ (corrected S) w := by
  classical
  by_cases hm : w ∈ S
  · have hg : AnalyticAt ℂ (unitFactor w) w := (local_factor w).choose_spec.1
    have hn : unitFactor w w ≠ 0 := (local_factor w).choose_spec.2.1
    have hlog : AnalyticAt ℂ (logDeriv (unitFactor w)) w := hg.deriv.div hg hn
    have ha : AnalyticAt ℂ (fun u => ∑ z ∈ S.erase w, principal z u) w :=
      principal_analytic_sum (Finset.notMem_erase w S)
    apply ((hlog.sub (arch_analyticAt hw)).sub ha).congr
    filter_upwards [away (S := S.erase w) (Finset.notMem_erase w S), log_split w]
      with u hu he
    simp only [corrected, Pi.sub_apply]
    rw [← Finset.add_sum_erase S (fun z => principal z u) hm]
    by_cases heq : u = w
    · subst u
      simp [hm, principal]
    · have hh : u ∉ S := fun h => hu (Finset.mem_erase.mpr ⟨heq, h⟩)
      rw [if_neg hh, he heq]
      unfold principal
      ring
  · have ha : AnalyticAt ℂ (fun u => ∑ z ∈ S, principal z u) w :=
      principal_analytic_sum hm
    apply (((regularized_analyticAt_iff hw).mpr (mt hS hm)).sub ha).congr
    filter_upwards [away hm] with u hu
    simp [corrected, hu, regularized]

private theorem principal_deriv (k : ℕ) {s z : ℂ} (hs : s ≠ z) :
    iteratedDeriv k (principal z) s =
      (-1) ^ k * (k.factorial : ℂ) * (order z : ℂ) / (s - z) ^ (k + 1) := by
  induction k generalizing s with
  | zero => simp [principal]
  | succ k ih =>
    have hg : iteratedDeriv k (principal z) =ᶠ[𝓝 s]
        fun w => (-1) ^ k * (k.factorial : ℂ) * (order z : ℂ) * ((w - z) ^ (k + 1))⁻¹ := by
      filter_upwards [eventually_ne_nhds hs] with w hw
      simpa only [div_eq_mul_inv] using ih hw
    have hx := ((((hasDerivAt_id s).sub_const z).pow (k + 1)).inv
      (pow_ne_zero _ (sub_ne_zero.mpr hs))).const_mul ((-1) ^ k * (k.factorial : ℂ) * (order z : ℂ))
    simp only [Pi.inv_apply, Pi.pow_apply, id_eq] at hx
    rw [iteratedDeriv_succ, hg.deriv_eq, hx.deriv]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    field_simp [sub_ne_zero.mpr hs]

private theorem principal_sum (k : ℕ) {s : ℂ} {S : Finset ℂ} (hs : s ∉ S) :
    AnalyticAt ℂ (fun w => ∑ z ∈ S, principal z w) s ∧
    iteratedDeriv k (fun w => ∑ z ∈ S, principal z w) s =
      ∑ z ∈ S, (-1) ^ k * (k.factorial : ℂ) * (order z : ℂ) / (s - z) ^ (k + 1) := by
  refine ⟨principal_analytic_sum hs, ?_⟩
  have hne (z : ℂ) (hz : z ∈ S) : s ≠ z := fun e => hs (e.symm ▸ hz)
  rw [iteratedDeriv_fun_sum (f := principal)
    (fun z hz => (principal_analytic (hne z hz)).contDiffAt)]
  exact Finset.sum_congr rfl fun z hz => principal_deriv k (hne z hz)

def wave (s : ℕ) (R : ℝ) (z : ℂ) := (R : ℂ) / ((s : ℂ) - z)

def remainder (s : ℕ) (R : ℝ) (k : ℕ) :=
  (-1 : ℂ) ^ k * (iteratedDeriv k (corrected (poles s R)) (s : ℂ) / (k.factorial : ℂ)) *
    (R : ℂ) ^ (k + 1)

private theorem center_avoids {s : ℕ} (hs : 3 ≤ s) (R : ℝ) : (s : ℂ) ∉ poles s R := by
  intro h
  have hlt := ((mem_poles s R s).mp h).1.2.2
  rw [Complex.natCast_re] at hlt
  exact hlt.not_ge (by exact_mod_cast (show 1 ≤ s by omega))

theorem expansion {s : ℕ} (hs : 3 ≤ s) (R : ℝ) (k : ℕ) :
    (fullCoefficient s k : ℂ) * (R : ℂ) ^ (k + 1) =
      remainder s R k + ∑ z ∈ poles s R, (order z : ℂ) * wave s R z ^ (k + 1) := by
  have hc : 1 < (s : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < s by omega)
  have h0 := center_avoids hs R
  have he : corrected (poles s R) =ᶠ[𝓝 (s : ℂ)]
      regularized - (fun u => ∑ z ∈ poles s R, principal z u) := by
    filter_upwards [away h0] with u hu
    simp [corrected, hu, regularized]
  obtain ⟨ha, hd⟩ := principal_sum k h0
  have hr := (regularized_series_at hc).analyticAt
  unfold remainder
  rw [he.iteratedDeriv_eq, iteratedDeriv_sub hr.contDiffAt ha.contDiffAt, hd,
    sub_div, iterated_regularized hc, coefficient_eq_real, mul_sub, sub_mul,
    ← mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
  rw [sub_add_eq_add_sub, add_sub_assoc, eq_comm, add_eq_left, sub_eq_zero, eq_comm]
  rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [wave, div_pow]
  have hn : (s : ℂ) - z ≠ 0 := sub_ne_zero.mpr (by intro h; exact h0 (h.symm ▸ hz))
  have hsq : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  field_simp
  linear_combination (order z : ℂ) * (R : ℂ) ^ (k + 1) * hsq

theorem bound {s : ℕ} {R : ℝ} (hR : 0 < R) (hRs : R < s) :
    ∃ C : ℝ, ∀ k : ℕ, ‖remainder s R k‖ ≤ C := by
  have ha : AnalyticOnNhd ℂ (corrected (poles s R)) (closedBall (s : ℂ) R) := by
    intro z hz
    have hd := mem_closedBall.mp hz
    apply corrected_analytic _ (fun h => (mem_poles s R z).mpr ⟨h, hd⟩)
    rw [dist_eq_norm] at hd
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).1
    rw [Complex.sub_re, Complex.natCast_re] at hh
    linarith
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn ha.continuousOn
  refine ⟨C * R, fun k => ?_⟩
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    (ha.differentiableOn.diffContOnCl_ball (by exact Set.Subset.rfl))
    (fun w hw => hC w (sphere_subset_closedBall hw))
  have hk : 0 < (k.factorial : ℝ) := by positivity
  simp only [remainder, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hk.le)
    (pow_nonneg hR.le _)).trans_eq ?_
  field_simp
  ring

/-- Simultaneous returns of finitely many phases have bounded gaps.
Taking powers first allows any fixed stride of exponents. -/
theorem returns {ι : Type*} [Finite ι] (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ L : ℕ, ∀ N : ℕ, ∃ j ∈ Finset.Icc N (N + L), ∀ i, 1 / 2 ≤ (u i ^ j).re := by
  classical
  let := Fintype.ofFinite ι
  let a (n : ℕ) : ι → ℂ := fun i => u i ^ n
  have ha : range a ⊆ closedBall 0 1 := by
    rintro _ ⟨m, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp [a, norm_pow, hu]
  have hc : IsCompact (closure (range a)) :=
    (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal ha isClosed_closedBall)
  have hcov : closure (range a) ⊆ ⋃ m : ℕ, ball (a m) (1 / 2) := by
    intro x hx
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num)
    exact mem_iUnion.mpr ⟨m, hm⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  let L := t.sup id
  refine ⟨L, fun N => ?_⟩
  obtain ⟨m, hm, hd⟩ := mem_iUnion₂.mp (ht (subset_closure (mem_range_self (f := a) (N + L))))
  have hmL : m ≤ L := Finset.le_sup (f := id) hm
  refine ⟨N + L - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun i => ?_⟩
  have hi := (dist_le_pi_dist (a (N + L)) (a m) i).trans_lt (mem_ball.mp hd)
  rw [dist_eq_norm] at hi
  have he : a (N + L) i - a m i = (u i ^ (N + L - m) - 1) * u i ^ m := by
    rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (show m ≤ N + L by omega)]
  rw [he, norm_mul, norm_pow, hu, one_pow, mul_one] at hi
  have hh := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hi)).1
  rw [Complex.sub_re, Complex.one_re] at hh
  linarith

/-- For arbitrary nonzero bases, a common return makes every real part
at least half its full modulus, simultaneously. -/
theorem positive_powers (S : Finset ℂ) (b : ℂ → ℂ) (hb : ∀ z ∈ S, b z ≠ 0) (d : ℕ) :
    ∃ L : ℕ, ∀ N : ℕ, ∃ j ∈ Finset.Icc N (N + L), ∀ z ∈ S,
      ‖b z‖ ^ (d * j) / 2 ≤ (b z ^ (d * j)).re := by
  let u (z : S) : ℂ := b z / (‖b z‖:ℂ)
  have hnorm (z : S) : ‖u z ^ d‖ = 1 := by
    rw [norm_pow, show ‖u z‖ = 1 from by
      unfold u
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hb z z.property))], one_pow]
  obtain ⟨L, hL⟩ := returns (fun z => u z ^ d) hnorm
  refine ⟨L, fun N => ?_⟩
  obtain ⟨j, hj, h⟩ := hL N
  refine ⟨j, hj, fun z hz => ?_⟩
  have hu := h ⟨z, hz⟩
  change 1 / 2 ≤ (((b z / (‖b z‖:ℂ)) ^ d) ^ j).re at hu
  rw [← pow_mul, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re] at hu
  have hpos := pow_pos (norm_pos_iff.mpr (hb z hz)) (d * j)
  linarith only [(le_div_iff₀ hpos).mp hu]

open PurePrimeFactorialHeads ScaledFactorialPrimeCutoff

/-- The signed error in the finite ordinary prime sum at the adapted cutoff. -/
def deficit (s : ℕ) (R : ℝ) (k : ℕ) :=
  pureCoefficient s k (ratioCutoff s k) * R ^ (k + 1)

/-- The pole contribution uses the analytic order of every distinct zero.
The remaining error includes the analytic part, higher powers and the omitted tail. -/
def error (s : ℕ) (R : ℝ) (k : ℕ) :=
  (remainder s R k).re +
    (pureCoefficient s k (ratioCutoff s k) - fullCoefficient s k) * R ^ (k + 1)

theorem deficit_identity {s : ℕ} (hs : 3 ≤ s) (R : ℝ) (k : ℕ) :
    deficit s R k = error s R k +
      ∑ z ∈ poles s R, (order z : ℝ) * (wave s R z ^ (k + 1)).re := by
  have h := congrArg Complex.re (expansion hs R k)
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.re_sum, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  unfold deficit error
  linarith only [h]

theorem error_bound {s : ℕ} (hs : 3 ≤ s) {R : ℝ} (hR : 0 < R)
    (hRs : R < (s : ℝ) - 1 / 2) :
    ∃ C : ℝ, ∀ k : ℕ, |error s R k| ≤ C := by
  obtain ⟨C, hC⟩ := bound hR (show R < (s : ℝ) by linarith)
  refine ⟨C + ((∑' n : ℕ, nonprimeWeight ((s : ℝ) - R) n) + 1) * R, fun k => ?_⟩
  have hh := prescribed_error_at_radius (s := s) (R := s) hs (by omega) k
  have hm := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hR.le (show R ≤ (s : ℝ) by linarith) k) (abs_nonneg _)).trans hh
  have hn := head_difference_bound hR.le s k (ratioCutoff s k) hRs
  let X := ratioCutoff s k
  have hsub : |pureCoefficient s k X - fullCoefficient s k| * R ^ k ≤
      (∑' n : ℕ, nonprimeWeight ((s : ℝ) - R) n) + 1 := by
    refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (headCoefficient s k X) _)
      (pow_nonneg hR.le k)).trans ?_
    rw [add_mul]
    exact add_le_add hn hm
  refine (abs_add_le _ _).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans (hC k)) ?_)
  rw [abs_mul, abs_of_pos (pow_pos hR _), pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsub hR.le

private theorem wave_norm {s : ℕ} {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ‖wave s R z‖ = R / dist z (s : ℂ) := by
  rw [wave, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, dist_comm, dist_eq_norm]

private theorem pole_ne {s : ℕ} (hs : 3 ≤ s) {R : ℝ} {z : ℂ} (hz : z ∈ poles s R) :
    z ≠ s := by
  intro h
  exact center_avoids hs R (h ▸ hz)

/-- An interior zero forces a positive, exponentially growing excursion
in every sufficiently long interval of the chosen progression. -/
theorem pole_excursions {s : ℕ} (hs : 3 ≤ s) {R : ℝ} (hR : 0 < R)
    (hRs : R < (s : ℝ) - 1 / 2) {z : ℂ} (hz : IsNontrivialZero z)
    (hin : dist z (s : ℂ) < R) {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, ∃ L : ℕ, ∀ N : ℕ, 0 < N → ∃ j ∈ Finset.Icc N (N + L),
      (R / dist z (s : ℂ)) ^ (d * j) / 2 - C ≤ deficit s R (d * j - 1) := by
  have hzS := (mem_poles s R z).mpr ⟨hz, hin.le⟩
  obtain ⟨C, hC⟩ := error_bound hs hR hRs
  have hn : ∀ w ∈ poles s R, wave s R w ≠ 0 := by
    intro w hw
    exact div_ne_zero (by exact_mod_cast hR.ne') (sub_ne_zero.mpr (pole_ne hs hw).symm)
  obtain ⟨L, hL⟩ := positive_powers (poles s R) (wave s R) hn d
  refine ⟨C, L, fun N hN => ?_⟩
  obtain ⟨j, hj, hj'⟩ := hL N
  have hpos := Nat.mul_pos hd (hN.trans_le (Finset.mem_Icc.mp hj).1)
  refine ⟨j, hj, ?_⟩
  rw [deficit_identity hs, Nat.sub_add_cancel hpos, ← wave_norm hR z]
  have hw (w : ℂ) (h : w ∈ poles s R) : 0 ≤ (wave s R w ^ (d * j)).re :=
    (by positivity : 0 ≤ ‖wave s R w‖ ^ (d * j) / 2).trans (hj' w h)
  have hsum := Finset.single_le_sum (s := poles s R)
    (f := fun w => (order w : ℝ) * (wave s R w ^ (d * j)).re)
    (fun w h => mul_nonneg (by positivity) (hw w h)) hzS
  have hm : 1 ≤ (order z : ℝ) := by exact_mod_cast order_pos hz
  have hterm := (hj' z hzS).trans (le_mul_of_one_le_left (hw z hzS) hm)
  linarith only [hterm.trans hsum, (abs_le.mp (hC (d * j - 1))).1]

/-- The bound may depend on the center and stride. Each length gets to
choose its own starting order. There is no absolute value. -/
def Blocks (s : ℕ) (R : ℝ) (d : ℕ) : Prop :=
  ∃ B : ℝ, ∀ L : ℕ, ∃ N : ℕ, 0 < N ∧
    ∀ j ∈ Finset.Icc N (N + L), deficit s R (d * j - 1) ≤ B

theorem blocks_iff {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d) {R : ℝ}
    (hR : 0 < R) (hRs : R < (s : ℝ) - 1 / 2) :
    Blocks s R d ↔ ∀ z : ℂ, IsNontrivialZero z → R ≤ dist z (s : ℂ) := by
  constructor
  · rintro ⟨B, hB⟩ z hz
    by_contra! hin
    obtain ⟨C, L, hL⟩ := pole_excursions hs hR hRs hz hin hd
    have hn := pole_ne hs ((mem_poles s R z).mpr ⟨hz, hin.le⟩)
    have he := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (dist_pos.mpr hn)).mpr hin)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (he.eventually (eventually_gt_atTop (2 * (B + C))))
    obtain ⟨N, hN, ha⟩ := hB (M + L)
    obtain ⟨j, hj, hx⟩ := hL (N + M) (by omega)
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    have hjm : M ≤ d * j := (show M ≤ j by omega).trans (Nat.le_mul_of_pos_left j hd)
    linarith only [hM (d * j) hjm, hx, ha j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  · intro h
    obtain ⟨C, hC⟩ := error_bound hs hR hRs
    refine ⟨C+∑ z ∈ poles s R, (order z : ℝ), fun L => ⟨1, by decide, fun j _ => ?_⟩⟩
    rw [deficit_identity hs]
    apply add_le_add ((abs_le.mp (hC _)).2)
    apply Finset.sum_le_sum
    intro z hz
    have he := le_antisymm ((mem_poles s R z).mp hz).2 (h z ((mem_poles s R z).mp hz).1)
    apply mul_le_of_le_one_right (by positivity)
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_pow, wave_norm hR, he, div_self hR.ne', one_pow]

#print axioms deficit_identity

#print axioms error_bound

#print axioms pole_excursions

#print axioms blocks_iff

end RiemannResearch.Analysis.PrimeMomentBlocks
