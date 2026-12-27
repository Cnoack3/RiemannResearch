/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Noack
-/
import RiemannResearch.RH.MertensCubicEnergy
import RiemannResearch.RH.MertensEnergyRH
import RiemannResearch.RH.BurnolCayleyJensen
import RiemannResearch.RH.TreeEulerCriterion
import RiemannResearch.RH.MertensWeightedEnergy
import RiemannResearch.RH.MertensWeightedMoments
import RiemannResearch.Analysis.FirstMellinSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sparse Pareto energy criteria for RH and bounds on zero multiplicity

Source: the user's sparse-cutoff question following `MertensCubicEnergy`.
The proof here uses a finite Mellin transform and the maximum modulus principle.
For Y = log X only cells up to floor X are used to bound the transform near the
critical line. On the far side of a half-disk the absolutely convergent tail
controls the error. A quadratic exponential permits both estimates on one contour.

Source for the general exponent: the user's finite convolution question. The
all-order proof here uses a denominator of degree m on the same half-disk.
The explicit Fourier coefficient is treated separately in the companion note.

The assumption `SparseCubic` is open. It is an input to the criterion, with no
density requirement on good cutoffs. Neither RH nor a zero statistics hypothesis
is needed for the implication.
-/

noncomputable section
open Filter Set Metric
open scoped Topology
namespace RiemannResearch.RH.MertensWeightedEnergy
open RiemannResearch.Analysis.Cesaro Burnol

/-- The exact Mellin first differences, stopped after N complete cells. -/
def stopped (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, mellinFirst s (n + 1) * (mertensPrefix (n + 1) : ℂ)

private theorem stopped_diff (N : ℕ) (s : ℂ) : DifferentiableAt ℂ (stopped N) s := by
  unfold stopped
  apply DifferentiableAt.fun_sum
  intro n _
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have h2 : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
  exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))).mul_const _

private theorem harmonic_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1)) ≤ 1 + Real.log ((N : ℝ) + 1) := by
  cases N with
  | zero => simp
  | succ n =>
    have hm : AntitoneOn (fun x : ℝ => 1 / x) (Icc 1 (1 + (n : ℝ))) := by
      intro x hx y _ hxy
      exact one_div_le_one_div_of_le (zero_lt_one.trans_le hx.1) hxy
    have hi := hm.sum_le_integral
    have hk : (0 : ℝ) ∉ uIcc 1 (1 + (n : ℝ)) := by
      rw [uIcc_of_le (by simp)]
      simp
    rw [integral_one_div hk, div_one] at hi
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (_ + 1)] at hi
    linarith [Real.log_le_log (by positivity : 0 < 1 + (n : ℝ))
      (show 1 + (n : ℝ) ≤ (n : ℝ) + 1 + 1 by linarith)]

theorem stopped_sq (N : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖stopped N s‖ ^ 2 ≤ ‖s‖ ^ 2 * (finiteEnergy 0 N * (1 + Real.log ((N : ℝ) + 1))) := by
  let a (n : ℕ) := |mertensPrefix (n + 1)| * ((n : ℝ) + 1) ^ (-1 : ℝ)
  let b (n : ℕ) := ((n : ℝ) + 1) ^ (-1 / 2 : ℝ)
  have he : ∑ n ∈ Finset.range N, a n ^ 2 = finiteEnergy 0 N := by
    unfold finiteEnergy RiemannResearch.LinearAlgebra.CumulativeCellEnergy.weightedPrefixEnergy
    apply Finset.sum_congr rfl
    intro n _
    unfold a weight mertensPrefix
    rw [mul_pow, sq_abs, pow_two (((n : ℝ) + 1) ^ (-1 : ℝ)), ← Real.rpow_add (by positivity),
      show (-1 : ℝ) + (-1) = -2 - 2 * 0 by ring, mul_comm]
  have hp : (∑ n ∈ Finset.range N, b n ^ 2) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    refine le_trans (le_of_eq ?_) (harmonic_bound N)
    apply Finset.sum_congr rfl
    intro n _
    unfold b
    rw [pow_two, ← Real.rpow_add (by positivity), show (-1 / 2 : ℝ) + -1 / 2 = -1 by ring,
      Real.rpow_neg_one, one_div]
  have hn : ‖stopped N s‖ ≤ ‖s‖ * ∑ n ∈ Finset.range N, a n * b n := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hv := mellinFirst_norm_le s (by linarith) (n + 1) (Nat.succ_pos _)
    rw [Nat.cast_add, Nat.cast_one] at hv
    refine (mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp) (show -s.re - 1 ≤ -1 + -1 / 2 by linarith))
        (norm_nonneg _))) (abs_nonneg _)).trans_eq ?_
    dsimp [a, b]
    rw [mul_assoc (|mertensPrefix _|), ← Real.rpow_add (by positivity)]
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
  rw [he] at hc
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_left hp (finiteEnergy_nonneg _ _))) (sq_nonneg _)

private def major (n : ℕ) : ℝ :=
  |mertensPrefix (n + 1)| * ((n : ℝ) + 1) ^ (-1 - 3 / 2 : ℝ)

private theorem major_sum : Summable major :=
  summable_absolute_mertens_moment (1 / 2) (3 / 2) hasFiniteEnergy_half (by norm_num)

private def cost : ℝ := ∑' n, major n

private theorem cost_nonneg : 0 ≤ cost :=
  tsum_nonneg fun i => by unfold major; positivity

private theorem tail (N : ℕ) {s : ℂ} (hs : 5 / 2 ≤ s.re) :
    ((N : ℝ) + 1) * ‖mertensTransform s - stopped N s‖ ≤ ‖s‖ * cost := by
  let f (n : ℕ) := mellinFirst s (n + 1) * (mertensPrefix (n + 1) : ℂ)
  have hf : Summable f :=
    mertensTransform_summable _ hasFiniteEnergy_half (by linarith) (by linarith)
  have hft : Summable (fun i => f (i + N)) := (summable_nat_add_iff N).mpr hf
  have he : mertensTransform s - stopped N s = ∑' i, f (i + N) := by
    change (∑' n, f n) - ∑ n ∈ Finset.range N, f n = _
    exact sub_eq_iff_eq_add.mpr ((hf.sum_add_tsum_nat_add N).symm.trans (add_comm _ _))
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hft.norm)
    (by positivity : 0 ≤ (N : ℝ) + 1)).trans ?_
  have hm : Summable (fun i => major (i + N)) := (summable_nat_add_iff N).mpr major_sum
  have hcost : ∑' i, major (i + N) ≤ cost := by
    unfold cost
    rw [← major_sum.sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by unfold major; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (norm_nonneg s))
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine ((hft.norm.mul_left _).tsum_le_tsum ?_ (hm.mul_left _))
  intro i
  let n := i + N
  have hn : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by simp [n]
  have hx : 0 < (n : ℝ) + 1 := by positivity
  have hpow := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n : ℝ) + 1 by simp)
    (show -s.re - 1 ≤ -1 - 3 / 2 - 1 by linarith)
  have hh := mellinFirst_norm_le s (by linarith) (n + 1) (Nat.succ_pos _)
  rw [Nat.cast_add, Nat.cast_one] at hh
  change ((N : ℝ) + 1) * ‖mellinFirst s (n + 1) * (mertensPrefix (n + 1) : ℂ)‖ ≤
    ‖s‖ * major n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul hn (mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))) (abs_nonneg _))
    (by positivity) hx.le).trans_eq ?_
  unfold major
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp

private def A (s : ℂ) := s * regularZetaRatio s

private theorem A_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ A s := by
  exact analyticAt_id.mul (analyticAt_regularZetaRatio (by intro e; simp [e] at hs))

private theorem A_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    A s = (s - 1) * riemannZeta s := by
  have hn : s ≠ 0 := by intro e; simp [e] at hs
  unfold A
  rw [regularZetaRatio_eq hs h1]
  field_simp

private theorem A_recip {s : ℂ} (hs : 5 / 2 ≤ s.re) :
    A s * mertensTransform s = s - 1 := by
  have hne : s ≠ 1 := by intro he; norm_num [he] at hs
  rw [A_eq (by linarith) hne, mertensTransform_eq_inv_zeta _ hasFiniteEnergy_half
    (by linarith) (by linarith), mul_assoc,
    mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_le_re (by linarith)), mul_one]

private def cap : Set ℂ := closedBall (0 : ℂ) 4 ∩ {z : ℂ | 0 ≤ z.re}

private theorem compact_cap : IsCompact cap :=
  (isCompact_closedBall (0 : ℂ) 4).inter_right
    (isClosed_le continuous_const Complex.continuous_re)

private theorem cap_norm {z : ℂ} (hz : z ∈ cap) : ‖z‖ ≤ 4 := by
  simpa using hz.1

private theorem cap_pos {ρ z : ℂ} (hr : 1 / 2 ≤ ρ.re) (hz : z ∈ cap) :
    0 < (ρ + z).re := by
  rw [Complex.add_re]
  linarith [show 0 ≤ z.re from hz.2]

private theorem rim {z : ℂ} (hz : z ∈ frontier cap) :
    z ∈ cap ∧ (2 ≤ z.re ∨ (z + z ^ 2).re ≤ 0) := by
  have hc : z ∈ cap := compact_cap.isClosed.closure_eq ▸ hz.1
  refine ⟨hc, or_iff_not_imp_left.mpr fun h => ?_⟩
  have he : (z + z ^ 2).re = z.re + 2*z.re^2 - ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two z, Complex.add_re, Complex.mul_re]
    ring
  by_cases hh : ‖z‖ < 4
  · have h0 : z.re ≤ 0 := by
      by_contra! hn
      apply hz.2
      apply mem_interior_iff_mem_nhds.mpr
      apply inter_mem
      · exact closedBall_mem_nhds_of_mem (by simpa using hh)
      · exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hn)
          (fun x h => show 0 ≤ x.re from le_of_lt (show 0 < x.re from h))
    nlinarith [show 0 ≤ z.re from hc.2, sq_nonneg ‖z‖]
  · have h4 := le_antisymm (cap_norm hc) (not_lt.mp hh)
    rw [he, h4]
    nlinarith [show 0 ≤ z.re from hc.2]

private theorem local_quadratic {ρ : ℂ} (h1 : ρ ≠ 1)
    (hz : riemannZeta ρ = 0) (hd : deriv riemannZeta ρ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝 ρ, ‖riemannZeta s‖ ≤ C * ‖s - ρ‖ ^ 2 := by
  by_cases hu : ∀ᶠ s in 𝓝 ρ, riemannZeta s = 0
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hu] with s hs
    rw [hs, norm_zero]
    positivity
  obtain ⟨m, g, hg, hg0, hfac⟩ :=
    (analyticAt_riemannZeta h1).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hu
  have hm0 : m ≠ 0 := by
    intro e
    apply hg0
    simpa [e, hz] using hfac.self_of_nhds.symm
  have hm1 : m ≠ 1 := by
    intro e
    have he : riemannZeta =ᶠ[𝓝 ρ] fun z => (z - ρ) * g z := by
      filter_upwards [hfac] with z hf
      simpa [e, smul_eq_mul] using hf
    have hh := (((hasDerivAt_id' ρ).sub_const ρ).mul
      hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
    rw [hh.deriv] at hd
    apply hg0
    simpa using hd
  refine ⟨‖g ρ‖ + 1, by positivity, ?_⟩
  filter_upwards [hfac, hg.continuousAt.tendsto.norm.eventually_lt_const
    (show ‖g ρ‖ < ‖g ρ‖ + 1 by linarith), ball_mem_nhds ρ (by norm_num : (0 : ℝ) < 1)]
    with s he hb hr
  rw [he, smul_eq_mul, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul hb.le (pow_le_pow_of_le_one (norm_nonneg _)
    (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hr)) (by omega))
    (by positivity) (by positivity)

private theorem local_power {m : ℕ} {ρ : ℂ} (h1 : ρ ≠ 1)
    (h : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝 ρ, ‖riemannZeta s‖ ≤ C * ‖s - ρ‖ ^ m := by
  by_cases hu : ∀ᶠ s in 𝓝 ρ, riemannZeta s = 0
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hu] with s hs
    rw [hs, norm_zero]
    positivity
  have ha := analyticAt_riemannZeta h1
  obtain ⟨k, g, hg, hg0, hfac⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hu
  have heq : analyticOrderAt riemannZeta ρ = (k : ℕ∞) :=
    ha.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hg0, hfac⟩
  rw [heq] at h
  have hmk : m ≤ k := by exact_mod_cast h
  refine ⟨‖g ρ‖ + 1, by positivity, ?_⟩
  filter_upwards [hfac, hg.continuousAt.tendsto.norm.eventually_lt_const
    (show ‖g ρ‖ < ‖g ρ‖ + 1 by linarith), ball_mem_nhds ρ (by norm_num : (0 : ℝ) < 1)]
    with s he hb hr
  rw [he, smul_eq_mul, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul hb.le (pow_le_pow_of_le_one (norm_nonneg _)
    (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hr)) hmk)
    (by positivity) (by positivity)

private theorem cap_power {m : ℕ} {ρ : ℂ} (hr : 1 / 2 ≤ ρ.re) (h1 : ρ ≠ 1)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝 ρ, ‖riemannZeta s‖ ≤ C * ‖s - ρ‖ ^ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ cap, ‖A (ρ + z)‖ ≤ B * ‖z‖ ^ m := by
  obtain ⟨C, hC, hc⟩ := hl
  obtain ⟨r, hr', he⟩ := Metric.mem_nhds_iff.mp
    (hc.and (eventually_ne_nhds h1))
  have hcont : ContinuousOn (fun z => A (ρ + z)) cap := by
    intro z hz'
    exact ((A_analytic (cap_pos hr hz')).continuousAt.comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  obtain ⟨D, hD⟩ := compact_cap.exists_bound_of_continuousOn hcont
  let B := (‖ρ‖ + 5) * C + |D| / r^m
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro z h
  by_cases hs : ‖z‖ < r
  · have hm : ρ + z ∈ ball ρ r := by simpa [mem_ball, dist_eq_norm] using hs
    obtain ⟨h₂, hne⟩ := he hm
    change ‖riemannZeta (ρ + z)‖ ≤ C * ‖ρ + z - ρ‖ ^ m at h₂
    rw [add_sub_cancel_left] at h₂
    rw [A_eq (cap_pos hr h) hne, norm_mul]
    have hv : ‖ρ + z - 1‖ ≤ ‖ρ‖ + 5 := by
      linarith [norm_sub_le (ρ + z) 1, norm_add_le ρ z, cap_norm h, norm_one (α := ℂ)]
    refine (mul_le_mul hv h₂ (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hu := (div_mul_cancel₀ |D| (pow_ne_zero m hr'.ne')).symm
    refine (hD z h).trans ((le_abs_self _).trans (hu.le.trans ?_))
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (pow_le_pow_left₀ hr'.le (le_of_not_gt hs) m) (by positivity) (by unfold B; positivity)
private def defect (ρ : ℂ) (N : ℕ) (z : ℂ) :=
  (ρ + z - 1) - A (ρ + z) * stopped N (ρ + z)

private def aux (m : ℕ) (ρ : ℂ) (N : ℕ) (Y : ℝ) (z : ℂ) :=
  defect ρ N z * Complex.exp (((Y / 32 : ℝ) : ℂ) * (z + z ^ 2)) /
    (1 + (Y : ℂ) * z)^m

private theorem denom {Y : ℝ} (hy : 0 ≤ Y) {z : ℂ} (hz : z ∈ cap) :
    1 + Y^2 * ‖z‖^2 ≤ ‖1 + (Y : ℂ) * z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  nlinarith only [mul_nonneg hy (show 0 ≤ z.re from hz.2)]

private theorem aux_diff (m : ℕ) {ρ : ℂ} (hr : 1 / 2 ≤ ρ.re) (N : ℕ) {Y : ℝ} (hy : 0 ≤ Y) :
    DifferentiableOn ℂ (aux m ρ N Y) (closure cap) := by
  rw [compact_cap.isClosed.closure_eq]
  intro z hz
  have hn : 1 + (Y : ℂ) * z ≠ 0 := by
    intro he
    have hw := denom hy hz
    rw [he, norm_zero] at hw
    nlinarith [mul_nonneg (sq_nonneg Y) (sq_nonneg ‖z‖)]
  have hi : DifferentiableAt ℂ (fun z => ρ + z) z :=
    (differentiableAt_const ρ).add differentiableAt_id
  have hd : DifferentiableAt ℂ (defect ρ N) z :=
    (hi.sub_const 1).sub (((A_analytic (cap_pos hr hz)).differentiableAt.comp z hi).mul
      ((stopped_diff N (ρ + z)).comp z hi))
  exact ((hd.mul (by fun_prop : DifferentiableAt ℂ
    (fun z => Complex.exp (((Y / 32 : ℝ) : ℂ) * (z + z ^ 2))) z)).div
    (by fun_prop : DifferentiableAt ℂ (fun z => (1 + (Y : ℂ) * z)^m) z)
    (pow_ne_zero m hn)).differentiableWithinAt

private theorem aux_norm (m : ℕ) (ρ : ℂ) (N : ℕ) (Y : ℝ) (z : ℂ) :
    ‖aux m ρ N Y z‖ = ‖defect ρ N z‖ * Real.exp (Y / 32 * (z + z ^ 2).re) /
      ‖1 + (Y : ℂ) * z‖^m := by
  simp [aux, norm_pow, Complex.norm_exp, Complex.mul_re]

private def barrier (m : ℕ) (ρ : ℂ) (B : ℝ) :=
  4^m * (‖ρ‖ + 5) + B + 2 * 4^m * B * ((‖ρ‖ + 5) * cost)

private theorem barrier_pos (m : ℕ) (ρ : ℂ) {B : ℝ} (hb : 0 < B) : 0 < barrier m ρ B := by
  have := cost_nonneg
  unfold barrier
  positivity

private theorem outer_bound {m : ℕ} {ρ : ℂ} (hr : 1 / 2 ≤ ρ.re)
    {N : ℕ} {Y B : ℝ} (hy : 0 ≤ Y) (hb : 0 < B)
    (hn : Real.exp Y ≤ 2 * ((N : ℝ) + 1))
    {p : ℂ → ℂ} {z : ℂ} (hz : z ∈ cap)
    (ha : ‖p z * A (ρ + z)‖ ≤ B * ‖z‖ ^ m) (hu : 2 ≤ z.re) :
    ‖p z * defect ρ N z‖ * Real.exp (Y / 32 * (z + z ^ 2).re) ≤
      2 * 4^m * B * ((‖ρ‖ + 5) * cost) := by
  have hs : 5 / 2 ≤ (ρ + z).re := by rw [Complex.add_re]; linarith
  have he : (z + z ^ 2).re ≤ 32 := by
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_pow]
    nlinarith [norm_nonneg z, cap_norm hz]
  have hex : Real.exp (Y / 32 * (z + z ^ 2).re) ≤ 2 * ((N : ℝ) + 1) := by
    apply le_trans _ hn
    rw [Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left he hy]
  have hA : ‖p z * A (ρ + z)‖ ≤ 4^m * B := by
    refine ha.trans ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) (cap_norm hz) m) hb.le
  have ht := (tail N hs).trans (mul_le_mul_of_nonneg_right
    (show ‖ρ + z‖ ≤ ‖ρ‖ + 5 by linarith [norm_add_le ρ z, cap_norm hz]) cost_nonneg)
  have hid : p z * defect ρ N z =
      p z * A (ρ + z) * (mertensTransform (ρ + z) - stopped N (ρ + z)) := by
    rw [mul_assoc, mul_sub (A _), A_recip hs]
    rfl
  rw [hid, norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hex
    (Real.exp_pos _).le (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * 4^m * B by positivity) using 1
  ring

private theorem barrier_bound {m : ℕ} {ρ : ℂ} (hr : 1 / 2 ≤ ρ.re)
    {N : ℕ} {Y B : ℝ} (hy : 0 ≤ Y) (hb : 0 < B)
    (hn : Real.exp Y ≤ 2 * ((N : ℝ) + 1))
    (hp : ∀ z ∈ cap, ‖stopped N (ρ + z)‖ ≤ Y ^ m)
    {p : ℂ → ℂ} (hpd : Differentiable ℂ p) (hpb : ∀ z ∈ cap, ‖p z‖ ≤ 4^m)
    (ha : ∀ z ∈ cap, ‖p z * A (ρ + z)‖ ≤ B * ‖z‖ ^ m) {w : ℂ} (hw : w ∈ cap) :
    ‖p w * defect ρ N w‖ * Real.exp (Y / 32 * (w + w ^ 2).re) ≤
      barrier m ρ B * ‖1 + (Y : ℂ) * w‖^m := by
  have hc := cost_nonneg
  have hd : DiffContOnCl ℂ (fun z => p z * aux m ρ N Y z) cap :=
    (hpd.differentiableOn.mul (aux_diff m hr N hy)).diffContOnCl
  have hnorm (z : ℂ) :
      ‖p z * aux m ρ N Y z‖ = ‖p z * defect ρ N z‖ *
        Real.exp (Y / 32 * (z + z ^ 2).re) / ‖1 + (Y : ℂ) * z‖^m := by
    rw [norm_mul, aux_norm, norm_mul]
    ring
  have base (z : ℂ) (hz : z ∈ cap) : 1 ≤ ‖1 + (Y : ℂ) * z‖ ∧
      Y * ‖z‖ ≤ ‖1 + (Y : ℂ) * z‖ := by
    constructor <;> nlinarith only [denom hy hz, norm_nonneg (1 + (Y : ℂ) * z),
      sq_nonneg (Y * ‖z‖)]
  have hden (z : ℂ) (hz : z ∈ cap) : 1 ≤ ‖1 + (Y : ℂ) * z‖^m :=
    one_le_pow₀ (base z hz).1
  rw [← div_le_iff₀ (zero_lt_one.trans_le (hden w hw)), ← hnorm]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le compact_cap.isBounded hd ?_
    (subset_closure hw)
  intro z hz
  obtain ⟨hz', hu⟩ := rim hz
  rw [hnorm, div_le_iff₀ (zero_lt_one.trans_le (hden z hz'))]
  rcases hu with hu | hu
  · refine (outer_bound hr hy hb hn hz' (ha z hz') hu).trans ?_
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 4^m * (‖ρ‖ + 5) + B)).trans
      (le_mul_of_one_le_right (barrier_pos m ρ hb).le (hden z hz'))
  · have he : Real.exp (Y / 32 * (z + z ^ 2).re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu)
    refine (mul_le_of_le_one_right (norm_nonneg _) he).trans ?_
    unfold defect
    rw [mul_sub, ← mul_assoc (p z) (A _)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul (p z * A _)]
    have hs : ‖ρ + z - 1‖ ≤ ‖ρ‖ + 5 := by
      linarith [norm_sub_le (ρ + z) 1, norm_add_le ρ z, cap_norm hz', norm_one (α := ℂ)]
    refine (add_le_add (mul_le_mul (hpb z hz') hs (norm_nonneg _) (by positivity))
      (mul_le_mul (ha z hz') (hp z hz') (norm_nonneg _) (by positivity))).trans ?_
    have h₁ := le_mul_of_one_le_right
      (show 0 ≤ 4^m * (‖ρ‖ + 5) by positivity) (hden z hz')
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity : 0 ≤ Y * ‖z‖) (base z hz').2 m) hb.le
    rw [mul_pow] at h₂
    unfold barrier
    have h₃ : 0 ≤ 2 * 4^m * B * ((‖ρ‖ + 5) * cost) * ‖1 + (Y : ℂ) * z‖^m := by
      positivity
    linarith only [h₁, h₂, h₃]

open MeasureTheory RiemannResearch.NumberTheory.PrimeNumberTheorem

/-- Arbitrarily small normalized energy at cofinal real cutoffs. Use m ≥ 1. -/
def SparsePower (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ X : ℝ, 1 ≤ X ∧ L ≤ Real.log X ∧
    paretoEnergy X ≤ ε * Real.log X ^ (2 * m - 1)

/-- Arbitrarily large real cutoffs, with no quantitative spacing constraint. -/
def SparseCubic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ X : ℝ, 1 ≤ X ∧ L ≤ Real.log X ∧
    paretoEnergy X ≤ ε * Real.log X ^ 3

private theorem complete_cells {X : ℝ} (hx : 1 ≤ X) :
    ∃ N : ℕ, (N : ℝ) + 1 ≤ X ∧ X ≤ 2 * ((N : ℝ) + 1) ∧
      finiteEnergy 0 N ≤ 2 * paretoEnergy X := by
  let N := ⌊X⌋₊ - 1
  have ht : ⌊X⌋₊ = N + 1 := by
    have := Nat.floor_pos.mpr hx
    unfold N
    omega
  have hn : (N : ℝ) + 1 ≤ X := by
    simpa only [ht, Nat.cast_succ] using Nat.floor_le (by linarith : 0 ≤ X)
  have hu : X ≤ (N : ℝ) + 1 + 1 := by
    simpa only [ht, Nat.cast_succ] using (Nat.lt_floor_add_one X).le
  refine ⟨N, hn, by linarith [Nat.cast_nonneg (α := ℝ) N], (prefix_le_pareto N).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f (x : ℝ) := |M x|^2 / x ^ 2
  have hi := (paretoEnergy_cells (N + 1)).1
  rw [Nat.cast_succ] at hi
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le (hx.trans hu)).mp hi
  have h2 : IntervalIntegrable f volume ((N : ℝ) + 1) X :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hn).mpr
      (hi'.mono_set (Icc_subset_Icc (by simp) hu))
  unfold paretoEnergy
  rw [← intervalIntegral.integral_add_adjacent_intervals (paretoEnergy_cells N).1 h2]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hn
    (fun x _ => by positivity))

private theorem sparse_stopped (m : ℕ) (hm : 1 ≤ m) (H : SparsePower m) {ρ : ℂ} (hr : 1 / 2 ≤ ρ.re)
    {δ : ℝ} (hd : 0 < δ) (L : ℝ) :
    ∃ Y : ℝ, ∃ N : ℕ, 1 ≤ Y ∧ L ≤ Y ∧ Real.exp Y ≤ 2 * ((N : ℝ) + 1) ∧
      ∀ z ∈ cap, ‖stopped N (ρ + z)‖ ≤ δ * Y^m := by
  let ε := δ^2 / (4 * (‖ρ‖ + 5)^2)
  obtain ⟨X, hx, hl, he⟩ := H ε (by unfold ε; positivity) (max 1 L)
  obtain ⟨N, hn, hu, hf⟩ := complete_cells hx
  obtain ⟨hy, hl'⟩ := max_le_iff.mp hl
  have hx' : 0 < X := zero_lt_one.trans_le hx
  refine ⟨Real.log X, N, hy, hl', (Real.exp_log hx').le.trans hu, ?_⟩
  intro z hz
  have hs : 1 / 2 ≤ (ρ + z).re := by
    rw [Complex.add_re]
    linarith [show 0 ≤ z.re from hz.2]
  have hr' : ‖ρ + z‖ ≤ ‖ρ‖ + 5 := by linarith [norm_add_le ρ z, cap_norm hz]
  have ht : 1 + Real.log ((N : ℝ) + 1) ≤ 2 * Real.log X :=
    by linarith [Real.log_le_log (by positivity) hn]
  have hv : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by simp)
  have hq := hf.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
  have hsq : ‖stopped N (ρ + z)‖^2 ≤ (δ * Real.log X ^ m)^2 := by
    refine (stopped_sq N hs).trans ?_
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr' 2)
      (mul_le_mul hq ht (by positivity) ((finiteEnergy_nonneg 0 N).trans hq))
      (mul_nonneg (finiteEnergy_nonneg _ _) (by positivity)) (sq_nonneg _)).trans_eq ?_
    have hid : Real.log X ^ (2 * m - 1) * Real.log X = (Real.log X ^ m)^2 := by
      rw [← pow_succ, ← pow_mul, show 2 * m - 1 + 1 = m * 2 by omega]
    unfold ε
    have hpos : 0 < ‖ρ‖ + 5 := by positivity
    field_simp
    linarith only [hid]
  exact le_of_sq_le_sq hsq (mul_nonneg hd.le (pow_nonneg (Real.log_nonneg hx) _))

/-- The exponential on the positive radius beats any fixed multiple of the denominator. -/
private theorem choose_radius (m : ℕ) (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, K ≤ t → D * (1 + t)^m < Real.exp (t / 32) := by
  obtain ⟨x, hx⟩ := eventually_atTop.1
    ((Real.tendsto_exp_div_pow_atTop m).eventually (eventually_gt_atTop (64^m * |D|)))
  refine ⟨max 1 (32*x), le_max_left _ _, ?_⟩
  intro t ht
  obtain ⟨ht', hu⟩ := max_le_iff.mp ht
  have hp : 0 < t := by linarith
  have he : 64^m * |D| < Real.exp (t / 32) / (t / 32)^m := hx _ (by linarith)
  rw [lt_div_iff₀ (by positivity)] at he
  refine lt_of_le_of_lt ?_ he
  refine (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans ?_
  rw [mul_comm (64^m) |D|, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m)
    (abs_nonneg _)

private theorem real_point {t Y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ Y) :
    ‖1 + (Y : ℂ) * (t : ℂ)‖ = 1 + Y*t ∧
      Real.exp (Y*t / 32) ≤ Real.exp (Y / 32 * ((t : ℂ) + (t : ℂ)^2).re) := by
  constructor
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · rw [Real.exp_le_exp, Complex.add_re, pow_two, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    linarith only [mul_nonneg hy (sq_nonneg t)]

private theorem real_mem {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 4) : (t : ℂ) ∈ cap := by
  refine ⟨?_, ht⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg ht] using hu

private theorem no_local_power {m : ℕ} (hm : 1 ≤ m) (H : SparsePower m)
    {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (hloc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝 ρ, ‖riemannZeta s‖ ≤ C * ‖s - ρ‖ ^ m) :
    False := by
  have h1 : ρ ≠ 1 := by intro e; norm_num [e] at hr
  obtain ⟨B, hb, ha⟩ := cap_power hr.ge h1 hloc
  obtain ⟨K, hk, hK⟩ := choose_radius m (8 * barrier m ρ B)
  have hk' : 0 < K := by linarith
  let δ := min 1 ((1/8) / (B * K^m))
  have hd' : 0 < δ := by unfold δ; positivity
  obtain ⟨Y, N, hy, hl, hn, hp⟩ := sparse_stopped m hm H hr.ge hd' (4 * K)
  have hy' : 0 < Y := by linarith
  let t := K / Y
  have ht : 0 < t := by unfold t; positivity
  have hyt : Y * t = K := mul_div_cancel₀ _ hy'.ne'
  have ht' : t ≤ 1/4 := (div_le_iff₀ hy').mpr (by linarith)
  have hw := real_mem ht.le (by linarith)
  have hp' (z : ℂ) (hu : z ∈ cap) : ‖stopped N (ρ + z)‖ ≤ Y^m :=
    (hp z hu).trans (mul_le_of_le_one_left (pow_nonneg hy'.le m) (min_le_left _ _))
  have h := barrier_bound (m := m) hr.ge hy'.le hb hn hp' (p := fun _ => 1)
    (differentiable_const _) (by intros; rw [norm_one]; exact one_le_pow₀ (by norm_num)) (by simpa using ha) hw
  have hlower : 1/4 ≤ ‖ρ + (t : ℂ) - 1‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.add_re, hr, Complex.ofReal_re, Complex.one_re]
    linarith [neg_le_abs (1 / 2 + t - 1)]
  have hupper : ‖A (ρ + (t : ℂ)) * stopped N (ρ + (t : ℂ))‖ ≤ 1/8 := by
    rw [norm_mul]
    refine (mul_le_mul (ha _ hw) (hp _ hw) (norm_nonneg _) (by positivity)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hm : δ * (B * K^m) ≤ 1/8 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have heq : B * t^m * (δ * Y^m) = δ * (B * K^m) := by rw [← hyt, mul_pow]; ring
    exact heq.le.trans hm
  have hd0 : 1/8 ≤ ‖defect ρ N (t : ℂ)‖ := by
    unfold defect
    refine le_trans ?_ (norm_sub_norm_le _ _)
    linarith
  obtain ⟨he, he'⟩ := real_point ht.le hy'.le
  rw [one_mul, he, hyt] at h
  rw [hyt] at he'
  have ht0 := (mul_le_mul hd0 he' (Real.exp_pos _).le (norm_nonneg _)).trans h
  linarith only [ht0, hK K le_rfl]

/-- A single multiple zero on the line precludes even a sparse subcubic bound. -/
theorem simple_on_line_of_sparse (H : SparseCubic) {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (hz : riemannZeta ρ = 0) : deriv riemannZeta ρ ≠ 0 := by
  intro hd
  have h1 : ρ ≠ 1 := by intro e; norm_num [e] at hr
  exact no_local_power (m := 2) (by decide) H hr (local_quadratic h1 hz hd)

private theorem right_nonzero {m : ℕ} (hm : 1 ≤ m) (H : SparsePower m) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hs' : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  have h1 : s ≠ 1 := by intro e; simp [e] at hs'
  let t := s.re - 1 / 2
  let ρ := s - (t : ℂ)
  have ht : 0 < t := by unfold t; linarith
  have hr : 1 / 2 ≤ ρ.re := by
    rw [show ρ = s - (t : ℂ) from rfl, Complex.sub_re, Complex.ofReal_re]
    unfold t
    linarith
  have hw := real_mem ht.le (by unfold t; linarith)
  have hcont : ContinuousOn (fun z => A (ρ + z)) cap := by
    intro z hz'
    exact ((A_analytic (cap_pos hr hz')).continuousAt.comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  obtain ⟨D, hD⟩ := compact_cap.exists_bound_of_continuousOn hcont
  let B := |D| + 1
  have hb : 0 < B := by unfold B; positivity
  have ha (z : ℂ) (hu : z ∈ cap) : ‖z^m * A (ρ + z)‖ ≤ B * ‖z‖^m := by
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hD z hu).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))) (by positivity)
  let c := t^m * ‖s - 1‖
  have hc : 0 < c := mul_pos (pow_pos ht m) (norm_pos_iff.mpr (sub_ne_zero.mpr h1))
  obtain ⟨K, _, hK⟩ := choose_radius m (barrier m ρ B / c)
  obtain ⟨Y, N, hy, hl, hn, hp⟩ := sparse_stopped m hm H hr one_pos (K / t)
  have hy' : 0 < Y := by linarith
  have hpb (z : ℂ) (hu : z ∈ cap) : ‖z^m‖ ≤ 4^m := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) (cap_norm hu) m
  have h := barrier_bound (m := m) hr hy'.le hb hn (by simpa using hp) (p := fun z => z^m)
    (by fun_prop) hpb ha hw
  have he : defect ρ N (t : ℂ) = s - 1 := by
    unfold defect ρ
    rw [sub_add_cancel, A_eq (by linarith) h1, hz]
    ring
  obtain ⟨hnorm, he'⟩ := real_point ht.le hy'.le
  rw [he, hnorm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h
  have hu := (mul_le_mul_of_nonneg_left he' hc.le).trans h
  have hf := hK _ ((div_le_iff₀ ht).mp hl)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm _ c] at hf
  exact (not_lt_of_ge hu) hf

/-- The sparse integral bound itself rules out off-line zeros. -/
theorem SparsePower.rh {m : ℕ} (H : SparsePower m) (hm : 1 ≤ m) : RiemannHypothesis := by
  apply PrimeTreeEuler.riemannHypothesis_iff_rootExtends.mpr
  refine ⟨fun s => (s - 1) / A s, ?_, ?_⟩
  · intro s hs
    change (1 / 2 : ℝ) < s.re at hs
    have hne : A s ≠ 0 := by
      by_cases h : s = 1
      · simp [h, A]
      rw [A_eq (by linarith) h]
      exact mul_ne_zero (sub_ne_zero.mpr h) (right_nonzero hm H hs)
    have hf : AnalyticAt ℂ (fun x : ℂ => x - 1) s := analyticAt_id.sub analyticAt_const
    exact hf.div (A_analytic (by linarith)) hne
  · intro s hs
    change Tendsto _ atTop (𝓝 ((s - 1) / A s))
    have h1 : s ≠ 1 := by intro e; simp [e] at hs
    have he : (s - 1) / A s = (riemannZeta s)⁻¹ := by
      rw [A_eq (by linarith) h1]
      have := sub_ne_zero.mpr h1
      have := riemannZeta_ne_zero_of_one_le_re hs.le
      field_simp
    rw [he]
    exact PrimeTreeEuler.tendsto_treeRoot hs

theorem SparseCubic.rh (H : SparseCubic) : RiemannHypothesis :=
  SparsePower.rh (m := 2) H (by decide)

/-- A zero of order at least m forces a strictly positive lower bound at every large cutoff. -/
theorem order_forces_energy {m : ℕ} (hm : 1 ≤ m) {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (ho : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * Real.log X ^ (2 * m - 1) < paretoEnergy X := by
  have h1 : ρ ≠ 1 := by intro e; norm_num [e] at hr
  have hn : ¬ SparsePower m := fun h => no_local_power hm h hr (local_power h1 ho)
  unfold SparsePower at hn
  push Not at hn
  obtain ⟨c, hc, L, h⟩ := hn
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop L)] with X hx hl
  exact h X hx hl


/-- Even one higher-order zero makes the lower normalization diverge. -/
theorem higher_order_diverges {m : ℕ} (hm : 1 ≤ m) {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (ho : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt riemannZeta ρ) :
    Tendsto (fun X => paretoEnergy X / Real.log X ^ (2 * m - 1)) atTop atTop := by
  obtain ⟨c, hc, he⟩ := order_forces_energy (by omega : 1 ≤ m + 1) hr ho
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [he, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (b/c)))]
    with X hx hy
  obtain ⟨hy₁, hy₂⟩ := max_le_iff.mp hy
  have hp : 0 < Real.log X := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans ?_ hx.le
  rw [show 2 * (m + 1) - 1 = 2 + (2 * m - 1) by omega, pow_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hb := (div_le_iff₀ hc).mp hy₂
  nlinarith only [hb, mul_le_mul_of_nonneg_left
    (show Real.log X ≤ Real.log X ^ 2 by nlinarith) hc.le]

/-- The conclusion concerns actual zeta zeros and the actual Pareto integral. -/
theorem rh_and_order_of_sparse_sequence {m : ℕ} (hm : 1 ≤ m)
    {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    (he : (fun n => paretoEnergy (X n)) =o[atTop] (fun n => Real.log (X n) ^ (2 * m - 1))) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 →
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) → ρ ≠ 1 →
      analyticOrderAt riemannZeta ρ < (m : ℕ∞) := by
  have H : SparsePower m := by
    intro ε hε L
    obtain ⟨n, hn, h1, hl⟩ := ((he.bound hε).and ((hx.eventually (eventually_ge_atTop 1)).and
      ((Real.tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop L)))).exists
    refine ⟨X n, h1, hl, ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_nonneg h1) (2 * m - 1))] at hn
    exact (le_abs_self _).trans hn
  have hrh := H.rh hm
  exact ⟨hrh, fun ρ hz hn h1 => lt_of_not_ge fun ho =>
    no_local_power hm H (hrh ρ hz hn h1) (local_power h1 ho)⟩


/-- Bounded normalized energy on a sparse sequence allows order m but excludes
every higher order. The proof spends only one of the two spare logarithms. -/
theorem rh_and_order_le_of_sparse_bound {m : ℕ} (hm : 1 ≤ m)
    {X : ℕ → ℝ} (hx : Tendsto X atTop atTop) {B : ℝ}
    (he : ∀ᶠ j in atTop, paretoEnergy (X j) ≤ B * Real.log (X j) ^ (2 * m - 1)) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 →
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) → ρ ≠ 1 →
      analyticOrderAt riemannZeta ρ < ((m + 1 : ℕ) : ℕ∞) := by
  have H : SparsePower (m + 1) := by
    intro ε hε L
    obtain ⟨j, hj, h1, hL⟩ := (he.and ((hx.eventually (eventually_ge_atTop 1)).and
      ((Real.tendsto_log_atTop.comp hx).eventually
        (eventually_ge_atTop (max L (max 1 (B / ε))))))).exists
    change max L (max 1 (B / ε)) ≤ Real.log (X j) at hL
    obtain ⟨hL, hY⟩ := max_le_iff.mp hL
    obtain ⟨hY, hb⟩ := max_le_iff.mp hY
    refine ⟨X j, h1, hL, hj.trans ?_⟩
    rw [show 2 * (m + 1) - 1 = 2 + (2 * m - 1) by omega, pow_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.log_nonneg h1) _)
    exact ((div_le_iff₀ hε).mp hb).trans (by
      rw [mul_comm _ ε]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hε.le)
  have hm' : 1 ≤ m + 1 := by omega
  have hrh := H.rh hm'
  exact ⟨hrh, fun ρ hz hn h1 => lt_of_not_ge fun ho =>
    no_local_power hm' H (hrh ρ hz hn h1) (local_power h1 ho)⟩

/-- There is a positive lower bound at every large cutoff if the line has a multiple zero. -/
theorem multiple_forces_cubic {ρ : ℂ} (hr : ρ.re = 1 / 2) (hz : riemannZeta ρ = 0)
    (hd : deriv riemannZeta ρ = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, c * Real.log X ^ 3 < paretoEnergy X := by
  have hn : ¬ SparseCubic := fun h => simple_on_line_of_sparse h hr hz hd
  unfold SparseCubic at hn
  push Not at hn
  obtain ⟨c, hc, L, h⟩ := hn
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop L)] with X hx hl
  exact h X hx hl

theorem sparseCubic_of_sequence {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    (he : (fun n => paretoEnergy (X n)) =o[atTop] (fun n => Real.log (X n) ^ 3)) :
    SparseCubic := by
  intro ε hε L
  obtain ⟨n, hn, h1, hl⟩ := ((he.bound hε).and ((hx.eventually (eventually_ge_atTop 1)).and
    ((Real.tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop L)))).exists
  refine ⟨X n, h1, hl, ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_nonneg h1) 3)] at hn
  exact (le_abs_self _).trans hn

/-- No density or spacing condition on X. RH and simplicity are both conclusions. -/
theorem rh_and_simple_of_sparse_sequence {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    (he : (fun n => paretoEnergy (X n)) =o[atTop] (fun n => Real.log (X n) ^ 3)) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 →
      (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) → ρ ≠ 1 → deriv riemannZeta ρ ≠ 0 := by
  have H := sparseCubic_of_sequence hx he
  exact ⟨H.rh, fun ρ hz hn h1 => simple_on_line_of_sparse H (H.rh ρ hz hn h1) hz⟩

/-- The arithmetic input can use one-sided estimates on the signed pairs alone. -/
theorem sparse_iff_signed :
    SparseCubic ↔ ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ N : ℕ, L ≤ Real.log ((N : ℝ) + 1) ∧
      offDiagonal 0 N ≤ ε * Real.log ((N : ℝ) + 1) ^ 3 := by
  constructor
  · intro H ε he L
    obtain ⟨X, hx, hl, hu⟩ := H (ε/16) (by positivity) (max 1 L + Real.log 2)
    obtain ⟨N, hn, ht, hf⟩ := complete_cells hx
    have hy := Real.log_le_log (zero_lt_one.trans_le hx) ht
    rw [Real.log_mul (by norm_num) (by positivity)] at hy
    have hk : 1 ≤ Real.log ((N : ℝ) + 1) := by linarith [le_max_left (1 : ℝ) L]
    refine ⟨N, by linarith [le_max_right (1 : ℝ) L], ?_⟩
    have hb : Real.log X ≤ 2 * Real.log ((N : ℝ) + 1) :=
      by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [finiteEnergy_identity] at hf
    have hc := pow_le_pow_left₀ (Real.log_nonneg hx) hb 3
    linarith only [hf, hu, diagonal_nonneg 0 N, mul_le_mul_of_nonneg_left hc he.le]
  · intro h ε he L
    obtain ⟨N, hn, hu⟩ := h (ε/2) (by positivity) (max L (max 1 (4/ε)))
    obtain ⟨hl, hn'⟩ := max_le_iff.mp hn
    obtain ⟨hk, ht⟩ := max_le_iff.mp hn'
    refine ⟨(N : ℝ) + 1, by simp, hl, ?_⟩
    refine (pareto_le_prefix (N := N) (by simp) le_rfl).trans ?_
    rw [finiteEnergy_identity]
    have hd : diagonal 0 N ≤ 1 + Real.log ((N : ℝ) + 1) := by
      have hm := RiemannResearch.LinearAlgebra.CumulativeCellEnergy.diagonalEnergy_le_linear_weight
        (weight 0) mobiusCoefficients (fun n => (weight_pos 0 n).le)
        mobiusCoefficients_sq_le_one N
      simp only [weight_mul_index] at hm
      unfold diagonal
      refine hm.trans ?_
      simpa [Real.rpow_neg_one, one_div] using harmonic_bound N
    have hp := (div_le_iff₀ he).mp ht
    have hq := mul_le_mul_of_nonneg_right hp (sq_nonneg (Real.log ((N : ℝ) + 1)))
    nlinarith only [hq, hk, hd, hu, sq_nonneg (Real.log ((N : ℝ) + 1) - 1)]


end RiemannResearch.RH.MertensWeightedEnergy
