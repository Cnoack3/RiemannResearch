import RiemannResearch.Analysis.ActualZeroDensityFraction
import RiemannResearch.Analysis.ActualZeroTailDensityTransfer
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ReflectedPassageTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All supporting lines of the Ingham profile

Use every point of contact simultaneously, including the endpoint of
slope three. The bound includes multiplicities and critical copies.
The finite estimate keeps the strict-tail boundary contribution.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

theorem eventually_edge_log_count :
    ∀ᶠ T : ℝ in atTop, 1 < (Ncount 0 T : ℝ) ∧
      Real.log T ≤ Real.log (Ncount 0 T) ∧
      Real.log (Ncount 0 T) ≤ Real.log T + Real.log (Real.log T) := by
  have hp : 1 / (2 * Real.pi) < 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith [Real.pi_gt_three]
  filter_upwards [eventually_count_ge_log, eventually_count_le_log_of_lt hp,
    eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (16*Real.pi)]
    with T hlo hhi ht hl
  have ht0 := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hN : T ≤ (Ncount 0 T : ℝ) := by
    apply le_trans _ hlo
    calc
      T = 1 / (16 * Real.pi) * T * (16 * Real.pi) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  rw [one_mul] at hhi
  refine ⟨ht.trans_le hN, Real.log_le_log ht0 hN, ?_⟩
  rw [← Real.log_mul ht0.ne' hL.ne']
  exact Real.log_le_log (ht0.trans_le hN) hhi

def edgeRate (u : ℝ) := 2*u/(3/2-u)

def edgeSlope (u : ℝ) := 3/(3/2-u)^2

/-- The gap from the supporting line is exactly quadratic. -/
theorem ingham_tangent_gap {u t : ℝ} (hu : u ≤ 1/2) (ht : t ≤ 1/2) :
    edgeRate t - (edgeRate u + edgeSlope u*(t-u)) =
      3*(t-u)^2/((3/2-t)*(3/2-u)^2) := by
  have hd : 0 < 3/2 - t := by linarith
  have hu' : 0 < 3/2 - u := by linarith
  have ht' : 0 < 3 - t*2 := by linarith
  have hv : 0 < 3 - u*2 := by linarith
  have ht'' : 0 < 3 - 2*t := by linarith
  have hv' : 0 < 3 - 2*u := by linarith
  unfold edgeRate edgeSlope
  field_simp
  ring

theorem edgeSlope_bounds {u : ℝ} (hu : u ≤ 1/2) :
    0 ≤ edgeSlope u ∧ edgeSlope u ≤ 3 := by
  have h : 1 ≤ 3/2-u := by linarith
  unfold edgeSlope
  refine ⟨by positivity, ?_⟩
  exact div_le_self (by norm_num) (one_le_pow₀ h)

theorem edgeSlope_intercept_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    edgeSlope u * u - edgeRate u ≤ 1 / 2 := by
  have h := ingham_tangent_gap hu.2 (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [show edgeRate 0 = 0 by norm_num [edgeRate], sub_zero, zero_sub, zero_sub,
    neg_sq] at h
  have hd0 : 0 < 3/2-u := by linarith [hu.2]
  have hd : 1 ≤ (3/2-u)^2 := one_le_pow₀ (by linarith [hu.2])
  have hx : u^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hu.1 hu.2 _
  have he : 3*u^2/(3/2*(3/2-u)^2) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < (3:ℝ)/2*(3/2-u)^2)).mpr
    linarith
  linarith only [h,he]

theorem edge_moment_of_expTail (T K q : ℝ) (hq : 0 ≤ q)
    (ht : ∀ t ∈ Icc (0 : ℝ) (1 / 2), strictTail T t ≤ K * Real.exp (-q * t)) :
    (∑ i : Copies T, Real.exp (q * copyDisplacement T i)) ≤
      (Ncount 0 T : ℝ) - strictTail T 0 + K * (1 + q/2) := by
  have hid : (∑ i : Copies T, Real.exp (q * copyDisplacement T i)) =
      (Ncount 0 T : ℝ) - strictTail T 0 +
        badWeightedSum T 0 (fun t => Real.exp (q*t)) := by
    rw [← edge_copy_sum_one, strictTail_eq_realSum, badWeightedSum_eq_realSum,
      realSum_eq_copies, realSum_eq_copies, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold copyDisplacement
    split_ifs with hi
    · simp
    · rw [le_antisymm (not_lt.mp hi) (abs_nonneg _)]
      simp
  have hder : ∀ t : ℝ, HasDerivAt (fun x => Real.exp (q*x)) (q*Real.exp (q*t)) t := by
    intro t
    simpa only [Function.comp_def, mul_one, mul_comm] using
      (Real.hasDerivAt_exp (q*t)).comp t ((hasDerivAt_id t).const_mul q)
  have h := badWeightedSum_le_of_expTail T 0 K q (fun t => Real.exp (q*t))
    (fun t => q*Real.exp (q*t)) (by norm_num) (by fun_prop) hder (Real.exp_pos _).le
    (fun t _ => mul_nonneg hq (Real.exp_pos _).le) ht
  have he : (fun t : ℝ => Real.exp (-q*t) * (q*Real.exp (q*t))) = fun _ => q := by
    funext t
    rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hid]
  apply add_le_add le_rfl
  apply h.trans_eq
  rw [he, intervalIntegral.integral_const, smul_eq_mul, mul_zero, mul_zero, Real.exp_zero]
  ring

/-- One threshold works at all tangencies on the entire strip. -/
theorem eventually_ingham_edge_moment :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      (∑ i : Copies T, Real.exp (edgeSlope u * Real.log (Ncount 0 T) * copyDisplacement T i)) ≤
        Real.exp ((1 + edgeSlope u * u - edgeRate u) * Real.log (Ncount 0 T) +
          4 * Real.log (Real.log T)) := by
  obtain ⟨C,hC,h⟩ := exceptional_fraction_ingham_sharp
  filter_upwards [h, eventually_edge_log_count,
    Real.tendsto_log_atTop.eventually_ge_atTop (4*C+1),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hcount hC' hL u hu
  let L := Real.log T
  let y := Real.log (Ncount 0 T)
  let s := edgeSlope u
  let E := Real.exp ((1+s*u-edgeRate u)*y)
  have hs : 0 ≤ s := (edgeSlope_bounds hu.2).1
  have hs3 : s ≤ 3 := (edgeSlope_bounds hu.2).2
  have htang (t : ℝ) (ht : t ≤ 1/2) : edgeRate u + s*(t-u) ≤ edgeRate t := by
    have hd : 0 < 3/2-t := by linarith
    apply sub_nonneg.mp
    rw [show s = edgeSlope u from rfl, ingham_tangent_gap hu.2 ht]
    positivity
  have hy : 0 < y := Real.log_pos hcount.1
  have hN := zero_lt_one.trans hcount.1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hE : 0 < E := Real.exp_pos _
  have hye : y ≤ L + Real.log L := hcount.2.2
  have hy2 : y ≤ 2*L := by linarith only [hye,Real.log_le_sub_one_of_pos hL0]
  have hsy : s*y ≤ 6*L := by linarith only [hy2,mul_le_mul_of_nonneg_right hs3 hy.le]
  have htail : ∀ t ∈ Icc (0:ℝ) (1/2),
      strictTail T t ≤ (C*L^2*E)*Real.exp (-(s*y)*t) := by
    intro t ht
    let r := 2*t/(3/2-t)
    have hd : 0 < 3/2-t := by linarith [ht.2]
    have hr : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) ht.1) hd.le
    have hr' : edgeRate u + s*(t-u) ≤ r := htang t ht.2
    have hx : -(r*(L+Real.log L)) + y ≤ (1+s*u-edgeRate u)*y + -(s*y)*t := by
      linarith only [mul_le_mul_of_nonneg_right hr' hy.le,
        mul_le_mul_of_nonneg_left hye hr]
    apply ((div_le_iff₀ hN).mp (hT t ht)).trans
    change C * (L^2 * Real.exp (-(r*(L+Real.log L)))) * (Ncount 0 T : ℝ) ≤ _
    calc
      _ = C*L^2*(Real.exp (-(r*(L+Real.log L))) * Real.exp y) := by
        rw [show Real.exp y = (Ncount 0 T : ℝ) from Real.exp_log hN]
        ring
      _ ≤ C*L^2*(E * Real.exp (-(s*y)*t)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold E
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hx
      _ = _ := by ring
  have hNE : (Ncount 0 T : ℝ) ≤ E := by
    apply le_trans (le_of_eq (Real.exp_log hN).symm)
    have h0 := htang 0 (by norm_num)
    rw [show edgeRate 0 = 0 by norm_num [edgeRate]] at h0
    apply Real.exp_le_exp.mpr
    change y ≤ (1+s*u-edgeRate u)*y
    linarith only [mul_le_mul_of_nonneg_right h0 hy.le]
  have hcoef : 1 + C*L^2*(1+s*y/2) ≤ L^4 := by
    change 4*C+1 ≤ L at hC'
    change 1 ≤ L at hL
    have h1 : 1 ≤ L^3 := one_le_pow₀ hL
    have h2 : 1 + s*y/2 ≤ 4*L := by linarith
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*L^2 by positivity),
      mul_le_mul_of_nonneg_right hC' (show 0 ≤ L^3 by positivity)]
  apply (edge_moment_of_expTail T _ _ (by positivity) htail).trans
  calc
    _ ≤ E + C*L^2*E*(1+s*y/2) :=
      add_le_add (le_trans (sub_le_self _ (strictTail_nonneg T 0)) hNE) le_rfl
    _ = E * (1+C*L^2*(1+s*y/2)) := by ring
    _ ≤ E * L^4 := mul_le_mul_of_nonneg_left hcoef hE.le
    _ = _ := by
      rw [Real.exp_add, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log hL0]

#print axioms ingham_tangent_gap
#print axioms edge_moment_of_expTail
#print axioms eventually_ingham_edge_moment

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
