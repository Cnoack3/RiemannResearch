/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.LogarithmicMatrixMoments
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.UniformStopLossTransfer
import RiemannResearch.Analysis.ActualZeroCriticalLineTailFraction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A rational certificate for the peer-reviewed line proportion

Pratt, Robles, Zaharescu and Zeindler, *More than five-twelfths of the zeros
of ζ are on the critical line*, §8, doi:10.1007/s40687-019-0199-8,
give the lower proportion below. The proof uses the actual finite on/off-line
partition. The profile and density inputs are explicit.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Cumulative critical-line proportion, with height-dependent slack and multiplicities. -/
def PRZZLineProportion : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ T : ℝ in atTop,
    0.417293962 - e ≤ (N0 0 T : ℝ) / (Ncount 0 T : ℝ)

private theorem przz_offline_fraction (hp : PRZZLineProportion) (e : ℝ) (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, strictTail T 0 / (Ncount 0 T : ℝ) ≤ 0.582706038 + e := by
  filter_upwards [hp e he, eventually_count_pos] with T hT hN
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := congrArg (fun x : ℝ => x / (Ncount 0 T : ℝ)) (strictTail_zero_add_onLineCount T)
  rw [add_div, div_self hn] at h
  linarith

/-- First n terms of the order-k polylogarithm, with no infinite-series convention. -/
def stopLossPolylog (n k : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, z ^ (i + 1) / ((i : ℝ) + 1) ^ k

private theorem lp_mono (n k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    stopLossPolylog n k x ≤ stopLossPolylog n k y := by
  apply Finset.sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)

/-- First-order polylogarithms with an explicit geometric tail.
Both logarithm errors are retained; the shorter exponential is bounded by the longer one. -/
private theorem profile_poly_upper {t : ℝ} (ht : 0 < t)
    (hz : Real.exp (-(8 / 7) * t) ≤ 1 / 2) (n : ℕ) :
    conreyStopLossProfile t ≤ stopLossPolylog n 1 (Real.exp (-(8 / 7) * t)) -
      stopLossPolylog n 1 (Real.exp (-(22 / 7) * t)) +
      4 * (Real.exp (-(8 / 7) * t)) ^ (n + 1) := by
  let z := Real.exp (-(8 / 7) * t)
  let y := Real.exp (-(22 / 7) * t)
  have hyz : y ≤ z := Real.exp_le_exp.mpr (by linarith)
  have hlog (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1 / 2) :
      |stopLossPolylog n 1 w + Real.log (1 - w)| ≤ 2 * w ^ (n + 1) := by
    have h1 : |w| < 1 := by rw [abs_of_nonneg hw]; linarith
    have h := Real.abs_log_sub_add_sum_range_le h1 n
    rw [abs_of_nonneg hw] at h
    apply (show |stopLossPolylog n 1 w + Real.log (1 - w)| ≤ w ^ (n + 1) / (1 - w) by
      simpa [stopLossPolylog] using h).trans
    apply (div_le_iff₀ (by linarith : 0 < 1 - w)).mpr
    nlinarith only [mul_nonneg (pow_nonneg hw (n + 1)) (show 0 ≤ 1 - 2 * w by linarith)]
  have h1 := (abs_le.mp (hlog z (Real.exp_pos _).le hz)).1
  have h2 := (abs_le.mp (hlog y (Real.exp_pos _).le (hyz.trans hz))).2
  have hn := pow_le_pow_left₀ (Real.exp_pos _).le hyz (n + 1)
  change conreyStopLossProfile t ≤ stopLossPolylog n 1 z - stopLossPolylog n 1 y + 4 * z ^ (n + 1)
  rw [conreyStopLossProfile, if_neg ht.ne', Real.log_div
    (by change 1 - y ≠ 0; linarith) (by change 1 - z ≠ 0; linarith)]
  change Real.log (1 - y) - Real.log (1 - z) ≤ _
  linarith only [h1, h2, hn]

private theorem exp_power_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) (v : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t) ^ (n + 1)) (Ioi v) ∧
    (∫ t in Ioi v, Real.exp (-c * t) ^ (n + 1)) =
      Real.exp (-c * v) ^ (n + 1) / (c * ((n : ℝ) + 1)) := by
  have hf : (fun t : ℝ => Real.exp (-c * t) ^ (n + 1)) =
      fun t : ℝ => Real.exp (-(c * ((n : ℝ) + 1)) * t) := by
    funext t
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  have hneg : -(c * ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (mul_pos hc (by positivity))
  refine ⟨by rw [hf]; exact integrableOn_exp_mul_Ioi hneg v, ?_⟩
  rw [hf, integral_exp_mul_Ioi hneg v, neg_div_neg_eq]
  rw [show Real.exp (-c * v) ^ (n + 1) = _ from congrFun hf v]

private theorem lp_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) (v : ℝ) :
    IntegrableOn (fun t => stopLossPolylog n 1 (Real.exp (-c * t))) (Ioi v) ∧
    (∫ t in Ioi v, stopLossPolylog n 1 (Real.exp (-c * t))) =
      stopLossPolylog n 2 (Real.exp (-c * v)) / c := by
  have hi (i : ℕ) : IntegrableOn (fun t => Real.exp (-c * t) ^ (i + 1) / ((i : ℝ) + 1)) (Ioi v) :=
    (exp_power_Ioi i hc v).1.div_const _
  simp only [stopLossPolylog, pow_one]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_div, (exp_power_Ioi i hc v).2]
  field_simp [hc.ne', (by positivity : (i : ℝ) + 1 ≠ 0)] <;> ring

private theorem conrey_integrable : IntegrableOn conreyStopLossProfile (Ioi (0 : ℝ)) := by
  have h := integrableOn_cosh_of_exp (f := conreyStopLossProfile) (q := 0) (width := 0)
    (a := 8 / 7) (M := 267 / 250) continuous_conreyStopLossProfile.measurable (le_refl (0 : ℝ))
    (by simp) (by norm_num) (fun t ht => ⟨conreyProfile_nonneg ht,
      by simpa only [neg_mul] using conreyStopLossProfile_le_endpoint ht⟩)
  simpa using h.1

private theorem profile_tail_poly_upper {v : ℝ} (hv : 0 < v)
    (hz : Real.exp (-(8 / 7) * v) ≤ 1 / 2) (n : ℕ) :
    (∫ t in Ioi v, conreyStopLossProfile t) ≤
      stopLossPolylog n 2 (Real.exp (-(8 / 7) * v)) / (8 / 7) -
      stopLossPolylog n 2 (Real.exp (-(22 / 7) * v)) / (22 / 7) +
        4 * Real.exp (-(8 / 7) * v) ^ (n + 1) / ((8 / 7) * ((n : ℝ) + 1)) := by
  have h1 := lp_Ioi n (by norm_num : (0 : ℝ) < 8 / 7) v
  have h2 := lp_Ioi n (by norm_num : (0 : ℝ) < 22 / 7) v
  have h3 := exp_power_Ioi n (by norm_num : (0 : ℝ) < 8 / 7) v
  calc
    _ ≤ ∫ t in Ioi v, stopLossPolylog n 1 (Real.exp (-(8 / 7) * t)) -
      stopLossPolylog n 1 (Real.exp (-(22 / 7) * t)) +
        4 * Real.exp (-(8 / 7) * t) ^ (n + 1) := by
      apply setIntegral_mono_on (conrey_integrable.mono_set (Ioi_subset_Ioi hv.le))
        ((h1.1.sub h2.1).add (h3.1.const_mul 4)) measurableSet_Ioi
      intro t ht
      exact profile_poly_upper (hv.trans ht)
        ((Real.exp_le_exp.mpr (by linarith only [(show v < t from ht)])).trans hz) n
    _ = _ := by
      have hdiff : IntegrableOn (fun t => stopLossPolylog n 1 (Real.exp (-(8 / 7) * t)) -
          stopLossPolylog n 1 (Real.exp (-(22 / 7) * t))) (Ioi v) := h1.1.sub h2.1
      rw [integral_add hdiff (h3.1.const_mul 4), integral_sub h1.1 h2.1,
        integral_const_mul, h1.2, h2.2, h3.2, mul_div_assoc]

theorem fractionStopLoss_area_le_strike {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) :
    stopLossIntegral (fractionStopLossProfile d) 0 ≤
      v * conreyStopLossProfile v + d * v ^ 2 / 2 + ∫ t in Ioi v, conreyStopLossProfile t := by
  have hi : IntegrableOn (fractionStopLossProfile d) (Ioi (0 : ℝ)) := by
    simpa using fractionStopLoss_integrable hd (le_refl (0 : ℝ)) (by norm_num)
  have hsmall : Ioc 0 v ⊆ Ioi (0 : ℝ) := fun _ h => h.1
  have hlarge : Ioi v ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hv
  have hunion : Ioi (0 : ℝ) = Ioc 0 v ∪ Ioi v := by
    ext t
    constructor
    · intro ht; rcases le_or_gt t v with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · exact fun h => h.elim (fun hh => hh.1) (fun hh => hv.trans_lt hh)
  have hdis : Disjoint (Ioc (0 : ℝ) v) (Ioi v) :=
    Set.disjoint_left.mpr fun _ ht h => (not_lt_of_ge ht.2) h
  have hc : Continuous (fun t => conreyStopLossProfile v + d * (v - t)) := by fun_prop
  have hhead : (∫ t in Ioc (0 : ℝ) v, fractionStopLossProfile d t) ≤
      ∫ t in (0 : ℝ)..v, conreyStopLossProfile v + d * (v - t) := by
    rw [intervalIntegral.integral_of_le hv]
    exact setIntegral_mono_on (hi.mono_set hsmall)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc (fun _ ht => fractionStopLoss_le_strike hd ht.1.le ht.2)
  have hval : (∫ t in (0 : ℝ)..v, conreyStopLossProfile v + d * (v - t)) =
      v * conreyStopLossProfile v + d * v ^ 2 / 2 := by
    have heq : (fun t : ℝ => conreyStopLossProfile v + d * (v - t)) =
        fun t => (conreyStopLossProfile v + d * v) - d * t := by funext t; ring
    rw [heq, intervalIntegral.integral_sub (by simp)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp [smul_eq_mul]; ring
  simp only [stopLossIntegral, zero_mul, Real.cosh_zero, one_mul]
  rw [hunion, setIntegral_union hdis measurableSet_Ioi (hi.mono_set hsmall) (hi.mono_set hlarge)]
  exact add_le_add (hhead.trans_eq hval) (setIntegral_mono_on (hi.mono_set hlarge)
    (conrey_integrable.mono_set hlarge) measurableSet_Ioi
      (fun t ht => (fractionStopLoss_bounds hd (hlarge ht).le).2))

/-- Upper area certificate for an arbitrary rational strike and enclosures
of the two geometric arguments. Only the finite sums need numerical work. -/
theorem fractionStopLoss_area_certificate {d v Z Y A : ℝ} (n : ℕ)
    (hd : 0 ≤ d) (hv : 0 < v) (hz : Real.exp (-(8 / 7) * v) ≤ Z) (hz' : Z ≤ 1 / 2)
    (hy : Y ≤ Real.exp (-(22 / 7) * v)) (hy' : 0 ≤ Y)
    (hnum : v * (stopLossPolylog n 1 Z - stopLossPolylog n 1 Y + 4 * Z ^ (n + 1)) + d * v ^ 2 / 2 +
      (stopLossPolylog n 2 Z / (8 / 7) - stopLossPolylog n 2 Y / (22 / 7) +
        4 * Z ^ (n + 1) / ((8 / 7) * ((n : ℝ) + 1))) < A * Real.pi) :
    stopLossIntegral (fractionStopLossProfile d) 0 / Real.pi < A := by
  have hf := profile_poly_upper hv (hz.trans hz') n
  have hi := profile_tail_poly_upper hv (hz.trans hz') n
  have hpow := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hz (n + 1)) (by norm_num : (0:ℝ) ≤ 4)
  have h₁ := hf.trans (add_le_add
    (sub_le_sub (lp_mono n 1 (Real.exp_pos _).le hz) (lp_mono n 1 hy' hy)) hpow)
  have h₂ := hi.trans (add_le_add
    (sub_le_sub (div_le_div_of_nonneg_right (lp_mono n 2 (Real.exp_pos _).le hz) (by norm_num))
      (div_le_div_of_nonneg_right (lp_mono n 2 hy' hy) (by norm_num)))
    (div_le_div_of_nonneg_right hpow (by positivity)))
  apply (div_lt_iff₀ Real.pi_pos).mpr
  exact (fractionStopLoss_area_le_strike hd hv.le).trans_lt
    ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hv.le) le_rfl) h₂).trans_lt hnum)

private theorem przz_exp_brackets :
    Real.exp (-(8 / 7) * 0.62604) ≤ 0.488960150 ∧ 0.139798345 ≤ Real.exp (-(22 / 7) * 0.62604) := by
  constructor
  · rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    apply (le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (8 / 7) * 0.62604) 16))
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  · let x : ℝ := (22 / 7) * 0.62604 / 2
    have h : Real.exp x ≤ 2.674539305 := by
      apply (Real.exp_bound' (by norm_num [x] : 0 ≤ x) (by norm_num [x] : x ≤ 1)
        (by decide : 0 < 18)).trans
      norm_num [x, Finset.sum_range_succ, Nat.factorial_succ]
    rw [show - (22 / 7) * 0.62604 = -(x + x) by dsimp [x]; ring, Real.exp_neg, Real.exp_add,
      le_inv_comm₀ (by norm_num) (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    calc
      _ ≤ 2.674539305 * 2.674539305 := mul_le_mul h h (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
/-- A strict interior bound makes both rounded limsup inequalities strict. -/
theorem przz_stopLoss_area_lt :
    stopLossIntegral (fractionStopLossProfile 0.582706038) 0 / Real.pi < 0.2833508644 := by
  let v : ℝ := 0.62604
  let a : ℝ := 8 / 7
  let b : ℝ := 22 / 7
  let z := Real.exp (-a * v)
  let y := Real.exp (-b * v)
  have hz : z ≤ 0.488960150 := przz_exp_brackets.1
  have hy : 0.139798345 ≤ y := przz_exp_brackets.2
  have hv : 0 < v := by norm_num [v]
  have hz' : z ≤ 1 / 2 := hz.trans (by norm_num)
  have hF := profile_poly_upper hv hz' 32
  have hI := profile_tail_poly_upper hv hz' 32
  have hArea := fractionStopLoss_area_le_strike (by norm_num : (0 : ℝ) ≤ 0.582706038) hv.le
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hz 33
  have hf1 := lp_mono 32 1 (Real.exp_pos _).le hz
  have hf2 := lp_mono 32 2 (Real.exp_pos _).le hz
  have hg1 := lp_mono 32 1 (by norm_num : (0 : ℝ) ≤ 0.139798345) hy
  have hg2 := lp_mono 32 2 (by norm_num : (0 : ℝ) ≤ 0.139798345) hy
  change conreyStopLossProfile v ≤ stopLossPolylog 32 1 z - stopLossPolylog 32 1 y + 4 * z ^ 33 at hF
  rw [show ((32 : ℕ) : ℝ) + 1 = 33 by norm_num] at hI
  change (∫ t in Ioi v, conreyStopLossProfile t) ≤
    stopLossPolylog 32 2 z / a - stopLossPolylog 32 2 y / b + 4 * z ^ 33 / (a * 33) at hI
  have hhead : conreyStopLossProfile v ≤ 0.52071927304 := by
    apply (hF.trans (add_le_add (sub_le_sub hf1 hg1)
      (mul_le_mul_of_nonneg_left hpow (by norm_num)))).trans
    norm_num [stopLossPolylog, Finset.sum_range_succ]
  have htail : (∫ t in Ioi v, conreyStopLossProfile t) ≤ 0.44999305300 := by
    apply (hI.trans (add_le_add (sub_le_sub (div_le_div_of_nonneg_right hf2 (by norm_num [a]))
      (div_le_div_of_nonneg_right hg2 (by norm_num [b])))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
        (by norm_num [a])))).trans
    norm_num [stopLossPolylog, a, b, Finset.sum_range_succ]
  apply (div_lt_iff₀ Real.pi_pos).mpr
  have hH := mul_le_mul_of_nonneg_left hhead hv.le
  dsimp [v] at hArea hH
  linarith only [hArea, hH, htail, Real.pi_gt_d20]

/-- The cumulative critical-line fraction and Conrey's shifted moment give the
fixed-strike envelope for the two-sided occurrence law. -/
theorem PRZZLineProportion.fractionStrikeBound (hp : PRZZLineProportion)
    (hF : ConreyStopLossHypothesis) : EventualStrikeBound (fractionStopLossProfile 0.582706038) :=
  fractionStopLoss_strikeBound hF (przz_offline_fraction hp)

private theorem split_Ioi {f : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    (∫ t in Ioi (0 : ℝ), f t) = (∫ t in (0 : ℝ)..v, f t) + ∫ t in Ioi v, f t := by
  have hu : Ioi (0 : ℝ) = Ioc 0 v ∪ Ioi v := by
    ext t
    constructor
    · intro ht
      rcases le_or_gt t v with h | h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    · rintro (h|h)
      · exact h.1
      · exact hv.trans_lt h
  have hd : Disjoint (Ioc (0 : ℝ) v) (Ioi v) :=
    Set.disjoint_left.mpr fun _ ht h => (not_lt_of_ge ht.2) h
  rw [intervalIntegral.integral_of_le hv, hu, setIntegral_union hd measurableSet_Ioi
    (hf.mono_set (fun _ ht => ht.1)) (hf.mono_set (Ioi_subset_Ioi hv))]

private def squareTailFactor (c v : ℝ) : ℝ := v^2/c + 2*v/c^2 + 2/c^3

private theorem squareTailFactor_nonneg {c v : ℝ} (hc : 0 < c) (hv : 0 ≤ v) :
    0 ≤ squareTailFactor c v := by unfold squareTailFactor; positivity

private theorem square_exp_Ioi {c v : ℝ} (hc : 0 < c) (hv : 0 ≤ v) :
    IntegrableOn (fun t : ℝ => t^2 * Real.exp (-c*t)) (Ioi v) ∧
    (∫ t in Ioi v, t^2 * Real.exp (-c*t)) = Real.exp (-c*v) * squareTailFactor c v := by
  let f := fun t : ℝ => Real.exp (-t)*t^2
  have hfun : (fun t : ℝ => t^2 * Real.exp (-c*t)) = fun t => f (c*t)/c^2 := by
    funext t
    dsimp [f]
    rw [neg_mul, mul_pow]
    field_simp [hc.ne']
  have hI0 : IntegrableOn (fun t : ℝ => t^2 * Real.exp (-c*t)) (Ioi 0) := by
    rw [hfun]
    apply Integrable.div_const
    apply (integrableOn_Ioi_comp_mul_left_iff f 0 hc).mpr
    simpa [f] using LogarithmicMatrixMoments.integrableOn_pow_mul_exp_neg 2
  refine ⟨hI0.mono_set (Ioi_subset_Ioi hv), ?_⟩
  have hfull : (∫ t in Ioi (0 : ℝ), t^2 * Real.exp (-c*t)) = 2/c^3 := by
    rw [hfun, integral_div, integral_comp_mul_left_Ioi f 0 hc, mul_zero]
    simp only [f, smul_eq_mul, LogarithmicMatrixMoments.integral_pow_mul_exp_neg]
    norm_num [Nat.factorial]
    field_simp [hc.ne']
  have hsplit := split_Ioi hv hI0
  rw [hfull, integral_pow_exp_between 2 c 0 v hc.ne'] at hsplit
  have hb : gammaEndpointPolynomial 2 (c*v) = 2+2*(c*v)+(c*v)^2 := by
    norm_num [gammaEndpointPolynomial, Finset.sum_range_succ, Nat.factorial]
    ring
  norm_num [hb, gammaEndpointPolynomial, Finset.sum_range_succ, Nat.factorial] at hsplit
  unfold squareTailFactor
  field_simp [hc.ne'] at hsplit ⊢
  linarith only [hsplit]

private theorem square_exp_power_Ioi (n : ℕ) {c v : ℝ} (hc : 0 < c) (hv : 0 ≤ v) :
    IntegrableOn (fun t : ℝ => t^2 * Real.exp (-c*t)^(n + 1)) (Ioi v) ∧
    (∫ t in Ioi v, t^2 * Real.exp (-c*t)^(n + 1)) =
      Real.exp (-c*v)^(n + 1) * squareTailFactor (c*((n : ℝ) + 1)) v := by
  have he (t : ℝ) : Real.exp (-c*t)^(n + 1) = Real.exp (-(c*((n : ℝ) + 1))*t) := by
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  simp_rw [he]
  exact square_exp_Ioi (mul_pos hc (by positivity)) hv

private def squareLP (n : ℕ) (c v z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, z^(i+1) * squareTailFactor (c*((i:ℝ)+1)) v / ((i:ℝ)+1)

private theorem squareLP_mono (n : ℕ) {c v z y : ℝ} (hc : 0 < c) (hv : 0 ≤ v)
    (hz : 0 ≤ z) (hzy : z ≤ y) : squareLP n c v z ≤ squareLP n c v y := by
  apply Finset.sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hz hzy _) (squareTailFactor_nonneg (mul_pos hc (by positivity)) hv))
    (by positivity)

private theorem square_lp_Ioi (n : ℕ) {c v : ℝ} (hc : 0 < c) (hv : 0 ≤ v) :
    IntegrableOn (fun t => t^2 * stopLossPolylog n 1 (Real.exp (-c*t))) (Ioi v) ∧
    (∫ t in Ioi v, t^2 * stopLossPolylog n 1 (Real.exp (-c*t))) = squareLP n c v (Real.exp (-c*v)) := by
  have hi (i : ℕ) : IntegrableOn (fun t : ℝ => t^2 * Real.exp (-c*t)^(i+1) / ((i:ℝ)+1))
      (Ioi v) := (square_exp_power_Ioi i hc hv).1.div_const _
  simp only [stopLossPolylog, pow_one, Finset.mul_sum, ← mul_div_assoc]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  unfold squareLP
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_div, (square_exp_power_Ioi i hc hv).2]

private theorem square_profile_strike_upper {d v : ℝ} (hd : 0 ≤ d) (hv : 0 < v)
    (hz : Real.exp (-(8/7)*v) ≤ 1/2) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), t^2 * fractionStopLossProfile d t) ≤
      conreyStopLossProfile v * v^3/3 + d*v^4/12 +
        (squareLP n (8/7) v (Real.exp (-(8/7)*v)) -
         squareLP n (22/7) v (Real.exp (-(22/7)*v)) +
         4 * Real.exp (-(8/7)*v)^(n + 1) * squareTailFactor ((8/7)*((n : ℝ) + 1)) v) := by
  have hi := fractionStopLoss_square_integrable hd
  rw [split_Ioi hv.le hi]
  apply add_le_add
  · have hb : (∫ t in (0 : ℝ)..v, t^2 * fractionStopLossProfile d t) ≤
        ∫ t in (0 : ℝ)..v, t^2 * (conreyStopLossProfile v+d*(v-t)) := by
      rw [intervalIntegral.integral_of_le hv.le, intervalIntegral.integral_of_le hv.le]
      apply setIntegral_mono_on (hi.mono_set (fun _ ht => ht.1))
        ((show Continuous (fun t : ℝ => t^2 * (conreyStopLossProfile v+d*(v-t))) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc
      intro t ht
      exact mul_le_mul_of_nonneg_left (fractionStopLoss_le_strike hd ht.1.le ht.2) (sq_nonneg _)
    apply hb.trans_eq
    let F := fun t : ℝ => ((conreyStopLossProfile v+d*v)/3)*t^3 - (d/4)*t^4
    have hder (t : ℝ) : HasDerivAt F (t^2*(conreyStopLossProfile v+d*(v-t))) t := by
      apply (((hasDerivAt_pow 3 t).const_mul ((conreyStopLossProfile v+d*v)/3)).sub
        ((hasDerivAt_pow 4 t).const_mul (d/4))).congr_deriv
      dsimp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [F]; ring
  · have h1 := square_lp_Ioi n (by norm_num : (0 : ℝ)<8/7) hv.le
    have h2 := square_lp_Ioi n (by norm_num : (0 : ℝ)<22/7) hv.le
    have h3 := square_exp_power_Ioi n (by norm_num : (0 : ℝ)<8/7) hv.le
    have hdiff : IntegrableOn (fun t : ℝ => t^2 * stopLossPolylog n 1 (Real.exp (-(8/7)*t)) -
        t^2 * stopLossPolylog n 1 (Real.exp (-(22/7)*t))) (Ioi v) := h1.1.sub h2.1
    calc
      _ ≤ ∫ t in Ioi v,
          (t^2*stopLossPolylog n 1 (Real.exp (-(8/7)*t)) - t^2*stopLossPolylog n 1 (Real.exp (-(22/7)*t))) +
          4*(t^2*Real.exp (-(8/7)*t)^(n + 1)) := by
        apply setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hv.le))
          (hdiff.add (h3.1.const_mul 4)) measurableSet_Ioi
        intro t ht
        have htv : v < t := ht
        have h := (fractionStopLoss_bounds hd (hv.trans htv).le).2.trans
          (profile_poly_upper (hv.trans htv) ((Real.exp_le_exp.mpr (by linarith only [htv])).trans hz) n)
        change t^2 * fractionStopLossProfile d t ≤
          t^2 * stopLossPolylog n 1 (Real.exp (-(8/7)*t)) - t^2 * stopLossPolylog n 1 (Real.exp (-(22/7)*t)) +
          4 * (t^2 * Real.exp (-(8/7)*t)^(n + 1))
        linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t)]
      _ = _ := by
        rw [integral_add hdiff (h3.1.const_mul 4), integral_sub h1.1 h2.1,
          integral_const_mul, h1.2, h2.2, h3.2]
        ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
-- Exact arithmetic checks two 32-term exponential series with their weighted integrals.
/-- Rational upper certificate for the quadratic-strike PRZZ area, using both
Conrey exponents and a geometric remainder at the rational strike 0.62604. -/
theorem przz_square_area_lt :
    (∫ t in Ioi (0 : ℝ), t^2 * fractionStopLossProfile 0.582706038 t) < 1.379430 := by
  let v : ℝ := 0.62604
  let a : ℝ := 8/7
  let b : ℝ := 22/7
  let z := Real.exp (-a*v)
  let y := Real.exp (-b*v)
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have hv : 0 < v := by norm_num [v]
  have hz : z ≤ 0.488960150 := przz_exp_brackets.1
  have hy : 0.139798345 ≤ y := przz_exp_brackets.2
  have hzhalf : z ≤ 1/2 := hz.trans (by norm_num)
  have hA := square_profile_strike_upper (by norm_num : (0 : ℝ)≤0.582706038) hv hzhalf 32
  have hF := profile_poly_upper hv hzhalf 32
  have hN := pow_le_pow_left₀ (Real.exp_pos _).le hz 33
  have hU := lp_mono 32 1 (Real.exp_pos _).le hz
  have hV := lp_mono 32 1 (by norm_num : (0 : ℝ)≤0.139798345) hy
  have hP := squareLP_mono 32 ha hv.le (Real.exp_pos _).le hz
  have hQ := squareLP_mono 32 hb hv.le (by norm_num : (0 : ℝ)≤0.139798345) hy
  change conreyStopLossProfile v ≤ stopLossPolylog 32 1 z - stopLossPolylog 32 1 y + 4*z^33 at hF
  have hhead : conreyStopLossProfile v ≤ stopLossPolylog 32 1 0.488960150 - stopLossPolylog 32 1 0.139798345 +
      4*0.488960150^33 := hF.trans (add_le_add (sub_le_sub hU hV)
        (mul_le_mul_of_nonneg_left hN (by norm_num)))
  rw [show ((32:ℕ):ℝ)+1=33 by norm_num] at hA
  have hfac := squareTailFactor_nonneg (mul_pos ha (by norm_num : (0 : ℝ)<33)) hv.le
  have hl : (∫ t in Ioi (0 : ℝ), t^2 * fractionStopLossProfile 0.582706038 t) ≤
      (stopLossPolylog 32 1 0.488960150 - stopLossPolylog 32 1 0.139798345 + 4*0.488960150^33) * v^3/3 +
      0.582706038*v^4/12 +
      (squareLP 32 a v 0.488960150 - squareLP 32 b v 0.139798345 +
        4*0.488960150^33*squareTailFactor (a*33) v) := by
    apply hA.trans
    apply add_le_add
    · exact add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhead (pow_nonneg hv.le _)) (by norm_num)) le_rfl
    · exact add_le_add (sub_le_sub hP hQ) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN (by norm_num)) hfac)
  apply hl.trans_lt
  norm_num [stopLossPolylog, squareLP, squareTailFactor, Finset.sum_range_succ, v, a, b]

theorem przz_eventually_horizontalEnergy (hF : ConreyStopLossHypothesis) (hp : PRZZLineProportion)
    {b : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b) :
    ∀ᶠ T : ℝ in atTop, Real.log T * horizontalEnergy T / T < 0.2833508644 := by
  have hd : (0 : ℝ) ≤ 0.582706038 := by norm_num
  exact eventually_horizontalEnergy_of_stopLoss (fractionStopLoss_measurable hd)
    (fun _ ht => (fractionStopLoss_bounds hd ht).1)
    (fractionStopLoss_strikeBound hF (przz_offline_fraction hp))
    hb hD (by simpa using fractionStopLoss_integrable hd (le_refl (0 : ℝ)) (by norm_num))
    przz_stopLoss_area_lt

theorem przz_eventually_sublog_transfer (hF : ConreyStopLossHypothesis) (hp : PRZZLineProportion)
    {b : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b) {w : ℝ → ℝ}
    (hw : Tendsto w atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, u ≠ 0 → |u| ≤ w T * Real.log T →
      Real.log T * (‖ordinateSum T u - landauSum T u‖ / T) / u ^ 2 < 0.1416754322 := by
  let width := min b 1 / 2
  have hpos : 0 < width := half_pos (lt_min hb zero_lt_one)
  have hbelow : width < b := by dsimp [width]; linarith only [min_le_left b 1, hb]
  have hsub : width < 8 / 7 := by dsimp [width]; linarith only [min_le_right b 1]
  let w' := fun T => |w T|
  have hw' : Tendsto w' atTop (𝓝 0) := by simpa [w'] using hw.abs
  have hwin : ∀ᶠ T : ℝ in atTop, 0 ≤ w' T ∧ w' T ≤ width :=
    (hw'.eventually_lt_const hpos).mono fun T h => ⟨abs_nonneg _, h.le⟩
  have hC : 1 / (2 * Real.pi) *
      stopLossIntegral (fractionStopLossProfile 0.582706038) 0 < 0.1416754322 := by
    have h := przz_stopLoss_area_lt
    rw [show 1 / (2 * Real.pi) * stopLossIntegral (fractionStopLossProfile 0.582706038) 0 =
      (stopLossIntegral (fractionStopLossProfile 0.582706038) 0 / Real.pi) / 2 by ring]
    linarith
  filter_upwards [eventually_fractionStopLoss_uniform_transfer hF
      (by norm_num : (0 : ℝ) ≤ 0.582706038)
    (przz_offline_fraction hp) hpos.le hsub hbelow hD hw' hwin hC,
    eventually_gt_atTop (1 : ℝ)] with T hT h1
  intro u hu h
  exact hT u hu (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_pos h1).le))

theorem przz_horizontalEnergy_limsup_lt (hF : ConreyStopLossHypothesis)
    (hp : PRZZLineProportion) {b : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b) :
    limsup (fun T : ℝ => Real.log T * horizontalEnergy T / T) atTop < 0.283350865 := by
  have hlo : ∀ᶠ T : ℝ in atTop, 0 ≤ Real.log T * horizontalEnergy T / T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact div_nonneg (mul_nonneg (Real.log_pos hT).le (horizontalEnergy_nonneg T))
      (zero_lt_one.trans hT).le
  exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo)
    ((przz_eventually_horizontalEnergy hF hp hb hD).mono fun _ h => h.le)).trans_lt (by norm_num)

theorem przz_sublog_transfer_limsup_lt (hF : ConreyStopLossHypothesis)
    (hp : PRZZLineProportion) {b : ℝ} (hb : 0 < b) (hD : UniformSelbergDensity b)
    {u : ℝ → ℝ} (hu : ∀ᶠ T : ℝ in atTop, u T ≠ 0)
    (hw : Tendsto (fun T => |u T| / Real.log T) atTop (𝓝 0)) :
    limsup (fun T : ℝ => Real.log T * (‖ordinateSum T (u T) - landauSum T (u T)‖ / T) /
      (u T) ^ 2) atTop < 0.1416754325 := by
  have hlo : ∀ᶠ T : ℝ in atTop, 0 ≤ Real.log T *
      (‖ordinateSum T (u T) - landauSum T (u T)‖ / T) / (u T) ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact div_nonneg (mul_nonneg (Real.log_pos hT).le
      (div_nonneg (norm_nonneg _) (zero_lt_one.trans hT).le)) (sq_nonneg _)
  apply lt_of_le_of_lt (b := (0.1416754322 : ℝ)) _ (by norm_num)
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlo)
  filter_upwards [przz_eventually_sublog_transfer hF hp hb hD hw, hu,
    eventually_gt_atTop (1 : ℝ)] with T hT hneq h1
  exact (hT (u T) hneq (by rw [div_mul_cancel₀ _ (Real.log_pos h1).ne'])).le

end RiemannResearch.Analysis.ActualZeroOrdinate
