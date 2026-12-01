/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ReflectedParetoMomentBound
import RiemannResearch.Analysis.HorizontalPhaseBootstrap
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fourth-order term of the complete reflected Pareto row

The Pareto mass at n is the exponential mass between log n and log (n+1).
Comparison on each of those intervals bounds the logarithmic moment.
The nonnegative even cosh series gives a uniform sixth-order error, including
all coordinates. The coefficient and interval comparison follow the user's
argument accompanying commit 97e10c6e. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ReflectedPareto
open ActualZeroOrdinate HorizontalPhaseBootstrap

private def site (k : ℕ) : ℝ := ((k + 1 + 1 : ℕ) : ℝ)

private theorem one_le_site (k : ℕ) : 1 ≤ site k := by
  dsimp [site]; norm_cast; omega

private def fourthSite (x : ℝ) : ℝ := ((Real.log x)^4 / 4) / (x * (x+1))

/-- A quarter of the full fourth Pareto logarithmic moment. -/
def quarticCoefficient : ℝ := ∑' k : ℕ, fourthSite (site k)

theorem quarticCoefficient_eq :
    quarticCoefficient = (1/4 : ℝ) * ∑' k : ℕ,
      (Real.log ((k+1+1 : ℕ) : ℝ))^4 /
        (((k+1+1 : ℕ) : ℝ) * (((k+1+1 : ℕ) : ℝ)+1)) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [fourthSite, site]
  ring

private theorem fourthSite_le_radial {x : ℝ} (hx : 1 ≤ x) (d : ℝ) :
    fourthSite x * d^4 ≤ radialSite x d := by
  have h := pow_le_pow_left₀ (div_nonneg (sq_nonneg (Real.log x * d)) (by norm_num))
    (Real.sq_div_two_le_cosh_sub_one (Real.log x * d)) 2
  have h' := div_le_div_of_nonneg_right h
    (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x+1))
  calc
    fourthSite x * d^4 = ((Real.log x*d)^2/2)^2 / (x*(x+1)) := by
      unfold fourthSite
      ring
    _ ≤ radialSite x d := h'

private theorem fourthSite_summable : Summable (fun k => fourthSite (site k)) := by
  have hs := (radialSite_summable_of_lt_half (d := 1/4) (by norm_num) (by norm_num)).mul_left 256
  apply hs.of_nonneg_of_le
  · intro k
    have hx := one_le_site k
    unfold fourthSite
    exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  · intro k
    change fourthSite (site k) ≤ 256 * radialSite (site k) (1/4)
    linarith only [fourthSite_le_radial (one_le_site k) (1/4)]

theorem quarticCoefficient_pos : 0 < quarticCoefficient := by
  have h : fourthSite (site 0) ≤ quarticCoefficient :=
    fourthSite_summable.le_tsum 0 fun k _ => by
      have hx := one_le_site k
      unfold fourthSite
      exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  apply lt_of_lt_of_le _ h
  have hlog : 0 < Real.log (site 0) := Real.log_pos (by norm_num [site])
  unfold fourthSite
  exact div_pos (div_pos (pow_pos hlog _) (by norm_num)) (by norm_num [site])

theorem quarticCoefficient_mul_le_radialCost {d : ℝ} (hd : 0 ≤ d) (hh : d < 1 / 2) :
    quarticCoefficient * d^4 ≤ radialCost d := by
  rw [quarticCoefficient, ← tsum_mul_right]
  exact (fourthSite_summable.mul_right _).tsum_le_tsum
    (fun k => fourthSite_le_radial (one_le_site k) d) (radialSite_summable_of_lt_half hd hh)

private def gammaTail (x : ℝ) : ℝ := Real.exp (-Real.log x) * gammaEndpointPolynomial 4 (Real.log x)

private theorem fourthSite_interval {x : ℝ} (hx : 1 ≤ x) :
    4 * fourthSite x ≤ gammaTail x - gammaTail (x+1) := by
  have hx0 : 0 < x := by linarith
  have hxp : 0 < x+1 := by linarith
  let l := Real.log x
  let u := Real.log (x+1)
  have hlu : l ≤ u := Real.log_le_log hx0 (by linarith)
  have hi (p : ℕ) :
      (∫ t in l..u, t^p * Real.exp (-t)) =
        Real.exp (-l) * gammaEndpointPolynomial p l -
          Real.exp (-u) * gammaEndpointPolynomial p u := by
    simpa using integral_pow_exp_between p 1 l u (by norm_num)
  have h0 : (∫ t in l..u, Real.exp (-t)) = x⁻¹ - (x+1)⁻¹ := by
    simpa [gammaEndpointPolynomial, l, u, Real.exp_neg, Real.exp_log hx0,
      Real.exp_log hxp] using hi 0
  calc
    4 * fourthSite x = l^4 * (x⁻¹ - (x+1)⁻¹) := by
      dsimp [fourthSite,l]; field_simp [hx0.ne', hxp.ne']; ring
    _ = ∫ t in l..u, l^4 * Real.exp (-t) := by rw [intervalIntegral.integral_const_mul, h0]
    _ ≤ ∫ t in l..u, t^4 * Real.exp (-t) := by
      apply intervalIntegral.integral_mono_on hlu
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg hx) ht.1 4) (Real.exp_pos _).le
    _ = _ := hi 4

/-- The missing interval (0, log 2) in the exponential moment gives strictness. -/
theorem quarticCoefficient_lt_six : quarticCoefficient < 6 := by
  have htel (n : ℕ) : 4 * ∑ k ∈ Finset.range n, fourthSite (site k) ≤
      gammaTail 2 - gammaTail (site n) := by
    induction n with
    | zero => simp [site]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := fourthSite_interval (one_le_site n)
      have hs : site (n+1) = site n + 1 := by simp [site]
      rw [hs]
      linarith
  have hbound (n : ℕ) : ∑ k ∈ Finset.range n, fourthSite (site k) ≤ gammaTail 2 / 4 := by
    have ht : 0 ≤ gammaTail (site n) := by
      have hl := Real.log_nonneg (one_le_site n)
      unfold gammaTail gammaEndpointPolynomial
      positivity
    linarith [htel n]
  have hh : quarticCoefficient ≤ gammaTail 2 / 4 :=
    le_of_tendsto' fourthSite_summable.tendsto_sum_tsum_nat hbound
  refine hh.trans_lt ?_
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have he := Real.sum_le_exp_of_nonneg hl.le 6
  have hstrict : (∑ j ∈ Finset.range 5, l^j / (j.factorial : ℝ)) < Real.exp l := by
    rw [show 6 = 5+1 by decide, Finset.sum_range_succ] at he
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) he
  rw [show Real.exp l = 2 from Real.exp_log (by norm_num)] at hstrict
  unfold gammaTail gammaEndpointPolynomial
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num [Nat.factorial] at *
  linarith

private theorem coefficient_le_prefix (m : ℕ) :
    quarticCoefficient ≤ (∑ k ∈ Finset.range m, fourthSite (site k)) + gammaTail (site m)/4 := by
  have ht (n : ℕ) : 4 * (∑ k ∈ Finset.range (m+n), fourthSite (site k)) + gammaTail (site (m+n)) ≤
      4 * (∑ k ∈ Finset.range m, fourthSite (site k)) + gammaTail (site m) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, mul_add]
      have he : site ((m+n)+1) = site (m+n)+1 := by simp [site]
      rw [he]
      linarith only [ih, fourthSite_interval (one_le_site (m+n))]
  apply le_of_tendsto fourthSite_summable.tendsto_sum_tsum_nat
  filter_upwards [eventually_ge_atTop m] with n hn
  have he : m+(n-m)=n := Nat.add_sub_of_le hn
  have h := ht (n-m)
  rw [he] at h
  have hp : 0 ≤ gammaTail (site n) := by
    have hl := Real.log_nonneg (one_le_site n)
    unfold gammaTail gammaEndpointPolynomial
    positivity
  linarith only [h,hp]

/-- Rational upper endpoints for log 2 through log 32. The exponential
partial-sum inequality below checks each entry independently. -/
private def upperLog (k : ℕ) : ℚ :=
  (([693149, 1098614, 1386296, 1609439, 1791761, 1945912, 2079443, 2197226,
    2302587, 2397897, 2484908, 2564951, 2639059, 2708052, 2772590, 2833215,
    2890373, 2944440, 2995734, 3044524, 3091044, 3135496, 3178055, 3218877,
    3258098, 3295838, 3332206, 3367297, 3401199, 3433989, 3465737] : List ℕ)[k]?.getD 0 : ℚ) /
    1000000

private def upperSite (k : ℕ) : ℚ := ((upperLog k)^4 / 4) / (((k:ℚ)+2)*((k:ℚ)+3))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- The kernel evaluates 31 rational exponential polynomials of degree 21.
private theorem upperLog_certificate : ∀ k : Fin 31,
    ((k.val:ℚ)+2) ≤ ∑ j ∈ Finset.range 22, (upperLog k.val)^j/(j.factorial:ℚ) := by
  decide +kernel

private theorem log_site_le_upper {k : ℕ} (hk : k < 31) : Real.log (site k) ≤ (upperLog k : ℝ) := by
  have hq := upperLog_certificate ⟨k,hk⟩
  have hu : (0:ℝ) ≤ (upperLog k : ℝ) := by unfold upperLog; positivity
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_site k))]
  have hcast : (k:ℝ)+2 ≤ ∑ j ∈ Finset.range 22, (upperLog k : ℝ)^j / (j.factorial : ℝ) := by
    exact_mod_cast hq
  apply le_trans _ (Real.sum_le_exp_of_nonneg hu 22)
  simpa [site, add_assoc] using hcast

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- The head certificate uses exact rational fourth powers at thirty sites.
private theorem rational_log_budget :
    let q := upperLog 30
    (∑ k ∈ Finset.range 30, upperSite k) + (24+24*q+12*q^2+4*q^3+q^4)/(4*32) < (5849/1000:ℚ) := by
  decide +kernel

/-- Keeping sites 2 through 31 exactly in the moment comparison and bounding
the rest by the continuous tail at 32 sharpens the numerical coefficient. -/
theorem quarticCoefficient_lt_5849 : quarticCoefficient < 5.849 := by
  let q : ℝ := upperLog 30
  have hhead : (∑ k ∈ Finset.range 30, fourthSite (site k)) ≤
      ∑ k ∈ Finset.range 30, (upperSite k : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have h := pow_le_pow_left₀ (Real.log_nonneg (one_le_site k))
      (log_site_le_upper (by omega : k<31)) 4
    have hsite : site k = (k:ℝ)+2 := by simp [site]; ring
    rw [hsite] at h
    have hd := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 4))
      (by positivity : 0 ≤ ((k:ℝ)+2)*((k:ℝ)+3))
    unfold fourthSite upperSite
    push_cast
    rw [hsite]
    convert hd using 1 <;> ring
  have hL : Real.log (site 30) ≤ q := log_site_le_upper (by decide : 30<31)
  have htail : gammaTail (site 30)/4 ≤ (24+24*q+12*q^2+4*q^3+q^4)/(4*32) := by
    have h0 := Real.log_nonneg (one_le_site 30)
    have h2 := pow_le_pow_left₀ h0 hL 2
    have h3 := pow_le_pow_left₀ h0 hL 3
    have h4 := pow_le_pow_left₀ h0 hL 4
    have hx : site 30 = 32 := by norm_num [site]
    rw [hx] at hL h2 h3 h4 ⊢
    unfold gammaTail gammaEndpointPolynomial
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<32)]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  apply (coefficient_le_prefix 30).trans_lt ((add_le_add hhead htail).trans_lt ?_)
  have hn := rational_log_budget
  dsimp only at hn
  let z := upperLog 30
  have hr : (((∑ k ∈ Finset.range 30, upperSite k) +
      (24+24*z+12*z^2+4*z^3+z^4)/(4*32) : ℚ) : ℝ) < (((5849/1000 : ℚ) : ℝ)) := by
    apply Rat.cast_lt.mpr
    exact hn
  push_cast at hr
  rw [show (5.849:ℝ) = 5849/1000 by norm_num]
  exact hr

private def evenTerm (z : ℝ) (k : ℕ) : ℝ :=
  z^(2*(k+1)) / ((2*(k+1)).factorial : ℝ)

private theorem fourthTail (z : ℝ) :
    (∑' k : ℕ, evenTerm z (k+1)) = Real.cosh z - 1 - z^2/2 := by
  have h := tsum_eq_zero_add' (f := evenTerm z)
    ((cosh_tail_summable z).comp_injective (fun _ _ h => Nat.add_right_cancel h))
  change (∑' k : ℕ, z^(2*(k+1)) / ((2*(k+1)).factorial : ℝ)) = _ at h
  rw [cosh_tail_tsum] at h
  have h0 : evenTerm z 0 = z^2/2 := by norm_num [evenTerm, Nat.factorial]
  rw [h0] at h
  linarith

private theorem scaled_fourthTail {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh (q*t)-1-(q*t)^2/2 ≤ t^4*(Real.cosh q-1-q^2/2) := by
  rw [← fourthTail, ← fourthTail, ← tsum_mul_left]
  have hs (z : ℝ) : Summable (fun k : ℕ => evenTerm z (k+1)) :=
    (cosh_tail_summable z).comp_injective (fun _ _ h => Nat.add_right_cancel h)
  apply (hs _).tsum_le_tsum _ ((hs _).mul_left _)
  intro k
  unfold evenTerm
  rw [mul_pow, ← mul_div_assoc, mul_comm (t^4)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht1 (by omega)) (pow_nonneg hq _)

private theorem cosh_square_remainder {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.cosh (q*t)-1)^2 - (q*t)^4/4 ≤ t^6 * (Real.cosh q-1)^2 := by
  let H := Real.cosh q-1
  let Q := q^2/2
  let A := Real.cosh (q*t)-1
  let B := (q*t)^2/2
  have hsmall : A-B ≤ t^4*(H-Q) := scaled_fourthTail hq ht ht1
  have hrem : 0 ≤ H-Q := sub_nonneg.mpr (Real.sq_div_two_le_cosh_sub_one _)
  have hpow : t^4 ≤ t^2 := pow_le_pow_of_le_one ht ht1 (by decide)
  have hB : B = t^2*Q := by dsimp [B,Q]; ring
  have hsum : A+B ≤ t^2*(H+Q) := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right hpow hrem, hB]
  have hAB : 0 ≤ A+B := add_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (by dsimp [B]; positivity)
  have hprod := mul_le_mul hsmall hsum hAB (mul_nonneg (by positivity) hrem)
  change A^2 - (q*t)^4/4 ≤ t^6*H^2
  have hBs : B^2 = (q*t)^4/4 := by dsimp [B]; ring
  rw [← hBs]
  nlinarith only [hprod, mul_nonneg (pow_nonneg ht 6) (sq_nonneg Q)]

/-- Positive sixth-order remainder, uniform up to and including both endpoints. -/
theorem radialCost_quartic_remainder {d : ℝ} (hd : 0 ≤ d) (hq : d ≤ 1 / 4) :
    0 ≤ radialCost d - quarticCoefficient*d^4 ∧
      radialCost d - quarticCoefficient*d^4 ≤ 8192*d^6 := by
  have hh : d < 1/2 := by linarith
  refine ⟨sub_nonneg.mpr (quarticCoefficient_mul_le_radialCost hd hh), ?_⟩
  have hp (k : ℕ) : radialSite (site k) d - fourthSite (site k)*d^4 ≤
      (4*d)^6 * radialSite (site k) (1/4) := by
    let x := site k
    have hx : 1 ≤ x := one_le_site k
    have h := cosh_square_remainder (q := Real.log x * (1/4)) (t := 4*d)
      (mul_nonneg (Real.log_nonneg hx) (by norm_num)) (by positivity) (by linarith)
    rw [show Real.log x * (1/4) * (4*d) = Real.log x*d by ring] at h
    have h' := div_le_div_of_nonneg_right h
      (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x+1))
    change radialSite x d - fourthSite x*d^4 ≤ (4*d)^6 * radialSite x (1/4)
    calc
      _ = ((Real.cosh (Real.log x*d)-1)^2 - (Real.log x*d)^4/4) / (x*(x+1)) := by
        unfold radialSite fourthSite
        ring
      _ ≤ ((4*d)^6 * (Real.cosh (Real.log x*(1/4))-1)^2) / (x*(x+1)) := h'
      _ = _ := by unfold radialSite; ring
  have hs0 : Summable (fun k : ℕ => radialSite (site k) d) := radialSite_summable_of_lt_half hd hh
  have hs := hs0.sub (fourthSite_summable.mul_right (d^4))
  have hs' :=
    (radialSite_summable_of_lt_half (d := 1/4) (by norm_num) (by norm_num)).mul_left ((4*d)^6)
  have h := hs.tsum_le_tsum hp hs'
  rw [hs0.tsum_sub (fourthSite_summable.mul_right (d^4)),
    tsum_mul_right, tsum_mul_left] at h
  change radialCost d - quarticCoefficient*d^4 ≤ (4*d)^6 * radialCost (1/4) at h
  have hr := radialCost_le_quartic (d := 1/4) (by norm_num) le_rfl
  have hp6 : 0 ≤ (4*d)^6 := by positivity
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hr hp6])

/-- The leading coefficient is the right-hand limit of the complete radial cost
divided by the fourth power of the displacement. -/
theorem tendsto_radialCost_div_pow_four :
    Tendsto (fun d : ℝ => radialCost d / d^4) (𝓝[>] 0) (𝓝 quarticCoefficient) := by
  have hd : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : Tendsto (fun d : ℝ => quarticCoefficient + 8192*d^2) (𝓝[>] 0)
      (𝓝 quarticCoefficient) := by
    simpa using tendsto_const_nhds.add ((hd.pow 2).const_mul (8192:ℝ))
  have hpositive : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hband : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ 1/4 :=
    (hpositive.and (hd.eventually_lt_const (by norm_num : (0:ℝ)<1/4))).mono
      fun _ h => ⟨h.1,h.2.le⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hband] with d h
    exact (le_div_iff₀ (pow_pos h.1 4)).mpr
      (sub_nonneg.mp (radialCost_quartic_remainder h.1.le h.2).1)
  · filter_upwards [hband] with d h
    apply (div_le_iff₀ (pow_pos h.1 4)).mpr
    nlinarith only [(radialCost_quartic_remainder h.1.le h.2).2]

end RiemannResearch.Analysis.ReflectedPareto
