/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryStride
import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.Analysis.PrimeDiskSquareSaving
import RiemannResearch.Analysis.ClassicalPrimeDiskMargin
import RiemannResearch.Analysis.PrimeMomentLogarithmicMargin
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Quantified normalized prime strides

Source: The Critical Line, least working stride. Combine the project's
classical disk margin with the signed prime expansion. The converse allows
arbitrarily long one-sided runs at level 1/4 and excludes equality of
the pole rate with the test rate. No bound on the onset of the tail is used.
-/

noncomputable section
open Filter Zeta23
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.Analysis.ClassicalPrimeDiskMargin
open RiemannResearch.Analysis.PrimeDiskSquareSaving
open RiemannResearch.Analysis.PrimeMomentLogarithmicMargin

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

/-- Signed shortfall measured in units of s^(-r). -/
def scaledShortfall (s h r : ℕ) : ℝ := (s:ℝ)^r * (1 - strideMass s (h*r))

theorem scaledShortfall_eq {s h r : ℕ} (hs : 3 ≤ s) (hh : 0 < h) (hr : 0 < r)
    {R : ℝ} (hR : 0 < R) :
    scaledShortfall s h r =
      ((s:ℝ) * (((s:ℝ)-1)/R)^h)^r * deficit s R (h*r-1) := by
  have hi := strideMass_identity hs hR (h*r-1)
  rw [Nat.sub_add_cancel (Nat.mul_pos hh hr)] at hi
  rw [scaledShortfall, hi, mul_pow, pow_mul]
  ring

/-- Transfer an empty closed disk to a little-o prime estimate. -/
theorem scaledShortfall_of_disk {s h : ℕ} (hs : 3 ≤ s) (hh : 0 < h)
    {R : ℝ} (hR : 0 < R) (hlt : R < (s:ℝ)-1/2)
    (hem : ∀ z : ℂ, IsNontrivialZero z → R < dist z (s:ℂ))
    (hq : (s:ℝ) * (((s:ℝ)-1)/R)^h < 1) :
    Tendsto (scaledShortfall s h) atTop (nhds 0) := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have ha : 0 < (s:ℝ) - 1 := by linarith
  have he : poles s R = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,hd⟩ := (mem_poles _ _ _).mp hz
    exact (hem z hz).not_ge hd
  obtain ⟨C,hC⟩ := error_bound hs hR hlt
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq
  have hc := hp.mul_const C
  rw [zero_mul] at hc
  apply squeeze_zero_norm' _ hc
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [scaledShortfall_eq hs hh hr hR, deficit_identity hs, he, Finset.sum_empty,
    add_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ((s:ℝ) * (((s:ℝ)-1)/R)^h)^r)]
  exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

private theorem rate_lt {s h : ℕ} (hs : 3 ≤ s) (hh : 0 < h)
    {u : ℝ} (hu : 0 < u) (hut : u < 1/2)
    (hscale : (s:ℝ) * Real.log s ≤ (h:ℝ) * u) :
    (s:ℝ) * (((s:ℝ)-1)/((s:ℝ)-1+u))^h < 1 := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hsp : 0 < (s:ℝ) := by linarith
  have ha : 0 < (s:ℝ)-1 := by linarith
  have hhp : 0 < (h:ℝ) := by exact_mod_cast hh
  let R := (s:ℝ)-1+u
  have hR : 0 < R := add_pos ha hu
  have ht : R < s := by unfold R; linarith
  have hq := div_pos ha hR
  have hb : Real.log (((s:ℝ)-1)/R) < -(u/s) := by
    refine (Real.log_le_sub_one_of_pos hq).trans_lt ?_
    rw [show ((s:ℝ)-1)/R - 1 = -(u/R) by
      field_simp
      unfold R
      ring]
    exact neg_lt_neg (div_lt_div_of_pos_left hu hR ht)
  apply (Real.log_lt_log_iff (mul_pos hsp (pow_pos hq h)) zero_lt_one).mp
  rw [Real.log_one, Real.log_mul hsp.ne' (pow_pos hq _).ne', Real.log_pow]
  have hbound : Real.log s ≤ (h:ℝ)*(u/s) := by
    rw [← mul_div_assoc, le_div_iff₀ hsp, mul_comm]
    exact hscale
  linarith only [hbound, mul_lt_mul_of_pos_left hb hhp]

/-- Any stride larger than s log²(s)/(2E) gives a two-sided little-o error
at late multiples. E is the project's unconditional classical constant. -/
theorem classical_scaledShortfall {s h : ℕ} (hs : 4 ≤ s)
    (hh : (s:ℝ) * (Real.log s)^2 < (h:ℝ) * (2 * marginConstant)) :
    Tendsto (scaledShortfall s h) atTop (nhds 0) := by
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hsp : 0 < (s:ℝ) := by linarith
  have hl := Real.log_pos (show (1:ℝ) < s by linarith)
  have hp : 0 < h := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at hh
    exact (not_lt_of_ge (by positivity)) hh
  have hhp : 0 < (h:ℝ) := by exact_mod_cast hp
  let u := (s:ℝ) * Real.log s / h
  have hu : 0 < u := by unfold u; positivity
  have hw : u < width s := by
    unfold u width
    rw [div_lt_div_iff₀ hhp hl]
    linarith only [hh]
  have hut := hw.trans_le (width_le_half hs')
  have hb : (s:ℝ) * Real.log s ≤ (h:ℝ) * u := by
    unfold u
    apply le_of_eq
    field_simp
  refine scaledShortfall_of_disk (by omega) hp (R := (s:ℝ)-1+u)
    (by linarith) (by linarith) ?_ (rate_lt (by omega) hp hu hut hb)
  intro z hz
  have hd := logarithmic_radius hs' z hz
  rw [squareDistance_eq_dist, Complex.ofReal_natCast] at hd
  have hm := (sq_le_sq₀ (show 0 ≤ (s:ℝ)-1+2*marginConstant/Real.log s by
    linarith [hu, show u < 2*marginConstant/Real.log s from hw]) dist_nonneg).mp hd
  exact lt_of_lt_of_le (by unfold width at hw; linarith) hm

#print axioms scaledShortfall_eq
#print axioms scaledShortfall_of_disk
#print axioms classical_scaledShortfall

/-- On any disk at which the test weight decays, a problematic pole
forces frequent (bounded-gap) scaled shortfalls above a quarter. -/
theorem scaledShortfall_peaks {s h : ℕ} (hs : 3 ≤ s) (hh : 0 < h)
    {R : ℝ} (hR : 0 < R) (hlt : R < (s:ℝ)-1/2)
    (hq : (s:ℝ) * (((s:ℝ)-1)/R)^h < 1)
    {z : ℂ} (hz : IsNontrivialZero z)
    (hbad : 1 ≤ (s:ℝ) * (((s:ℝ)-1)/dist z (s:ℂ))^h) :
    ∃ L M : ℕ, ∀ N ≥ M, ∃ j ∈ Finset.Icc N (N+L), 1/4 < scaledShortfall s h j := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have ha : 0 < (s:ℝ)-1 := by linarith
  have hd : 0 < dist z (s:ℂ) := by
    apply dist_pos.mpr
    intro he
    have ht := hz.2.2
    rw [he, Complex.natCast_re] at ht
    linarith
  have hin : dist z (s:ℂ) < R := by
    by_contra! hle
    have hdiv := div_le_div_of_nonneg_left ha.le hR hle
    exact hq.not_ge (hbad.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_pos ha hd).le hdiv _) (by positivity)))
  obtain ⟨C,L,hL⟩ := pole_excursions hs hR hlt hz hin hh
  let q := (s:ℝ) * (((s:ℝ)-1)/R)^h
  have hqn : 0 ≤ q := by unfold q; positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hqn hq).mul_const C
  rw [zero_mul] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))).and (eventually_gt_atTop 0))
  refine ⟨L,M,fun N hN => ?_⟩
  obtain ⟨j,hj,hj'⟩ := hL N (hM N hN).2
  have hlate := hN.trans (Finset.mem_Icc.mp hj).1
  have hc : q^j*C < 1/4 := (hM j hlate).1
  refine ⟨j,hj,?_⟩
  rw [scaledShortfall_eq hs hh (hM j hlate).2 hR]
  have he : q^j*(R / dist z (s:ℂ))^(h*j) =
      ((s:ℝ) * (((s:ℝ)-1)/dist z (s:ℂ))^h)^j := by
    rw [pow_mul, ← mul_pow]
    unfold q
    rw [mul_assoc, ← mul_pow, show ((s:ℝ)-1)/R * (R / dist z (s:ℂ)) = ((s:ℝ)-1)/dist z (s:ℂ) by field_simp]
  have hge : 1 ≤ ((s:ℝ) * (((s:ℝ)-1)/dist z (s:ℂ))^h)^j := one_le_pow₀ hbad
  rw [← he] at hge
  have hm := mul_le_mul_of_nonneg_left hj' (pow_nonneg hqn j)
  change 1/4 < q^j * deficit s R (h*j-1)
  linarith only [hc,hge,hm]

#print axioms scaledShortfall_peaks

end RiemannResearch.RH.Burnol.PrimeAiryGrid
