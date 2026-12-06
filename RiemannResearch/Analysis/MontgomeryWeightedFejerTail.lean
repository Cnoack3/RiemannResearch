/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.MontgomeryWeightedFejer
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dyadic rate for truncating the weighted Fejér observable

On (H,2H] each reciprocal-square term costs at most its analytic order
divided by H². The actual dyadic Riemann--von Mangoldt count bounds this
shell. The explicit envelope below telescopes on successive doubled heights.
Its eventual starting height may depend on the chosen count coefficient.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryWeightedFejer
open ActualZeroOrdinate

theorem reciprocalTail_dyadic {H : ℝ} (hH : 0 < H) :
    reciprocalTail H - reciprocalTail (2*H) ≤ (Ncount H (2*H):ℝ)/H^2 := by
  classical
  have hle : H ≤ 2*H := by linarith
  let s := cutoff (2*H) \ cutoff H
  let w := fun z : ℂ => (zeroMult z : ℝ)/(1+z.im^2)
  have he := Finset.sum_sdiff (f := w) (ActualZeroCoshMass.cutoff_subset_of_le hle)
  have h₁ := reciprocalTail_add_prefix H
  have h₂ := reciprocalTail_add_prefix (2*H)
  change (∑ z ∈ s, w z) + (∑ z ∈ cutoff H, w z) = ∑ z ∈ cutoff (2*H), w z at he
  change reciprocalTail H + (∑ z ∈ cutoff H, w z) = reciprocalMass at h₁
  change reciprocalTail (2*H) + (∑ z ∈ cutoff (2*H), w z) = reciprocalMass at h₂
  have hs : reciprocalTail H - reciprocalTail (2*H) = ∑ z ∈ s, w z := by
    linarith only [he,h₁,h₂]
  have hn : (∑ z ∈ s, zeroMult z) = Ncount H (2*H) := by
    have h := Finset.sum_sdiff (f := zeroMult) (ActualZeroCoshMass.cutoff_subset_of_le hle)
    change (∑ z ∈ s, zeroMult z) + (∑ z ∈ cutoff H, zeroMult z) =
      ∑ z ∈ cutoff (2*H), zeroMult z at h
    rw [← count_eq_sum, ← count_eq_sum] at h
    have ha := Ncount_add (a:=0) (b:=H) (c:=2*H) hH.le hle
    omega
  have hn' : (∑ z ∈ s, (zeroMult z : ℝ)) = (Ncount H (2*H) : ℝ) := by exact_mod_cast hn
  rw [hs, ← hn', Finset.sum_div]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨hc,hout⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hv,hp,_⟩ := mem_cutoff.mp hc
  have hgt : H < z.im := lt_of_not_ge fun h => hout (mem_cutoff.mpr ⟨hv,hp,h⟩)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hH)
    (by linarith only [pow_le_pow_left₀ hH.le hgt.le 2])

private def envelope (c h : ℝ) : ℝ := 2*c*(Real.log h + Real.log 2)/h

private theorem envelope_step (c : ℝ) {h : ℝ} (hh : 0 < h) :
    envelope c h - envelope c (2*h) = c*Real.log h/h := by
  unfold envelope
  rw [Real.log_mul (by norm_num) hh.ne']
  field_simp [hh.ne']
  ring

/-- Quantitative bound valid from any height where the dyadic count upper
bound is available throughout the remaining range. -/
theorem reciprocalTail_bound_of_dyadic {c H : ℝ} (hc : 0 ≤ c) (hH : 1 ≤ H)
    (hcount : ∀ h ≥ H, (Ncount h (2*h) : ℝ) ≤ c*h*Real.log h) :
    reciprocalTail H ≤ 2*c*(Real.log H + Real.log 2)/H := by
  let a := fun n : ℕ => (2:ℝ)^n * H
  have hp : 0 < H := zero_lt_one.trans_le hH
  have ha (n : ℕ) : H ≤ a n := by
    dsimp [a]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) hp.le
  have step (n : ℕ) : a (n+1) = 2*a n := by simp only [a,pow_succ]; ring
  have hdiff (h : ℝ) (hge : H ≤ h) :
      reciprocalTail h - envelope c h ≤ reciprocalTail (2*h) - envelope c (2*h) := by
    have hh := hp.trans_le hge
    have bound := (reciprocalTail_dyadic hh).trans
      (div_le_div_of_nonneg_right (hcount _ hge) (sq_nonneg _))
    have he : c*h*Real.log h/h^2 = c*Real.log h/h := by field_simp [hh.ne'] <;> ring
    rw [he, ← envelope_step c hh] at bound
    linarith only [bound]
  have hi (n : ℕ) :
      reciprocalTail H - envelope c H ≤ reciprocalTail (a n) - envelope c (a n) := by
    induction n with
    | zero => simp [a]
    | succ n ih => rw [step]; exact ih.trans (hdiff _ (ha n))
  have grow : Tendsto a atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hp
  have hlim := reciprocalTail_tendsto_zero.comp grow
  have hv : reciprocalTail H - envelope c H ≤ 0 := by
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    have hl := Real.log_nonneg (hH.trans (ha n))
    have hl' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hpos : 0 ≤ envelope c (a n) := by
      unfold envelope
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) (add_nonneg hl hl'))
        (hp.trans_le (ha n)).le
    exact (hi n).trans (sub_le_self _ hpos)
  exact sub_nonpos.mp hv

/-- Unconditional logarithmic-over-height rate. The height threshold
depends on the chosen c above the Riemann--von Mangoldt coefficient. -/
theorem eventually_reciprocalTail_bound {c : ℝ} (hc : 1 / (2 * Real.pi) < c) :
    ∀ᶠ H : ℝ in atTop, reciprocalTail H ≤ 2*c*(Real.log H + Real.log 2)/H := by
  have h : ∀ᶠ t : ℝ in atTop, (Ncount t (2*t) : ℝ) ≤ c*t*Real.log t := by
    simpa only [zetaZeroConfig_N] using
      Assembly.eventually_N_le_log_of_lt zetaZeroConfig (RvM.riemannVonMangoldt gammaFacts) hc
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (1:ℝ)] with H hk hH
  exact reciprocalTail_bound_of_dyadic ((by positivity : 0 < 1 / (2 * Real.pi)).trans hc).le
    hH (fun h hh => hK h (hk.trans hh))

/-- A height-only tail error plus the explicitly retained finite-head cost. -/
theorem eventually_weightedFejer_error {c : ℝ} (hc : 1 / (2 * Real.pi) < c) :
    ∀ᶠ H : ℝ in atTop, ∀ T ≥ H, 1 < T →
      |weightedFejer T - weightedLimit| ≤
        prefixCost H/(Real.log T)^2 + 16*c*reciprocalMass*(Real.log H + Real.log 2)/H := by
  filter_upwards [eventually_reciprocalTail_bound hc] with H hh
  intro T hT ht
  apply (weightedFejer_error hT ht).trans
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (8*reciprocalMass)*(2*c*(Real.log H + Real.log 2)/H) :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) reciprocalMass_nonneg)
    _ = _ := by ring

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejer.eventually_reciprocalTail_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_reciprocalTail_bound

/--
info:
'RiemannResearch.Analysis.MontgomeryWeightedFejer.eventually_weightedFejer_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_weightedFejer_error

end RiemannResearch.Analysis.MontgomeryWeightedFejer
