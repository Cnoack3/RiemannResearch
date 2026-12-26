/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergRemainder
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.QuadraticSelbergTail
import RiemannResearch.Analysis.QuadraticSelbergModeTail
import RiemannResearch.Analysis.QuadraticSelbergModes
import RiemannResearch.Analysis.QuadraticSelbergContour
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergTilt
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import RiemannResearch.Analysis.QuadraticSelbergSummability
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Localized second von Mangoldt expansion under RH

The error is controlled in L¹ before taking the real part. A common
height cutoff handles both tails. Only then is a finite subset of zeros
fixed, and the compact convergence theorem is used for this subset.
-/

noncomputable section
open MeasureTheory Set Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open ActualZeroOrdinate SelbergSharp

private theorem tail_mono {u v : ℝ} (h : u ≤ v) {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ t in (Icc (-v) v)ᶜ, ‖f t‖) ≤ ∫ t in (Icc (-u) u)ᶜ, ‖f t‖ :=
  setIntegral_mono_set hf.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx hu => hx ⟨(neg_le_neg h).trans hu.1, hu.2.trans h⟩)

theorem remainder_L1 (rh : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : Finset NontrivialZero in atTop, ∀ᶠ j : ℕ in atTop,
      (∫ t, ‖difference S j t‖) < ε := by
  have he : 0 < ε / 3 := by positivity
  obtain ⟨u, _, hu⟩ := density_tail rh _ he
  obtain ⟨v, _, hv⟩ := mode_tail _ he
  let U := max u v
  filter_upwards [compact_error rh U] with S hS
  filter_upwards [late, eventually_gt_atTop (0 : ℕ), hv S,
    hS.eventually (gt_mem_nhds he)] with j hj hj' hspec hc
  have hd := density_integrable rh hj
  have hm := modes_integrable S hj'
  have hi : Integrable (difference S j) := hd.sub hm
  have hleft := (tail_mono (le_max_left u v) hd).trans (hu j hj)
  have hright := (tail_mono (le_max_right u v) hm).trans hspec
  have ht : (∫ t in (Icc (-U) U)ᶜ, ‖difference S j t‖) ≤ ε / 3 + ε / 3 := by
    apply le_trans _ (add_le_add hleft hright)
    rw [← integral_add hd.norm.integrableOn hm.norm.integrableOn]
    exact integral_mono hi.norm.integrableOn (hd.norm.integrableOn.add hm.norm.integrableOn)
      (fun _ => norm_sub_le _ _)
  rw [← integral_add_compl (measurableSet_Icc (a := -U) (b := U)) hi.norm]
  change (∫ t in Icc (-U) U, ‖difference S j t‖) < ε / 3 at hc
  linarith only [hc, ht]

theorem expansion_of_RH (rh : RiemannHypothesis) : Expansion := by
  intro ε hε
  filter_upwards [remainder_L1 rh ε hε] with S hs
  filter_upwards [late, eventually_gt_atTop (0 : ℕ), hs] with j hj hj' h
  rw [residual_exact rh S hj hj']
  exact (Complex.abs_re_le_norm _).trans_lt (norm_integral_le_integral_norm _ |>.trans_lt h)

theorem sharp_threshold (rh : RiemannHypothesis) (B : ℝ) :
    DilationCap residual B ↔ totalCharge ≤ B :=
  threshold (expansion_of_RH rh) B

theorem localized_iff_simple (rh : RiemannHypothesis) :
    DilationCap residual 0 ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 :=
  cap_iff_simple (expansion_of_RH rh)

theorem mean_iff_simple (rh : RiemannHypothesis) :
    SmallMean residual ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 :=
  smallMean_iff_simple (expansion_of_RH rh)

theorem localized_iff_boundary (rh : RiemannHypothesis) (b : ℝ → ℝ) :
    DilationCap residual 0 ↔ ∃ᶠ T : ℝ in atTop, 0 < Ncount 0 T ∧
      quadraticSelbergTilt T (b T) 0 < 1 + 2 / (Ncount 0 T : ℝ) :=
  cap_iff_boundary rh (expansion_of_RH rh) b

theorem simple_of_localized (rh : RiemannHypothesis) (hc : DilationCap residual 0) :
    SelbergSharp.Simple := by
  intro s hs
  have hr : s.re = 1 / 2 := location rh ⟨s, hs⟩
  have hz : IsNontrivialZero s := ⟨hs.1, by linarith, by linarith⟩
  exact (mult_one_iff rh ⟨s, hs⟩).mp ((localized_iff_simple rh).mp hc s hz)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.remainder_L1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainder_L1

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.expansion_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expansion_of_RH

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sharp_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_threshold

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.localized_iff_simple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localized_iff_simple

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.mean_iff_simple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mean_iff_simple

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.localized_iff_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localized_iff_boundary

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_of_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_localized

/-- The literal cosine term with the unscaled ordinate. -/
def cosTerm (j : ℕ) (ρ : NontrivialZero) : ℝ :=
  charge ρ * Real.cos ((j : ℝ) * (ρ.val.im * Real.log 2))

theorem cosTerm_eq (j : ℕ) (ρ : NontrivialZero) :
    cosTerm j ρ = charge ρ * wave (orbit ρ) j := by
  unfold cosTerm wave
  rw [Circle.coe_pow, orbit, Circle.coe_exp, ← Complex.exp_nat_mul, Complex.exp_re]
  rw [← Complex.ofReal_natCast, ← mul_assoc ((j : ℝ) : ℂ) _ Complex.I,
    ← Complex.ofReal_mul,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re,
    neg_zero, Real.exp_zero, one_mul]

theorem summable_cosTerm (j : ℕ) : Summable (cosTerm j) := by
  apply Summable.of_norm_bounded summable_charge
  intro ρ
  unfold cosTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (charge_nonneg ρ)]
  exact mul_le_of_le_one_right (charge_nonneg ρ) (Real.abs_cos_le_one _)

/-- An absolutely convergent real series over all distinct nontrivial zeros.
The approximation error tends to zero along the full dyadic sequence. -/
theorem mellin_expansion (rh : RiemannHypothesis) :
    Tendsto (fun j : ℕ => residual j - ∑' ρ, cosTerm j ρ) atTop (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall := (summable_charge.hasSum.eventually
    (lt_mem_nhds (sub_lt_self (∑' ρ, charge ρ) (half_pos hε))))
  obtain ⟨S, hs, ht⟩ := (((expansion_of_RH rh) (ε / 2) (half_pos hε)).and hsmall).exists
  change (∑' ρ, charge ρ) - ε / 2 < ∑ ρ ∈ S, charge ρ at ht
  have hrest : (∑' ρ : {ρ // ρ ∉ S}, charge ρ.val) < ε / 2 := by
    rw [← summable_charge.sum_add_tsum_subtype_compl S] at ht
    linarith only [ht]
  filter_upwards [hs] with j hj
  have hb : ‖∑' ρ : {ρ // ρ ∉ S}, cosTerm j ρ.val‖ < ε / 2 := by
    have hsub := summable_charge.subtype (fun ρ => ρ ∉ S)
    have hn := ((summable_cosTerm j).subtype (fun ρ => ρ ∉ S)).norm
    refine (norm_tsum_le_tsum_norm hn).trans_lt ((hn.tsum_le_tsum ?_ hsub).trans_lt hrest)
    intro ρ
    change ‖cosTerm j ρ.val‖ ≤ charge ρ.val
    unfold cosTerm
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (charge_nonneg _)]
    exact mul_le_of_le_one_right (charge_nonneg _) (Real.abs_cos_le_one _)
  rw [dist_zero_right, ← (summable_cosTerm j).sum_add_tsum_subtype_compl S, ← sub_sub]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [Real.norm_eq_abs, show ∑ ρ ∈ S, cosTerm j ρ = ∑ ρ ∈ S, charge ρ * wave (orbit ρ) j from
    Finset.sum_congr rfl fun ρ _ => cosTerm_eq j ρ]
  linarith only [hj, hb]

/-- Failure of simplicity would force a strictly positive average cost on
every sufficiently long prefix, even with no cancellation across signs. -/
theorem repeated_forces_mean (rh : RiemannHypothesis) {ρ : ℂ}
    (hz : IsNontrivialZero ρ) (hm : 1 < zeroMult ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n < positiveCost residual n := by
  have h : ¬SmallMean residual := fun hs =>
    hm.ne' ((mean_iff_simple rh).mp hs ρ hz)
  unfold SmallMean at h
  obtain ⟨c, hc⟩ := not_forall.mp h
  obtain ⟨hpos, hfail⟩ := Classical.not_imp.mp hc
  exact ⟨c, hpos, (not_frequently.mp hfail).mono fun _ hn => lt_of_not_ge hn⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.summable_cosTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_cosTerm

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.mellin_expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mellin_expansion

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.repeated_forces_mean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeated_forces_mean

/-- The optimal one-sided bound is attained as a limit superior. -/
theorem peak (rh : RiemannHypothesis) :
    Upper residual totalCharge ∧
      ∀ ε : ℝ, 0 < ε → ∃ᶠ j : ℕ in atTop, totalCharge - ε < residual j := by
  refine ⟨(cap_transfer (B := totalCharge) charge_nonneg summable_charge.hasSum
    (expansion_of_RH rh)).2 le_rfl, ?_⟩
  intro ε hε
  by_contra h
  have hu : Upper residual (totalCharge - ε) := by
    intro δ hδ
    filter_upwards [not_frequently.mp h] with j hj
    exact (le_of_not_gt hj).trans (le_add_of_nonneg_right hδ.le)
  exact (not_le_of_gt (sub_lt_self totalCharge hε)) ((sharp_threshold rh _).mp hu.dilation)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peak

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.cosTerm_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cosTerm_eq

end RiemannResearch.Analysis.QuadraticSelbergWindow
