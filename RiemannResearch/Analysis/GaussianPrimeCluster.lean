/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.WeilExplicitFormula.RvM.LocalCount
import RiemannResearch.RH.WeilExplicitFormula.RvM.ZetaGrowth
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.StrongPNTPrefix
import RiemannResearch.NumberTheory.PrimeNumberTheorem.MertensClassicalContour
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Short right-hand clusters of actual zeta zeros

The disk argument adapts Zeta23.RvM.half_count_large (vendored from
anthropics/formal-math, zeta23, fbdc36bbf17d20af3fd0447c6d1a8a02773c9844).
We move the center to 1.001 + it, keep the right half only and use linear
growth. This gives an explicit logarithmic coefficient for the Gaussian
prime deficit question. The height at which it applies is existential.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate

open Zeta23.RvM Complex
open RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.MobiusContour

private theorem log_disk_ratio : (0.68:ℝ) < Real.log (0.999 / 0.502) := by
  have h := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < 2 / (0.999 / 0.502) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  linarith only [h, Real.log_two_gt_d9]

/-- A bounded cluster in the right half strip, counted with multiplicities. -/
private theorem cluster_sum_bound {T t C : ℝ} (ht : 2 ≤ t) (hT : t ≤ T) (hC : 0 < C)
    (hI : ∀ v : ℝ, ‖(riemannZeta (((1.001 : ℝ) : ℂ) + v * I))⁻¹‖ ≤ C)
    (S : Finset ℂ) (hs : ∀ ρ ∈ S, ρ ∈ cutoff T ∧ 1/2 ≤ ρ.re ∧ |ρ.im-t| ≤ 0.01) :
    (∑ ρ ∈ S, (zeroMult ρ : ℝ)) ≤
      1 / Real.log (0.999 / 0.502) * Real.log ((3000*C)*T) := by
  classical
  let s : ℂ := ((1.001 : ℝ) : ℂ) + t * I
  have hsr : s.re = 1.001 := by norm_num [s]
  have hsi : s.im = t := by simp [s]
  have hn := riemannZeta_ne_zero_of_one_lt_re (show 1 < s.re by linarith)
  let u := (riemannZeta s)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hn
  have hc : ‖u‖ ≤ C := hI t
  let g := gfun s 1 u
  have him (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 ≤ (s+1*z).im ∧ (s+1*z).im ≤ 2*T := by
    rw [one_mul, Complex.add_im, hsi]
    obtain ⟨hl,hr⟩ := abs_le.mp ((abs_im_le_norm z).trans hz)
    constructor <;> linarith
  have hne (z : ℂ) (hz : ‖z‖ ≤ 1) : s+1*z ≠ 1 := by
    intro h
    have h' := (him z hz).1
    rw [h, Complex.one_im] at h'
    norm_num at h'
  have han : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact gfun_analyticAt (hne z hz)
  have hg : g 0 = 1 := by simp [g, gfun, u, hn]
  have hf : (SetOfZeros 1 g).Finite := by
    have hK := riemannZeta_zeros_finite_of_isCompact (isCompact_closedBall s 1)
    refine (hK.image fun ρ => ρ - s).subset ?_
    rintro z ⟨hz,hgz⟩
    refine ⟨s+1*z,⟨?_,hne z hz,?_⟩,?_⟩
    · simpa [Metric.mem_closedBall,dist_eq_norm] using hz
    · simpa [g,gfun,hu] using hgz
    · simp
  have hbound : ∀ z : ℂ, ‖z‖ ≤ 0.999 → ‖g z‖ ≤ (3000*C)*T := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by linarith
    have hre : 0.001 ≤ (s+1*z).re := by
      rw [one_mul,Complex.add_re,hsr]
      linarith [(abs_le.mp ((abs_re_le_norm z).trans hz')).1]
    have hi := him z hz'
    have hb := riemannZeta_linear_growth (by norm_num : (0:ℝ) < 0.001) hre
      (hi.1.trans (le_abs_self _))
    rw [abs_of_pos (by linarith [hi.1] : 0 < (s+1*z).im)] at hb
    have h₁ : ‖riemannZeta (s+1*z)‖ ≤ 3000*T := by linarith [hi.2]
    change ‖riemannZeta (s+1*z) * u‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul h₁ hc (norm_nonneg _) (by linarith)).trans (by apply le_of_eq; ring)
  have hr : (0.502 : ℝ) < 1 := by norm_num
  have hZ := ZerosBound (r := 0.502) (R := 0.999) (by norm_num) hr (by norm_num)
    (by norm_num) han hg hf hbound
  let φ := fun ρ : ℂ => ρ - s
  have hi : Function.Injective φ := fun _ _ he => sub_left_inj.mp he
  have he (ρ : ℂ) : s+1*φ ρ = ρ := by simp [φ]
  have hm (ρ : ℂ) (hρ : ρ ∈ S) : φ ρ ∈ (finiteSetOfZeros_mono hr hf).toFinset := by
    obtain ⟨hz,hr',hi'⟩ := hs ρ hρ
    have h₀ := (mem_cutoff.mp hz).1
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · have h₁ : (ρ-s).re = ρ.re-1.001 := by rw [sub_re,hsr]
      have h₂ : (ρ-s).im = ρ.im-t := by rw [sub_im,hsi]
      have hx : (ρ-s).re ^ 2 ≤ (0.501:ℝ)^2 := by
        rw [h₁]
        nlinarith [h₀.2.2]
      have hy : (ρ-s).im ^ 2 ≤ (0.01:ℝ)^2 := by
        rw [h₂]
        nlinarith [abs_le.mp hi' |>.1, abs_le.mp hi' |>.2]
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 0.502) two_ne_zero).mp
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp only [φ]
      nlinarith only [hx,hy]
    · change riemannZeta (s+1*φ ρ) * u = 0
      rw [he, h₀.1,zero_mul]
  have hmult (ρ : ℂ) (hρ : ρ ∈ S) : (zeroMult ρ : ℝ) = (analyticOrderNatAt g (φ ρ) : ℝ) := by
    have hn' : s+1*φ ρ ≠ 1 := by
      rw [he]
      exact (mem_cutoff.mp (hs ρ hρ).1).1.not_trivial.2
    rw [show g = gfun s 1 u from rfl, analyticOrderNatAt_gfun one_ne_zero hu hn',he]
  rw [Finset.sum_congr rfl hmult, ← Finset.sum_image (f := fun z => (analyticOrderNatAt g z : ℝ))
    (fun _ _ _ _ h => hi h)]
  push_cast at hZ
  refine le_trans ?_ hZ
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hz
    exact hm ρ hρ
  · intros; positivity

/-- Uniform local density coefficient. The abscissa of every copy in S
is at least one half, and all ordinates are within 0.01 of t. -/
theorem narrow_cluster_bound :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, t ≤ 2*(k:ℝ) →
    ∀ S : Finset (Copies (2*(k:ℝ))),
    (∀ i ∈ S, 1/2 ≤ i.1.1.re ∧ |i.1.1.im-t| ≤ 0.01) →
    (S.card : ℝ) ≤ 1.48 * Real.log (2*(k:ℝ)) := by
  classical
  obtain ⟨C,hC,hI⟩ := inv_zeta_bdd_on_vertical_line_gt_one (by norm_num : (1:ℝ) < 1.001)
  have hK := Real.tendsto_log_atTop.comp
    (show Tendsto (fun k : ℕ => 2*(k:ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [hK.eventually_ge_atTop (Ncount 0 3 : ℝ),
    hK.eventually_ge_atTop (200 * Real.log (3000*C)), eventually_gt_atTop (0:ℕ)]
    with k hlow hhigh hk t ht S hS
  let T := 2*(k:ℝ)
  have ht0 : 0 < T := by unfold T; positivity
  change (Ncount 0 3 : ℝ) ≤ Real.log T at hlow
  change 200 * Real.log (3000*C) ≤ Real.log T at hhigh
  have hlog : 0 ≤ Real.log T := (Nat.cast_nonneg _).trans hlow
  let p := fun ρ : ℂ => 1/2 ≤ ρ.re ∧ |ρ.im-t| ≤ 0.01
  let F := (cutoff T).filter p
  have hsub (ρ : ℂ) (hρ : ρ ∈ F) : ρ ∈ cutoff T ∧ 1/2 ≤ ρ.re ∧ |ρ.im-t| ≤ 0.01 :=
    Finset.mem_filter.mp hρ
  have hsum : (S.card : ℝ) ≤ ∑ ρ ∈ F, (zeroMult ρ : ℝ) := by
    have he : (∑ ρ ∈ F, (zeroMult ρ : ℝ)) =
        ∑ i : Copies T, if p i.1.1 then (1:ℝ) else 0 := by
      rw [← realSum_eq_copies T (fun ρ => if p ρ then (1:ℝ) else 0)]
      simp [realSum,F,Finset.sum_filter]
    rw [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS i hi⟩
  refine hsum.trans ?_
  change _ ≤ 1.48 * Real.log T
  by_cases hh : 2 ≤ t
  · refine (cluster_sum_bound hh ht hC hI F hsub).trans ?_
    rw [one_div, inv_mul_le_iff₀ (by linarith [log_disk_ratio] :
      0 < Real.log (0.999 / 0.502)), Real.log_mul (by positivity) ht0.ne']
    linarith only [hlog,hhigh,mul_le_mul_of_nonneg_right log_disk_ratio.le hlog]
  · have hs : F ⊆ cutoff 3 := by
      intro ρ hρ
      obtain ⟨hρ',_,hm⟩ := hsub ρ hρ
      obtain ⟨h₁,h₂,_⟩ := mem_cutoff.mp hρ'
      exact mem_cutoff.mpr ⟨h₁,h₂,by linarith [(abs_le.mp hm).2]⟩
    have hbound : (∑ ρ ∈ F, (zeroMult ρ : ℝ)) ≤ (Ncount 0 3 : ℝ) := by
      rw [count_eq_sum]
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    linarith

#print axioms narrow_cluster_bound

end RiemannResearch.Analysis.GaussianPrimePowerTest
