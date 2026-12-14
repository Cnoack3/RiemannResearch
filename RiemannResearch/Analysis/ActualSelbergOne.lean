/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotSquareRootEnergy
import RiemannResearch.Analysis.ActualMovingExcessGrid
import RiemannResearch.Analysis.ActualSelbergNearExcessCriterion
import RiemannResearch.Analysis.ActualSelbergDensityAssembly
import RiemannResearch.Analysis.ActualConreyBaluyotDensity
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualSelbergDensityInterpolation
import RiemannResearch.Analysis.ActualZeroSublinearEnergy

/-!
# A one-log density estimate with exponent one

On the transition interval round the scaled threshold down by less
than one, using monotonicity of the actual excess. Outside it use the
total count and the proved Ingham–Littlewood profile. All three bounds
are uniform, including in the threshold. The proof does not take a
limit of density constants as an exponent increases to one.

Sources: Baluyot (2017), Theorem 1.2.1 for the density formulation,
and Chourasiya–Simonič, arXiv:2507.15184, Theorem 1 for the Ingham
profile. Both estimates used here are derived from the project proofs.
-/

noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ConreyBaluyot

theorem uniformSelbergDensity_one : UniformSelbergDensity 1 := by
  apply (uniformSelbergDensity_iff_dyadic_transition_logExcess 2 (by norm_num)
    zero_lt_one (by norm_num)).mpr
  obtain ⟨C, hC, h⟩ := squareRoot_excess (B := 6) (by norm_num)
  obtain ⟨H,hH⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (1 : ℝ)))
  have hH1 := (hH H le_rfl).2
  refine ⟨C * Real.exp 1, H, by positivity, hH1, ?_⟩
  intro T ht v _ hlo hhi
  obtain ⟨hg, ht1⟩ := hH T (by linarith only [ht, hH1])
  have ht0 := zero_lt_one.trans ht1
  have hl := Real.log_pos ht1
  let x := (v - 1 / 2) * Real.log T
  let k := ⌊x⌋₊
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; exact hlo.le)
  have hkx : (k : ℝ) ≤ x := Nat.floor_le (by unfold x; linarith only [hlo])
  have hb : (k : ℝ) ≤ 6 * Real.log (Real.log T) := by
    apply hkx.trans
    unfold x
    linarith only [hhi]
  have hv : movingSigma T k ≤ v := by
    unfold movingSigma
    linarith only [(div_le_iff₀ hl).mpr hkx]
  have hexp : Real.exp (-(k : ℝ)) ≤
      Real.exp 1 * Real.exp (-(1 * Real.log T) * (v - 1 / 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hf : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    unfold x at hf
    linarith only [hf]
  apply ((moving_excess_antitone _ _ hv).trans (hg k hk hb)).trans
  exact (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ C * T)).trans_eq (by ring)

/-- Single constant for both envelopes and all heights, with the true
multiplicity count on the left and the full curved Ingham profile. -/
theorem selberg_ingham_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      let q := 3 * (1 - σ) / (2 - σ)
      rightInclusiveCount T σ ≤ C * min
        (T ^ (3 / 2 - σ) * Real.log T) (T ^ q * (Real.log T) ^ (2 + q)) := by
  obtain ⟨A,hA,ha⟩ := uniformSelbergDensity_one.all_heights_ge_two zero_le_one (by norm_num)
  obtain ⟨B,hB,hb⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨max A B, hB.trans_le (le_max_right _ _), ?_⟩
  intro T ht σ hσ q
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  rw [mul_min_of_nonneg _ _ (show 0 ≤ max A B from hA.trans (le_max_left _ _))]
  apply le_min
  · have h := ha T ht σ hσ.1
    rw [show 1 - 1 * (σ - 1 / 2) = 3 / 2 - σ by ring, mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hb T ht σ hσ).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- In particular the classical quarter now has a closed proof. -/
theorem uniformSelbergDensity_quarter : UniformSelbergDensity (1 / 4) :=
  uniformSelbergDensity_mono (by norm_num) uniformSelbergDensity_one

/-- Both the constant and the starting height are independent of the
exponent, which can therefore depend on the height. -/
theorem selberg_ingham_uniform_slopes :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ a ∈ Icc (1 : ℝ) (4 / 3),
      SelbergDensityBound T (C * Real.exp (6 * (a - 1) * Real.log (Real.log T))) a := by
  obtain ⟨A,H,hA,hH,ha⟩ := uniformSelbergDensity_one
  obtain ⟨B,K,hB,_,hb⟩ := ingham_tangent_density_log_loss
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop K] with T hT hK
  intro a h
  have ht := hH.trans_le hT
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [selbergDensityBound_iff_exp T _ _ ht0]
  intro σ hσ
  let x := (σ - 1 / 2) * Real.log T
  let l := Real.log (Real.log T)
  rw [show max A B * Real.exp (6 * (a - 1) * Real.log (Real.log T)) * T * Real.log T *
      Real.exp (-(a * Real.log T) * (σ - 1 / 2)) =
      max A B * T * Real.log T * Real.exp (6 * (a - 1) * l - a * x) by
        unfold l x
        rw [sub_eq_add_neg (6 * _ * _), Real.exp_add]
        ring_nf]
  rcases le_total x (6 * l) with hx | hx
  · have he : -(1 * Real.log T) * (σ - 1 / 2) ≤ 6 * (a - 1) * l - a * x := by
      have hh := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hx)
      unfold x at hh ⊢
      linarith only [hh]
    apply ((selbergDensityBound_iff_exp _ _ _ ht0).mp (ha T hT) σ hσ).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le) hl.le)
      (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
  · have he : 2 * l - 4 / 3 * x ≤ 6 * (a - 1) * l - a * x := by
      linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hx)]
    apply (hb T hK σ hσ).trans
    calc
      _ = B * T * Real.log T * Real.exp (2 * l - 4 / 3 * x) := by
        unfold x l
        rw [Real.rpow_def_of_pos hl, show Real.log (Real.log T) * 3 =
          Real.log (Real.log T) + 2 * Real.log (Real.log T) by ring, Real.exp_add,
          Real.exp_log hl, sub_eq_add_neg (2 * _), Real.exp_add]
        ring_nf
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le) hl.le)
        (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)

/-- The price of increasing the slope via the Ingham tangent. -/
theorem selberg_ingham_log_profile {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 4 / 3) :
    UniformLogLossDensity a (6 * a - 5) := by
  have hr : 3 * (a - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h := (uniformLogLossDensity_of_uniformSelberg 1 uniformSelbergDensity_one).interpolate
    ingham_tangent_density_log_loss hr
  exact h.weaken (by linarith) (by linarith)

/-- This endpoint has a total log exponent of 13/7. -/
theorem selberg_ingham_eight_sevenths : UniformLogLossDensity (8 / 7) (13 / 7) := by
  have h := selberg_ingham_log_profile (a := 8 / 7) (by norm_num) (by norm_num)
  exact h.weaken le_rfl (by norm_num)

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_one
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniformSelbergDensity_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_quarter
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selberg_ingham_eight_sevenths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selberg_ingham_eight_sevenths
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selberg_ingham_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selberg_ingham_envelope

end RiemannResearch.Analysis.ActualZeroOrdinate
