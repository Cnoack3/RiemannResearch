/-
SPDX-License-Identifier: Apache-2.0
Adapted on 2026-12-21 from the local formula development by Kristian Muri
Knausgård, preserved by Yi Liu and ajp88. See XuWindowSources.md for the
pinned source, its notices and the scope of the port. Extracted source,
relocated imports and namespaces, and adapted proofs to the local Lean version.
-/
import RiemannResearch.Analysis.XuWindowFourier
import RiemannResearch.Analysis.XuContinuousFormula
import RiemannResearch.Analysis.XuWindowIdentity
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.Poisson.PaperFT
import RiemannResearch.RH.WeilExplicitFormula.Hypotheses
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # A quantitative local explicit formula at nontrivial zeta zeros -/

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder
noncomputable section

namespace RiemannResearch.Analysis.Xu

namespace LocalFormula

theorem integrable_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) : Integrable fun v : ℝ => ϱ ^ 2 / (ϱ ^ 2 + v ^ 2) := by
  refine (integrable_inv_one_add_sq.comp_div hϱ.ne').congr (ae_of_all _ fun v => ?_)
  simp only
  field_simp

theorem integral_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) : ∫ v : ℝ, ϱ ^ 2 / (ϱ ^ 2 + v ^ 2) = π * ϱ := by
  have h := Measure.integral_comp_div (fun v : ℝ => (1 + v ^ 2)⁻¹) ϱ
  rw [integral_univ_inv_one_add_sq, abs_of_pos hϱ, smul_eq_mul] at h
  rw [← mul_comm, ← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  field_simp

theorem integral_near {ϱ X : ℝ} (hϱ : 0 < ϱ) (hX : 0 ≤ X) :
    ∫ t in Set.Ioi 0, Set.indicator (Set.Iic X) (fun t : ℝ => ϱ / (ϱ + t)) t = ϱ * Real.log (1 + X / ϱ) := by
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le hX]
  have e : (fun t : ℝ => ϱ / (ϱ + t)) = fun t => ϱ * (ϱ + t)⁻¹ := by funext t; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left (fun x => x⁻¹),
    integral_inv]
  · congr 1
    rw [add_zero]
    congr 1
    field_simp
  · rw [Set.uIcc_of_le (by linarith)]
    intro h
    exact absurd h.1 (by linarith)

theorem integrableOn_near {ϱ X : ℝ} (hϱ : 0 < ϱ) :
    IntegrableOn (Set.indicator (Set.Iic X) (fun t : ℝ => ϱ / (ϱ + t))) (Set.Ioi 0) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic]
  refine (ContinuousOn.integrableOn_Icc (a := 0) (b := X) ?_).mono_set ?_
  · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht => ?_
    have := ht.1; positivity
  · rintro t ⟨h1, h2⟩; exact ⟨le_of_lt h2, h1⟩

theorem integral_Ioi_inv_sq {X : ℝ} (hX : 0 < X) : ∫ t in Set.Ioi X, t ^ (-2 : ℝ) = 1 / X := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hX]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

theorem integral_Ioi_rpow_three_halves {X : ℝ} (hX : 0 < X) :
    ∫ t in Set.Ioi X, t ^ (-(3 / 2) : ℝ) = 2 / Real.sqrt X := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hX]
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
  field_simp

theorem mu_near {C : ℝ} (hS : ∀ τ : ℝ, 1 ≤ |τ| →
    |Zeta23.mu τ - 1 / (2 * π) * Real.log (|τ| / (2 * π))| ≤ C / τ ^ 2)
    {γ v : ℝ} (hγ : 2 ≤ |γ|) (hv : |v| ≤ |γ| / 2) :
    |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤ 4 * max C 0 / γ ^ 2 + |v| / (π * |γ|) := by
  have hγ0 : 0 < |γ| := by linarith
  have h1 : |γ| / 2 ≤ |v + γ| := by
    have := abs_sub_abs_le_abs_sub γ (-v)
    rw [sub_neg_eq_add, abs_neg, add_comm γ v] at this
    linarith
  have hτ : 1 ≤ |v + γ| := by linarith
  have hS' := hS _ hτ
  have hγ2 : 0 < γ ^ 2 := by nlinarith [sq_abs γ]
  have hsq : γ ^ 2 / 4 ≤ (v + γ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, sq_abs, sq_abs] at this
    norm_num at this
    linarith
  have hC1 : C / (v + γ) ^ 2 ≤ 4 * max C 0 / γ ^ 2 := by
    have hpos : 0 < (v + γ) ^ 2 := by linarith
    calc C / (v + γ) ^ 2 ≤ max C 0 / (v + γ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
      _ ≤ max C 0 / (γ ^ 2 / 4) := div_le_div_of_nonneg_left (le_max_right _ _) (div_pos hγ2 (by norm_num)) hsq
      _ = 4 * max C 0 / γ ^ 2 := by field_simp
  set x := |v + γ| / |γ| with hx
  have hx0 : 1 / 2 ≤ x := by rw [hx, le_div_iff₀ hγ0]; linarith
  have hxv : |x - 1| ≤ |v| / |γ| := by
    rw [hx, div_sub_one hγ0.ne', abs_div, abs_of_pos hγ0]
    exact div_le_div_of_nonneg_right (by
      have := abs_abs_sub_abs_le_abs_sub (v + γ) γ
      simpa using this) hγ0.le
  have hlog : |Real.log x| ≤ 2 * (|v| / |γ|) := by
    have hxpos : 0 < x := by linarith
    have u1 := Real.log_le_sub_one_of_pos hxpos
    have u2 := Real.one_sub_inv_le_log_of_pos hxpos
    have u3 : 1 - x⁻¹ = (x - 1) / x := by field_simp
    rw [abs_le] at hxv ⊢
    constructor
    · rw [u3] at u2
      have : -(2 * (|v| / |γ|)) ≤ (x - 1) / x := by
        rw [le_div_iff₀ hxpos]
        have : 0 ≤ |v| / |γ| := by positivity
        nlinarith
      linarith
    · linarith
  have hlog' : Real.log (|v + γ| / (2 * π)) - Real.log (|γ| / (2 * π)) = Real.log x := by
    rw [hx, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  have htri : |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤
      |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|v + γ| / (2 * π))| + 1 / (2 * π) * |Real.log x| := by
    have : Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π)) =
        (Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|v + γ| / (2 * π))) + 1 / (2 * π) * Real.log x := by
      rw [← hlog']; ring
    rw [this]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  refine htri.trans ?_
  have : 1 / (2 * π) * |Real.log x| ≤ |v| / (π * |γ|) := by
    calc 1 / (2 * π) * |Real.log x| ≤ 1 / (2 * π) * (2 * (|v| / |γ|)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = |v| / (π * |γ|) := by field_simp
  linarith

theorem mu_far {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ τ : ℝ, |Zeta23.mu τ| ≤ C * (1 + Real.log (1 + |τ|)))
    {γ v : ℝ} (hγ : 2 ≤ |γ|) (hv : |γ| / 2 < |v|) :
    |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤ 3 * (C + 1) * (1 + Real.log |v|) := by
  have hv1 : 1 < |v| := by linarith
  have hlv : 0 ≤ Real.log |v| := Real.log_nonneg hv1.le
  have h4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
    have he : 2.7 < Real.exp 1 := by
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    have : 4 / Real.exp 1 - 1 ≤ 1 := by rw [div_sub_one (Real.exp_pos 1).ne', div_le_one (Real.exp_pos 1)]; linarith
    linarith
  have hlogπ : Real.log (4 * π) ≤ 3 := by
    have hπ : π < 3.15 := Real.pi_lt_d2
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * π / Real.exp 2 by positivity)
    rw [Real.log_div (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at this
    have he : 7.3 < Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    have : 4 * π / Real.exp 2 - 1 ≤ 1 := by
      rw [div_sub_one (Real.exp_pos 2).ne', div_le_one (Real.exp_pos 2)]; nlinarith
    linarith
  have hA : |Zeta23.mu (v + γ)| ≤ C * (3 + Real.log |v|) := by
    refine (hμ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hle : 1 + |v + γ| ≤ 4 * |v| := by
      have := abs_add_le v γ; linarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have hB : |Real.log (|γ| / (2 * π))| ≤ 3 + Real.log |v| := by
    have hg : 0 < |γ| := by linarith
    rw [Real.log_div hg.ne' (by positivity)]
    have hlg : 0 ≤ Real.log |γ| := Real.log_nonneg (by linarith)
    have hl2π : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hlγ : Real.log |γ| ≤ Real.log 2 + Real.log |v| := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log hg (by linarith)
    have : Real.log 2 + Real.log (2 * π) = Real.log (4 * π) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    rw [abs_le]; constructor <;> linarith
  have hpi : 1 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  calc |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))|
      ≤ |Zeta23.mu (v + γ)| + 1 / (2 * π) * |Real.log (|γ| / (2 * π))| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
    _ ≤ C * (3 + Real.log |v|) + 1 * (3 + Real.log |v|) := by
        gcongr
    _ ≤ 3 * (C + 1) * (1 + Real.log |v|) := by nlinarith

theorem inv_max_le_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) (v : ℝ) :
    1 / max 1 (|v| / ϱ) ^ 2 ≤ 2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2)) := by
  have hM : 0 < max 1 (|v| / ϱ) ^ 2 := by positivity
  rcases le_total |v| ϱ with h | h
  · rw [max_eq_left (by rw [div_le_one hϱ]; exact h), one_pow, div_one]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    nlinarith [sq_abs v, abs_nonneg v]
  · rw [max_eq_right (by rw [le_div_iff₀ hϱ, one_mul]; exact h), div_pow, one_div_div, sq_abs,
      ← mul_div_assoc, div_le_div_iff₀ (by nlinarith [sq_abs v]) (by positivity)]
    have : ϱ ^ 2 ≤ v ^ 2 := by nlinarith [sq_abs v]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ϱ)]

theorem inv_max_mul_abs_le {ϱ : ℝ} (hϱ : 0 < ϱ) (v : ℝ) :
    1 / max 1 (|v| / ϱ) ^ 2 * |v| ≤ 2 * (ϱ * (ϱ / (ϱ + |v|))) := by
  have hv := abs_nonneg v
  rw [show 2 * (ϱ * (ϱ / (ϱ + |v|))) = 2 * ϱ ^ 2 / (ϱ + |v|) by ring, le_div_iff₀ (by positivity)]
  rcases le_total |v| ϱ with h | h
  · rw [max_eq_left (by rw [div_le_one hϱ]; exact h), one_pow, div_one, one_mul]
    nlinarith
  · rw [max_eq_right (by rw [le_div_iff₀ hϱ, one_mul]; exact h), div_pow, one_div_div]
    have hv0 : 0 < |v| := lt_of_lt_of_le hϱ h
    have e : ϱ ^ 2 / |v| ^ 2 * |v| * (ϱ + |v|) = ϱ ^ 2 * (ϱ + |v|) / |v| := by field_simp
    rw [e, div_le_iff₀ hv0]
    nlinarith

theorem inv_max_le_rho_div_sq {ϱ : ℝ} (hϱ : 0 < ϱ) {v : ℝ} (hv : v ≠ 0) :
    1 / max 1 (|v| / ϱ) ^ 2 ≤ ϱ ^ 2 * |v| ^ (-2 : ℝ) := by
  have hv0 : 0 < |v| := abs_pos.mpr hv
  have h1 : |v| / ϱ ≤ max 1 (|v| / ϱ) := le_max_right _ _
  have h2 : (|v| / ϱ) ^ 2 ≤ max 1 (|v| / ϱ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.rpow_neg hv0.le, Real.rpow_two, div_le_iff₀ (by positivity)]
  rw [div_pow] at h2
  calc 1 = (ϱ ^ 2 * (|v| ^ 2)⁻¹) * ((|v| ^ 2) / ϱ ^ 2) := by field_simp
    _ ≤ (ϱ ^ 2 * (|v| ^ 2)⁻¹) * max 1 (|v| / ϱ) ^ 2 := by gcongr
variable {ν : ℕ}

theorem norm_paperFT_kwin_shift (W : Fin ν → Window) (j k : Fin ν) {ψ T : ℝ} (γ : ℝ) (hψ : 0 < ψ)
    (hT : 1 < T) (v : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) ((v + γ : ℝ) : ℂ)‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * (1 / max 1 (|v| / (2 * π / (ψ * Real.log T))) ^ 2) := by
  have h := norm_paperFT_kwin_real_le W j k γ hψ hT (v + γ)
  have hL := Real.log_pos hT
  have e : |ψ * (v + γ - γ) * Real.log T / (2 * π)| = |v| / (2 * π / (ψ * Real.log T)) := by
    rw [add_sub_cancel_right, abs_div, abs_mul, abs_mul, abs_of_pos hψ, abs_of_pos hL,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    field_simp
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  ring
set_option maxHeartbeats 1000000 in
theorem norm_R_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ν : ℕ} (W : Fin ν → Window) (j k : Fin ν) {ψ T γ : ℝ},
    0 < ψ → 1 < T → 2 ≤ |γ| →
    ‖∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r *
        ((Zeta23.mu r - 1 / (2 * π) * Real.log (|γ| / (2 * π)) : ℝ) : ℂ)‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * K *
        ((2 * π / (ψ * Real.log T)) / γ ^ 2 + (2 * π / (ψ * Real.log T)) ^ 2 *
          (1 + Real.log (1 + |γ|) + Real.log (1 + ψ * Real.log T / (2 * π))) / |γ|) := by
  obtain ⟨CS, hCS⟩ := Zeta23.gammaFacts.stirling
  obtain ⟨Cμ, hCμ0, hμ⟩ := abs_mu_le
  set K₀ := 3 * (Cμ + 1) with hK₀
  set CS' := max CS 0 with hCS'
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hCS'0 : 0 ≤ CS' := le_max_right _ _
  refine ⟨8 * π * CS' + 4 / π + 20 * K₀, by positivity, ?_⟩
  intro ν W j k ψ T γ hψ hT hγ
  have hL := Real.log_pos hT
  set ϱ := 2 * π / (ψ * Real.log T) with hϱdef
  have hϱ : 0 < ϱ := by positivity
  have hinvϱ : ψ * Real.log T / (2 * π) = 1 / ϱ := by rw [hϱdef]; field_simp
  rw [hinvϱ]
  set A := (π * (W j).bvNorm) * (π * (W k).bvNorm) with hA
  have hA0 : 0 ≤ A := by have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  set c₀ := 1 / (2 * π) * Real.log (|γ| / (2 * π))
  set X := |γ| / 2 with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hX0 : 0 < X := by linarith
  have hγ0 : 0 < |γ| := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
  set h₁ : ℝ → ℝ := fun t => ϱ / (ϱ + t)
  set h₂ : ℝ → ℝ := fun t => (1 + Real.log X) * t ^ (-2 : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ)
  set g : ℝ → ℝ := fun t => 1 / (π * |γ|) * (2 * ϱ * Set.indicator (Set.Iic X) h₁ t) +
    K₀ * ϱ ^ 2 * Set.indicator (Set.Ioi X) h₂ t with hg
  set G : ℝ → ℝ := fun v => A * (4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) + g |v|) with hG
  set F : ℝ → ℝ := fun v => ‖Zeta23.paperFT (kwin W ψ T j k γ) ((v + γ : ℝ) : ℂ)‖ * |Zeta23.mu (v + γ) - c₀|
  have hpt : ∀ v, F v ≤ G v := by
    intro v
    have hm := norm_paperFT_kwin_shift W j k γ hψ hT v
    rw [← hϱdef] at hm
    set q := 1 / max 1 (|v| / ϱ) ^ 2
    have hq0 : 0 ≤ q := by positivity
    have hf0 : ∀ t, 0 ≤ Set.indicator (Set.Ioi X) h₂ t := fun t =>
      Set.indicator_nonneg (fun t ht => by
        have : 0 < t := lt_trans hX0 ht
        positivity) _
    have hfirst : 0 ≤ 4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) := by positivity
    rcases le_or_gt |v| X with hv | hv
    ·
      have hB := mu_near hCS hγ hv
      have hind : Set.indicator (Set.Iic X) h₁ |v| = ϱ / (ϱ + |v|) := Set.indicator_of_mem (Set.mem_Iic.mpr hv) h₁
      have hind2 : Set.indicator (Set.Ioi X) h₂ |v| = 0 :=
        Set.indicator_of_notMem (fun h => absurd h (not_lt.mpr hv)) _
      have hq1 := inv_max_le_rho_sq hϱ v
      have hq2 := inv_max_mul_abs_le hϱ v
      calc F v ≤ A * q * (4 * CS' / γ ^ 2 + |v| / (π * |γ|)) :=
            mul_le_mul hm hB (abs_nonneg _) (by positivity)
        _ = A * (4 * CS' / γ ^ 2 * q + 1 / (π * |γ|) * (q * |v|)) := by ring
        _ ≤ A * (4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) +
              1 / (π * |γ|) * (2 * (ϱ * (ϱ / (ϱ + |v|))))) := by gcongr
        _ = G v := by
            simp only [hG, hg, hind, hind2, mul_zero, add_zero]
            ring
    ·
      have hB := mu_far hCμ0 hμ hγ hv
      have hv0 : 0 < |v| := lt_trans hX0 hv
      have hvne : v ≠ 0 := abs_pos.mp hv0
      have hind : Set.indicator (Set.Iic X) h₁ |v| = 0 :=
        Set.indicator_of_notMem (fun h => absurd (Set.mem_Iic.mp h) (not_le.mpr hv)) _
      have hind2 : Set.indicator (Set.Ioi X) h₂ |v| = h₂ |v| := Set.indicator_of_mem hv _
      have hq3 := inv_max_le_rho_div_sq hϱ hvne
      have hlog : 1 + Real.log |v| ≤ (1 + Real.log X) + 2 * Real.sqrt |v| / Real.sqrt X := by
        have hy : 0 < |v| / X := by positivity
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
        rw [Real.log_sqrt hy.le, Real.log_div hv0.ne' hX0.ne', Real.sqrt_div' _ hX0.le] at h1
        have : 0 ≤ Real.sqrt |v| / Real.sqrt X := by positivity
        rw [mul_div_assoc]
        linarith
      have hrp : |v| ^ (-2 : ℝ) * Real.sqrt |v| = |v| ^ (-(3 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
        norm_num
      calc F v ≤ A * q * (K₀ * (1 + Real.log |v|)) := mul_le_mul hm hB (abs_nonneg _) (by positivity)
        _ ≤ A * (ϱ ^ 2 * |v| ^ (-2 : ℝ)) * (K₀ * ((1 + Real.log X) + 2 * Real.sqrt |v| / Real.sqrt X)) := by
            have : 0 ≤ 1 + Real.log |v| := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ |v|); linarith
            gcongr
        _ = A * (K₀ * ϱ ^ 2 * h₂ |v|) := by
            simp only [h₂]
            rw [← hrp]
            field_simp
        _ ≤ G v := by
            simp only [hG, hg, hind, hind2, mul_zero, zero_add]
            nlinarith [mul_nonneg hA0 hfirst]
  have hh₁m : Measurable h₁ := measurable_const.div (measurable_const.add measurable_id)
  have hh₂m : Measurable h₂ :=
    (measurable_const.mul (measurable_id.pow_const _)).add (measurable_const.mul (measurable_id.pow_const _))
  have hint_near : Integrable fun v : ℝ => Set.indicator (Set.Iic X) h₁ |v| := by
    refine ((integrable_indicator_iff (s := Set.Icc (-X) X) (f := fun _ : ℝ => (1 : ℝ)) measurableSet_Icc).mpr
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc]))).mono'
      ((hh₁m.indicator measurableSet_Iic).comp measurable_abs).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    by_cases hv : |v| ≤ X
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hv),
        Set.indicator_of_mem (show v ∈ Set.Icc (-X) X from abs_le.mp hv)]
      simp only [h₁, Real.norm_eq_abs]
      have := abs_nonneg v
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    · rw [Set.indicator_of_notMem (fun h => hv (Set.mem_Iic.mp h)), norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hfar_bd : ∀ t : ℝ, X < t → h₂ t ≤ (1 + Real.log X + 2 / Real.sqrt X) * (2 : ℝ) ^ (3 / 2 : ℝ) *
      (1 + t) ^ (-(3 / 2) : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    have hA1 : t ^ (-2 : ℝ) ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hA2 : t ^ (-(3 / 2) : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ) := by
      have h := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < 1 + t) (by linarith : 1 + t ≤ 2 * t)
        (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
      have h2 : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc t ^ (-(3 / 2) : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * (((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ * t ^ (-(3 / 2) : ℝ)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h h2.le
    have hsX : 0 ≤ 2 / Real.sqrt X := by positivity
    simp only [h₂]
    calc (1 + Real.log X) * t ^ (-2 : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ)
        ≤ (1 + Real.log X) * t ^ (-(3 / 2) : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ) := by gcongr
      _ = (1 + Real.log X + 2 / Real.sqrt X) * t ^ (-(3 / 2) : ℝ) := by ring
      _ ≤ (1 + Real.log X + 2 / Real.sqrt X) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) := by gcongr
      _ = _ := by ring
  have hint_far : Integrable fun v : ℝ => Set.indicator (Set.Ioi X) h₂ |v| := by
    refine ((integrable_one_add_norm (μ := volume) (E := ℝ) (r := 3 / 2) (by norm_num)).const_mul
      ((1 + Real.log X + 2 / Real.sqrt X) * (2 : ℝ) ^ (3 / 2 : ℝ))).mono'
      ((hh₂m.indicator measurableSet_Ioi).comp measurable_abs).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    by_cases hv : X < |v|
    · rw [Set.indicator_of_mem (show |v| ∈ Set.Ioi X from hv)]
      have hv0 : 0 < |v| := lt_trans hX0 hv
      have h0 : 0 ≤ h₂ |v| := by simp only [h₂]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs]
      have := hfar_bd |v| hv
      linarith
    · rw [Set.indicator_of_notMem (show |v| ∉ Set.Ioi X from hv), norm_zero]
      positivity
  have hgint : Integrable fun v : ℝ => g |v| :=
    ((hint_near.const_mul (2 * ϱ)).const_mul (1 / (π * |γ|))).add (hint_far.const_mul (K₀ * ϱ ^ 2))
  have hGint : Integrable G :=
    (((integrable_rho_sq hϱ).const_mul 2).const_mul (4 * CS' / γ ^ 2)).add hgint |>.const_mul A
  have h1 : ‖∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)‖ ≤ ∫ v, F v := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_add_right_eq_self (fun r : ℝ =>
      ‖Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)‖) γ]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ∫ v, F v ≤ ∫ v, G v :=
    integral_mono_of_nonneg (ae_of_all _ fun v => by simp only [F]; positivity) hGint (ae_of_all _ hpt)
  have hnearI : ∫ t in Set.Ioi 0, Set.indicator (Set.Iic X) h₁ t = ϱ * Real.log (1 + X / ϱ) :=
    integral_near hϱ hX0.le
  have hfarI : ∫ t in Set.Ioi 0, Set.indicator (Set.Ioi X) h₂ t =
      (1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X) := by
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hX0.le]
    have i1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi X) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0
    have i2 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Set.Ioi X) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0
    simp only [h₂]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_Ioi_inv_sq hX0, integral_Ioi_rpow_three_halves hX0]
  have hnearOn : IntegrableOn (Set.indicator (Set.Iic X) h₁) (Set.Ioi 0) := integrableOn_near hϱ
  have hfarOn : IntegrableOn (Set.indicator (Set.Ioi X) h₂) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hX0.le]
    exact ((integrableOn_Ioi_rpow_of_lt (by norm_num) hX0).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hX0).const_mul _)
  have hgI : ∫ t in Set.Ioi 0, g t = 1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ))) +
      K₀ * ϱ ^ 2 * ((1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X)) := by
    simp only [hg]
    rw [integral_add ((hnearOn.const_mul _).const_mul _) (hfarOn.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hnearI, hfarI]
  have h3 : ∫ v, G v = A * (4 * CS' / γ ^ 2 * (2 * (π * ϱ)) +
      2 * (1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ))) +
        K₀ * ϱ ^ 2 * ((1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X)))) := by
    simp only [hG]
    rw [integral_const_mul, integral_add (((integrable_rho_sq hϱ).const_mul 2).const_mul _) hgint,
      integral_const_mul, integral_const_mul, integral_rho_sq hϱ, integral_comp_abs (f := g), hgI]
  have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hsX0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hfar_simp : (1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X) =
      2 * (5 + Real.log X) / |γ| := by
    rw [show 2 / Real.sqrt X * (2 / Real.sqrt X) = 4 / (Real.sqrt X * Real.sqrt X) by ring, hsX, hX]
    field_simp
    ring
  have hLg : 0 ≤ Real.log (1 + |γ|) := Real.log_nonneg (by linarith)
  have hiϱ : 0 ≤ 1 / ϱ := by positivity
  have hLϱ : 0 ≤ Real.log (1 + 1 / ϱ) := Real.log_nonneg (by linarith)
  have hlogX : Real.log X ≤ Real.log (1 + |γ|) := Real.log_le_log hX0 (by rw [hX]; linarith)
  have hlog1 : Real.log (1 + X / ϱ) ≤ Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    apply Real.log_le_log (by positivity)
    have : X / ϱ ≤ |γ| * (1 / ϱ) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by rw [hX]; linarith) hϱ.le
    rw [show (1 + |γ|) * (1 + 1 / ϱ) = 1 + 1 / ϱ + |γ| + |γ| * (1 / ϱ) by ring]
    linarith [abs_nonneg γ]
  rw [hfar_simp] at h3
  refine h1.trans (h2.trans (le_of_eq h3 |>.trans ?_))
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA0
  set P := ϱ / γ ^ 2
  set Q := ϱ ^ 2 / |γ|
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  set B := Q * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ))
  have hB0 : 0 ≤ B := by positivity
  have e1 : 4 * CS' / γ ^ 2 * (2 * (π * ϱ)) = 8 * π * CS' * P := by simp only [P]; ring
  have e2 : 2 * (1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ)))) =
      4 / π * (Q * Real.log (1 + X / ϱ)) := by
    simp only [Q]; field_simp; ring
  have e3 : 2 * (K₀ * ϱ ^ 2 * (2 * (5 + Real.log X) / |γ|)) = 4 * K₀ * (Q * (5 + Real.log X)) := by
    simp only [Q]; field_simp; ring
  have e4 : ϱ ^ 2 * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ)) / |γ| = B := by
    simp only [B, Q]; ring
  rw [mul_add 2, e1, e2, e3, e4]
  have hπ : 0 < 4 / π := by positivity
  have k1 : 8 * π * CS' * P ≤ 8 * π * CS' * (P + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k2 : 4 / π * (Q * Real.log (1 + X / ϱ)) ≤ 4 / π * (P + B) := by
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    have : Q * Real.log (1 + X / ϱ) ≤ B := by
      simp only [B]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ0
    linarith
  have k3 : 4 * K₀ * (Q * (5 + Real.log X)) ≤ 20 * K₀ * (P + B) := by
    have h5 : Q * (5 + Real.log X) ≤ 5 * B := by
      have hb : 5 * B = Q * (5 * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ))) := by simp only [B]; ring
      rw [hb]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ0
    have h6 : 4 * K₀ * (Q * (5 + Real.log X)) ≤ 4 * K₀ * (5 * B) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : 20 * K₀ * B ≤ 20 * K₀ * (P + B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  calc 8 * π * CS' * P + (4 / π * (Q * Real.log (1 + X / ϱ)) + 4 * K₀ * (Q * (5 + Real.log X)))
      ≤ 8 * π * CS' * (P + B) + (4 / π * (P + B) + 20 * K₀ * (P + B)) := by linarith
    _ = (8 * π * CS' + 4 / π + 20 * K₀) * (P + B) := by ring

theorem norm_pole_le (W : Fin ν → Window) (j k : Fin ν) {ψ T : ℝ} (γ : ℝ) (hψ : 0 < ψ) (hT : 1 < T)
    {s : ℂ} (hs : s.re = 0) (hsi : |s.im| = 1 / 2) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) s‖ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) *
      (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / (2 * π / (ψ * Real.log T))) ^ 2) := by
  have hL := Real.log_pos hT
  rw [paperFT_kwin W j k γ hψ hT, norm_mul, norm_star]
  set w : ℂ := (s - γ) * Real.log T / (2 * π)
  have hre : ∀ y : ℂ, y = ψ * w ∨ y = ψ * star w → |y.re| = |γ| / (2 * π / (ψ * Real.log T)) ∧
      π * |y.im| = ψ * Real.log T / 4 := by
    intro y hy
    have hw_re : w.re = -γ * Real.log T / (2 * π) := by
      simp only [w, Complex.div_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, hs]
      simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
      field_simp
    have hw_im : w.im = s.im * Real.log T / (2 * π) := by
      simp only [w, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, hs]
      simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
      field_simp
    rcases hy with rfl | rfl
    · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hw_re, hw_im, abs_mul, abs_div, abs_neg,
        abs_of_pos hψ, abs_of_pos hL, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hsi]
      refine ⟨by field_simp, by field_simp; norm_num⟩
    · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.star_def, Complex.conj_re,
        Complex.conj_im, hw_re, hw_im, abs_mul, abs_div, abs_neg, abs_of_pos hψ, abs_of_pos hL,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hsi]
      refine ⟨by field_simp, by field_simp; norm_num⟩
  have hb : ∀ (V : Window) (y : ℂ), (y = ψ * w ∨ y = ψ * star w) →
      ‖V.check y‖ ≤ π * V.bvNorm * Real.exp (ψ * Real.log T / 4) /
        max 1 (|γ| / (2 * π / (ψ * Real.log T))) := by
    intro V y hy
    obtain ⟨h1, h2⟩ := hre y hy
    have := V.check_bound y
    rw [h1, h2] at this
    rw [le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact this
  have hj := hb (W j) _ (Or.inl rfl)
  have hk := hb (W k) _ (Or.inr rfl)
  have hM : 0 < max 1 (|γ| / (2 * π / (ψ * Real.log T))) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h0 : 0 ≤ π * (W j).bvNorm * Real.exp (ψ * Real.log T / 4) /
      max 1 (|γ| / (2 * π / (ψ * Real.log T))) := by have := (W j).bvNorm_nonneg; positivity
  calc ‖(W j).check (ψ * w)‖ * ‖(W k).check (ψ * star w)‖
      ≤ (π * (W j).bvNorm * Real.exp (ψ * Real.log T / 4) / max 1 (|γ| / (2 * π / (ψ * Real.log T)))) *
        (π * (W k).bvNorm * Real.exp (ψ * Real.log T / 4) / max 1 (|γ| / (2 * π / (ψ * Real.log T)))) :=
        mul_le_mul hj hk (norm_nonneg _) h0
    _ = _ := by
        rw [show Real.exp (ψ * Real.log T / 2) = Real.exp (ψ * Real.log T / 4) * Real.exp (ψ * Real.log T / 4) by
          rw [← Real.exp_add]; ring_nf]
        field_simp

def errProf (K ψ T γ : ℝ) : ℝ :=
  2 * (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / (2 * π / (ψ * Real.log T))) ^ 2) +
    K * ((2 * π / (ψ * Real.log T)) / γ ^ 2 + (2 * π / (ψ * Real.log T)) ^ 2 *
      (1 + Real.log (1 + |γ|) + Real.log (1 + ψ * Real.log T / (2 * π))) / |γ|)

theorem Mfull_err (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ν : ℕ} (W : Fin ν → Window) (j k : Fin ν)
    {ψ T : ℝ}, 0 < ψ → 1 < T → ∀ ρ : Zeta23.zetaZeroConfig.carrier, 2 ≤ |(ρ : ℂ).im| →
      ‖Mfull W ψ T ρ j k - (((lambdaGamma T (ρ : ℂ).im : ℝ) : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ -
          star (Jwin W ψ T k j ρ))‖ ≤
        (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (ρ : ℂ).im := by
  obtain ⟨K, hK, hR⟩ := norm_R_le
  refine ⟨K, hK, fun W j k ψ T hψ hT ρ hγ => ?_⟩
  have hρ : (ρ : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH ρ.2
  rw [Mfull_sub_eq W j k hRH hψ hT hρ]
  have hp1 := norm_pole_le W j k (ρ : ℂ).im hψ hT (s := I / 2) (by simp) (by simp)
  have hp2 := norm_pole_le W j k (ρ : ℂ).im hψ hT (s := -I / 2) (by simp) (by norm_num [abs_of_neg])
  have hr := hR W j k hψ hT hγ
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hr).trans (le_of_eq_of_le rfl ?_))
  unfold errProf
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  nlinarith [hp1, hp2]
end LocalFormula
end RiemannResearch.Analysis.Xu
end
