/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSimonicDyadicProfile
import RiemannResearch.Analysis.ActualSelbergDyadicAssembly
import RiemannResearch.Analysis.ActualSelbergIngham
import RiemannResearch.Analysis.ActualInghamDensityBound

/-! # The quarter-slope density estimate from a near-line dyadic input

Simonič, *Explicit zero density estimate for the Riemann zeta-function near
the critical line*, equation (5), https://arxiv.org/pdf/1910.08274#page=2.
Only the published numerical estimate on the near-line strip is a premise.
The endpoint on the line uses the total count with analytic multiplicity.
The remainder of the strip uses the repository's unconditional Ingham bound.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

theorem uniformSelbergDensity_quarter_of_simonic (h : SimonicDyadicSource) :
    UniformSelbergDensity (1/4) := by
  let η : ℝ := 69/1000
  have hb : 1/2 + η = simonicAbscissa := by norm_num [η,simonicAbscissa]
  obtain ⟨F,H,hF,hH,hfar⟩ := exists_selberg_far_windows_of_ingham
    (η := η) (by norm_num : (1/4:ℝ) ≤ 4/3) (by norm_num [η]) inghamDensityBound
  obtain ⟨A,hA,hcount⟩ := exists_count_le_height_log
  let D := max A (max F simonicDyadicCoefficient)
  let H₀ := max (max H 9) simonicHeight
  have hDH : F ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDS : simonicDyadicCoefficient ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hDA : A ≤ D := le_max_left _ _
  have hHF : H ≤ H₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hH9 : (9:ℝ) ≤ H₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hHS : simonicHeight ≤ H₀ := le_max_right _ _
  apply uniformSelbergDensity_of_dyadic_windows (by norm_num) (by norm_num)
  refine ⟨D,H₀,hA.le.trans hDA,hH.trans_le hHF,?_⟩
  intro T hT σ hσ
  let S := T/2
  have hS : H₀ ≤ S := by dsimp [S]; linarith
  have hS1 : 1 < S := (hH.trans_le hHF).trans_le hS
  have hS0 := zero_lt_one.trans hS1
  have hST : S ≤ T := by dsimp [S] at hS0 ⊢; linarith
  have ht : 0 < T := hS0.trans_le hST
  have h2S : 2*S = T := by dsimp [S]; ring
  let p := 1 - (1/4:ℝ)*(σ-1/2)
  have hp : 0 ≤ p := by dsimp [p]; linarith [hσ.2]
  have hL := Real.log_nonneg (hS1.le.trans hST)
  have hinc {C : ℝ} (hCD : C ≤ D) :
      C*T^p*Real.log T ≤ D*T^p*Real.log T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg ht.le _)) hL
  by_cases he : σ = 1/2
  · subst σ
    rw [rightInclusiveWindow_eq_sub hST]
    simp only [sub_self,mul_zero,sub_zero,Real.rpow_one]
    exact (sub_le_self _ (rightInclusiveCount_nonneg _ _)).trans
      ((rightInclusiveCount_le_count _ _).trans
        ((hcount T ((hH9.trans hS).trans hST)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDA ht.le) hL)))
  · by_cases hn : σ ≤ simonicAbscissa
    · have hσ' : 1/2 < σ := lt_of_le_of_ne hσ.1 (Ne.symm he)
      have hSrc := simonic_inclusiveWindow_oneLog h (hHS.trans hS) ⟨hσ',hn⟩
      rw [h2S] at hSrc
      have heq : simonicExponent σ = p := by dsimp [simonicExponent,p]; ring
      rw [heq] at hSrc
      have hC0 : 0 ≤ simonicDyadicCoefficient := by
        have hlog := Real.log_nonneg (show 1 ≤ simonicHeight by norm_num [simonicHeight])
        apply add_nonneg (by norm_num : 0 ≤ (5357 : ℝ) / 1000)
        exact div_nonneg (mul_nonneg (by norm_num) hlog)
          (Real.rpow_nonneg (by norm_num [simonicHeight]) _)
      exact hSrc.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hS0.le hST hp) hC0) (Real.log_le_log hS0 hST)
        (Real.log_nonneg hS1.le) (mul_nonneg hC0 (Real.rpow_nonneg ht.le p))).trans (hinc hDS))
    · have hfar' := hfar T ((hHF.trans hS).trans hST) σ
        ⟨by rw [hb]; exact le_of_lt (lt_of_not_ge hn), hσ.2⟩
      exact hfar'.trans (hinc hDH)

end RiemannResearch.Analysis.ActualZeroOrdinate
