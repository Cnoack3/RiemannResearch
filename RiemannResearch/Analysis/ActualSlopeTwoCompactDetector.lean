/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualLewkoDensity
import RiemannResearch.Analysis.ActualSelbergSlopeTwo
import RiemannResearch.Analysis.ActualSelbergDyadicAssembly

/-!
# Extending slope two from a fixed overlap above three quarters

Lewko's registered, independently verified source is described in
`ActualLewkoDensity`. Its strong branch begins strictly above three quarters.
Huxley's estimate and the Bellotti zero-free cap are the source propositions
in `ActualHuxleyKorobovVinogradov`. The actual short-strip input can be given
either at the strong BGSTB scale or at the weaker one-log scale.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- On a compact overlap, half of the uniform exponent saving covers the
source epsilon and half gives a vanishing power of the height. -/
private theorem lewko_overlap_exponent {b σ : ℝ}
    (hb : 3 / 4 < b) (hl : b ≤ σ) (hr : σ ≤ 7 / 8) :
    lewkoDensityCoefficient σ * (1 - σ) + (b - 3 / 4) / 8 ≤
      2 * (1 - σ) - (b - 3 / 4) / 8 := by
  have hs : 3 / 4 < σ := hb.trans_le hl
  have hs1 : σ ≤ 1 := by linarith only [hr]
  have hd : 0 ≤ b - 3 / 4 := sub_nonneg.mpr hb.le
  have hcoef : 3 / (2 * σ) ≤ 2 - 2 * (b - 3 / 4) := by
    apply (div_le_iff₀ (by linarith only [hs] : 0 < 2 * σ)).mpr
    nlinarith only [hl, mul_nonneg hd (sub_nonneg.mpr hs1)]
  have hcoef' : lewkoDensityCoefficient σ = 3 / (2 * σ) := by
    simp [lewkoDensityCoefficient, show ¬ σ ≤ 9 / 13 by linarith only [hs],
      show ¬ σ ≤ 5 / 7 by linarith only [hs], not_le.mpr hs]
  rw [hcoef']
  nlinarith only [mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hs1),
    mul_le_mul_of_nonneg_left (show (1 / 8 : ℝ) ≤ 1 - σ by linarith only [hr]) hd]

/-- Uniform little-o of the exact slope-two power throughout any closed far
strip with lower edge strictly above three quarters. -/
theorem eventually_slopeTwo_far_lewko {b : ℝ} (hb : 3 / 4 < b)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hv : BellottiKorobovVinogradovCount) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ ε * T ^ (2 * (1 - σ)) := by
  let η := (b - 3 / 4) / 8
  have hη : 0 < η := div_pos (sub_pos.mpr hb) (by norm_num)
  obtain ⟨C, hC, hc⟩ := uniform_lewko_density_away_from_boundary hL
    (δ := b - 3 / 4) (sub_pos.mpr hb) hη
  obtain ⟨D, _, hd⟩ := weighted_huxley_count_superlog hH hv (σ₀ := (7 / 8 : ℝ))
    (by norm_num) 1 zero_le_one
  have hc0 : Tendsto (fun T : ℝ => C * T ^ (-η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hη).const_mul C
  have hd0 : Tendsto (fun T : ℝ => D * (Real.log T) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop zero_lt_one).comp Real.tendsto_log_atTop).const_mul D
  filter_upwards [hd, hc0.eventually (gt_mem_nhds hε), hd0.eventually (gt_mem_nhds hε),
    eventually_ge_atTop (2 : ℝ)] with T hfar hCε hDε hT₂
  have hT : 0 < T := by linarith only [hT₂]
  intro σ hσ
  by_cases hs : σ ≤ 7 / 8
  · have hhalf : 1 / 2 ≤ σ := by linarith only [hb, hσ.1]
    have hraw := hc σ ⟨hhalf, hσ.2⟩ (Or.inr (by linarith only [hσ.1])) T hT₂
    have hgap := lewko_overlap_exponent hb hσ.1 hs
    calc
      _ ≤ C * T ^ (lewkoDensityCoefficient σ * (1 - σ) + η) := hraw
      _ ≤ C * T ^ (2 * (1 - σ) - η) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT₂]) hgap) hC.le
      _ = (C * T ^ (-η)) * T ^ (2 * (1 - σ)) := by
        rw [show 2 * (1 - σ) - η = -η + 2 * (1 - σ) by ring, Real.rpow_add hT]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCε.le (Real.rpow_nonneg hT.le _)
  · apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hT (2 * (σ - 1 / 2))))
    calc
      _ ≤ _ := hfar σ ⟨(lt_of_not_ge hs).le, hσ.2⟩
      _ = (D * (Real.log T) ^ (-(1 : ℝ))) * T := by ring
      _ ≤ ε * T := mul_le_mul_of_nonneg_right hDε.le hT.le
      _ = ε * T ^ (2 * (1 - σ)) * T ^ (2 * (σ - 1 / 2)) := by
        rw [mul_assoc, ← Real.rpow_add hT, show 2 * (1 - σ) + 2 * (σ - 1 / 2) = 1 by ring,
          Real.rpow_one]

/-- BGSTB input is needed only through one fixed overlap b>3/4. -/
theorem bgstbStripDensity_one_of_lewko {b : ℝ} (hb : 3 / 4 < b)
    (hs : BGSTBStripDensity b) (hL : LewkoDensityHypothesis)
    (hH : HuxleyDensityHypothesis) (hv : BellottiKorobovVinogradovCount) :
    BGSTBStripDensity 1 := by
  intro ε hε
  filter_upwards [hs ε hε, eventually_slopeTwo_far_lewko hb hL hH hv ε hε] with T hnear hfar
  intro σ hσ
  by_cases hl : σ ≤ b
  · exact hnear σ ⟨hσ.1, hl⟩
  · exact hfar σ ⟨(lt_of_not_ge hl).le, hσ.2⟩

/-- Assemble the compact count with the far-strip bound at coefficient one. -/
theorem uniformSelbergDensity_two_of_compact_oneLog_far {b : ℝ}
    (hlow : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) b,
      rightInclusiveCount T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T)
    (hfar : ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ))) : UniformSelbergDensity 2 := by
  obtain ⟨D, hD, hd⟩ := hlow
  have ht : ∀ᶠ T : ℝ in atTop, SelbergDensityBound T (max D 1) 2 := by
    filter_upwards [hd, hfar,
      Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℝ)]
      with T hleft hright hlog hT
    intro σ hσ
    rw [show 1 - 2 * (σ - 1 / 2) = 2 * (1 - σ) by ring]
    have hp := Real.rpow_nonneg (show 0 ≤ T by linarith) (2 * (1 - σ))
    by_cases hl : σ ≤ b
    · exact (hleft σ ⟨hσ.1, hl⟩).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D 1) hp) (zero_le_one.trans hlog))
    · have hx := hright σ ⟨(lt_of_not_ge hl).le, hσ.2⟩
      exact hx.trans (calc
        _ = (1 * T ^ (2 * (1 - σ))) * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right D 1) hp)
          hlog zero_le_one (mul_nonneg (hD.trans (le_max_left _ _)) hp))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ht
  exact ⟨max D 1, max 2 T₀, hD.trans (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _),
    fun T hT => hT₀ T ((le_max_right _ _).trans hT)⟩

/-- For the one-log conclusion the entire compact input may itself retain a
logarithm. This includes the moving endpoint at the one-log scale. -/
theorem uniformSelbergDensity_two_of_compact_oneLog_lewko {b : ℝ} (hb : 3 / 4 < b)
    (hlow : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) b,
      rightInclusiveCount T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hv : BellottiKorobovVinogradovCount) : UniformSelbergDensity 2 :=
  uniformSelbergDensity_two_of_compact_oneLog_far hlow (by
    simpa only [one_mul] using eventually_slopeTwo_far_lewko hb hL hH hv 1 zero_lt_one)

#print axioms eventually_slopeTwo_far_lewko
#print axioms bgstbStripDensity_one_of_lewko
#print axioms uniformSelbergDensity_two_of_compact_oneLog_lewko
/-- Geometric summation of slope-two dyadic windows on any compact strip
with right endpoint below one. -/
theorem compact_oneLog_of_compact_dyadic {b : ℝ}
    (hb1 : b < 1)
    (hwindow : ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧
      ∀ T : ℝ, 2 * H ≤ T → ∀ σ ∈ Icc (1 / 2 : ℝ) b,
        rightInclusiveWindow (T / 2) T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) b,
      rightInclusiveCount T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T := by
  obtain ⟨D, H, hD, hH₁, hw⟩ := hwindow
  let r : ℝ := (2 : ℝ) ^ (-(2 * (1 - b)))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by
    dsimp [r]
    calc
      _ < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hb1])
      _ = 1 := Real.rpow_zero _
  let A : ℝ := (Ncount 0 (2 * H) : ℝ) / Real.log H
  have hA : 0 ≤ A := div_nonneg (Nat.cast_nonneg _) (Real.log_pos hH₁).le
  let K : ℝ := (A + D) / (1 - r)
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hK : 0 ≤ K := div_nonneg (add_nonneg hA hD) hden.le
  have heq : K * (1 - r) = A + D := div_mul_cancel₀ _ hden.ne'
  have hAK : A ≤ K := by nlinarith only [heq, mul_nonneg hK hr0, hD]
  have hc : K * r + D ≤ K := by nlinarith only [heq, hA]
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop H] with T hT
  intro σ hσ
  have hp : 0 ≤ 2 * (1 - σ) := by linarith only [hσ.2, hb1]
  have hscale : (2 : ℝ) ^ (-(2 * (1 - σ))) ≤ r := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hσ.2]
  apply bound_of_dyadic_power_log (fun t => rightInclusiveCount t σ)
    hH₁ hK hp (rightInclusiveCount_monotone_height σ) ?_ hscale hc ?_ T hT
  · calc
      rightInclusiveCount (2 * H) σ ≤ (Ncount 0 (2 * H) : ℝ) := rightInclusiveCount_le_count _ _
      _ = A * Real.log H := (div_mul_cancel₀ _ (Real.log_pos hH₁).ne').symm
      _ ≤ K * Real.log H := mul_le_mul_of_nonneg_right hAK (Real.log_pos hH₁).le
  · intro S hS
    rw [← rightInclusiveWindow_eq_sub (show S / 2 ≤ S by linarith only [hS, hH₁])]
    exact hw S hS σ hσ

/-- Geometric summation through b < 1 and assembly with a uniform far strip. -/
theorem uniformSelbergDensity_two_of_compact_dyadic_far {b : ℝ}
    (hb1 : b < 1)
    (hwindow : ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧
      ∀ T : ℝ, 2 * H ≤ T → ∀ σ ∈ Icc (1 / 2 : ℝ) b,
        rightInclusiveWindow (T / 2) T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T)
    (hfar : ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ))) : UniformSelbergDensity 2 :=
  uniformSelbergDensity_two_of_compact_oneLog_far
    (compact_oneLog_of_compact_dyadic hb1 hwindow) hfar

/-- A compact dyadic one-log count need only reach one b between three
quarters and one. Its geometric ratio stays uniformly below one. -/
theorem uniformSelbergDensity_two_of_compact_dyadic_lewko {b : ℝ}
    (hb : 3 / 4 < b) (hb1 : b < 1)
    (hwindow : ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧
      ∀ T : ℝ, 2 * H ≤ T → ∀ σ ∈ Icc (1 / 2 : ℝ) b,
        rightInclusiveWindow (T / 2) T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hv : BellottiKorobovVinogradovCount) : UniformSelbergDensity 2 :=
  uniformSelbergDensity_two_of_compact_dyadic_far hb1 hwindow (by
    simpa only [one_mul] using eventually_slopeTwo_far_lewko hb hL hH hv 1 zero_lt_one)

#print axioms uniformSelbergDensity_two_of_compact_dyadic_lewko

end RiemannResearch.Analysis.ActualZeroOrdinate
