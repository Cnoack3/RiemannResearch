import RiemannResearch.Analysis.RunContrastStrip
import RiemannResearch.Analysis.RunDensityContrast
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A smaller exponent for each fixed contrast cutoff

Use the strict margin above the strip edge under failure of the strip.
This permits the endpoint exponent for the weight, by the same quadratic
band argument as for pairPass. The resulting prime-only condition allows
either observation pattern at each slope and arbitrary cofinal cutoffs.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- In the nontrivial range B ≥ 203 the reference slope can be B itself. -/
def contrastWidth (B : ℕ) : ℝ := (1012174 / 10000) / (B : ℝ)

def contrastPower (B : ℕ) : ℝ :=
  3 * (1/2 - contrastWidth B) / (3/2 - contrastWidth B) / 2

theorem contrastWidth_mem {B : ℕ} (hB : 203 ≤ B) :
    0 < contrastWidth B ∧ contrastWidth B < 1/2 := by
  have hp : 0 < B := by omega
  unfold contrastWidth
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < B)]
  linarith only [show (203:ℝ) ≤ B by exact_mod_cast hB]

theorem contrastPower_mem {B : ℕ} (hB : 203 ≤ B) :
    0 < contrastPower B ∧ contrastPower B < 1/2 := by
  obtain ⟨hl,hu⟩ := contrastWidth_mem hB
  have hden : 0 < 3/2 - contrastWidth B := by linarith
  have hp := sub_pos.mpr hu
  unfold contrastPower
  constructor
  · positivity
  · have hq : 3 * (1/2 - contrastWidth B) / (3/2 - contrastWidth B) < 1 := by
      rw [div_lt_iff₀ hden]
      linarith
    linarith

/-- For B ≥ 203 a larger weight j^(-p_B) suffices. The proof uses the
exceptional band estimate above the displaced edge, with no logarithmic
loss in this weight. -/
theorem contrastPower_iff_strip {B : ℕ} (hB : 203 ≤ B) :
    (∀ C : ℝ, ∃ J, C < slopeMass
      (fun j => densityContrastPass B j ∨ singleContrastPass B j) (contrastPower B) J) ↔
    maximalDisplacement ≤ contrastWidth B := by
  obtain ⟨hp,hp'⟩ := contrastPower_mem hB
  have h4 : max B 4 = B := max_eq_left (by omega)
  constructor
  · intro h
    by_contra! hd
    have hf := contrastPass_eventually_exception (B := B) (by rw [h4]; exact hd)
    obtain ⟨hl,hu⟩ := contrastWidth_mem hB
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd hu)
    obtain ⟨hd',hu'⟩ := lt_min_iff.mp hb'
    have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) <
        3 * (1/2 - contrastWidth B) / (3/2 - contrastWidth B) := by
      rw [div_lt_div_iff₀ (by linarith : 0 < 2 - (1/2 + b))
        (by linarith : 0 < 3/2 - contrastWidth B)]
      linarith only [hb]
    obtain ⟨s,hs,hs'⟩ := exists_between hq
    have hsum : s < contrastPower B + contrastPower B := by
      unfold contrastPower
      linarith only [hs']
    have hbnd := slopeMass_bound_of_band (Q := leaderException) hp hsum hf
    have hupp : ∃ C : ℝ, ∀ J, slopeMass
        (fun j => densityContrastPass B j ∨ singleContrastPass B j) (contrastPower B) J ≤ C := by
      apply hbnd
      filter_upwards [(leaderExceptionBand_power_zero (hl.trans hb).le hd' hu' hs).eventually_le_const
        zero_lt_one, eventually_gt_atTop (0 : ℕ)] with M hm hM
      exact (div_le_one (by positivity : (0:ℝ) < (2*(M:ℝ))^s)).mp hm
    obtain ⟨C,hC⟩ := hupp
    obtain ⟨J,hJ⟩ := h C
    exact hJ.not_ge (hC J)
  · intro hd
    apply slopeMass_unbounded_of_eventually hp hp'.le
    filter_upwards [eventually_gt_atTop (max B 4)] with j hj
    exact Or.inl (contrastPass_of_strip hj (by rw [h4]; exact hd)).1

/-- A sufficient and necessary arithmetic condition. No uniform lower
density in B, j or the cutoff on the lower position occurs here. -/
theorem cofinal_contrastPower_iff_RH :
    (∀ N : ℕ, ∃ B : ℕ, N ≤ B ∧ 203 ≤ B ∧ ∀ C : ℝ, ∃ J, C < slopeMass
      (fun j => densityContrastPass B j ∨ singleContrastPass B j) (contrastPower B) J) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply densityContrastMass_iff_RH.mp
    intro N
    obtain ⟨B,hN,hB,hm⟩ := h N
    apply (densityContrastMass_iff_strip N).mpr
    have hp : 0 < max N 4 := by omega
    refine ((contrastPower_iff_strip hB).mp hm).trans ?_
    unfold contrastWidth
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Nat.cast_le.mpr (by omega : max N 4 ≤ B))
  · intro hr N
    let B := max N 203
    have hB : 203 ≤ B := le_max_right _ _
    refine ⟨B,le_max_left _ _,hB,(contrastPower_iff_strip hB).mpr ?_⟩
    exact (maximalDisplacement_eq_zero_iff_RH.mpr hr).trans_le (contrastWidth_mem hB).1.le

#print axioms contrastPower_iff_strip
#print axioms cofinal_contrastPower_iff_RH
end RiemannResearch.Analysis.PrimeRuns
