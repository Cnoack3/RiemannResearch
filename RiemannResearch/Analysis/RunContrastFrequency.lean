import RiemannResearch.Analysis.RunContrastStrip
import RiemannResearch.Analysis.RunDensityContrast
import RiemannResearch.Analysis.RunObservationDensity
import RiemannResearch.Analysis.RunUniformDensity
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunPairProfile
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Unconditional frequencies for synchronous prime contrasts

The upper bound keeps the factor (j-i)/j even for neighboring slopes.
The coefficient may be any fixed positive number once the reference
slope is high enough outside a set of finite inverse-square-root mass.
The exact coefficient 101.2174/i is a different, shrinking target.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

theorem slopeRate_eq_pairRate {j : ℕ} (hj : 4 ≤ j) : slopeRate j = pairRate j := by
  have hp := pairRate_nonneg hj
  exact le_antisymm (slopeRate_le hp ((pairRate_le_iff hj hp).mp le_rfl))
    ((pairRate_le_iff hj (slopeRate_nonneg j)).mpr fun _ hz => rate_le_slopeRate hz)

/-- The increment of the excess is the exact nonnegative remainder. -/
theorem contrast_excess_identity {i j : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) :
    (slopeRate j - slopeRate i) * j + (riseExcess j - riseExcess i) =
      (maximalDisplacement - slopeRate i) * ((j : ℝ) - i) := by
  rw [slopeRate_eq_pairRate hi, slopeRate_eq_pairRate (hi.trans hij),
    ← pairRate_excess hi, ← pairRate_excess (hi.trans hij)]
  ring

def synchronousContrast (i j k l r : ℕ) : ℝ :=
  jumpLog (runIndex (testValuation j k) r) - jumpLog (runIndex (testValuation i l) r)

/-- Only the lower slope needs to be visible for an upper frequency bound.
There is no assumption on the rotation at the upper slope. -/
theorem synchronousContrast_upper {i j : ℕ} (hi : 4 ≤ i) (hij : i < j)
    (hn : ¬ leaderException i) (k l : ℕ) {u : ℝ} (hu : slopeRate j - slopeRate i < u) :
    UniformNegligible (fun r => u ≤ synchronousContrast i j k l r) := by
  have hm : ¬ gapMiss i := fun h => hn (gapMiss.to_leaderException hi h)
  obtain ⟨b,hb,hb'⟩ := exists_between (show slopeRate j < slopeRate i + u by linarith)
  obtain ⟨hv,hs⟩ := testValuation_spec (hi.trans hij.le) k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (jumpLog_upper hv hs hb)
  apply uniform_of_no_fixed_gap
  intro d hd
  filter_upwards [eventually_ge_atTop N, (gapLog_tendsto hi hm l hd).eventually_const_lt
    (show b - u < slopeRate i by linarith)] with r hr hl
  rintro ⟨h₁,h₂⟩
  unfold synchronousContrast at h₁ h₂
  apply hl.not_ge
  exact max_le (by linarith only [h₁,hN r hr]) (by linarith only [h₂,hN (r+d) (by omega)])

/-- A statement just about finite prime readings. The interval length
needed for a specified error can depend on i, j and the progressions. -/
def contrastFrequencyBound (i : ℕ) (c : ℝ) : Prop :=
  ∀ j : ℕ, i < j → ∀ k l : ℕ, UniformNegligible (fun r =>
    c * ((j : ℝ) - i) / j ≤ synchronousContrast i j k l r)

theorem contrastFrequencyBound_of_gap {i : ℕ} (hi : 4 ≤ i) (hn : ¬ leaderException i)
    {c : ℝ} (hc : maximalDisplacement - slopeRate i < c) : contrastFrequencyBound i c := by
  intro j hij k l
  apply synchronousContrast_upper hi hij hn k l
  have hj : 0 < j := by omega
  have hd : 0 < (j : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hij)
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < j)]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hc hd)
  rw [← contrast_excess_identity hi hij.le]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (riseExcess_mono hi hij.le))

/-- Every fixed positive coefficient works outside a set of lower
slopes of finite inverse-square-root mass. -/
theorem contrastFrequencyBound_failure_mass {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ J, slopeMass (fun i => ¬ contrastFrequencyBound i c) (1/2) J ≤ C := by
  apply slopeMass_bound_of_eventually_leaderException
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    slopeRate_tendsto.eventually_const_lt (sub_lt_self maximalDisplacement hc)] with i hi h
  intro hf
  by_contra hn
  exact hf (contrastFrequencyBound_of_gap hi hn (by linarith))

theorem cofinal_contrastFrequencyBound {c : ℝ} (hc : 0 < c) (B : ℕ) :
    ∃ i : ℕ, B ≤ i ∧ 4 ≤ i ∧ contrastFrequencyBound i c := by
  obtain ⟨C,hC⟩ := contrastFrequencyBound_failure_mass hc
  by_contra hn
  have h : ∀ᶠ i : ℕ in atTop, ¬ contrastFrequencyBound i c := by
    filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (4 : ℕ)] with i hB hi
    exact fun hp => hn ⟨i,hB,hi,hp⟩
  obtain ⟨J,hJ⟩ := slopeMass_unbounded_of_eventually (by norm_num) le_rfl h C
  exact hJ.not_ge (hC J)

/-- Negligibility on all translates gives bounded gaps for any eventual
superset of the complementary observations. -/
theorem UniformNegligible.positive_of_complement {P Q : ℕ → Prop}
    (h : UniformNegligible P) (hs : ∀ᶠ r : ℕ in atTop, ¬ P r → Q r) :
    PositiveUpperDensity Q := by
  classical
  obtain ⟨M,hM⟩ := h 1 one_pos
  have hg : BoundedGaps (fun r => ¬ P r) := by
    refine ⟨M+1,fun a => ?_⟩
    by_contra hb
    have hc : M + 1 ≤ runCount P a (M+1) := by
      have sub : Finset.Ico a (a+(M+1)) ⊆
          (Finset.range (a+(M+1))).filter (fun n => a ≤ n ∧ P n) := by
        intro n hn
        obtain ⟨ha,hu⟩ := Finset.mem_Ico.mp hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,ha,?_⟩
        by_contra hbad
        exact hb ⟨n,ha,hu,hbad⟩
      have hl := Finset.card_le_card sub
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hl
      exact hl
    have ht := hM a (M+1) (by omega)
    rw [runFraction, div_lt_iff₀ (by positivity : (0:ℝ) < ((M+1 : ℕ) : ℝ)), one_mul] at ht
    exact ht.not_ge (Nat.cast_le.mpr hc)
  obtain ⟨c,hc,L,hL⟩ := (hg.eventually_mono hs).positive_fraction
  exact ⟨c,hc,(eventually_atTop.mpr ⟨L,hL 0⟩).frequently⟩

/-- The exact shrinking coefficient at one reference already identifies
the closed strip. On that strip every late synchronized reading passes. -/
theorem contrastFrequencyBound_iff_strip {i : ℕ} (hi : 4 ≤ i) :
    contrastFrequencyBound i ((1012174 / 10000) / (i : ℝ)) ↔
      maximalDisplacement ≤ (1012174 / 10000) / (i : ℝ) := by
  have he (j : ℕ) : (1012174 / 10000) / (i : ℝ) * ((j : ℝ) - i) / j =
      contrastAllowance i j := by
    unfold contrastAllowance
    ring
  constructor
  · intro h
    have hf : ∀ᶠ j : ℕ in atTop, densityContrastPass i j := by
      filter_upwards [eventually_gt_atTop i] with j hij
      obtain ⟨hv,hs⟩ := testValuation_spec hi 0
      refine ⟨i,0,testValuation i 0,le_rfl,hi,hij,hv,hs,fun N => ?_⟩
      apply (h j hij 0 0).positive_of_complement
      filter_upwards [eventually_ge_atTop N] with r hr
      intro hn
      rw [he] at hn
      exact ⟨r,hr,(lt_of_not_ge hn).le⟩
    have hd := (densityContrastMass_iff_strip i).mp
      (slopeMass_unbounded_of_eventually (by norm_num) le_rfl hf)
    rwa [max_eq_left hi] at hd
  · intro hd j hij k l
    apply uniform_of_no_fixed_gap
    intro d _
    filter_upwards [eventual_all_contrasts hi hij hd k] with r hr
    rintro ⟨h₁,_⟩
    rw [he] at h₁
    exact (hr (testValuation i l) r).not_ge h₁

#print axioms contrast_excess_identity
#print axioms synchronousContrast_upper
#print axioms contrastFrequencyBound_failure_mass
#print axioms cofinal_contrastFrequencyBound
#print axioms contrastFrequencyBound_iff_strip
end RiemannResearch.Analysis.PrimeRuns
