import RiemannResearch.Analysis.MontgomeryClippedPrimeComparison
import RiemannResearch.Analysis.MicroscopicAdjacentRankPairs
import RiemannResearch.Analysis.MicroscopicGapDeficitBounds
import RiemannResearch.Analysis.SineDilationLower
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import Mathlib.Tactic

/-!
# A one-sided local arithmetic comparison for strict positive-gap PCC

For each fixed positive rational width the observed common-boundary
pair count is compared with the sine model. A bounded part of the
signed prime trace is charged against the available margin. There is
no collision term. The exact rank truncation error has one sign.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MicroscopicRankCover MicroscopicSelbergPrimeTrace

def adjacentScore (T r : ℝ) (J : ℕ) :=
  crossRank T r J - crossModel r + r/2 * min 1 |cesaroSignedTrace T r|

def adjacentError (T r : ℝ) :=
  2*r*((cesaroSignedTrace T r + integratedGapDeficit T r) -
    (cesaroSignedTrace T (2*r) + integratedGapDeficit T (2*r)))

theorem adjacentError_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => adjacentError T r) atTop (𝓝 0) := by
  have h := ((cesaroSignedTrace_add_gapDeficit_fixed hr).sub
    (cesaroSignedTrace_add_gapDeficit_fixed (show 0 < 2*r by positivity))).const_mul (2*r)
  simpa only [adjacentError,sub_zero,mul_zero] using h

theorem adjacentScore_exact {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (J : ℕ) :
    adjacentScore T r J + (crossAll T r - crossRank T r J) =
      2*r*(cesaroSignedTrace T (2*r) + min 1 |cesaroSignedTrace T r| / 4 -
        cesaroSignedTrace T r) + adjacentError T r := by
  have ha := unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht hr
  have hb := unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht
    (show 0 < 2*r by positivity)
  unfold adjacentScore crossModel crossAll adjacentError
  linarith only [ha,hb]

def AdjacentPrimeRanks : Prop :=
  ∀ q : ℚ, 0 < q → ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, adjacentScore T q J ≤ ε

theorem positiveGapPCC_iff_adjacentPrimeRanks :
    PositiveGapPCC ↔ AdjacentPrimeRanks := by
  rw [positiveGapPCC_iff_clippedPrimeUpper]
  constructor
  · intro h q hq J _ ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hs : 0 < ε/(4*(q:ℝ)) := by positivity
    filter_upwards [h q hq _ hs,eventually_gt_atTop (1:ℝ),
      (adjacentError_tendsto hr).eventually_le_const (half_pos he)] with T hu ht hz
    have hh := (le_div_iff₀ (by positivity : 0 < 4*(q:ℝ))).mp
      (sub_le_iff_le_add'.mpr hu)
    linarith only [adjacentScore_exact ht hr J,(crossRank_omission ht hr.le J).1,hh,hz]
  intro h q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨c,hc,hu⟩ := crossRank_exponential
  obtain ⟨A,_,ha⟩ := hu q hr
  have hd : 0 < (q:ℝ)*ε/2 := by positivity
  have hlim : Tendsto (fun j : ℕ => A*(q:ℝ)*Real.exp (-c*(j:ℝ))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def] using hl.const_mul (A*(q:ℝ))
  obtain ⟨J,hj,hpos⟩ := ((hlim.eventually_lt_const hd).and (eventually_gt_atTop 0)).exists
  filter_upwards [ha,h q hq J hpos _ hd,eventually_gt_atTop (1:ℝ),
    (adjacentError_tendsto hr).eventually_const_lt (neg_neg_of_pos hd)] with T hb hs ht hl
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [hs,hl,hj,(hb q hr.le le_rfl J).2,hd,adjacentScore_exact ht hr J]

theorem crossModel_lower {r : ℝ} (hr : 3 / 4 ≤ r) : 2*r^2 - r/2 ≤ crossModel r := by
  unfold crossModel
  linarith only [sineVariance_increment (show 0 ≤ r by linarith)
    (show r ≤ 2*r by linarith),sineVariance_half hr]

theorem adjacentScore_upper {r : ℝ} (hr : 0 < r) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, adjacentScore T r J ≤ (crossCap J + 1/2)*r - crossModel r + ε := by
  have hm := (unfoldedWindowMean_tendsto r).const_mul (crossCap J)
  filter_upwards [eventually_gt_atTop (1:ℝ),hm.eventually_le_const
    (show crossCap J*r < crossCap J*r + ε by linarith)] with T ht hh
  unfold adjacentScore
  linarith only [crossRank_upper ht hr.le J,hh,mul_le_mul_of_nonneg_left
    (min_le_left (1:ℝ) |cesaroSignedTrace T r|) hr.le]

theorem adjacentScore_wide {r : ℝ} {J : ℕ} (hj : 0 < J)
    (hw : crossCap J + 1 ≤ 2 * r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, adjacentScore T r J ≤ ε := by
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hr : 3/4 ≤ r := by linarith only [hw,hj',crossCap_lower J]
  have hp : 0 < r := by linarith
  filter_upwards [adjacentScore_upper hp J he] with T ht
  linarith only [ht,crossModel_lower hr,mul_le_mul_of_nonneg_right hw hp.le]

theorem adjacentScore_linear {r : ℝ} {J : ℕ} (hj : 0 < J)
    (hw : (4 - Real.sqrt 8) * (J : ℝ) + 2 ≤ 2 * r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, adjacentScore T r J ≤ ε :=
  adjacentScore_wide hj (by linarith only [hw,crossCap_upper hj]) he

def InteriorAdjacentRanks : Prop :=
  ∀ q : ℚ, 0 < q → ∀ J : ℕ, 0 < J → crossModel q < (crossCap J + 1/2)*(q:ℝ) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, adjacentScore T q J ≤ ε

theorem positiveGapPCC_iff_interiorAdjacentRanks :
    PositiveGapPCC ↔ InteriorAdjacentRanks := by
  rw [positiveGapPCC_iff_adjacentPrimeRanks]
  constructor
  · exact fun h q hq J hj _ => h q hq J hj
  intro h q hq J hj ε he
  rcases lt_or_ge (crossModel q) ((crossCap J + 1/2)*(q:ℝ)) with hu|hu
  · exact h q hq J hj hu ε he
  filter_upwards [adjacentScore_upper (by exact_mod_cast hq : (0:ℝ) < q) J he] with T ht
  linarith only [hu,ht]

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.adjacentScore_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjacentScore_linear
/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_interiorAdjacentRanks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_interiorAdjacentRanks

end RiemannResearch.Analysis.MontgomeryPrimeTrace
