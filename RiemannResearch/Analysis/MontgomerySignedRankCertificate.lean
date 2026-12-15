import RiemannResearch.Analysis.MontgomerySignedDyadicBounds
import RiemannResearch.Analysis.MontgomeryAdjacentPrimeRanks
import RiemannResearch.Analysis.MicroscopicAdjacentRankPairs
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import Mathlib.Tactic

/-!
# A lower test with a freely chosen rank cutoff

The term discarded from the cross count now has the favorable sign.
An upper certificate at one cutoff applies to every larger cutoff.
The signed trace is measured at the original width only. All copies
at the same ordinate are retained and their cross weight is zero.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MicroscopicSelbergPrimeTrace SignedDyadicComparison

def rankShortfall (T r : ℝ) (J : ℕ) :=
  crossModel r + 6*r*cesaroSignedTrace T r - crossRank T r J

theorem rankShortfall_exact {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (J : ℕ) :
    rankShortfall T r J + adjacentError T r =
      2*r*step cesaroSignedTrace T r + (crossAll T r - crossRank T r J) := by
  have h := adjacentScore_exact ht hr J
  unfold adjacentScore at h
  unfold rankShortfall step
  linarith only [h]

theorem rankShortfall_antitone {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    Antitone (rankShortfall T r) := by
  have hh := div_nonneg hr (div_nonneg (Real.log_pos ht).le (show 0 ≤ 2*Real.pi by positivity))
  intro J K h
  unfold rankShortfall
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (zero_lt_one.trans ht).le
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h3
  · exact le_rfl
  · omega
  · exact (crossWeight_bounds hh _ _).1
  · exact le_rfl

theorem signedStep_le_of_rank {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (J : ℕ) :
    2*r*step cesaroSignedTrace T r ≤ rankShortfall T r J + adjacentError T r := by
  rw [rankShortfall_exact ht hr J]
  exact le_add_of_nonneg_right (crossRank_omission ht hr.le J).1

/-- One threshold for the approximation, with no growth condition
on J. The finite-height error term has its exact sign in the identity. -/
theorem rankShortfall_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℝ, 0 < Q → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop,
      ∀ r : ℝ, 0 < r → r ≤ Q → ∀ J : ℕ,
        let b := rankShortfall T r J + adjacentError T r - 2*r*step cesaroSignedTrace T r
        0 ≤ b ∧ b ≤ A*r*Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := crossRank_exponential
  refine ⟨c,hc,?_⟩
  intro Q hQ
  obtain ⟨A,hA,ha⟩ := h Q hQ
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_gt_atTop (1:ℝ)] with T hu ht
  intro r hr hb J
  dsimp only
  rw [rankShortfall_exact ht hr,add_sub_cancel_left]
  exact hu r hr.le hb J

def RankCertificate : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ᶠ T : ℝ in atTop,
    ∀ K : ℕ, J ≤ K → rankShortfall T q K ≤ ε

/-- Only one witness, even a height-dependent witness, is needed
for sufficiency. The cutoff need not tend to infinity. -/
def AdaptiveRankCertificate : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ J : ℕ,
    rankShortfall T q J ≤ ε

theorem RankCertificate.adaptive (h : RankCertificate) : AdaptiveRankCertificate := by
  intro q hq ε he
  obtain ⟨J,hJ⟩ := h q hq ε he
  exact hJ.mono fun _ ht => ⟨J,ht J le_rfl⟩

theorem positiveGapPCC_of_adaptiveRank (h : AdaptiveRankCertificate) : PositiveGapPCC := by
  apply positiveGapPCC_iff_cesaroStep.mpr
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 < (q:ℝ)*ε := by positivity
  filter_upwards [h q hq _ hd, (adjacentError_tendsto hr).eventually_le_const hd,
    eventually_gt_atTop (1:ℝ)] with T hj herr ht
  obtain ⟨J,hJ⟩ := hj
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [signedStep_le_of_rank ht hr J,hJ,herr]

theorem rankCertificate_of_positiveGapPCC (h : PositiveGapPCC) : RankCertificate := by
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨c,hc,hu⟩ := rankShortfall_bounds
  obtain ⟨A,_,ha⟩ := hu q hr
  have hl : Tendsto (fun j : ℕ => A*(q:ℝ)*Real.exp (-c*(j:ℝ))) atTop (𝓝 0) := by
    have hlim := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def] using hlim.const_mul (A*(q:ℝ))
  obtain ⟨J,hJ⟩ := (hl.eventually_lt_const (half_pos he)).exists
  have hz : Vanishes cesaroSignedTrace := positiveGapPCC_iff_rationalCesaroSignedTrace.mp h
  have hh := ((hz.step_limit q hq).const_mul (2*(q:ℝ))).sub (adjacentError_tendsto hr)
  rw [mul_zero,sub_zero] at hh
  refine ⟨J,?_⟩
  filter_upwards [ha,hh.eventually_le_const (half_pos he),
    eventually_gt_atTop (1:ℝ)] with T hb ht hT
  intro K hK
  apply (rankShortfall_antitone hT hr.le hK).trans
  have hs := (hb q hr le_rfl J).2
  linarith only [hs,ht,hJ]

theorem positiveGapPCC_iff_rankCertificate : PositiveGapPCC ↔ RankCertificate :=
  ⟨rankCertificate_of_positiveGapPCC,fun h => positiveGapPCC_of_adaptiveRank h.adaptive⟩

theorem positiveGapPCC_iff_adaptiveRank : PositiveGapPCC ↔ AdaptiveRankCertificate :=
  ⟨fun h => (rankCertificate_of_positiveGapPCC h).adaptive,positiveGapPCC_of_adaptiveRank⟩

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_adaptiveRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_adaptiveRank

end RiemannResearch.Analysis.MontgomeryPrimeTrace
