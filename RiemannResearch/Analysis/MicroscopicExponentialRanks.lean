import RiemannResearch.Analysis.MicroscopicExponentialTails
import RiemannResearch.Analysis.MicroscopicRankBinomialTail
import RiemannResearch.Analysis.MicroscopicRankDilation
import RiemannResearch.Analysis.MicroscopicPrimeVacancy
import Mathlib.Tactic

/-!
# Exponential truncation in neighbor rank

Combine the actual count theorem with the shifted binomial cover.
The rank estimate preserves the exponential rate even at cutoff zero.
The prime projection also has the logarithmic vacancy bound with no
separate count-tail hypothesis.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicRankCover
open MicroscopicCountTail

theorem uniform_rank_exponent :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 < q → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ,
      actualRankTail T q J ≤ A * Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := uniform_exponential_counts
  refine ⟨c,hc,?_⟩
  intro q hq
  obtain ⟨A,hA,he⟩ := h (2*q) (by positivity)
  exact eventually_rankTail_same_exponent hq hA.le hc (he.mono fun _ f => f _ le_rfl)

end RiemannResearch.Analysis.MicroscopicRankCover

namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open MicroscopicRankCover

/-- Uniform in width, with the linear factor retained at the origin. -/
theorem dilation_rank_tail_exponential :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℝ, 0 < Q → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ r : ℝ, 0 ≤ r → r ≤ Q → ∀ J : ℕ,
        0 ≤ observedDilation T r - rankDilation T r J ∧
        observedDilation T r - rankDilation T r J ≤ C * r * Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := uniform_rank_exponent
  refine ⟨c,hc,?_⟩
  intro Q hQ
  obtain ⟨A,hA,he⟩ := h (2*Q) (by positivity)
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with T he ht
  intro r hr hrQ J
  obtain ⟨ha,hb⟩ := observed_sub_rank_bounds ht hr hrQ J
  exact ⟨ha,hb.trans ((mul_le_mul_of_nonneg_left (he J) (by positivity : 0 ≤ 2*r)).trans_eq
    (by ring))⟩

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.dilation_rank_tail_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dilation_rank_tail_exponential

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace

namespace RiemannResearch.Analysis.MicroscopicPrimeVacancy
open ZeroDPPCollisionLoss ZeroDPPRankVacancy ZeroDPPProjectionBridge
open RiemannResearch.Probability.DPP.ZeroOrdinateInfinite

theorem prime_triangleLoss_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      0 ≤ primeDeletedFraction T → primeDeletedFraction T ≤ 1 →
        (b^2-a^2) * primeDeletedFraction T ≤ triangleLoss primeFrequencies T a b ∧
        triangleLoss primeFrequencies T a b ≤
          C*primeDeletedFraction T*(1-Real.log (primeDeletedFraction T)) := by
  obtain ⟨C,hC,h⟩ := eventually_prime_triangleLoss_log ha hab
    (MicroscopicCountTail.expTranslatedCountTail_unconditional b)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hu ht
  exact fun h0 h1 => ⟨prime_triangleLoss_lower ht ha hab,hu h0 h1⟩

end RiemannResearch.Analysis.MicroscopicPrimeVacancy
