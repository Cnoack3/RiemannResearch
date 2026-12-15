import RiemannResearch.Analysis.MontgomeryOneSidedGapDeficit
import RiemannResearch.Analysis.MicroscopicExponentialRanks
import RiemannResearch.Analysis.MicroscopicRankDilation
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import Mathlib.Tactic

/-!
# Exact local prime comparison on retained ranks

The full trace contrast splits into a retained comparison, the omitted
nonnegative rank contribution and the signed centering error. The latter
vanishes at each fixed positive width. The comparison retains the measured
equal-height mass, which need not have a prescribed limit.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MicroscopicSelbergPrimeTrace

def primeContrast (T r : ℝ) :=
  cesaroSignedTrace T (2*r) + |cesaroSignedTrace T r|/4 - cesaroSignedTrace T r

def centeringError (T r : ℝ) :=
  r*(3/2*(cesaroSignedTrace T r + integratedGapDeficit T r) -
    2*(cesaroSignedTrace T (2*r) + integratedGapDeficit T (2*r)))

def localRankScore (T r : ℝ) (J : ℕ) :=
  rankDilation T r J - r/2*(normalizedOrdinateCollision T - 1) +
    r*max (-cesaroSignedTrace T r) 0

theorem localRankScore_exact {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (J : ℕ) :
    localRankScore T r J + (observedDilation T r - rankDilation T r J) =
      2*r*primeContrast T r + centeringError T r := by
  rw [observedDilation_eq_deficits ht hr]
  unfold localRankScore primeContrast centeringError
  rcases le_total 0 (cesaroSignedTrace T r) with hp|hn
  · rw [abs_of_nonneg hp,max_eq_right (neg_nonpos.mpr hp)]
    ring
  rw [abs_of_nonpos hn,max_eq_left (neg_nonneg.mpr hn)]
  ring

theorem centeringError_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => centeringError T r) atTop (𝓝 0) := by
  have h := (((cesaroSignedTrace_add_gapDeficit_fixed hr).const_mul (3/2)).sub
    ((cesaroSignedTrace_add_gapDeficit_fixed (show 0 < 2*r by positivity)).const_mul 2)).const_mul r
  simpa only [centeringError,mul_zero,sub_zero] using h

/-- The same absolute rate works at every fixed positive width. -/
theorem localRankScore_error :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ T : ℝ in atTop, ∀ J : ℕ,
        0 ≤ 2*r*primeContrast T r + centeringError T r - localRankScore T r J ∧
        2*r*primeContrast T r + centeringError T r - localRankScore T r J ≤
          A*r*Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := dilation_rank_tail_exponential
  refine ⟨c,hc,?_⟩
  intro r hr
  obtain ⟨A,hA,he⟩ := h r hr
  refine ⟨A,hA,?_⟩
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with T hw ht
  intro J
  rw [← localRankScore_exact ht hr J, add_sub_cancel_left]
  exact hw r hr.le le_rfl J

def LocalRankUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, localRankScore T q J ≤ ε

theorem positiveGapPCC_iff_localRankUpper : PositiveGapPCC ↔ LocalRankUpper := by
  obtain ⟨c,hc,h⟩ := localRankScore_error
  constructor
  · intro hp q hq J _ ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    obtain ⟨_,_,hu⟩ := h q hr
    have hx := positiveGapPCC_iff_rationalCesaroSignedTrace.mp hp
    have hy := hx (2*q) (by positivity)
    push_cast at hy
    have hz := (((hy.add ((hx q hq).abs.div_const 4)).sub (hx q hq)).const_mul
      (2*(q:ℝ))).add (centeringError_tendsto hr)
    simp only [abs_zero,zero_div,add_zero,sub_zero,mul_zero] at hz
    filter_upwards [hu,hz.eventually_le_const he] with T ht hh
    exact (sub_nonneg.mp (ht J).1).trans hh
  intro hu
  apply positiveGapPCC_iff_localPrimeUpper.mpr
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨A,hA,ha⟩ := h q hr
  have hd : 0 < (q:ℝ)*ε/2 := by positivity
  have hlim : Tendsto (fun j : ℕ => A*(q:ℝ)*Real.exp (-c*(j:ℝ))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def] using hl.const_mul (A*(q:ℝ))
  obtain ⟨J,hj,hpos⟩ := ((hlim.eventually_lt_const hd).and (eventually_gt_atTop 0)).exists
  filter_upwards [ha,hu q hq J hpos _ hd,
    (centeringError_tendsto hr).eventually_const_lt (neg_neg_of_pos hd)] with T hb hs hl
  have hv : primeContrast T q ≤ ε := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2*(q:ℝ) by positivity)).mp
    linarith only [hs,hl,hj,(hb J).2,hd]
  unfold primeContrast at hv
  linarith only [hv]

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_localRankUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_localRankUpper

end RiemannResearch.Analysis.MontgomeryPrimeTrace
