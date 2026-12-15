import RiemannResearch.Analysis.MicroscopicGapDeficitBounds
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import Mathlib.Tactic

/-!
# A single lower comparison for the signed gap deficit

At positive rational widths it suffices for the doubled width to
dominate the deficit plus a quarter of its absolute value up to o(1).
A positive discrepancy would grow on doubling, a negative one on halving.
The two obstructions use different unconditional bounds.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

def DeficitGrowth : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    integratedGapDeficit T q + |integratedGapDeficit T q|/4 ≤
      integratedGapDeficit T (2*q) + ε

private theorem double_iterate {K : ℝ} (hb : GapBounds K) (hg : DeficitGrowth) (n : ℕ) :
    ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      integratedGapDeficit T q ≤ (4/5:ℝ)^n * (K+1) + ε := by
  induction n with
  | zero =>
    intro q hq ε he
    filter_upwards [hb.2 q (by exact_mod_cast hq)] with T ht
    rw [pow_zero, one_mul]
    linarith only [ht.2.1, ht.2.2.1, he]
  | succ n ih =>
    intro q hq ε he
    filter_upwards [hg q hq _ (half_pos he), ih (2*q) (by positivity) _ (half_pos he)]
      with T h1 h2
    push_cast at h2
    rw [pow_succ]
    linarith only [h1,h2,he,le_abs_self (integratedGapDeficit T q)]

private theorem half_iterate {K : ℝ} (hb : GapBounds K) (hg : DeficitGrowth) (n : ℕ) :
    ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      -integratedGapDeficit T q ≤ (3/4:ℝ)^n * ((K+1)*(1+(q:ℝ))) + ε := by
  induction n with
  | zero =>
    intro q hq ε he
    filter_upwards [hb.2 q (by exact_mod_cast hq)] with T ht
    rw [pow_zero, one_mul]
    linarith only [ht.2.2.2, he]
  | succ n ih =>
    intro q hq ε he
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hk := hb.1
    filter_upwards [hg (q/2) (by positivity) _ (half_pos he),
      ih (q/2) (by positivity) _ (half_pos he)] with T h1 h2
    push_cast at h1 h2
    rw [show 2*((q:ℝ)/2) = q by ring] at h1
    rw [pow_succ]
    have hp : 0 ≤ (3/4:ℝ)^n * (K+1) * (q:ℝ) := by positivity
    linarith only [h1,h2,he,hp,neg_le_abs (integratedGapDeficit T ((q:ℝ)/2))]

theorem positiveGapPCC_iff_deficitGrowth : PositiveGapPCC ↔ DeficitGrowth := by
  rw [positiveGapPCC_iff_rationalIntegratedGapDeficit]
  constructor
  · intro h q hq ε he
    have hx := h q hq
    have hy := h (2*q) (by positivity)
    push_cast at hy
    have hz := (hx.add (hx.abs.div_const 4)).sub hy
    simp only [abs_zero,zero_div,add_zero,sub_zero] at hz
    filter_upwards [hz.eventually_le_const he] with T ht
    linarith only [ht]
  intro h q hq
  obtain ⟨K,hb⟩ := gapBounds_exist
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).mul_const (K+1)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const ((K+1)*(1+(q:ℝ)))
  rw [zero_mul] at hu hl
  obtain ⟨n,hn⟩ := (hu.eventually_lt_const (half_pos he)).exists
  obtain ⟨m,hm⟩ := (hl.eventually_lt_const (half_pos he)).exists
  filter_upwards [double_iterate hb h n q hq _ (half_pos he),
    half_iterate hb h m q hq _ (half_pos he)] with T h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith only [h1,h2,hn,hm]

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.positiveGapPCC_iff_deficitGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_deficitGrowth

end RiemannResearch.Analysis.MontgomeryPositiveGap

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap

/-- An upper comparison on the actual sampled argument and prime-power
energy. The trace at neither of the two widths is assumed small. -/
def LocalPrimeUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    cesaroSignedTrace T (2*q) + |cesaroSignedTrace T q|/4 ≤ cesaroSignedTrace T q + ε

theorem positiveGapPCC_iff_localPrimeUpper : PositiveGapPCC ↔ LocalPrimeUpper := by
  constructor
  · intro hp q hq ε he
    have h := positiveGapPCC_iff_rationalCesaroSignedTrace.mp hp
    have hx := h q hq
    have hy := h (2*q) (by positivity)
    push_cast at hy
    have hz := (hy.add (hx.abs.div_const 4)).sub hx
    simp only [abs_zero,zero_div,add_zero,sub_zero] at hz
    filter_upwards [hz.eventually_le_const he] with T ht
    linarith only [ht]
  intro hu
  apply positiveGapPCC_iff_deficitGrowth.mpr
  intro q hq ε he
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hs : 0 < ε/4 := by positivity
  filter_upwards [hu q hq _ hs,
    (Metric.tendsto_nhds.mp (cesaroSignedTrace_add_gapDeficit_fixed hp)) _ hs,
    (Metric.tendsto_nhds.mp (cesaroSignedTrace_add_gapDeficit_fixed
      (show 0 < 2*(q:ℝ) by positivity))) _ hs] with T h h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt] at h1 h2
  rcases le_total 0 (integratedGapDeficit T q) with ht|ht
  · rw [abs_of_nonneg ht]
    linarith only [h,h1.2,h2.1,he,neg_le_abs (cesaroSignedTrace T q)]
  rw [abs_of_nonpos ht]
  linarith only [h,h1.2,h2.1,he,le_abs_self (cesaroSignedTrace T q)]

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_localPrimeUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_localPrimeUpper

end RiemannResearch.Analysis.MontgomeryPrimeTrace
