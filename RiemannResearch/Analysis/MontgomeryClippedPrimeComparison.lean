import RiemannResearch.Analysis.MontgomeryOneSidedGapDeficit
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.MicroscopicGapDeficitBounds
import Mathlib.Tactic

/-!
# Bounded penalty in the arithmetic comparison

While the signed trace stays away from zero the penalty forces a
fixed increment. Iterate toward smaller widths for a positive trace
and toward larger widths for a negative one. The error tolerance in
each comparison is chosen before the height tends to infinity.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap

def ClippedPrimeUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    cesaroSignedTrace T (2*q) + min 1 |cesaroSignedTrace T q| / 4 ≤ cesaroSignedTrace T q + ε

private theorem trace_bounds {K : ℝ} (hb : GapBounds K) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ T : ℝ in atTop, -(K+2) ≤ cesaroSignedTrace T r ∧
      cesaroSignedTrace T r ≤ (K+1)*(1+r)+1 := by
  filter_upwards [hb.2 r hr,(Metric.tendsto_nhds.mp
    (cesaroSignedTrace_add_gapDeficit_fixed hr)) 1 one_pos] with T hk ht
  rw [Real.dist_eq,sub_zero,abs_lt] at ht
  constructor <;> linarith only [ht.1,ht.2,hk.2.1,hk.2.2.1,hk.2.2.2]

private theorem negative_trace {K d : ℝ} (hb : GapBounds K) (hp : ClippedPrimeUpper)
    (hd : 0 < d) (hd1 : 16*d ≤ 1) (n : ℕ) :
    ∀ q : ℚ, 0 < q → ∀ᶠ T : ℝ in atTop, cesaroSignedTrace T q ≤ -16*d →
      -(K+2)+(n:ℝ)*d ≤ cesaroSignedTrace T q := by
  induction n with
  | zero =>
    intro q hq
    filter_upwards [trace_bounds hb (by exact_mod_cast hq : (0:ℝ) < q)] with T ht
    intro _
    simpa using ht.1
  | succ n ih =>
    intro q hq
    filter_upwards [hp q hq d hd, ih (2*q) (by positivity)] with T h h'
    intro hx
    push_cast at h' ⊢
    have hs : 8*d ≤ min 1 |cesaroSignedTrace T q| :=
      le_min (by linarith) (by linarith [neg_le_abs (cesaroSignedTrace T q)])
    have hw := h' (by linarith only [h,hx,hs,hd])
    linarith only [h,hs,hw]

private theorem positive_trace {K d : ℝ} (hb : GapBounds K) (hp : ClippedPrimeUpper)
    (hd : 0 < d) (hd1 : 16*d ≤ 1) (n : ℕ) :
    ∀ q : ℚ, 0 < q → ∀ᶠ T : ℝ in atTop, 16*d ≤ cesaroSignedTrace T q →
      cesaroSignedTrace T q + (n:ℝ)*d ≤ (K+1)*(1+(q:ℝ))+1 := by
  induction n with
  | zero =>
    intro q hq
    filter_upwards [trace_bounds hb (by exact_mod_cast hq : (0:ℝ) < q)] with T ht
    intro _
    simpa using ht.2
  | succ n ih =>
    intro q hq
    have hk := hb.1
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [hp (q/2) (by positivity) d hd, ih (q/2) (by positivity)] with T h h'
    intro hx
    push_cast at h h' ⊢
    rw [show 2*((q:ℝ)/2) = q by ring] at h
    have hs0 : 0 ≤ min 1 |cesaroSignedTrace T ((q:ℝ)/2)| := by positivity
    have hs : 8*d ≤ min 1 |cesaroSignedTrace T ((q:ℝ)/2)| :=
      le_min (by linarith) (by linarith [le_abs_self (cesaroSignedTrace T ((q:ℝ)/2))])
    have hw := h' (by linarith only [h,hx,hs,hd])
    linarith only [h,hs,hw,mul_nonneg (by positivity : 0 ≤ K+1) hq'.le]

theorem positiveGapPCC_iff_clippedPrimeUpper : PositiveGapPCC ↔ ClippedPrimeUpper := by
  constructor
  · intro h q hq ε he
    filter_upwards [positiveGapPCC_iff_localPrimeUpper.mp h q hq ε he] with T ht
    linarith only [ht,min_le_right (1:ℝ) |cesaroSignedTrace T q|]
  intro h
  rw [positiveGapPCC_iff_rationalCesaroSignedTrace]
  intro q hq
  obtain ⟨K,hb⟩ := gapBounds_exist
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := min 1 ε / 16
  have hd : 0 < d := by unfold d; positivity
  have hd1 : 16*d ≤ 1 := by unfold d; linarith [min_le_left (1:ℝ) ε]
  have hde : 16*d ≤ ε := by unfold d; linarith [min_le_right (1:ℝ) ε]
  obtain ⟨n,hn⟩ := exists_nat_gt ((K+2)/d)
  obtain ⟨m,hm⟩ := exists_nat_gt (((K+1)*(1+(q:ℝ))+1)/d)
  rw [div_lt_iff₀ hd] at hn hm
  filter_upwards [negative_trace hb h hd hd1 n q hq,
    positive_trace hb h hd hd1 m q hq] with T h1 h2
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor
  · by_contra! ht
    linarith only [ht,he,hn,h1 (by linarith only [ht,hde])]
  · by_contra! ht
    linarith only [ht,he,hm,h2 (by linarith only [ht,hde])]

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_clippedPrimeUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_clippedPrimeUpper

end RiemannResearch.Analysis.MontgomeryPrimeTrace
