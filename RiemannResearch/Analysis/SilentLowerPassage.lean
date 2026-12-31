import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.SilentPrimeTraceHeight
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedSilentSeparation
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The negative silent test and the prime trace at a single height

Source: the user's strict one-sign question. The fixed-block limit separates
strict passage from an endpoint where the signed recovery error must beat
the exponential remainder. The arithmetic comparison uses the signed
single-prime trace. Its required cofinal lower bound remains open.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent
open ActualZeroOrdinate UnifiedPrimeOrdinate SilentPrimeTrace

def lowerExcess (X : ℕ) (T : ℝ) : ℝ :=
  (∑ i, Real.exp (-shift X T i)) - (Ncount 0 T : ℝ)

def curvature (X : ℕ) (T : ℝ) : ℝ :=
  ∑ i, (Real.exp (-shift X T i) - (1 - shift X T i))

theorem curvature_nonneg (X : ℕ) (T : ℝ) : 0 ≤ curvature X T :=
  sum_nonneg fun i _ => sub_nonneg.mpr (by linarith [Real.add_one_le_exp (-shift X T i)])

theorem curvature_eq (X : ℕ) (T : ℝ) :
    curvature X T = lowerExcess X T + ∑ i, shift X T i := by
  rw [curvature, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, card_copies, lowerExcess]
  ring

theorem curvature_limit {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (curvature X) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun T => ha.trans_le (curvature_nonneg X T)
  · intro b hb
    filter_upwards [signed_exp_upper hx hb] with T h
    rw [curvature_eq, lowerExcess]
    linarith only [h.2]

theorem lower_exact (X : ℕ) {T : ℝ} (hn : 0 < Ncount 0 T) :
    lowerExcess X T = 4 - 4 / S * moment twin X silent T + curvature X T := by
  rw [curvature_eq, sum_shift X hn, mul_sub, div_mul_cancel₀ _ S_pos.ne']
  ring

theorem lower_limit {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (lowerExcess X) atTop (𝓝 (4 - 4 / S * rate twin X)) := by
  have h := (((silent_limit hx).const_mul (4 / S)).const_sub 4).add (curvature_limit hx)
  rw [add_zero] at h
  exact h.congr' (eventually_count_pos.mono fun _ hn => (lower_exact X hn).symm)

theorem lowerTest_iff (X : ℕ) (T : ℝ) : LowerTest X T ↔ lowerExcess X T < 2 := by
  rw [lowerExcess, sub_lt_iff_lt_add, add_comm (2 : ℝ)]
  rfl

theorem lower_of_strict {X : ℕ} (hx : 1 ≤ X) (h : S / 2 < rate twin X) :
    ∀ᶠ T : ℝ in atTop, LowerTest X T := by
  have hb : 2 < 4 / S * rate twin X := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ S_pos]
    linarith
  exact ((lower_limit hx).eventually_lt_const (by linarith :
    4 - 4 / S * rate twin X < 2)).mono fun T ht => (lowerTest_iff X T).mpr ht

/-- With no pair estimate one has every fixed allowance strictly above four. -/
theorem relaxed_lower {b : ℝ} (hb : 4 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      (∑ i, Real.exp (-shift X T i)) < (Ncount 0 T : ℝ) + b := by
  filter_upwards [eventually_ge_atTop 1] with X hx
  have hr : 0 ≤ rate twin X := by rw [twin_rate]; positivity
  have hs := S_pos
  have hl : 4 - 4 / S * rate twin X < b :=
    (sub_le_self _ (mul_nonneg (by positivity) hr)).trans_lt hb
  filter_upwards [(lower_limit hx).eventually_lt_const hl] with T ht
  rw [lowerExcess, sub_lt_iff_lt_add, add_comm b] at ht
  exact ht

/-- Rounding uses the signed trace of individual primes at exactly X^5.
The nonnegative integer is defined without a primality test on a pair. -/
def traceCount (X : ℕ) : ℕ := ⌊deficit X (SilentPrimeTrace.height X) / 2 + 1 / 2⌋₊

def traceRate (X : ℕ) : ℝ := Real.log X ^ 2 / X * traceCount X

theorem traceCount_exact :
    ∀ᶠ X : ℕ in atTop, traceCount X = (TwinJointGram.twinSites X).card := by
  filter_upwards [eventually_recover] with X h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold traceCount
  exact (Nat.floor_eq_iff (by
    linarith [Nat.cast_nonneg (α := ℝ) (TwinJointGram.twinSites X).card])).mpr
    ⟨by linarith, by linarith⟩

theorem traceRate_exact :
    ∀ᶠ X : ℕ in atTop, traceRate X = rate twin X := by
  filter_upwards [traceCount_exact] with X hx
  rw [traceRate, hx, twin_rate]
  rfl

/-- One fixed height per block suffices to recover the full silent limit. -/
theorem lower_limit_trace :
    ∀ᶠ X : ℕ in atTop, Tendsto (lowerExcess X) atTop (𝓝 (4 - 4 / S * traceRate X)) := by
  filter_upwards [traceRate_exact, eventually_ge_atTop 1] with X he hx
  rw [he]
  exact lower_limit hx

/-- An unrounded comparison in units of the single-prime statistic.
The finite error is at most 3/16 in twice-count units. -/
theorem trace_bracket :
    ∀ᶠ X : ℕ in atTop,
      (Real.log X ^ 2 / X * (deficit X (SilentPrimeTrace.height X) - 3 / 16) > S →
        ∀ᶠ T : ℝ in atTop, LowerTest X T) ∧
      ((∃ᶠ T : ℝ in atTop, LowerTest X T) →
        S ≤ Real.log X ^ 2 / X * (deficit X (SilentPrimeTrace.height X) + 3 / 16)) := by
  filter_upwards [eventually_recover, eventually_ge_atTop 1] with X h hx
  obtain ⟨hl,hu⟩ := abs_le.mp h
  let a := Real.log X ^ 2 / (X : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hr : rate twin X = a * (TwinJointGram.twinSites X).card := twin_rate X
  have lo := mul_le_mul_of_nonneg_left
    (show deficit X (SilentPrimeTrace.height X) - 3 / 16 ≤
      (2 : ℝ) * (TwinJointGram.twinSites X).card by linarith) ha
  have hi := mul_le_mul_of_nonneg_left
    (show (2 : ℝ) * (TwinJointGram.twinSites X).card ≤
      deficit X (SilentPrimeTrace.height X) + 3 / 16 by linarith) ha
  constructor
  · intro hs
    apply lower_of_strict hx
    change S < a * _ at hs
    linarith
  · intro ht
    change S ≤ a * _
    linarith [rate_of_lower hx ht]

/-- On the exact boundary the linear signal must still pay the full
exponential curvature. This cannot be decided by its limit alone. -/
theorem endpoint_iff (X : ℕ) {T : ℝ} (hn : 0 < Ncount 0 T) :
    LowerTest X T ↔
      S / 4 * curvature X T < moment twin X silent T - S / 2 := by
  rw [lowerTest_iff, lower_exact X hn, div_mul_eq_mul_div]
  have hs := S_pos
  have e : 4 - 4 * moment twin X silent T / S + curvature X T < 2 ↔
      2 + curvature X T < 4 * moment twin X silent T / S := by
    constructor <;> intro h <;> linarith
  rw [e, lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem lower_iff_trace :
    (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, LowerTest X T) ↔
    ∃ᶠ X : ℕ in atTop, S / 2 < traceRate X ∨
      (traceRate X = S / 2 ∧ ∃ᶠ T : ℝ in atTop,
        S / 4 * curvature X T < moment twin X silent T - traceRate X) := by
  apply frequently_congr
  filter_upwards [traceRate_exact, eventually_ge_atTop 1] with X he hx
  rw [he]
  constructor
  · intro h
    rcases (rate_of_lower hx h).eq_or_lt with hEq | hlt
    · refine Or.inr ⟨hEq.symm,?_⟩
      rw [← hEq]
      exact (h.and_eventually eventually_count_pos).mono fun T ht =>
        (endpoint_iff X ht.2).mp ht.1
    · exact Or.inl hlt
  · rintro (h | ⟨heq,h⟩)
    · exact (lower_of_strict hx h).frequently
    · rw [heq] at h
      exact (h.and_eventually eventually_count_pos).mono fun T ht =>
        (endpoint_iff X ht.2).mpr ht.1

end RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent

run_cmd do
  for decl in [``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.lower_limit,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.relaxed_lower,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.traceCount_exact,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.lower_limit_trace,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.trace_bracket,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.lower_iff_trace] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
