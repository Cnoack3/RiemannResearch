import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SilentPrimeTrace
import RiemannResearch.Analysis.SilentPrimeTraceHeight
import RiemannResearch.Analysis.SilentDyadicTrace
import RiemannResearch.Analysis.SilentFirstTrace
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.TwinJointTail
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Signed Mellin observations and the unsigned endpoint count

Source: the user's question in the five-goal research program, note 385.
We treat the prescribed height X^5 and arbitrary tails of actual zeta ordinates.
Removing both endpoints of every fully occupied candidate site preserves
the signed packet at every real argument. The exact loss in the unsigned
count equals the optimal joint surplus on any tail.

The existence of arbitrarily large crossing blocks remains open.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.SilentPrimeTrace
open ActualZeroOrdinate CalibratedTwins TwinJointGram
open TiltedPrimeOrdinate.Silent

/-- On the two possible endpoint classes keep a prime precisely
when the other endpoint at its candidate site is composite. -/
def isolatedMask (n : ℕ) : ℝ :=
  if n % 6 = 5 then indicator n * (1 - indicator (n+2))
  else if n % 6 = 1 then indicator n * (1 - indicator (n-2)) else 0

def isolatedWeight (n : ℕ) : ℝ := isolatedMask n - isolatedMask (n+2)

private theorem isolated_values {n : ℕ} (hr : n % 6 = 5) :
    isolatedMask n = indicator n * (1 - indicator (n+2)) ∧
    isolatedMask (n+2) = indicator (n+2) * (1 - indicator n) := by
  have h : (n+2) % 6 = 1 := by omega
  simp [isolatedMask, hr, h]

/-- There is no positive overlap anywhere in the comparison mask. -/
theorem isolated_disjoint (n : ℕ) : isolatedMask n * isolatedMask (n+2) = 0 := by
  by_cases h : n % 6 = 5
  · rw [(isolated_values h).1, (isolated_values h).2]
    by_cases hp : n.Prime <;> simp [indicator, hp]
  · by_cases h' : n % 6 = 1
    · have h3 : (n+2) % 6 = 3 := by omega
      simp [isolatedMask, h3]
    · simp [isolatedMask, h, h']

theorem isolated_on_sites {X n : ℕ} (hn : n ∈ sites X) :
    isolatedWeight n = imbalance n ∧
    isolatedMask n + isolatedMask (n+2) = imbalance n ^ 2 := by
  obtain ⟨ha,hb⟩ := isolated_values (sites_mem hn).2.2
  unfold isolatedWeight imbalance
  rw [ha,hb]
  constructor
  · ring
  · by_cases hp : n.Prime <;> by_cases hq : (n+2).Prime <;>
      norm_num [indicator, hp, hq]

/-- Equality before taking a modulus, averaging or even sampling at zeros. -/
theorem isolated_packet (X : ℕ) (t : ℝ) :
    packet (sites X) isolatedWeight t = packet (sites X) imbalance t := by
  unfold packet
  refine sum_congr rfl fun n hn => ?_
  rw [(isolated_on_sites hn).1]

theorem isolated_power (X : ℕ) (T : ℝ) :
    powerSum (sites X) isolatedWeight T = powerSum (sites X) imbalance T := by
  unfold powerSum
  exact sum_congr rfl fun i _ => by rw [isolated_packet]

def isolatedDeficit (X : ℕ) (T : ℝ) : ℝ :=
  (∑ n ∈ sites X, (isolatedMask n + isolatedMask (n+2))) -
    powerSum (sites X) isolatedWeight T / (Ncount 0 T : ℝ)

/-- All the change is in the unsigned endpoint term, at every T. -/
theorem exact_deficit_gap {X : ℕ} (hx : 6 ≤ X) (T : ℝ) :
    deficit X T - isolatedDeficit X T = 2 * ((twinSites X).card : ℝ) := by
  have he : (∑ n ∈ sites X, (isolatedMask n + isolatedMask (n+2))) =
      ∑ n ∈ sites X, imbalance n ^ 2 :=
    sum_congr rfl fun _ hn => (isolated_on_sites hn).2
  rw [deficit, isolatedDeficit, isolated_power, he]
  linarith [endpoint_identity hx]

/-- The actual tail attains the exact gap at every prescribed height floor. -/
theorem gap_max {X : ℕ} (hx : 6 ≤ X) (T H : ℝ) :
    IsGreatest (attainable H X (mask 0) (mask 2))
      (deficit X T - isolatedDeficit X T) := by
  rw [exact_deficit_gap hx]
  have h := max_tail H X (mask 0) (mask 2)
  rwa [mask_entry_eq] at h

theorem isolated_max (X : ℕ) (H : ℝ) :
    IsGreatest (attainable H X isolatedMask (fun n => isolatedMask (n+2))) 0 := by
  have h := max_tail H X isolatedMask (fun n => isolatedMask (n+2))
  simpa only [entry, isolated_disjoint, sum_const_zero, mul_zero] using h

/-- The comparison trace is precisely the signed off-diagonal term. -/
theorem isolated_residual {X : ℕ} (hx : 6 ≤ X) {T : ℝ} (hn : 0 < Ncount 0 T) :
    isolatedDeficit X T = -(residual (sites X) imbalance T / (Ncount 0 T : ℝ)) := by
  linarith [exact_deficit_gap hx T, deficit_exact hx hn]

theorem isolated_error :
    ∀ᶠ X : ℕ in atTop, |isolatedDeficit X (height X)| ≤ 27 / Real.log X ^ 2 := by
  filter_upwards [error_log, eventually_ge_atTop 6] with X he hx
  rw [← exact_deficit_gap hx (height X), sub_sub_cancel] at he
  exact he

/-- The two possible ranges are separated by a fixed gap. -/
theorem trace_gap :
    ∀ᶠ X : ℕ in atTop,
      (3 / 16 < deficit X (height X) ↔ 0 < (twinSites X).card) ∧
      (deficit X (height X) ≤ 3 / 16 ∨ 29 / 16 ≤ deficit X (height X)) := by
  filter_upwards [eventually_recover] with X hx
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  by_cases hp : 0 < (twinSites X).card
  · have h1 : (1 : ℝ) ≤ (twinSites X).card := by
      exact_mod_cast (show 1 ≤ (twinSites X).card from hp)
    exact ⟨iff_of_true (by linarith) hp, Or.inr (by linarith)⟩
  · rw [show (twinSites X).card = 0 by omega, Nat.cast_zero, mul_zero, sub_zero] at hu
    exact ⟨iff_of_false (not_lt.mpr hu) hp, Or.inl hu⟩

/-- A crossing of the prescribed trace is eventually equivalent to a
positive surplus on any tail, with the floor chosen after the block. -/
theorem crossing_iff_tail :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℝ,
      3 / 16 < deficit X (height X) ↔
        ∃ w ∈ attainable H X (mask 0) (mask 2), 0 < w := by
  filter_upwards [trace_gap, eventually_ge_atTop 6] with X hx h6 H
  rw [hx.1]
  have h := gap_max h6 (height X) H
  rw [exact_deficit_gap h6] at h
  constructor
  · intro hp
    exact ⟨_, h.1, by positivity⟩
  · rintro ⟨w,hw,hp⟩
    have hpos := hp.trans_le (h.2 hw)
    by_contra! hz
    rw [show (twinSites X).card = 0 by omega, Nat.cast_zero, mul_zero] at hpos
    exact lt_irrefl _ hpos

/-- The strict inequality includes its correct quantifier over X. -/
theorem twins_iff_trace_crossing :
    Twins ↔ ∃ᶠ X : ℕ in atTop, 3 / 16 < deficit X (height X) := by
  have hc : Covers (fun X => Ioc X (2 * X)) :=
    Eventually.of_forall fun _ => ⟨fun _ hin => (mem_Ioc.mp hin).1,
      fun _ h₁ h₂ _ _ => mem_Ioc.mpr ⟨h₁,h₂⟩⟩
  rw [← count_iff hc]
  apply frequently_congr
  filter_upwards [trace_gap] with X hx
  exact hx.1.symm

/-- A single large twin forces a whole interval of robust crossings.
For A = ceil(p/2), every block with A ≤ X ≤ 2A-2 contains the start p. -/
theorem twins_iff_long_runs :
    Twins ↔ ∃ᶠ A : ℕ in atTop, ∀ X : ℕ, A ≤ X → X + 2 ≤ 2*A →
      29 / 16 ≤ deficit X (height X) := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := eventually_atTop.mp trace_gap
    apply frequently_atTop.mpr
    intro M
    obtain ⟨p,hp,h₁,h₂⟩ := h (2 * (B + M + 2))
    refine ⟨(p+1)/2, by omega, ?_⟩
    intro X hx hu
    have hk : 0 < (twinSites X).card :=
      card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,h₁,h₂⟩⟩
    have ht := hB X (by omega)
    exact ht.2.resolve_left (not_le.mpr (ht.1.mpr hk))
  · intro h
    apply twins_iff_trace_crossing.mpr
    refine (h.and_eventually (eventually_ge_atTop 2)).mono ?_
    rintro A ⟨ha,hA⟩
    exact lt_of_lt_of_le (by norm_num : (3:ℝ)/16 < 29/16) (ha A le_rfl (by omega))

private theorem error_vanishes :
    Tendsto (fun X : ℕ => (27:ℝ) / Real.log X ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using ((tendsto_inv_atTop_zero.comp h).const_mul (27 : ℝ))

/-- It suffices to beat a vanishing upper bound on the signed error. -/
theorem twins_iff_log_crossing :
    Twins ↔ ∃ᶠ X : ℕ in atTop, 27 / Real.log X ^ 2 < deficit X (height X) := by
  rw [twins_iff_trace_crossing]
  apply frequently_congr
  filter_upwards [trace_gap, error_log,
    error_vanishes.eventually_lt_const (by norm_num : (0:ℝ) < 3/16)] with X hx he hs
  constructor
  · exact fun hp => hs.trans hp
  · intro hp
    apply hx.1.mpr
    by_contra! hz
    rw [show (twinSites X).card = 0 by omega, Nat.cast_zero, mul_zero, sub_zero] at he
    exact hp.not_ge ((le_abs_self _).trans he)

/-- The negation is a concrete estimate for every sufficiently large block. -/
theorem no_twins_iff_vanishing :
    ¬ Twins ↔ Tendsto (fun X : ℕ => deficit X (height X)) atTop (𝓝 0) := by
  rw [twins_iff_trace_crossing, not_frequently]
  constructor
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [h, trace_gap, error_log,
        error_vanishes.eventually_lt_const (neg_pos.mpr hb)] with X hn hx he hl
      have hk := mt hx.1.mpr hn
      rw [show (twinSites X).card = 0 by omega, Nat.cast_zero, mul_zero, sub_zero] at he
      linarith [(abs_le.mp he).1]
    · intro b hb
      filter_upwards [h, trace_gap, error_log,
        error_vanishes.eventually_lt_const hb] with X hn hx he hl
      have hk := mt hx.1.mpr hn
      rw [show (twinSites X).card = 0 by omega, Nat.cast_zero, mul_zero, sub_zero] at he
      exact lt_of_le_of_lt ((le_abs_self _).trans he) hl
  · intro h
    exact (h.eventually_lt_const (by norm_num : (0:ℝ) < 3/16)).mono fun _ hx => not_lt.mpr hx.le

run_cmd do
  for decl in [``isolated_disjoint, ``isolated_on_sites, ``isolated_packet,
      ``isolated_power, ``exact_deficit_gap, ``gap_max, ``isolated_max, ``isolated_residual,
      ``isolated_error, ``trace_gap, ``crossing_iff_tail, ``twins_iff_trace_crossing,
      ``twins_iff_long_runs, ``twins_iff_log_crossing, ``no_twins_iff_vanishing] do
    for ax in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.SilentPrimeTrace
