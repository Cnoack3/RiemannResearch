import RiemannResearch.Analysis.TwinDivisorLimits
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# The signed surplus test for Mixed TP-06

The exact target is a prime p above every bound with p + 2 prime.
We retain both the signed progression error and the prime-power leakage.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer CalibratedTwins LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

/-- Both corrections are essential at single-pair resolution. -/
def correctedSurplus (X : ℕ) : ℝ :=
  measured X - (signedError X (cutoff X) + leakage X)

theorem correctedSurplus_exact {X : ℕ} (hd : cutoff X ≤ X + 1) :
    correctedSurplus X = primeOnlyBlock X (2 * X) 2 := by
  unfold correctedSurplus
  linarith only [measured_exact hd]

/-- Empty blocks give zero. A single pair already contributes at least log² X. -/
theorem correctedSurplus_gap {X : ℕ} (hx : 2 ≤ X) (hd : cutoff X ≤ X + 1) :
    (count (block X) = 0 ∧ correctedSurplus X = 0) ∨
    (0 < count (block X) ∧ (Real.log X)^2 ≤ correctedSurplus X) := by
  rw [correctedSurplus_exact hd]
  have hx' : (0 : ℝ) < X := by exact_mod_cast (lt_trans Nat.zero_lt_one (show 1 < X from hx))
  obtain ⟨hl, hu⟩ := primeOnly_count_squeeze (show 1 < X from hx)
  rcases (count (block X)).eq_zero_or_pos with hz | hp
  · left
    refine ⟨hz, ?_⟩
    rw [hz, Nat.cast_zero, mul_zero] at hl
    rw [hz, Nat.cast_zero, mul_zero, mul_zero] at hu
    exact (div_eq_zero_iff.mp (le_antisymm hu hl)).resolve_right hx'.ne'
  · right
    refine ⟨hp, ?_⟩
    have hc : (1 : ℝ) ≤ count (block X) := by exact_mod_cast (Nat.succ_le_of_lt hp)
    have key : (Real.log X)^2 / X ≤ primeOnlyBlock X (2 * X) 2 / X :=
      (le_mul_of_one_le_right (by positivity : 0 ≤ (Real.log X)^2 / X) hc).trans hl
    exact (div_le_div_iff_of_pos_right hx').mp key

theorem tp06_iff_corrected_positive :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ (p + 2).Prime) ↔
      ∃ᶠ X : ℕ in atTop, signedError X (cutoff X) + leakage X < measured X := by
  have step (X : ℕ) (hx : 2 ≤ X) (hd : cutoff X ≤ X) :
      0 < count (block X) ↔ signedError X (cutoff X) + leakage X < measured X := by
    rw [← charge_hit hx (hd.trans (Nat.le_succ _)), measured, large_signed]
    constructor <;> intro h <;> linarith only [h]
  change Twins ↔ _
  rw [← count_iff block_covers]
  constructor
  · intro h
    exact (h.and_eventually (cutoff_le.and (eventually_ge_atTop 2))).mono
      fun X x => (step X x.2.2 x.2.1.1).mp x.1
  · intro h
    exact (h.and_eventually (cutoff_le.and (eventually_ge_atTop 2))).mono
      fun X x => (step X x.2.2 x.2.1.1).mpr x.1

/-- Under failure of TP-06 the signed surplus is identically zero on a tail. -/
theorem correctedSurplus_zero_of_not_twins (h : ¬ Twins) :
    ∀ᶠ X : ℕ in atTop, correctedSurplus X = 0 := by
  have h0 : ∀ᶠ X : ℕ in atTop, ¬ 0 < count (block X) :=
    not_frequently.mp (fun hfreq => h ((count_iff block_covers).mp hfreq))
  filter_upwards [h0, cutoff_le, eventually_ge_atTop (2 : ℕ)] with X hn hd hx
  exact ((correctedSurplus_gap hx (hd.1.trans (Nat.le_succ _))).resolve_right
    (fun hh => hn hh.1)).2

/-- Infinitude is equivalent to escaping every eventual logarithmic upper bound.
There are no analytic assumptions in either direction. -/
theorem tp06_iff_no_log_envelope :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ (p + 2).Prime) ↔
      ¬ ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, correctedSurplus X ≤ C * Real.log X := by
  change Twins ↔ _
  constructor
  · rintro h ⟨C, hC⟩
    have hf := (count_iff block_covers).mpr h
    obtain ⟨X, hp, hb, hd, hx, ht⟩ := (hf.and_eventually
      (hC.and (cutoff_le.and ((eventually_ge_atTop (2 : ℕ)).and
        (log_top.eventually (eventually_gt_atTop (max C 0))))))).exists
    change max C 0 < Real.log X at ht
    have hi := ((correctedSurplus_gap hx (hd.1.trans (Nat.le_succ _))).resolve_left
      (fun hh => hp.ne' hh.1)).2
    have hs := mul_lt_mul_of_pos_right ((le_max_left C 0).trans_lt ht)
      ((le_max_right C 0).trans_lt ht)
    rw [← pow_two] at hs
    exact (not_lt_of_ge (hi.trans hb)) hs
  · intro h
    by_contra hn
    apply h
    refine ⟨0, ?_⟩
    filter_upwards [correctedSurplus_zero_of_not_twins hn] with X he
    rw [he, zero_mul]

#print axioms correctedSurplus_exact
#print axioms correctedSurplus_gap
#print axioms tp06_iff_corrected_positive
#print axioms correctedSurplus_zero_of_not_twins
#print axioms tp06_iff_no_log_envelope

run_cmd do
  for decl in [``correctedSurplus_exact,
      ``correctedSurplus_gap,
      ``tp06_iff_corrected_positive,
      ``correctedSurplus_zero_of_not_twins,
      ``tp06_iff_no_log_envelope] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
end
