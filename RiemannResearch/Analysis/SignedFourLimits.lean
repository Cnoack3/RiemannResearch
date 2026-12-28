import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.TwinDivisorLimits
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The signed correction and the four limits, pp. 23–24

Source: Prime powers, zeta ordinates and the twin-prime surplus, equation (6).
Separate the two leakage terms, then compare both residuals at scale X.
The coarse limits use the existing TwinDivisorLimits results. The second-order
comparison uses an exact finite center. TwinDivisorCenter evaluates this
center by partial summation.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer LogarithmicPrimePairs CalibratedTwins
open RiemannResearch.NumberTheory.GRHProgressions

def startLoss (X : ℕ) : ℝ :=
  ∑ n ∈ block X, if ¬n.Prime ∧ (n + 2).Prime then Λ n * Λ (n + 2) else 0

def endLoss (X : ℕ) : ℝ :=
  ∑ n ∈ block X, if (n + 2).Prime then 0 else Λ n * Λ (n + 2)

theorem losses (X : ℕ) :
    leakage X = startLoss X + endLoss X ∧ 0 ≤ startLoss X ∧ 0 ≤ endLoss X := by
  constructor
  · rw [leakage, raw, primeOnlyBlock, startLoss, endLoss, block,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Prime <;> by_cases k : (n + 2).Prime <;> simp [h,k]
  · constructor <;> apply sum_nonneg <;> intro n _ <;> split <;>
      first | exact le_rfl | exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

theorem split_gaps {X D : ℕ} (hd : D ≤ X + 1) :
    large X D - compositeLarge X D = primeOnlyBlock X (2 * X) 2 + startLoss X ∧
    compositeLarge X D - charge X (Ioc D (X + 1)) = endLoss X := by
  have h : large X D - compositeLarge X D = primeOnlyBlock X (2 * X) 2 + startLoss X := by
    rw [deleted_exact hd, primeOnlyBlock, startLoss, block, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases a : n.Prime <;> by_cases b : (n + 2).Prime <;> simp [a,b]
  exact ⟨h, by linarith only [h, large_exact hd, (losses X).1]⟩

theorem composite_correction {X : ℕ} (hd : cutoff X ≤ X + 1) :
    large X (cutoff X) - compositeLarge X (cutoff X) - startLoss X =
      correctedSurplus X := by
  rw [correctedSurplus_exact hd, (split_gaps hd).1, add_sub_cancel_right]

theorem four_limits (grh : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun X => lower C X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun X => large X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun X => compositeLarge X (cutoff X) / size X) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun X => charge X (Ioc (cutoff X) (X + 1)) / size X) atTop (𝓝 (1/2:ℝ)) :=
  ⟨lower_limit hc, large_limit grh, composite_limit grh, proper_limit grh⟩

def properMass (X : ℕ) := charge X (Ioc (cutoff X) (X + 1))
def compMass (X : ℕ) := compositeLarge X (cutoff X)

theorem gap_sublinear :
    Tendsto (fun X : ℕ => (compMass X - properMass X) / X) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) leakage_zero
  · filter_upwards [cutoff_le] with X hd
    rw [compMass, properMass, (split_gaps (hd.1.trans (Nat.le_succ _))).2]
    exact div_nonneg (losses X).2.2 (Nat.cast_nonneg X)
  · filter_upwards [cutoff_le] with X hd
    rw [compMass, properMass, (split_gaps (hd.1.trans (Nat.le_succ _))).2, (losses X).1]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (losses X).2.1) (Nat.cast_nonneg X)

/-- Restore the measured total and the short-divisor budget in the lower bound. -/
def restore (C : ℝ) (X : ℕ) :=
  total X - ((X : ℝ) - PrimorialProjection.progressionBudget C X 1) * Real.log X +
    cost C X (cutoff X)

def deficit (C : ℝ) (V : ℕ → ℝ) (X : ℕ) :=
  restore C X - (V X - lower C X (cutoff X))

theorem proper_deficit (C : ℝ) (X : ℕ) : deficit C properMass X = measured X := by
  unfold deficit restore properMass lower measured
  ring

theorem comp_deficit (C : ℝ) {X : ℕ} (hd : cutoff X ≤ X + 1) :
    deficit C compMass X = correctedSurplus X + signedError X (cutoff X) + startLoss X := by
  have hh : compMass X - properMass X = endLoss X := (split_gaps hd).2
  have hp := proper_deficit C X
  unfold deficit at hp ⊢
  unfold correctedSurplus
  linarith only [hh, hp, (losses X).1]

theorem tp06_iff_comp (C : ℝ) :
    Twins ↔ ∃ᶠ X : ℕ in atTop,
      compMass X - lower C X (cutoff X) <
        restore C X - signedError X (cutoff X) - startLoss X := by
  rw [show Twins ↔ ∃ᶠ X : ℕ in atTop, signedError X (cutoff X) + leakage X < measured X
    from tp06_iff_corrected_positive]
  have key : ∀ᶠ X : ℕ in atTop,
      signedError X (cutoff X) + leakage X < measured X ↔
      compMass X - lower C X (cutoff X) <
        restore C X - signedError X (cutoff X) - startLoss X := by
    filter_upwards [cutoff_le] with X hd
    have he := comp_deficit C (hd.1.trans (Nat.le_succ _))
    unfold deficit correctedSurplus at he
    constructor <;> intro h <;> linarith only [he,h]
  exact ⟨fun h => (h.and_eventually key).mono fun _ hx => hx.2.mp hx.1,
         fun h => (h.and_eventually key).mono fun _ hx => hx.2.mpr hx.1⟩

theorem deficit_error (grh : Goldbach.GRH) (C : ℝ) {V : ℕ → ℝ}
    (hv : V = properMass ∨ V = compMass) :
    Tendsto (fun X : ℕ => (deficit C V X - primeOnlyBlock X (2 * X) 2) / X)
      atTop (𝓝 0) := by
  rcases hv with rfl | rfl
  · simpa only [proper_deficit] using (show
      Tendsto (fun X : ℕ => (measured X - primeOnlyBlock X (2 * X) 2) / X)
      atTop (𝓝 0) from measured_limit grh)
  · have h := (measured_limit grh).sub gap_sublinear
    rw [sub_zero] at h
    refine h.congr fun X => ?_
    rw [← proper_deficit C X, ← sub_div]
    unfold deficit
    ring

theorem deficit_iff (grh : Goldbach.GRH) (C a : ℝ) {V : ℕ → ℝ}
    (hv : V = properMass ∨ V = compMass) :
    Tendsto (fun X : ℕ => deficit C V X / X) atTop (𝓝 a) ↔
    Tendsto (fun X : ℕ => onePair X * (count (block X) : ℝ)) atTop (𝓝 a) := by
  rw [← raw_count_iff a, asymptotic_iff a]
  have he := deficit_error grh C hv
  constructor
  · intro h
    simpa only [sub_div, sub_sub_cancel, sub_zero] using h.sub he
  · intro h
    simpa only [sub_div, sub_add_cancel, zero_add] using he.add h

theorem centered_limit_iff (grh : Goldbach.GRH) {C b : ℝ} (a : ℝ)
    (hb : Tendsto (fun X : ℕ => restore C X / X) atTop (𝓝 b)) {V : ℕ → ℝ}
    (hv : V = properMass ∨ V = compMass) :
    Tendsto (fun X : ℕ => (V X - lower C X (cutoff X)) / X) atTop (𝓝 (b - a)) ↔
    Tendsto (fun X : ℕ => onePair X * (count (block X) : ℝ)) atTop (𝓝 a) := by
  rw [← deficit_iff grh C a hv]
  constructor
  · intro h
    simpa only [deficit, sub_div, sub_sub_cancel] using hb.sub h
  · intro h
    simpa only [deficit, sub_div, sub_sub_cancel] using hb.sub h

run_cmd do
  for decl in [``losses, ``split_gaps, ``composite_correction, ``four_limits, ``gap_sublinear,
      ``proper_deficit, ``comp_deficit, ``tp06_iff_comp, ``deficit_error,
      ``deficit_iff, ``centered_limit_iff] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
