import Lean.Util.CollectAxioms
import RiemannResearch.RH.LocalGram
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Local Mellin inversion and the signed shift-two statistic

Source: GramFredholmWindow.md, section 6. Each window has width m + 3.
The sum runs over anchors first, and then over every possible left
displacement. Zero padding implements the two clipped ends. The mixed
term is retained with its sign at every finite cutoff.
-/

open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.MellinTwinResidual
noncomputable section
open CalibratedTwins TiltedPrimeOrdinate TwinPowerTransfer PrimeTupleCountLaws
open RiemannResearch.RH.Pareto.ResidueMellin.LocalGram

def nodes (n m : ℕ) (r : Fin (m + 1)) (i : Fin (m + 3)) : ℕ := n - r.val + i.val

def center (n m : ℕ) (r : Fin (m + 1)) : ℝ :=
  ((n - r.val : ℕ) : ℝ) + ((m : ℝ) + 2) / 2

def padded (X : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℂ :=
  if X < j ∧ j ≤ 2 * X+2 then (a j : ℂ) else 0

def recoverRow (X n m : ℕ) (r : Fin (m + 1)) (a : ℕ → ℝ) :=
  readout (center n m r) (nodes n m r) (padded X a ∘ nodes n m r)

def recoveredPair (X n m : ℕ) (r : Fin (m + 1)) (a b : ℕ → ℝ) : ℝ :=
  (recoverRow X n m r a ⟨r.val, by omega⟩).re *
    (recoverRow X n m r b ⟨r.val+2, by omega⟩).re

def gramCorr (X m : ℕ) (a b : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Ioc X (2 * X), (∑ r : Fin (m + 1), recoveredPair X n m r a b) /
    ((m : ℝ)+1)) / X

theorem recoverRow_eq (X n m : ℕ) (r : Fin (m + 1)) (a : ℕ → ℝ) (hn : m < n) :
    recoverRow X n m r a = padded X a ∘ nodes n m r := by
  apply recover
  · unfold center
    positivity
  · intro i
    unfold nodes
    omega
  · intro i j he
    exact Fin.ext (Nat.add_left_cancel he)

theorem pair_exact {X n m : ℕ} (hm : m ≤ X) (hn : n ∈ Ioc X (2 * X))
    (r : Fin (m + 1)) (a b : ℕ → ℝ) :
    recoveredPair X n m r a b = a n * b (n + 2) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have h := hm.trans_lt hl
  have h₁ : n - r.val + r.val = n := by omega
  have h₂ : n - r.val + (r.val + 2) = n + 2 := by omega
  simp only [recoveredPair, recoverRow_eq X n m r _ h, Function.comp_apply, nodes, h₁, h₂,
    padded, if_pos (show X < n ∧ n ≤ 2 * X+2 by omega),
    if_pos (show X < n + 2 ∧ n + 2 ≤ 2 * X+2 by omega), Complex.ofReal_re]

theorem gram_exact {X m : ℕ} (hm : m ≤ X) (a b : ℕ → ℝ) :
    gramCorr X m a b = corr X a b := by
  unfold gramCorr corr
  congr 1
  refine sum_congr rfl fun n hn => ?_
  simp only [pair_exact hm hn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity : (m : ℝ)+1 ≠ 0)

def signedGram (X m : ℕ) (g : ℕ → ℝ) :=
  gramCorr X m (primeWeight X - g) (primeWeight X - g)

def singleTerm (X : ℕ) (g : ℕ → ℝ) :=
  corr X (primeWeight X) g + corr X g (primeWeight X) - corr X g g

theorem signed_exact {X m : ℕ} (hm : m ≤ X) (g : ℕ → ℝ) :
    signedGram X m g + singleTerm X g = rate twin X := by
  rw [signedGram, gram_exact hm, residual_exact, singleTerm]
  ring

theorem signed_count {X m : ℕ} (hm : m ≤ X) (g : ℕ → ℝ) :
    signedGram X m g + singleTerm X g = onePair X * count (block X) := by
  rw [signed_exact hm, twin_rate]
  rfl

theorem infinite_iff_crossing (m : ℕ → ℕ) (hm : ∀ᶠ X in atTop, m X ≤ X)
    (g : ℕ → ℕ → ℝ) :
    Twins ↔ ∃ᶠ X in atTop, -singleTerm X (g X) < signedGram X (m X) (g X) := by
  rw [positive_iff g]
  have eq : ∀ᶠ X in atTop, (0 < detector X (g X) ↔
      -singleTerm X (g X) < signedGram X (m X) (g X)) := by
    filter_upwards [hm] with X h
    rw [detector_exact, ← signed_count h]
    constructor <;> intro ha <;> linarith
  exact ⟨fun h => (h.and_eventually eq).mono fun _ p => p.2.mp p.1,
    fun h => (h.and_eventually eq).mono fun _ p => p.2.mpr p.1⟩

theorem half_unit {X m : ℕ} (hx : 1 < X) (hm : m ≤ X) (g : ℕ → ℝ) {z : ℝ}
    (hz : |z - signedGram X m g| < onePair X / 2) :
    onePair X / 2 < z + singleTerm X g ↔ 0 < count (block X) := by
  apply half_test hx g
  rw [detector_exact, ← signed_count hm, add_sub_add_right_eq_sub]
  exact hz

theorem hl_iff_zero (m : ℕ → ℕ) (hm : ∀ᶠ X in atTop, m X ≤ X)
    (g : ℕ → ℕ → ℝ)
    (h : Tendsto (fun X => singleTerm X (g X)) atTop (𝓝 (tupleSingularSeries twin))) :
    HardyLittlewood twin ↔ Tendsto (fun X => signedGram X (m X) (g X)) atTop (𝓝 0) := by
  unfold HardyLittlewood
  constructor
  · intro hr
    have he := hr.sub h
    rw [sub_self] at he
    apply he.congr'
    filter_upwards [hm] with X hx
    exact sub_eq_of_eq_add (signed_exact hx (g X)).symm
  · intro hr
    have he := hr.add h
    rw [zero_add] at he
    apply he.congr'
    filter_upwards [hm] with X hx
    exact signed_exact hx (g X)

end
end RiemannResearch.Analysis.MellinTwinResidual


run_cmd do
  for decl in [``RiemannResearch.Analysis.MellinTwinResidual.recoverRow_eq,
      ``RiemannResearch.Analysis.MellinTwinResidual.pair_exact,
      ``RiemannResearch.Analysis.MellinTwinResidual.gram_exact,
      ``RiemannResearch.Analysis.MellinTwinResidual.signed_exact,
      ``RiemannResearch.Analysis.MellinTwinResidual.signed_count,
      ``RiemannResearch.Analysis.MellinTwinResidual.infinite_iff_crossing,
      ``RiemannResearch.Analysis.MellinTwinResidual.half_unit,
      ``RiemannResearch.Analysis.MellinTwinResidual.hl_iff_zero] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
