import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SilentLowerPassage
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The allowance for one twin in a silent block

Source: the user's question about taking the allowance down to four in
the negative silent test. A margin fixed before the height limit can be
arbitrarily small, provided it is positive and below a single pair's
contribution. The existence of such passages cofinally remains open.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent
open TwinJointGram CalibratedTwins

def pairDrop (X : ℕ) : ℝ := 4 / S * (Real.log X ^ 2 / X)

theorem limit_by_count {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (lowerExcess X) atTop (𝓝 (4 - pairDrop X * (twinSites X).card)) := by
  simpa only [twin_rate, pairDrop, twinSites, mul_assoc] using lower_limit hx

/-- The margin is fixed with X. This works for every interior margin,
including half of one pair's drop. -/
theorem one_pair {X : ℕ} (hx : 1 ≤ X) {δ : ℝ} (hd : 0 < δ) (hs : δ < pairDrop X) :
    ∀ᶠ T : ℝ in atTop, lowerExcess X T < 4 - δ ↔ 0 < (twinSites X).card := by
  have h := limit_by_count hx
  by_cases hp : 0 < (twinSites X).card
  · have hone : (1 : ℝ) ≤ (twinSites X).card := by
      exact_mod_cast (show 1 ≤ (twinSites X).card from hp)
    have ht := hs.trans_le (le_mul_of_one_le_right (hd.trans hs).le hone)
    filter_upwards [h.eventually_lt_const (sub_lt_sub_left ht 4)] with T hT
    exact iff_of_true hT hp
  · rw [show (twinSites X).card = 0 by omega, Nat.cast_zero, mul_zero, sub_zero] at h
    filter_upwards [(tendsto_order.mp h).1 _ (sub_lt_self 4 hd)] with T hT
    exact iff_of_false (not_lt.mpr hT.le) hp

theorem one_pair_frequently {X : ℕ} (hx : 1 ≤ X) {δ : ℝ}
    (hd : 0 < δ) (hs : δ < pairDrop X) :
    (∃ᶠ T : ℝ in atTop, lowerExcess X T < 4 - δ) ↔ 0 < (twinSites X).card := by
  constructor
  · intro h
    obtain ⟨T,ht,he⟩ := (h.and_eventually (one_pair hx hd hs)).exists
    exact he.mp ht
  · intro h
    exact ((one_pair hx hd hs).mono fun _ he => he.mpr h).frequently

theorem twins_iff_margin {δ : ℕ → ℝ}
    (hδ : ∀ᶠ X in atTop, 0 < δ X ∧ δ X < pairDrop X) :
    Twins ↔ ∃ᶠ X in atTop, ∃ᶠ T in atTop, lowerExcess X T < 4 - δ X := by
  have hc : Covers (fun X => Ioc X (2 * X)) :=
    Eventually.of_forall fun _ => ⟨fun _ hin => (mem_Ioc.mp hin).1,
      fun _ h₁ h₂ _ _ => mem_Ioc.mpr ⟨h₁,h₂⟩⟩
  rw [← count_iff hc]
  apply frequently_congr
  filter_upwards [hδ, eventually_ge_atTop 1] with X hd hx
  exact (one_pair_frequently hx hd.1 hd.2).symm

/-- The drop 1/X avoids needing a numerical value of the singular series. -/
theorem twins_iff_reciprocal :
    Twins ↔ ∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, lowerExcess X T < 4 - 1 / X := by
  apply twins_iff_margin (δ := fun X => 1 / (X : ℝ))
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (S + 1), eventually_ge_atTop (2 : ℕ)] with X h hx
  change S + 1 ≤ Real.log (X : ℝ) at h
  have hS := S_pos
  have hx' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  refine ⟨by positivity, ?_⟩
  unfold pairDrop
  field_simp
  nlinarith [sq_nonneg (Real.log (X : ℝ) - 1)]

end RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent

run_cmd do
  for decl in [``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.twins_iff_margin,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.twins_iff_reciprocal] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
