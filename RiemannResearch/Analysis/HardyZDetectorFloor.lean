import RiemannResearch.Analysis.HardyZRegularMesh
import RiemannResearch.Analysis.CriticalProportionClosedWindow
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Mult

/-!
# Unconditional floor and the remaining slope estimate

The numerical floor transports the existing cumulative Theorem D.
The upper endpoint missing from the grid costs at most one simple root.
The sharp density question is separated from convergence at fixed height.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

private theorem absorb_one {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ ε * (Ncount 0 T : ℝ) := by
  let c := 1 / (2 * Real.pi) / 2
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 / (2 * Real.pi) := half_lt_self (by positivity)
  filter_upwards [eventually_count_ge_log_of_lt hc', Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 / (ε * c))] with T hn hl ht
  have ht' : 0 ≤ T := le_trans (by positivity) ht
  have hx := (div_le_iff₀ (by positivity : 0 < ε * c)).mp ht
  apply le_trans _ (mul_le_mul_of_nonneg_left hn he.le)
  linarith only [hx, mul_le_mul_of_nonneg_left hl (mul_nonneg (mul_nonneg he.le hc.le) ht')]

/-- The height is chosen before the resolution. -/
theorem regular_floor_of_cumulative {p κ : ℝ}
    (h : ∀ ε > 0, ∃ U : ℝ, ∀ T ≥ U, (p - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T)
    (hκ : κ < p) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      κ * (Ncount 0 T : ℝ) ≤ regularHits T n := by
  let ε := (p - κ) / 2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨U, hu⟩ := h ε he
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop U, absorb_one he] with T ht hU hN
  filter_upwards [regular_recovery ht] with n hn
  have hp := hu T hU
  rw [← simpleCount_N0simple] at hp
  have hi : (simpleCriticalCount T : ℝ) ≤ (interiorRows T).card + (1 : ℝ) := by
    exact_mod_cast interiorRows_bound T
  rw [hn]
  unfold ε at hp hN
  linarith only [hp, hi, hN]

/-- The height is chosen before the resolution. -/
theorem regular_floor {κ : ℝ} (hκ : κ < ThmD.HD 1) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      κ * (Ncount 0 T : ℝ) ≤ regularHits T n :=
  regular_floor_of_cumulative ThmD.thmD₀_simple_mult_cumulative hκ

theorem regular_floor_decimal :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      0.67250070367941 * (Ncount 0 T : ℝ) ≤ regularHits T n :=
  regular_floor montgomeryTaylor_fraction_gt_67250070367941

def RegularLower : Prop := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ T : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
    (1 - ε) * (Ncount 0 T : ℝ) ≤ regularHits T n

def SlopeLower : Prop := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ T : ℝ in atTop, ∃ (W : Weight) (B : ℝ), 0 < B ∧
    B ^ 2 * ((1 - ε) * (Ncount 0 T : ℝ)) ≤ W.slopeMass B T

theorem density_of_slopeLower (h : SlopeLower) : SimpleDensity := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h ((1 - a) / 2) (by linarith), eventually_count_pos] with T ht hn
    obtain ⟨W, B, hb, he⟩ := ht
    have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
    apply (lt_div_iff₀ hp).mpr
    apply (mul_lt_mul_of_pos_right (show a < 1 - (1 - a) / 2 by linarith) hp).trans_le
    exact le_of_mul_le_mul_left (he.trans (W.mass_le B T)) (sq_pos_of_pos hb)
  · intro b hb
    filter_upwards [eventually_count_pos] with T hn
    have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
    have hm := (simpleCriticalCount_le_criticalLineCount T).trans (criticalLineCount_le_count T)
    exact lt_of_le_of_lt ((div_le_one hp).mpr (by exact_mod_cast hm)) hb

theorem regularLower_of_density (h : SimpleDensity) : RegularLower := by
  intro ε he
  have hh := (tendsto_order.mp h).1 (1 - ε / 2) (by linarith)
  filter_upwards [hh, eventually_count_pos, eventually_gt_atTop 1,
    absorb_one (show 0 < ε / 2 by positivity)] with T h₁ hn ht h₂
  filter_upwards [regular_recovery ht] with n he
  have h₃ := (lt_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < Ncount 0 T)).mp h₁
  have hi : (simpleCriticalCount T : ℝ) ≤ (interiorRows T).card + (1 : ℝ) := by
    exact_mod_cast interiorRows_bound T
  rw [he]
  linarith only [hi, h₂, h₃]

theorem slopeLower_of_regular (h : RegularLower) : SlopeLower := by
  intro ε he
  filter_upwards [h ε he, eventually_gt_atTop 1] with T ht hp
  obtain ⟨n, hn, hh⟩ := (ht.and (regular_recovery hp)).exists
  obtain ⟨B, hb, hm⟩ := raw_cap T
  refine ⟨raw, B, hb, ?_⟩
  rw [hh] at hn
  rw [hm T le_rfl, ← simpleRows_card]
  exact mul_le_mul_of_nonneg_left (hn.trans (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.erase_subset _ _)))) (sq_nonneg _)

theorem simple_iff_slope : SimpleDensity ↔ SlopeLower :=
  ⟨fun h => slopeLower_of_regular (regularLower_of_density h), density_of_slopeLower⟩

theorem simple_iff_regular : SimpleDensity ↔ RegularLower :=
  ⟨regularLower_of_density, fun h => density_of_slopeLower (slopeLower_of_regular h)⟩

theorem density_of_regular (h : RegularLower) :
    SimpleDensity ∧ Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have hs := simple_iff_regular.mpr h
  exact ⟨hs, (simpleCriticalDensity_iff_criticalDensity_and_nonsimpleCritical.mp hs).1⟩

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.regular_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms regular_floor

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.regular_floor_decimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms regular_floor_decimal

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.simple_iff_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_slope

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.simple_iff_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_regular

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.density_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_of_regular

end RiemannResearch.Analysis.CriticalSignDetector
