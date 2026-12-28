import RiemannResearch.Analysis.StationaryHeights
import RiemannResearch.Analysis.SelectedGlobal
import RiemannResearch.Analysis.SignedIntegral
import RiemannResearch.Analysis.StationaryCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform and selected rounding schedules

The original and corrected uniform estimates each use a single cutoff
for every block through Y. The selected real heights are established
separately for the two original signals in a given block.
-/
noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.SharpStationary
open StationaryTwinAnchors SelectedRecovery

private theorem rounding_budget {K : ℝ} (hk : 0 < K) (T₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D d T : ℝ, 1 ≤ D → d ≤ D → C * D ≤ T →
      T₀ ≤ T ∧ 4 * D ≤ T ∧ K * d / T < 1 / 2 := by
  let C := max (max 4 T₀) (2 * K + 1)
  have h₁ : max 4 T₀ ≤ C := le_max_left _ _
  have h₂ : 2 * K + 1 ≤ C := le_max_right _ _
  have h₄ : 4 ≤ C := (le_max_left _ _).trans h₁
  have hc : 0 < C := by linarith
  refine ⟨C, hc, ?_⟩
  intro D d T hD hd hT
  have hD0 : 0 < D := by linarith
  have hct := (le_mul_of_one_le_right hc.le hD).trans hT
  refine ⟨((le_max_right _ _).trans h₁).trans hct,
    (mul_le_mul_of_nonneg_right h₄ hD0.le).trans hT, ?_⟩
  rw [div_lt_iff₀ (hc.trans_le hct)]
  linarith only [mul_le_mul_of_nonneg_left hd hk.le,
    mul_lt_mul_of_pos_right (show 2 * K < C by linarith) hD0, hT]

private theorem product_mono {X Y : ℕ} (hx : 3 ≤ X) (hxy : X ≤ Y) :
    (X : ℝ) * scale X ≤ (Y : ℝ) * scale Y :=
  mul_le_mul (by exact_mod_cast hxy) (scale_mono hx hxy) (scale_pos hx).le (Nat.cast_nonneg _)

/-- All uncorrected lag-zero counts are recovered at every sufficiently
large multiple of Y²/log Y, uniformly for the blocks through Y. -/
theorem sharp_round (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y X : ℕ, 3 ≤ X → X ≤ Y → ∀ T : ℝ,
      C * Y * scale Y ≤ T → Correct X T := by
  obtain ⟨K, hk, hs⟩ := uniform_sharp rh
  obtain ⟨T₀, ht₀⟩ := eventually_atTop.mp hs
  obtain ⟨C, hc, hbudget⟩ := rounding_budget hk T₀
  refine ⟨C, hc, ?_⟩
  intro Y X hx hxy T hT
  have hy := hx.trans hxy
  have hy1 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hyD : (Y : ℝ) ≤ Y * scale Y :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (scale_one hy)
  rw [mul_assoc] at hT
  obtain ⟨ht, hD, he⟩ := hbudget _ _ T (hy1.trans hyD) (product_mono hx hxy) hT
  have hxT : (X : ℝ) ≤ T := by
    have hxr : (X : ℝ) ≤ Y := by exact_mod_cast hxy
    linarith
  rw [← mul_assoc] at he
  exact (ht₀ T ht X hx hxT).1.correct he

/-- With the pair kernel subtracted, Y²/log² Y suffices simultaneously. -/
theorem corrected_round (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y X : ℕ, 3 ≤ X → X ≤ Y → ∀ T : ℝ,
      C * (scale Y)^2 ≤ T → Corrected X T (bias T) := by
  obtain ⟨K, hk, hs⟩ := uniform_sharp rh
  obtain ⟨T₀, ht₀⟩ := eventually_atTop.mp hs
  obtain ⟨C, hc, hbudget⟩ := rounding_budget hk T₀
  refine ⟨C, hc, ?_⟩
  intro Y X hx hxy T hT
  have hy := hx.trans hxy
  have hsize : 1 ≤ (scale Y)^2 ∧ (Y : ℝ) ≤ 4 * (scale Y)^2 :=
    SelectedRecovery.size_bounds hy
  have hm := pow_le_pow_left₀ (scale_pos hx).le (scale_mono hx hxy) 2
  obtain ⟨ht, hD, he⟩ := hbudget _ _ T hsize.1 hm hT
  have hxT : (X : ℝ) ≤ T :=
    (show (X : ℝ) ≤ Y by exact_mod_cast hxy).trans (hsize.2.trans hD)
  exact (ht₀ T ht X hx hxT).2.correct he

/-- At the common quadratic height the errors of both original signals
are bounded by K/log Y for all lags and all blocks through Y. -/
theorem quadratic_rate (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 3 ≤ X → X ≤ Y →
      Close X ((Y : ℝ)^2) (K / L Y) := by
  obtain ⟨K, hk, hs⟩ := uniform_sharp rh
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hs
  refine ⟨K, hk, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop T₀)] with Y hY
  intro X hx hxy
  have hy := hx.trans hxy
  have hy1 : (3 : ℝ) ≤ Y := by exact_mod_cast hy
  have hy2 : (Y : ℝ) ≤ (Y : ℝ)^2 := by nlinarith
  have hxT := (show (X : ℝ) ≤ Y by exact_mod_cast hxy).trans hy2
  refine (h₀ _ (hY.trans hy2) X hx hxT).1.mono ?_
  have hl : 0 < L Y := zero_lt_one.trans_le (log_one hy)
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < (Y : ℝ)^2) hl]
  calc
    _ = K * ((X : ℝ) * scale X) * L Y := by ring
    _ ≤ K * ((Y : ℝ) * scale Y) * L Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (product_mono hx hxy) hk.le) hl.le
    _ = K * (Y : ℝ)^2 := by rw [mul_assoc K, mul_assoc (Y : ℝ), scale_mul hy, sq]

/-- Each original real signal rounds correctly at some height in the shorter
window. The two witnesses may differ. -/
theorem selected_round (rh : RiemannHypothesis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 3 ≤ X → ∀ U : ℝ, C * (scale X)^2 ≤ U →
      (∃ t ∈ Set.Icc U (2 * U), round (measured X 0 t).re = (TwinDelta.delta X : ℤ)) ∧
      (∃ t ∈ Set.Icc U (2 * U), round (paired X 0 t).re = (TwinDelta.delta X : ℤ)) := by
  obtain ⟨A, _, ha⟩ := both_support
  obtain ⟨B, _, hb⟩ := SelectedRecovery.integral_bound rh
  exact global_both_separate (A := A) (D := A) (B := B) rh
    (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) hb

/-- info: 'RiemannResearch.Analysis.SharpStationary.sharp_round' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_round

/-- info: 'RiemannResearch.Analysis.SharpStationary.corrected_round' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corrected_round

/-- info: 'RiemannResearch.Analysis.SharpStationary.quadratic_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_rate

/-- info: 'RiemannResearch.Analysis.SharpStationary.selected_round' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected_round

end RiemannResearch.Analysis.SharpStationary
