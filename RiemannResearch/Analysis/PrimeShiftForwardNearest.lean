import RiemannResearch.Analysis.PrimeShiftForwardDyadic
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftGrid
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.PrimeShiftProgressions
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimorialProjection
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# One nearest tangent for the reversible energy

The input identities are those of PrimeShiftGrid. Choosing a nearest
integer controls the discarded square by one quarter of log squared.
Even in the allowed GRH range, cofinal positivity remains open.
-/
noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeShift.Reversible.Forward
open TwinPowerTransfer PrimorialProjection RiemannResearch.NumberTheory.GRHProgressions

def nearest (X : ℕ) : ℤ := ⌊drift X / Real.log X + 1 / 2⌋

theorem rounding {X : ℕ} (hx : 2 ≤ X) :
    (drift X - nearest X * Real.log X) ^ 2 ≤ Real.log X ^ 2 / 4 := by
  have hL := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
  have h1 : (nearest X : ℝ) ≤ drift X / Real.log X + 1 / 2 := Int.floor_le _
  have h2 : drift X / Real.log X + 1 / 2 < (nearest X : ℝ) + 1 := Int.lt_floor_add_one _
  have hl := (le_div_iff₀ hL).mp
    (show (nearest X : ℝ) - 1 / 2 ≤ drift X / Real.log X by linarith)
  have hu := (div_le_iff₀ hL).mp
    (show drift X / Real.log X ≤ (nearest X : ℝ) + 1 / 2 by linarith)
  have he : |drift X - nearest X * Real.log X| ≤ Real.log X / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,div_pow] at hs
  exact hs.trans (le_of_eq (by norm_num))

theorem nearest_allowed (grh : Goldbach.GRH) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 2 ≤ X → allowed c X (nearest X) := by
  obtain ⟨c,hc,hg⟩ := grh_squares grh
  refine ⟨c,hc,?_⟩
  intro X hx
  have hd : drift X ^ 2 ≤ 4 * X * tol c X 1 ^ 2 := by
    rw [drift_square (by omega)]
    exact mul_le_mul_of_nonneg_left
      (hg X 1 (by omega) (by omega) 1 (by norm_num)).2 (by positivity)
  unfold allowed
  nlinarith only [hd,rounding hx,sq_nonneg (Real.log X),
    sq_nonneg (2 * drift X - nearest X * Real.log X)]

theorem nearest_gap {B : ℝ} {X : ℕ} (hx : 2 ≤ X) (h : Exact B (2 * X + 2)) :
    (increment X = 0 → line B X (nearest X) ≤ 0) ∧
    (0 < increment X → 15 / 4 * Real.log X ^ 2 ≤ line B X (nearest X)) := by
  have h0 : 0 < X := by omega
  have he := line_exact h0 h (nearest X)
  obtain ⟨hl,hu⟩ := bracket hx
  constructor
  · intro hz
    have hw : W X ≤ 0 := by
      simpa only [high,hz,Nat.cast_zero,zero_mul,zero_div] using hu
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg X) hw,he,
      sq_nonneg (drift X - nearest X * Real.log X)]
  · intro hp
    have hi : (1:ℝ) ≤ increment X := by exact_mod_cast hp
    have hw := (div_le_iff₀ (by positivity : 0 < (X:ℝ))).mp
      (show (increment X : ℝ) * Real.log X ^ 2 / X ≤ W X from hl)
    nlinarith only [hw, mul_le_mul_of_nonneg_right hi (sq_nonneg (Real.log X)),rounding hx,he]

theorem nearest_comparison (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop,
      (1 / 4 < energy 2 j ↔ 0 < line B (2 ^ j) (nearest (2 ^ j))) := by
  obtain ⟨B,hB,he⟩ := actual_fourier rh
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  refine ⟨B,hB,?_⟩
  filter_upwards [eventual_tests rh 2 (by decide),eventually_ge_atTop (max M 2)] with j ht hj
  have hp : j < 2 ^ j := Nat.lt_two_pow_self
  have hx : 2 ≤ 2 ^ j := by omega
  have h := nearest_gap hx (hM (2 * 2 ^ j + 2) (by omega))
  rw [ht.1,delta]
  constructor
  · intro hi
    have hl := Real.log_pos (show (1 : ℝ) < ((2 ^ j : ℕ) : ℝ) by
      exact_mod_cast (show 1 < (2 : ℕ) ^ j by omega))
    exact lt_of_lt_of_le (by positivity) (h.2 hi)
  · intro hi
    by_contra! hz
    exact (not_lt.mpr (h.1 (Nat.eq_zero_of_le_zero hz))) hi

theorem nearest_divergence (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ (Tendsto (partialEnergy 2) atTop atTop ↔
      ∀ M : ℕ, ∃ j ≥ M, 0 < line B (2 ^ j) (nearest (2 ^ j))) := by
  obtain ⟨B,hB,h⟩ := nearest_comparison rh
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨B,hB,?_⟩
  rw [divergence_iff rh 2 (by decide), ← crossing_iff rh 2 (by decide)]
  constructor
  · intro ht M
    obtain ⟨j,hj,he⟩ := ht (max N M)
    exact ⟨j,(le_max_right N M).trans hj,(hN j ((le_max_left N M).trans hj)).mp he⟩
  · intro ht M
    obtain ⟨j,hj,he⟩ := ht (max N M)
    exact ⟨j,(le_max_right N M).trans hj,(hN j ((le_max_left N M).trans hj)).mpr he⟩

end RiemannResearch.Analysis.PrimeShift.Reversible.Forward
