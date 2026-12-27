import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftProgressions
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.PrimorialProjection
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A logarithmic grid at the scale of a single new pair

For modulus one the positive square left in the one-sided test is scalar.
Approximate it from below by affine tangents at multiples of log X.
The GRH progression estimate bounds the grid independently of any twin
counts. The cofinal positivity of one of these probes remains open.
Source: user-provided inverse Mellin and Fourier rigidity question.
-/
noncomputable section
open Finset Filter Zeta23
namespace RiemannResearch.Analysis.PrimeShift
open TwinPowerTransfer PrimorialProjection
open RiemannResearch.NumberTheory.GRHProgressions

def drift (X : ℕ) := Real.sqrt X * (err₀ X 1 0 + err₂ X 1 0)

def line (A : ℝ) (X : ℕ) (j : ℤ) : ℝ :=
  4 * X * lowerTest A X 1 + 2 * (j * Real.log X) * drift X - (j * Real.log X)^2

def allowed (c : ℝ) (X : ℕ) (j : ℤ) : Prop :=
  (j * Real.log X)^2 ≤ 8 * X * tol c X 1 ^ 2 + 2 * Real.log X ^ 2

def hit (A c : ℝ) (X : ℕ) : Prop :=
  ∃ j : ℤ, allowed c X j ∧ 3 * Real.log X ^ 2 < line A X j

theorem drift_square {X : ℕ} (hx : 0 < X) :
    drift X ^ 2 = 4 * X * squareCost X 1 1 := by
  have h (n : ℕ) : err₀ X 1 n + 1 * err₂ X 1 n =
      err₀ X 1 0 + err₂ X 1 0 := by
    have he : (n : ZMod 1) = ((0:ℕ):ZMod 1) := Subsingleton.elim _ _
    unfold err₀ err₂ PrimorialProjection.P model₀ model₂
    rw [he,one_mul]
  simp_rw [squareCost,h]
  rw [sum_const, card_block, nsmul_eq_mul, drift, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  <;> ring

theorem line_exact {A : ℝ} {X : ℕ} (hx : 0 < X) (h : Exact A (2 * X + 2)) (j : ℤ) :
    line A X j + (drift X - j * Real.log X)^2 = 4 * X * W X := by
  have hw := weighted_exact h
  rw [exact_split X 1, remainder_squares] at hw
  change comparison A X 1 + (squareCost X 1 1 - squareCost X 1 (-1)) = W X at hw
  rw [← hw, line, lowerTest]
  linear_combination drift_square hx

theorem grid_one {A c : ℝ} {X : ℕ} (hx : 2 ≤ X) (h : Exact A (2 * X + 2))
    (hc : squareCost X 1 1 ≤ tol c X 1 ^ 2) :
    (0 < increment X ↔ hit A c X) := by
  have hx' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have h0 : 0 < X := by omega
  have hL := Real.log_pos hx'
  obtain ⟨hl,hu⟩ := bracket hx
  constructor
  · intro hp
    let j : ℤ := ⌊drift X / Real.log X⌋
    have ha : (j:ℝ) * Real.log X ≤ drift X :=
      (le_div_iff₀ hL).mp (Int.floor_le _)
    have hb : drift X < ((j:ℝ)+1) * Real.log X :=
      (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
    have hh : (drift X - j * Real.log X)^2 < Real.log X ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    refine ⟨j,?_,?_⟩
    · have hd : drift X ^ 2 ≤ 4 * X * tol c X 1 ^ 2 := by
        rw [drift_square h0]
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      unfold allowed
      nlinarith only [hd,hh,sq_nonneg (2 * drift X - j * Real.log X)]
    · have hi : (1:ℝ) ≤ increment X := by exact_mod_cast hp
      have hW := (div_le_iff₀ (by positivity : 0 < (X:ℝ))).mp
        (show (increment X : ℝ) * Real.log X ^ 2 / X ≤ W X from hl)
      nlinarith only [hW, mul_le_mul_of_nonneg_right hi (sq_nonneg (Real.log X)),
        hh,line_exact h0 h j]
  · rintro ⟨j,_,hj⟩
    by_contra! hz
    have hw : W X ≤ 0 := by
      simpa only [high, Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_mul, zero_div] using hu
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg X) hw,
      hj, sq_nonneg (Real.log X), sq_nonneg (drift X - j * Real.log X), line_exact h0 h j]

theorem eventual_grid (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop, (0 < increment X ↔ hit A c X) := by
  obtain ⟨A,hA,he⟩ := actual_fourier rh
  obtain ⟨c,hc,hg⟩ := grh_squares grh
  obtain ⟨B,hB⟩ := eventually_atTop.1 he
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [eventually_ge_atTop (max B 2)] with X hX
  exact grid_one (by omega) (hB (2 * X + 2) (by omega))
    (hg X 1 (by omega) (by omega) 1 (by norm_num)).2

theorem grid_iff (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ((∀ k : ℕ, ∃ X : ℕ, k < (T X).rank) ↔
        ∀ M : ℕ, ∃ i ≥ M, hit A c (2^i)) := by
  obtain ⟨A,c,hA,hc,he⟩ := eventual_grid rh grh
  obtain ⟨B,hB⟩ := eventually_atTop.1 he
  refine ⟨A,c,hA,hc,?_⟩
  rw [unbounded_iff]
  constructor
  · intro h M
    obtain ⟨p,hp,ht⟩ := h (2^(max B M))
    let i := Nat.log 2 (p-1)
    have h2 := ht.1.two_le
    have hlo : 2^i ≤ p-1 := Nat.pow_log_le_self 2 (by omega)
    have hhi : p-1 < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hi : max B M ≤ i := by
      by_contra! hn
      have hs := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ max B M by omega)
      omega
    have hb := (le_max_left B M).trans hi
    refine ⟨i,(le_max_right B M).trans hi,(hB _ (hb.trans (Nat.lt_two_pow_self).le)).mp ?_⟩
    rw [increment_count]
    apply card_pos.mpr
    rw [pow_succ, Nat.mul_comm] at hhi
    exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,ht⟩⟩
  · intro h N
    obtain ⟨i,hi,hh⟩ := h (max B N)
    have hb := ((le_max_left B N).trans hi).trans (Nat.lt_two_pow_self).le
    have hp := (hB _ hb).mpr hh
    rw [increment_count] at hp
    obtain ⟨p,hp⟩ := card_pos.mp hp
    obtain ⟨hw,ht⟩ := mem_filter.mp hp
    exact ⟨p,lt_trans (((le_max_right B N).trans hi).trans_lt Nat.lt_two_pow_self)
      (mem_Ioc.mp hw).1,ht⟩

end RiemannResearch.Analysis.PrimeShift
