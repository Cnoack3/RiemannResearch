import RiemannResearch.RH.PrimeAiryUniformConvergence
import RiemannResearch.RH.LegalTailMeanCapacityDilation
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.PrimeAirySquareRate
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.Analysis.PrimeMomentBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The prime-square correction through the clipped logarithm

Source: Noack, Prime phases and the Airy sheet, eq. (8), and Prime Airy
Confinement, eq. (1). We retain the finite cutoff in the actual deficit.
The error bound is required only at the single center under discussion.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.RH.Pareto.PrimePowerSchur

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

private theorem clip_log_error {d x e : ℝ} (hx : 0 ≤ x) (he : |d - x| ≤ e) :
    |Real.log (1 + max d 0) - x| ≤ e + x ^ 2 := by
  let y := max d 0
  have hy : 0 ≤ y := le_max_right _ _
  have h := abs_le.mp he
  have he' := (abs_nonneg _).trans he
  have hl : Real.log (1 + y) ≤ y := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+y by positivity)]
  have hu : y ≤ x + e := max_le (by linarith) (by positivity)
  let z := min x y
  have hz : 0 ≤ z := le_min hx hy
  have hm : x - e ≤ z := le_min (by linarith) (le_trans (by linarith : x-e ≤ d)
    (le_max_left _ _))
  have hz' : 1 + z > 0 := by positivity
  have hlog : z - z ^ 2 ≤ Real.log (1+y) := by
    refine le_trans ?_ (Real.log_le_log hz' (add_le_add le_rfl (min_le_right x y)))
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hz')
    rw [le_sub_comm, ← one_div, div_le_iff₀ hz']
    nlinarith [pow_nonneg hz 3]
  have hh := pow_le_pow_left₀ hz (show z ≤ x from min_le_left _ _) 2
  change |Real.log (1+y) - x| ≤ _
  rw [abs_le]
  constructor <;> linarith [sq_nonneg x]

def squareRatio (s : ℕ) : ℝ := testRadius s / ((s : ℝ) - 1/2)

/-- The geometric bound on the normalized deficit is separated from taking
the positive part and log. -/
theorem height_square_error {s : ℕ} (hs : 3 ≤ s) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ, |deficit s ((s:ℝ)-1/2) k - 1/2| ≤
      C * (((s:ℝ)-1/2)/squareOuterRadius s)^(k+1)) :
    ∃ κ : ℝ, 0 < κ ∧ κ < squareRatio s ∧ ∀ j : ℕ, 0 < j →
      |height s j - (-(j:ℝ)^(2/3:ℝ) + 1/2 * squareRatio s ^ j)| ≤
        (C + 1/4) * κ ^ j := by
  let b := (s:ℝ)-1/2
  let q := b / squareOuterRadius s
  let t := squareRatio s
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < b := by unfold b; linarith
  have ho : b < squareOuterRadius s := (squareOuterRadius_bounds hs).1
  have hq : 0 < q := div_pos hb (hb.trans ho)
  have hq' : q < 1 := (div_lt_one (hb.trans ho)).mpr ho
  have hr : 0 < (s:ℝ)^2-s := by nlinarith
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hr) hb
  have ht' : t < 1 := (div_lt_one hb).mpr
    ((Real.sqrt_lt hr.le hb.le).mpr (by unfold b; nlinarith))
  let κ := max (q*t) (t^2)
  refine ⟨κ, lt_of_lt_of_le (mul_pos hq ht) (le_max_left _ _),
    max_lt (by nlinarith) (by nlinarith), ?_⟩
  intro j hj
  have hd : deficit s (testRadius s) (j-1) = deficit s b (j-1) * t^j := by
    unfold deficit
    rw [Nat.sub_add_cancel hj, mul_assoc, ← mul_pow]
    have hbt : b * t = testRadius s := by
      change b * (testRadius s / b) = _
      field_simp
    rw [hbt]
  have he : |deficit s (testRadius s) (j-1) - 1/2 * t^j| ≤ C * (q*t)^j := by
    have hh := h (j-1)
    rw [Nat.sub_add_cancel hj] at hh
    rw [hd, ← sub_mul, abs_mul, abs_of_pos (pow_pos ht _), mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (pow_pos ht _).le
  rw [height, signal, if_neg hj.ne', show ∀ a u v : ℝ, a - u - (-u + v) = a - v by
    intros; ring]
  refine (clip_log_error (by positivity) he).trans ?_
  rw [add_mul C, mul_pow (1/2 : ℝ), ← pow_mul, Nat.mul_comm j 2, pow_mul]
  rw [show (1/2:ℝ)^2 = 1/4 by norm_num]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hq ht).le (le_max_left _ _) j) hC)
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg t) (le_max_right _ _) j) (by norm_num))

/-- Under a cofinal arithmetic bound the explicit prime-square estimate
transfers to every center. This does not establish the cofinal bound. -/
theorem square_correction_of_cofinal
    (h : ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ Confined s) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ < squareRatio s ∧ ∀ j : ℕ, 0 < j →
      |height s j - (-(j:ℝ)^(2/3:ℝ) + 1/2 * squareRatio s ^ j)| ≤ C * κ ^ j := by
  have hr := normalizedLegalTailMeanCapacity_iSup_eq_one_iff_RH.mp
    (capacity_of_cofinal_confinement h)
  obtain ⟨C,hC,hb⟩ := deficit_square_rate_RH hr hs
  obtain ⟨κ,hκ,hκ',he⟩ := height_square_error hs hC hb
  exact ⟨C + 1/4, κ, by positivity, hκ, hκ', he⟩

#print axioms square_correction_of_cofinal
end RiemannResearch.RH.Burnol.PrimeAiryGrid
