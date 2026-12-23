import RiemannResearch.Analysis.PrimeHaarCoefficients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two cuts of a weighted Haar row

Subtract the two prefix response vectors before squaring. Only cuts in a
common block contribute a cross term at that level. Compare the interval
cancellation in Xiao, Wang and Gehrke, arXiv:0909.5530, Appendix B.
This deterministic calculation uses no noise law.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.PrimeHaarSegment
open PrimeHaarPrefix PrimeHaarCoefficients

private theorem offBlock (h k j : ℕ) (hh : 0 < h) (hne : k / (h + h) ≠ j) :
    tent (j * (h + h)) h k = 0 := by
  have hp : 0 < h + h := by omega
  by_contra hn
  unfold tent at hn
  apply hne
  apply Nat.le_antisymm
  · apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
    omega
  · rw [Nat.le_div_iff_mul_le hp]
    omega

/-- Product of the two unscaled tent heights in the same block, zero elsewhere. -/
def common (b h k l : ℕ) : ℝ :=
  let j := k / (h + h)
  if j < b ∧ j = l / (h + h) then
    (tent (j * (h + h)) h k : ℝ) * (tent (j * (h + h)) h l : ℝ)
  else 0

theorem level_cross (w : ℕ → ℝ) (b h k l : ℕ) (hh : 0 < h) :
    (∑ j ∈ range b, response w b h k j * response w b h l j) =
      (w b)^2 / (2 * (h : ℝ)) * common b h k l := by
  let i := k / (h + h)
  have hz (j : ℕ) (hj : j ∈ range b) (hne : j ≠ i) :
      response w b h k j * response w b h l j = 0 := by
    rw [response_eq w b h k j (mem_range.mp hj), offBlock h k j hh (Ne.symm hne)]
    simp
  unfold common
  change _ = (w b)^2 / (2 * (h : ℝ)) * (if i < b ∧ i = l / (h + h) then
      (tent (i * (h + h)) h k : ℝ) * (tent (i * (h + h)) h l : ℝ) else 0)
  by_cases hi : i < b
  · rw [sum_eq_single_of_mem i (mem_range.mpr hi) hz,
      response_eq w b h k i hi, response_eq w b h l i hi]
    by_cases he : i = l / (h + h)
    · rw [if_pos ⟨hi, he⟩, mul_mul_mul_comm, ← pow_two, div_pow,
        Real.sq_sqrt (by positivity)]
    · have hn : ¬ (i < b ∧ i = l / (h + h)) := fun e => he e.2
      rw [if_neg hn, offBlock h l i hh (Ne.symm he)]
      simp
  · have hn : ¬ (i < b ∧ i = l / (h + h)) := fun e => hi e.1
    rw [if_neg hn, mul_zero]
    exact sum_eq_zero fun j hj => hz j hj (fun e => hi (e ▸ mem_range.mp hj))

def segmentDetails (w : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 0
  | n + 1, b, k, l =>
    (∑ j ∈ range b, (response w b (2^n) l j - response w b (2^n) k j)^2) +
      segmentDetails w n (b + b) k l

def crossDetails (w : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 0
  | n + 1, b, k, l =>
    (w b)^2 / (2 * ((2^n : ℕ) : ℝ)) * common b (2^n) k l +
      crossDetails w n (b + b) k l

private theorem polar (w : ℕ → ℝ) (n b k l : ℕ) :
    segmentDetails w n b k l =
      details w n b k + details w n b l - 2 * crossDetails w n b k l := by
  induction n generalizing b with
  | zero => simp [segmentDetails, details, crossDetails]
  | succ n ih =>
    rw [segmentDetails, details, details, crossDetails, ih,
      ← level_cross w b (2^n) k l (by positivity)]
    have he (x y : ℝ) : (y - x)^2 = x^2 + y^2 - 2 * (x * y) := by ring
    simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    ring

def dc (w : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ _i ∈ range k, w 1 / Real.sqrt ((2 : ℝ)^n)

def segment (w : ℕ → ℝ) (n k l : ℕ) : ℝ :=
  (dc w n l - dc w n k)^2 + segmentDetails w n 1 k l

/-- Signed polarization with the constant mode and all common blocks retained. -/
theorem segment_eq (w : ℕ → ℝ) (n k l : ℕ) :
    segment w n k l = energy w n k + energy w n l -
      2 * (dc w n k * dc w n l + crossDetails w n 1 k l) := by
  rw [segment, polar, energy, energy]
  unfold dc
  ring

theorem segment_cost (w : ℕ → ℝ) (K : ℝ) (hw : ∀ b : ℕ, 0 < b → (w b)^2 = K * b)
    (n k l : ℕ) (hk : k ≤ 2^n) (hl : l ≤ 2^n) :
    segment w n k l = K * (2 : ℝ)^n *
      (PrimeHaarEnergy.cost n (k / (2 : ℝ)^n) + PrimeHaarEnergy.cost n (l / (2 : ℝ)^n)) -
      2 * (K * (k : ℝ) * l / (2 : ℝ)^n + crossDetails w n 1 k l) := by
  have he : dc w n k * dc w n l = K * (k : ℝ) * l / (2 : ℝ)^n := by
    simp only [dc, sum_const, card_range, nsmul_eq_mul]
    rw [mul_mul_mul_comm, ← pow_two, div_pow, Real.sq_sqrt (by positivity),
      hw 1 (by decide), Nat.cast_one]
    ring
  rw [segment_eq, he, energy_eq w K hw n k hk, energy_eq w K hw n l hl]
  ring

/--
info: 'RiemannResearch.Analysis.PrimeHaarSegment.segment_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms segment_cost

end RiemannResearch.Analysis.PrimeHaarSegment
