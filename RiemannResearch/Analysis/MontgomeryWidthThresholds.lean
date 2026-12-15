import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import Mathlib.Tactic

/-!
# Why strict coefficient bounds enter the width recurrence

These examples are abstract error profiles only. Neither profile is
claimed to arise from zeta ordinates or from any point process.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.MontgomeryWidthLoss

theorem positive_edge (k : ℝ) :
    Balance (fun _ r => min r 1) (fun _ => 8 / 3) k ∧
      ¬ Vanishing (surplus (fun _ r => min r 1)) := by
  constructor
  · intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hh (x : ℝ) (hx : 0 < x) : 0 < min x 1 := lt_min hx one_pos
    apply Eventually.of_forall
    intro T
    simp only [surplus, shortfall, max_eq_left (hh _ hr).le,
      max_eq_left (hh (2 * q) (by positivity)).le, max_eq_left (hh (4 * q) (by positivity)).le,
      max_eq_right (neg_nonpos.mpr (hh _ hr).le),
      max_eq_right (neg_nonpos.mpr (hh (2 * q) (by positivity)).le),
      max_eq_right (neg_nonpos.mpr (hh (4 * q) (by positivity)).le)]
    have h₂ := min_le_min (show (q:ℝ) ≤ 2 * (q:ℝ) by linarith only [hr])
      (show (1:ℝ) ≤ 1 from le_rfl)
    have h₄ := min_le_min (show (q:ℝ) ≤ 4 * (q:ℝ) by linarith only [hr])
      (show (1:ℝ) ≤ 1 from le_rfl)
    linarith
  · intro h
    obtain ⟨T, hT⟩ := (h 1 one_pos (1 / 2) (by norm_num)).exists
    norm_num [surplus] at hT

theorem negative_edge (b : ℝ → ℝ) :
    Balance (fun _ r => -min (r^4) 1) b 288 ∧
      ¬ Vanishing (shortfall (fun _ r => -min (r^4) 1)) := by
  constructor
  · intro q _ ε he
    have hh (x : ℝ) : 0 ≤ min (x^4) 1 := le_min (by positivity) zero_le_one
    have hu (x : ℝ) : 2 * min ((2 * x)^4) 1 + min ((4 * x)^4) 1 ≤ 288 * min (x^4) 1 := by
      rcases le_total (x^4) 1 with h|h
      · rw [min_eq_left h]
        linarith only [min_le_left ((2 * x)^4) (1:ℝ), min_le_left ((4 * x)^4) (1:ℝ)]
      · rw [min_eq_right h]
        linarith only [min_le_right ((2 * x)^4) (1:ℝ), min_le_right ((4 * x)^4) (1:ℝ)]
    apply Eventually.of_forall
    intro T
    simp only [surplus, shortfall, neg_neg, max_eq_left (hh _),
      max_eq_right (neg_nonpos.mpr (hh _))]
    linarith only [hu q, he]
  · intro h
    obtain ⟨T, hT⟩ := (h 1 one_pos (1 / 2) (by norm_num)).exists
    norm_num [shortfall] at hT

end RiemannResearch.Analysis.MontgomeryWidthLoss
