import RiemannResearch.Analysis.PrimePhaseDirectedPassage

open scoped BigOperators
open RiemannResearch.Analysis.PrimePhasePassage

namespace RiemannResearch.Analysis.PrimePhaseKMT

/-- A fixed signed selection of three of the four scalar channels. Apply
twice to the same channel arrays to control both marks on one realization. -/
theorem passage_error_of_channel_prefix_error {n : ℕ} (hn : 0 < n)
    (w v : Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (hv : ∀ i, Continuous (v i)) {a b : ℝ} (hab : a ≤ b)
    (X Y : Fin n → Fin 4 → ℝ → ℝ) (ch : Fin 3 → Fin 4)
    (s : Fin 3 → ℝ) (e : Fin n → Fin 4 → ℝ)
    (hs : ∀ j, |s j| ≤ 1)
    (hrep : ∀ i t, w i t - v i t = ∑ j, s j * (X i (ch j) t - Y i (ch j) t))
    (hprefix : ∀ i c t, t ∈ Set.Icc a b → |X i c t - Y i c t| ≤ e i c) :
    |passage w a b - passage v a b| ≤ 2 * ∑ i, ∑ j, e i (ch j) := by
  apply passage_stability hn w v hw hv hab (fun i => ∑ j, e i (ch j))
  intro i t ht
  rw [hrep]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hs j) (abs_nonneg _)).trans
    (by simpa only [one_mul] using hprefix i (ch j) t ht)

/-- info: 'RiemannResearch.Analysis.PrimePhaseKMT.passage_error_of_channel_prefix_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_error_of_channel_prefix_error

end RiemannResearch.Analysis.PrimePhaseKMT
