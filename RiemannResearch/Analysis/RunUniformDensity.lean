import RiemannResearch.Analysis.RunExceptionalSlopes
import RiemannResearch.Analysis.RunTransfer

/-!
# Uniformly small exceptional fractions on long intervals

A separate eventual assertion for each fixed slope suffices. First choose
a finite range of slopes at the desired accuracy. Their individual starting
thresholds can then be absorbed by one finite prefix, uniformly in the
starting index of the interval.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns

/-- The fraction of hits tends to zero uniformly in the interval start. -/
def UniformNegligible (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a L : ℕ, N ≤ L → runFraction P a L < ε

private theorem fraction_le_prefix {P Q : ℕ → Prop} {A : ℕ}
    (h : ∀ n : ℕ, A ≤ n → P n → Q n) (a L : ℕ) :
    runFraction P a L ≤ (A : ℝ) / (L : ℝ) + runFraction Q a L := by
  classical
  let S := (Finset.range (a + L)).filter (fun n => a ≤ n ∧ P n)
  let T := (Finset.range (a + L)).filter (fun n => a ≤ n ∧ Q n)
  have hs : S ⊆ Finset.range A ∪ T := by
    intro n hn
    obtain ⟨hi, ha, hp⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    rcases lt_or_ge n A with hl | hu
    · exact Or.inl (Finset.mem_range.mpr hl)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, ha, h n hu hp⟩)
  have hc : runCount P a L ≤ A + runCount Q a L := by
    have hb := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at hb
    exact hb
  unfold runFraction
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg L)

/-- No uniform convergence rate in the unbounded slope parameter is used. -/
theorem uniform_of_fixed {p : ℕ → ℝ → Prop}
    (h : ∀ j : ℕ, 4 ≤ j → ∀ᶠ t : ℝ in atTop, ¬ p j t) :
    UniformNegligible (fun n => p (runSlope n) (runCenter n)) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨J, N, hN⟩ := few_slopes (ε / 2) hhalf
  have hfixed : ∀ᶠ n : ℕ in atTop,
      ∀ j : ↥(Finset.Icc 4 J), ¬ p j.1 (runCenter n) :=
    Filter.eventually_all.mpr fun j =>
      runCenter_tendsto.eventually (h j.1 (Finset.mem_Icc.mp j.2).1)
  obtain ⟨A, hA⟩ := eventually_atTop.mp hfixed
  have hlarge (n : ℕ) (hn : A ≤ n) (hp : p (runSlope n) (runCenter n)) :
      J < runSlope n := by
    by_contra! hle
    exact hA n hn ⟨runSlope n, Finset.mem_Icc.mpr ⟨runSlope_ge n, hle⟩⟩ hp
  have hlim : Tendsto (fun L : ℕ => (A : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (A : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_lt_const hhalf)
  refine ⟨max N M, ?_⟩
  intro a L hL
  have he := add_lt_add (hM L ((le_max_right N M).trans hL))
    (hN a L ((le_max_left N M).trans hL))
  rw [add_halves] at he
  exact (fraction_le_prefix (P := fun n => p (runSlope n) (runCenter n))
    (Q := fun n => J < runSlope n) hlarge a L).trans_lt he

/-- A uniform exceptional-density estimate supplies arbitrarily long
intervals with no exceptions. -/
theorem UniformNegligible.longRuns {P : ℕ → Prop} (h : UniformNegligible P) :
    LongRuns (fun n => ¬ P n) := by
  apply longRuns_iff_sparse_intervals.mpr
  intro ε hε A K
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨A, K + N + 1, le_rfl, by omega, hN A _ (by omega)⟩

#print axioms uniform_of_fixed
#print axioms UniformNegligible.longRuns

end RiemannResearch.Analysis.PrimeRuns
