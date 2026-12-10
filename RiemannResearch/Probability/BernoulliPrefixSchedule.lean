import RiemannResearch.Probability.BernoulliFiniteSelection

/-! # The finite prefix of an arbitrary Bernoulli occupation schedule
Cutting off the weights before forming the finite selected set gives exactly
the distribution of the first N bits of the original law. Summability of the
original weights is unnecessary.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace RiemannResearch.Probability.FiniteSelection
open RiemannResearch.Probability.DPP

def finiteSchedule (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (N : ℕ) : Schedule where
  weight j := if j<N then p j else 0
  bounds j := by split_ifs <;> first | exact hp j | exact ⟨le_rfl,zero_le_one⟩
  summable := summable_of_ne_finset_zero (s := Finset.range N) (fun j hj => by
    have hn : ¬ j<N := fun e => hj (Finset.mem_range.mpr e)
    simp [hn])

private theorem prefix_pattern {N : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range N) :
    (prefixSelection N ⁻¹' {s}) = {x : Bits | ∀ j : Fin N, x j.val = decide (j.val ∈ s)} := by
  ext x
  change prefixSelection N x = s ↔ ∀ j : Fin N, x j.val = decide (j.val ∈ s)
  constructor
  · intro he j
    by_cases hj : j.val ∈ s
    · have hmem : j.val ∈ prefixSelection N x := he.symm ▸ hj
      simpa [hj] using (Finset.mem_filter.mp hmem).2
    · have hmem : j.val ∉ prefixSelection N x := he.symm ▸ hj
      have hx : x j.val ≠ true := fun ht => hmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,ht⟩)
      cases h : x j.val <;> simp_all
  · intro he
    ext j
    by_cases hj : j<N
    · have h := he ⟨j,hj⟩
      change x j = decide (j ∈ s) at h
      simp [prefixSelection,hj,h]
    · have hj' : j ∉ s := fun hmem => hj (Finset.mem_range.mp (hs hmem))
      simp [prefixSelection,hj,hj']

/-- All measurable events in the selected prefix depend on its first N weights alone. -/
theorem prefix_law_congr {p q : ℕ → ℝ} (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (hq : ∀ j, q j ∈ Icc (0:ℝ) 1)
    (N : ℕ) (hprefix : ∀ j<N, p j=q j) :
    (diagonalLaw p hp).map (prefixSelection N) = (diagonalLaw q hq).map (prefixSelection N) := by
  classical
  have hone (s : Finset ℕ) :
      diagonalLaw p hp (prefixSelection N ⁻¹' {s}) = diagonalLaw q hq (prefixSelection N ⁻¹' {s}) := by
    by_cases hs : s ⊆ Finset.range N
    · let e : Fin N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
      let S := Finset.univ.filter (fun j : Fin N => j.val ∈ s)
      have he : prefixSelection N ⁻¹' {s} = {x : Bits | ∀ i : Fin N, x (e i) = decide (i ∈ S)} := by
        rw [prefix_pattern s hs]
        simp [S,e]
      rw [he]
      apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [diagonalLaw_configuration p hp e S,diagonalLaw_configuration q hq e S]
      exact Finset.prod_congr rfl fun j _ => by
        change (if j ∈ S then p j.val else 1-p j.val) = if j ∈ S then q j.val else 1-q j.val
        rw [hprefix j.val j.isLt]
    · have he : prefixSelection N ⁻¹' {s} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        change prefixSelection N x=s at hx
        exact hs (hx ▸ Finset.filter_subset _ _)
      rw [he,measure_empty,measure_empty]
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply (measurable_prefix N) hE,Measure.map_apply (measurable_prefix N) hE]
  have hsing (s : Finset ℕ) (_ : s ∈ E) : MeasurableSet (prefixSelection N ⁻¹' {s}) :=
    (measurable_prefix N) (measurableSet_singleton s)
  rw [← tsum_measure_preimage_singleton (μ := diagonalLaw p hp) E.to_countable hsing,
    ← tsum_measure_preimage_singleton (μ := diagonalLaw q hq) E.to_countable hsing]
  exact tsum_congr fun s => hone s.val

/-- Exact equality between the global finite-selection provider at the cut
weights and the spatial mixture's finite-prefix selector. -/
theorem finiteSchedule_modes (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (N : ℕ) :
    modes (finiteSchedule p hp N) = (diagonalLaw p hp).map (prefixSelection N) := by
  let b := finiteSchedule p hp N
  have htail (j : ℕ) : b.weight (j+N)=0 := if_neg (by omega)
  have hzero : diagonalLaw b.weight b.bounds (tailHit N) = 0 := by
    apply le_antisymm ((tailHit_le b N).trans ?_) zero_le
    simp_rw [htail]
    simp
  have hae : ∀ᵐ x ∂diagonalLaw b.weight b.bounds, x ∉ tailHit N := by
    apply ae_iff.mpr
    simpa using hzero
  calc
    _ = (diagonalLaw b.weight b.bounds).map (prefixSelection N) := Measure.map_congr (hae.mono fun _ hx => selected_eq_prefix hx)
    _ = _ := prefix_law_congr b.bounds hp N (fun j hj => if_pos hj)

end RiemannResearch.Probability.FiniteSelection
