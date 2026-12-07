import RiemannResearch.Analysis.DyadicPrimeGapHorizontalLimit
import RiemannResearch.RH.CountableZetaDetector
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Nonzero singleton tests outside a countable set of cutoff heights

Fix a countable family of unfolded gaps. A pair of physical ordinates can
realize a particular nonzero gap at only one positive cutoff height for the
dyadic logarithmic unfolding. The signed singleton reading consequently
vanishes at all sufficiently high cutoffs outside one countable set, for
every nonzero member of the family simultaneously. The theorem retains the
original distinct-label counting convention.
-/

noncomputable section
open Set MeasureTheory Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode
open ActualZeroOrdinate

private theorem solved_singleton_height {T d x : ℝ} (ht : 0 < T) (hx : x ≠ 0)
    (he : scale T * d = x) : 2 * Real.pi * Real.exp (2 * Real.pi * x / d) = T := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hd : d ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact hx he.symm
  have hl : Real.log (T / (2 * Real.pi)) = 2 * Real.pi * x / d := by
    apply (eq_div_iff hd).2
    unfold scale at he
    field_simp [Real.pi_ne_zero] at he
    linarith only [he]
  rw [← hl, Real.exp_log (div_pos ht hp)]
  field_simp [Real.pi_ne_zero]

/-- One countable exceptional set in the cutoff variable works for a whole
countable family of nonzero singleton gap tests. -/
theorem singleton_tests_off_countable_heights (S : Set ℝ) (hS : S.Countable) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ T ∉ E, 2 * Real.pi < T →
      ∀ x ∈ S, x ≠ 0 → actualIntervalMean T x x = 0 ∧ horizontalMean T x x = 0 := by
  classical
  let Z : Set ℂ := {z | IsNontrivialZero z}
  let f : ℝ × (ℂ × ℂ) → ℝ := fun v =>
    2 * Real.pi * Real.exp (2 * Real.pi * v.1 / (v.2.1.im - v.2.2.im))
  let E := f '' (S ×ˢ (Z ×ˢ Z))
  have hZ : Z.Countable := RiemannResearch.RH.zeta_strip_zeros_countable
  refine ⟨E, (hS.prod (hZ.prod hZ)).image f, ?_⟩
  intro T hTE ht x hx hx0
  have ht0 : 0 < T := (by positivity : 0 < 2 * Real.pi).trans ht
  have hzero (i : ℕ) (hi : i ∈ ranks T) (j : ℕ) (hj : j ∈ (ranks T).erase i) :
      weight T x x i j = 0 := by
    obtain ⟨ci,hci⟩ := mem_chronologicalList.mp (cutoffOrdinate_mem ((mem_ranks_iff ht0.le).mp hi).1)
    obtain ⟨cj,hcj⟩ := mem_chronologicalList.mp
      (cutoffOrdinate_mem ((mem_ranks_iff ht0.le).mp (Finset.mem_of_mem_erase hj)).1)
    have he : ¬ (x ≤ scale T * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i) ∧
        scale T * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i) ≤ x) := by
      intro hh
      apply hTE
      refine ⟨(x, cj.1.1, ci.1.1), ⟨hx, (mem_cutoff.mp cj.1.2).1, (mem_cutoff.mp ci.1.2).1⟩, ?_⟩
      change 2 * Real.pi * Real.exp (2 * Real.pi * x / (copyOrdinate (2*T) cj - copyOrdinate (2*T) ci)) = T
      rw [hci,hcj]
      exact solved_singleton_height ht0 hx0 (le_antisymm hh.2 hh.1)
    simp only [weight, if_neg he]
  have ha : actualIntervalMean T x x = 0 := by
    unfold actualIntervalMean
    rw [Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (hzero i hi)), zero_div]
  refine ⟨ha, ?_⟩
  by_cases hn : (signedRanks T).Nonempty
  · have hs := actual_zeroMode_edge_split (l := x) (r := x) ht le_rfl hn
    have hself : selfWeight x x = 0 := if_neg (fun h => hx0 (le_antisymm h.1 h.2))
    have hsm : smoothEdgeMean T x x = 0 := by simp [smoothEdgeMean, anchorMean]
    rw [ha,hsm,hself,add_zero,sub_zero] at hs
    exact hs.symm
  · simp [horizontalMean, anchorMean, Finset.not_nonempty_iff_eq_empty.mp hn]

theorem singleton_tests_ae_height (S : Set ℝ) (hS : S.Countable) :
    ∀ᵐ T : ℝ ∂volume, 2 * Real.pi < T →
      ∀ x ∈ S, x ≠ 0 → actualIntervalMean T x x = 0 ∧ horizontalMean T x x = 0 := by
  obtain ⟨E,hE,h⟩ := singleton_tests_off_countable_heights S hS
  filter_upwards [hE.ae_notMem volume] with T hT
  exact h T hT

theorem singleton_tests_frequently (S : Set ℝ) (hS : S.Countable) :
    ∃ᶠ T : ℝ in atTop, ∀ x ∈ S, x ≠ 0 →
      actualIntervalMean T x x = 0 ∧ horizontalMean T x x = 0 := by
  obtain ⟨E, hE, he⟩ := singleton_tests_off_countable_heights S hS
  rw [frequently_atTop]
  intro b
  let c := max b (2 * Real.pi)
  obtain ⟨T, hT, htc⟩ := (hE.dense_compl ℝ).exists_between (by linarith : c < c + 1)
  exact ⟨T, (le_max_left b (2 * Real.pi)).trans htc.1.le,
    he T hT ((le_max_right b (2 * Real.pi)).trans_lt htc.1)⟩

theorem singleton_limit_value {x L : ℝ} (hx : x ≠ 0)
    (ht : Tendsto (fun T => horizontalMean T x x) atTop (𝓝 L)) : L = 0 := by
  have hz : ∃ᶠ T : ℝ in atTop, horizontalMean T x x = 0 :=
    (singleton_tests_frequently {x} (countable_singleton x)).mono
      (fun T hT => (hT x (mem_singleton x) hx).2)
  by_contra hne
  have he := ht.eventually (isOpen_ne.mem_nhds hne)
  exact hz (by simpa using he)

end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
