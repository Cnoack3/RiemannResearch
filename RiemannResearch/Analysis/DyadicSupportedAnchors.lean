import RiemannResearch.Analysis.SignedPairSingletonHeights
import RiemannResearch.Analysis.SignedPairIntervalTests
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.PrimeTwoCollisionWindow
import Mathlib.MeasureTheory.Measure.Support

/-! # Anchoring an actual occurrence at a generic dyadic cutoff

The finite occurrence law gives every label positive mass. Genericity is in
the cutoff variable and works for every anchor and a prescribed countable
family of nonzero gaps. An actual realized gap gives a positive singleton
reading at the chosen height, even though almost every height has reading
zero for that same gap. The gap in this obstruction may depend on the height.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicSupportedAnchors
open ActualZeroOrdinate ActualInfinitePrimeTorus DyadicPrimeGapZeroMode

/-- A single ordered partner contributes its full weight divided by the
number of occurrence labels. This applies also to different tied labels. -/
theorem partner_le_mean {T l r : ℝ} {i j : ℕ} (hi : i ∈ ranks T)
    (hj : j ∈ (ranks T).erase i) :
    weight T l r i j / ((ranks T).card : ℝ) ≤ actualIntervalMean T l r := by
  have hw (a b : ℕ) : 0 ≤ weight T l r a b := by
    simp only [weight]; split <;> norm_num
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.single_le_sum (fun b _ => hw i b) hj).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hw a b)) hi)

/-- One exceptional height set serves every actual root and partner in
every block. Only the root's own label is erased. -/
theorem all_anchor_singletons (S : Set ℝ) (hS : S.Countable) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ T ∉ E, 2 * Real.pi < T →
      ∀ u ∈ S, u ≠ 0 → horizontalMean T u u = 0 ∧
        ∀ i ∈ ranks T, ∀ j ∈ (ranks T).erase i, weight T u u i j = 0 := by
  obtain ⟨E,hE,h⟩ := singleton_tests_off_countable_heights S hS
  refine ⟨E,hE,?_⟩
  intro T hTE ht u hu hu0
  obtain ⟨hm,hh⟩ := h T hTE ht u hu hu0
  refine ⟨hh,?_⟩
  intro i hi j hj
  have hn : 0 < ((ranks T).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩)
  have hw := partner_le_mean (l := u) (r := u) hi hj
  rw [hm, div_le_iff₀ hn, zero_mul] at hw
  exact le_antisymm hw (by simp only [weight]; split <;> norm_num)

open DyadicZeroWasserstein in
/-- Each occurrence has its actual coordinate in the support of the finite
dyadic probability measure, including the horizontal coordinate. -/
theorem occurrence_mem_support (P : Finset ℕ) (T : ℝ) (c : Occ T) :
    coord P T c.1.val ∈ (mu P T).support := by
  classical
  rw [Measure.support_eq_forall_isOpen]
  intro U hc _
  simp only [DyadicZeroWasserstein.mu, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  apply ENNReal.mul_pos_iff.mpr
  constructor
  · simp [ENNReal.inv_pos]
  · apply lt_of_lt_of_le _ (Finset.single_le_sum
      (f := fun j : Occ T => Measure.dirac (coord P T j.1.val) U)
      (fun _ _ => bot_le) (Finset.mem_univ c))
    simp [Measure.dirac_apply_of_mem hc]

/-- For every admissible cutoff outside a single countable set, an arbitrary
specified copy of an actual zero can be used as the root. Its real part,
height and prime phases are those of the given zero. -/
theorem prescribed_occurrence_anchors (P : Finset ℕ) (S : Set ℝ) (hS : S.Countable) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ (ρ : ℂ), IsNontrivialZero ρ →
      ∀ (a : Fin (zeroMult ρ)) (T : ℝ), T ∉ E → 2 * Real.pi < T →
      T < ρ.im → ρ.im ≤ 2*T →
      DyadicZeroWasserstein.coord P T ρ ∈ (DyadicZeroWasserstein.mu P T).support ∧
      ∃ i : Fin (Ncount 0 (2*T)), i.val ∈ ranks T ∧
        (orderedCopies (2*T) i).1.val = ρ ∧ (orderedCopies (2*T) i).2.val = a.val ∧
        ∀ u ∈ S, u ≠ 0 → horizontalMean T u u = 0 ∧
          ∀ j ∈ (ranks T).erase i.val, weight T u u i.val j = 0 := by
  classical
  obtain ⟨E, hE, he⟩ := all_anchor_singletons S hS
  refine ⟨E, hE, ?_⟩
  intro ρ hρ a T hTE ht hlo hhi
  have ht0 : 0 < T := (by positivity : 0 < 2 * Real.pi).trans ht
  have hcut := mem_cutoff.mpr ⟨hρ, ht0.trans hlo, hhi⟩
  let c : Copies (2*T) := ⟨⟨ρ,hcut⟩, a⟩
  let i := (orderedCopies (2*T)).symm c
  have hi : orderedCopies (2*T) i = c := Equiv.apply_symm_apply _ _
  have ho : cutoffOrdinate (2*T) i = ρ.im := by
    rw [← orderedCopy_ordinate, hi]; rfl
  have hir := (mem_ranks_iff ht0.le).mpr ⟨i.isLt, ho.symm ▸ hlo⟩
  have hmem : ρ ∈ (zerosIn_finite T (2*T)).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hρ, hlo, hhi⟩
  let d : DyadicZeroWasserstein.Occ T := ⟨⟨ρ,hmem⟩,a⟩
  refine ⟨occurrence_mem_support P T d, i, hir, ?_, ?_, ?_⟩
  · rw [hi]
  · rw [hi]
  · intro u hu hu0
    obtain ⟨hz,hj⟩ := he T hTE ht u hu hu0
    exact ⟨hz,hj i hir⟩

/-- Admissible generic cutoffs are dense throughout the possible anchoring
interval. In particular such a cutoff exists for every height above 2π. -/
theorem generic_cutoff_between {E : Set ℝ} (hE : E.Countable) {γ a b : ℝ}
    (hab : a < b) (ha : max (2 * Real.pi) (γ / 2) ≤ a) (hb : b ≤ γ) :
    ∃ T ∉ E, a < T ∧ T < b ∧ 2 * Real.pi < T ∧ T < γ ∧ γ ≤ 2*T := by
  obtain ⟨T, ht, hlo, hhi⟩ := (hE.dense_compl ℝ).exists_between hab
  have hπ := (le_max_left (2 * Real.pi) (γ/2)).trans ha
  have hγ := (le_max_right (2 * Real.pi) (γ/2)).trans ha
  exact ⟨T, ht, hlo, hhi, hπ.trans_lt hlo, hhi.trans_le hb, by linarith⟩

private theorem count_step {t : ℝ} (ht : 64 ≤ t) :
    Ncount 0 t < Ncount 0 (t+8) := by
  have h := PurePrimePowerCollision.eight_unit_count_increment ht
  have hlog := Real.log_pos (show 1 < t by linarith)
  have : (Ncount 0 t : ℝ) < (Ncount 0 (t+8) : ℝ) := by nlinarith
  exact_mod_cast this

/-- For every height from 64 onwards one can choose a positive gap with
an actual spike of size at least one divided by the dyadic mass. For that
same gap the reading vanishes at almost every admissible height. -/
theorem realized_singleton_spike {T : ℝ} (ht : 64 ≤ T) :
    T ∈ (volume : Measure ℝ).support ∧ ∃ u : ℝ, 0 < u ∧
      1 / ((ranks T).card : ℝ) ≤ horizontalMean T u u ∧
      ∀ᵐ V : ℝ ∂volume, 2 * Real.pi < V → horizontalMean V u u = 0 := by
  classical
  have hπ : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  let i := Ncount 0 T
  let j := Ncount 0 (T+8)
  have hij : i < j := count_step ht
  have hj : j < Ncount 0 (2*T) := (count_step (by linarith : 64 ≤ T+8)).trans_le
    (Ncount_mono le_rfl (by linarith : T+8+8 ≤ 2*T))
  have hi := hij.trans hj
  have hiR : i ∈ ranks T := Finset.mem_Ico.mpr ⟨le_rfl,hi⟩
  have hjR : j ∈ (ranks T).erase i := Finset.mem_erase.mpr
    ⟨ne_of_gt hij,Finset.mem_Ico.mpr ⟨hij.le,hj⟩⟩
  have hmin := min_eq_right (by linarith : T+8 ≤ 2*T)
  have hiO : cutoffOrdinate (2*T) i ≤ T+8 :=
    (cutoffOrdinate_le_iff_lt_Ncount hi).mpr (by rwa [hmin])
  have hjO : T+8 < cutoffOrdinate (2*T) j := by
    apply lt_of_not_ge
    intro h
    have hk := (cutoffOrdinate_le_iff_lt_Ncount hj).mp h
    rw [hmin] at hk
    exact (lt_irrefl j) hk
  let u := scale T * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i)
  have hu : 0 < u := mul_pos (scale_pos hπ) (sub_pos.mpr (hiO.trans_lt hjO))
  have hg := partner_le_mean (l := u) (r := u) hiR hjR
  have hw : weight T u u i j = 1 := if_pos ⟨le_rfl,le_rfl⟩
  have hne : (signedRanks T).Nonempty := by rw [signedRanks_eq]; exact ⟨i,hiR⟩
  have hh := SignedPairEndpoints.singleton_identity hπ hne u
  rw [if_neg hu.ne', zero_add] at hh
  refine ⟨by simp [Measure.support_eq_univ], u, hu, ?_, ?_⟩
  · rw [hh]
    simpa [hw] using hg
  · filter_upwards [singleton_tests_ae_height {u} (countable_singleton u)] with V hV
    exact fun hv => (hV hv u (mem_singleton u) hu.ne').2

#print axioms prescribed_occurrence_anchors
#print axioms realized_singleton_spike
end RiemannResearch.Analysis.DyadicSupportedAnchors
