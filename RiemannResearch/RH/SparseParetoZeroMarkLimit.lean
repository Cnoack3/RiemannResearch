import RiemannResearch.RH.SparseParetoEmptyCriterion
import Mathlib.Topology.Order.MonotoneConvergence

/-! # The unnormalized mark detects the total horizontal charge

When the unweighted cosh charge has finite total mass, the moving first
feature gives exactly its value at the origin times that total. When the
charge is unbounded, the marked determinant difference after removal of its
empirical normalization tends to infinity. All cutoffs retain multiplicity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.ActualZeroCoshMass
open MellinFrequency

private def prefixMark (H T u : ℝ) : ℝ :=
  ∑ ρ ∈ cutoff H, singleCharge u ρ * ‖feature 0 (ρ.im / T)‖ ^ 2

private theorem full_prefixMark (T u : ℝ) : prefixMark T T u = markedMass T u := by
  simp only [prefixMark, markedMass, realSum, singleCharge, mul_assoc]

private theorem prefixMark_tendsto (H u : ℝ) :
    Tendsto (fun T => prefixMark H T u) atTop
      (𝓝 (coshMass H u * ‖feature 0 0‖ ^ 2)) := by
  unfold prefixMark
  rw [show coshMass H u = ∑ ρ ∈ cutoff H, singleCharge u ρ from rfl, Finset.sum_mul]
  apply tendsto_finsetSum
  intro ρ _
  have hx : Tendsto (fun T : ℝ => ρ.im / T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul ρ.im
  have hc : Continuous (feature 0) := modeFeature_continuous (index 0)
  exact (((hc.tendsto 0).comp hx).norm.pow 2).const_mul _

private theorem prefixMark_le {H T : ℝ} (h : H ≤ T) (u : ℝ) :
    prefixMark H T u ≤ markedMass T u := by
  rw [← full_prefixMark]
  exact Finset.sum_le_sum_of_subset_of_nonneg (cutoff_subset_of_le h)
    (fun ρ _ _ => mul_nonneg (singleCharge_nonneg u ρ) (sq_nonneg _))

private theorem mark_tail_bound (u : ℝ) {H T C : ℝ} (h : H ≤ T)
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖feature 0 x‖ ^ 2 ≤ C) :
    markedMass T u ≤ prefixMark H T u + (coshMass T u - coshMass H u) * C := by
  classical
  let g := fun ρ : ℂ => singleCharge u ρ * ‖feature 0 (ρ.im / T)‖ ^ 2
  have hs := cutoff_subset_of_le h
  have hsum : (∑ ρ ∈ cutoff T \ cutoff H, g ρ) + prefixMark H T u = markedMass T u := by
    rw [← full_prefixMark]
    exact Finset.sum_sdiff hs
  have hcharge : (∑ ρ ∈ cutoff T \ cutoff H, singleCharge u ρ) + coshMass H u =
      coshMass T u := Finset.sum_sdiff hs
  have hb : (∑ ρ ∈ cutoff T \ cutoff H, g ρ) ≤
      (∑ ρ ∈ cutoff T \ cutoff H, singleCharge u ρ) * C := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ρ hρ
    obtain ⟨_, hi, ht⟩ := mem_cutoff.mp (Finset.mem_sdiff.mp hρ).1
    exact mul_le_mul_of_nonneg_left (hC _ ⟨div_nonneg hi.le (hi.trans_le ht).le,
      (div_le_one (hi.trans_le ht)).mpr ht⟩) (singleCharge_nonneg u ρ)
  rw [← hcharge, add_sub_cancel_right, ← hsum, add_comm (prefixMark H T u)]
  exact add_le_add hb le_rfl

/-- The mass below each fixed cutoff persists in the asymptotic lower bound.
This statement requires no finite-total-charge or critical-line assumption. -/
theorem eventually_lt_markedMass_of_prefix {H a u : ℝ}
    (ha : a < coshMass H u * ‖feature 0 0‖ ^ 2) :
    ∀ᶠ T : ℝ in atTop, a < markedMass T u := by
  filter_upwards [eventually_ge_atTop H, (prefixMark_tendsto H u).eventually_const_lt ha]
    with T hT hp
  exact hp.trans_le (prefixMark_le hT u)

/-- The entire charge survives in the finite-mass case. -/
theorem markedMass_tendsto_total {u : ℝ}
    (hb : BddAbove (Set.range (fun T => coshMass T u))) :
    Tendsto (fun T => markedMass T u) atTop
      (𝓝 ((⨆ H : ℝ, coshMass H u) * ‖feature 0 0‖ ^ 2)) := by
  let S := ⨆ H : ℝ, coshMass H u
  let w := ‖feature 0 0‖ ^ 2
  have hs : Tendsto (fun H => coshMass H u) atTop (𝓝 S) :=
    tendsto_atTop_ciSup (coshMass_monotone u) hb
  have hw : Tendsto (fun H => coshMass H u * w) atTop (𝓝 (S * w)) := hs.mul_const w
  have hc : Continuous (fun x => ‖feature 0 x‖ ^ 2) :=
    (modeFeature_continuous (index 0)).norm.pow 2
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).bddAbove_image hc.continuousOn
  have htail : Tendsto (fun H => coshMass H u * w + (S - coshMass H u) * |C|) atTop
      (𝓝 (S * w)) := by
    have hcst : Tendsto (fun _ : ℝ => S) atTop (𝓝 S) := tendsto_const_nhds
    simpa only [sub_self, zero_mul, add_zero] using hw.add ((hcst.sub hs).mul_const |C|)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨H, hH⟩ := (hw.eventually_const_lt ha).exists
    exact eventually_lt_markedMass_of_prefix hH
  · intro b hb'
    obtain ⟨H, hH⟩ := (htail.eventually_lt_const hb').exists
    have hp := (prefixMark_tendsto H u).add_const ((S - coshMass H u) * |C|)
    filter_upwards [eventually_ge_atTop H, hp.eventually_lt_const hH] with T hT ht
    have hsum := mark_tail_bound u hT (C := |C|)
      (fun x hx => (hC ⟨x, hx, rfl⟩).trans (le_abs_self C))
    have hST : coshMass T u ≤ S := le_ciSup hb T
    exact (hsum.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hST _) (abs_nonneg C)))).trans_lt ht

/-- If the total cosh charge is infinite, even the rank-one numerator escapes
every finite bound. No monotonicity of the marked mass is needed. -/
theorem markedMass_tendsto_infty {u : ℝ}
    (hb : ¬ BddAbove (Set.range (fun T => coshMass T u))) :
    Tendsto (fun T => markedMass T u) atTop atTop := by
  have hu := tendsto_atTop_atTop_of_monotone' (coshMass_monotone u) hb
  have hw : 0 < ‖feature 0 0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr first_feature_at_origin_ne_zero)
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨H, hH⟩ := (hu.eventually_gt_atTop (a / ‖feature 0 0‖ ^ 2)).exists
  exact (eventually_lt_markedMass_of_prefix ((div_lt_iff₀ hw).mp hH)).mono (fun _ h => h.le)

/-- Finiteness of the total charge is independent of the nonzero mark
frequency. It is exactly finiteness of the sum of the squared horizontal
displacements, counted with multiplicity. -/
theorem coshMass_bounded_iff_horizontal {u : ℝ} (hu : u ≠ 0) :
    BddAbove (Set.range (fun T => coshMass T u)) ↔ BddAbove (Set.range horizontalEnergy) := by
  have hq : 0 < u ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hu) (by norm_num)
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / (u ^ 2 / 2), ?_⟩
    rintro _ ⟨T, rfl⟩
    apply (le_div_iff₀ hq).mpr
    refine le_trans ?_ (hC (Set.mem_range_self T))
    rw [horizontalEnergy, ← realSum_mul_const, coshMass]
    apply realSum_mono
    intro ρ _
    calc
      _ = (u * (ρ.re - 1/2)) ^ 2 / 2 := by ring
      _ ≤ _ := Real.sq_div_two_le_cosh_sub_one _
  · rintro ⟨C, hC⟩
    let k := 4 * (Real.cosh (|u| / 2) - 1)
    have hk : 0 ≤ k := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_cosh _))
    refine ⟨k * C, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact (coshMass_le_horizontalEnergy_sharp T u).trans
      (mul_le_mul_of_nonneg_left (hC (Set.mem_range_self T)) hk)

/-- In the finite-energy case all frequencies have a finite mark limit. In
the infinite-energy case every nonzero frequency detects divergence. -/
theorem markedMass_energy_dichotomy :
    (BddAbove (Set.range horizontalEnergy) ∧
      ∀ u : ℝ, u ≠ 0 → Tendsto (fun T => markedMass T u) atTop
        (𝓝 ((⨆ H : ℝ, coshMass H u) * ‖feature 0 0‖ ^ 2))) ∨
    (¬ BddAbove (Set.range horizontalEnergy) ∧
      ∀ u : ℝ, u ≠ 0 → Tendsto (fun T => markedMass T u) atTop atTop) := by
  by_cases hE : BddAbove (Set.range horizontalEnergy)
  · exact Or.inl ⟨hE, fun _ hu => markedMass_tendsto_total
      ((coshMass_bounded_iff_horizontal hu).mpr hE)⟩
  · exact Or.inr ⟨hE, fun _ hu => markedMass_tendsto_infty
      (fun h => hE ((coshMass_bounded_iff_horizontal hu).mp h))⟩

/-- Infinite squared displacement forces the scaled empty-probability gap
of the actual label ensembles to diverge along every eventually positive
rank schedule, even though their unscaled gap tends to zero. -/
theorem scaledEmptyGap_tendsto_infty_of_energy {rank : ℝ → ℕ}
    (hr : ∀ᶠ T in atTop, 0 < rank T) {u : ℝ} (hu : u ≠ 0)
    (hE : ¬ BddAbove (Set.range horizontalEnergy)) :
    Tendsto (fun T => scaledEmptyGap (rank T) T u) atTop atTop := by
  have h := markedMass_tendsto_infty (fun h => hE ((coshMass_bounded_iff_horizontal hu).mp h))
  have hp : 0 < partitionBound u ^ 2 := pow_pos (partitionBound_pos u) _
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hr, h.eventually_ge_atTop (partitionBound u ^ 2 * a)] with T hT ha
  by_contra hn
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp
  exact hlt.not_ge (ha.trans ((markedMass_le_rankMass hT T u).trans
    (scaled_empty_bounds (rank T) T u).1))

/-- Boundedness of the scaled empty-probability differences is exactly
boundedness of total squared displacement. -/
theorem scaledEmptyGap_bounded_iff_energy {rank : ℝ → ℕ}
    (hr : ∀ᶠ T in atTop, 0 < rank T) {u : ℝ} (hu : u ≠ 0) :
    BddAbove (Set.range (fun T => scaledEmptyGap (rank T) T u)) ↔
      BddAbove (Set.range horizontalEnergy) := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hE
    have h := scaledEmptyGap_tendsto_infty_of_energy hr hu hE
    obtain ⟨T, hT⟩ := (h.eventually_gt_atTop C).exists
    exact (not_lt_of_ge (hC (Set.mem_range_self T))) hT
  · rintro ⟨C,hC⟩
    refine ⟨energyFactor u * C, ?_⟩
    rintro _ ⟨T,rfl⟩
    exact (scaledEmptyGap_le_energy _ T u).trans
      (mul_le_mul_of_nonneg_left (hC (Set.mem_range_self T)) (energyFactor_nonneg u))

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
