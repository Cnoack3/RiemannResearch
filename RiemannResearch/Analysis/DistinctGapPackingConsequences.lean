import RiemannResearch.Analysis.MontgomeryDistinctWindowPacking
import RiemannResearch.Analysis.DistinctGapNumeric
import RiemannResearch.Analysis.MicroscopicFirstGapVacancy

/-! Positive *adjacent* chronological gaps and the optimized packing floor on
unweighted distinct ordinates. Both assertions use the repository's unconditional
Montgomery–Taylor proportion; the positive-gap count excludes tied labels. -/
noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate
open MicroscopicPositiveGapProjection ZeroDPPCollisionLoss

private theorem actualSupport_eq_distinct (T : ℝ) :
    actualOrdinateSupport T = distinctOrdinates T := by
  ext y
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact copyOrdinate_mem_distinct T j
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    let j : Copies T := ⟨⟨z,hz⟩,⟨0,multiplicity_pos hz⟩⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

/-- The distinct-height density also gives a floor for the first *positive*
chronological rank, even if an unknown fraction of the labels are tied. -/
theorem eventually_firstPositiveIndexGap_gt_montgomeryTaylor {q z : ℝ}
    (hq : 0 < q) (hz : z < ThmD.HD 1 - 1 / q) :
    ∀ᶠ T : ℝ in atTop, z < positiveIndexGapMass T q 1 := by
  obtain ⟨b, hb, hb'⟩ := exists_between (show z + 1 / q < ThmD.HD 1 by linarith)
  have hbase := eventually_microscopicNeighborBases_lower hq true 0 (z := b)
    (by simpa using hb')
  have hinv := unfoldedCutoff_inv_tendsto_zero.eventually_lt_const
    (show 0 < b - (z + 1 / q) by linarith)
  filter_upwards [hbase, hinv, eventually_gt_atTop (1 : ℝ)] with T hB hI hT
  have hpack := firstGap_distinct_packing hT hq
  rw [actualSupport_eq_distinct, sub_div] at hpack
  simp [microscopicNeighborBases] at hB
  change b < ((distinctOrdinates T).card : ℝ) / unfoldedCutoff T at hB
  change (unfoldedCutoff T)⁻¹ < b - (z + 1 / q) at hI
  change ((distinctOrdinates T).card : ℝ) / unfoldedCutoff T -
    1 / unfoldedCutoff T - 1 / q ≤ positiveIndexGapMass T q 1 at hpack
  rw [← one_div] at hI
  linarith only [hB, hI, hpack]

theorem eventually_firstPositiveIndexGap_three_halves_gt :
    ∀ᶠ T : ℝ in atTop, 7 / 1200 < positiveIndexGapMass T (3 / 2) 1 := by
  apply eventually_firstPositiveIndexGap_gt_montgomeryTaylor (by norm_num)
  norm_num
  linarith only [montgomeryTaylor_fraction_gt_269_div_400]

private theorem rankFloor_sum (q κ : ℝ) (hq : 0 < q) (n : ℕ) :
    (∑ k ∈ Finset.range n, (κ - ((k+1 : ℕ):ℝ)/q)) =
      (n:ℝ)*κ - (n:ℝ)*(n+1)/(2*q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp [hq.ne']
    <;> ring

/-- Optimize the rank-sum bound at J = floor (κq). Retaining the fractional
part gives the full integer improvement over the affine envelope. -/
theorem eventually_distinctPositiveMass_gt_optimized {q z : ℝ} (hq : 0 < q)
    (hz : let κ := ThmD.HD 1
          let δ := κ*q - (⌊κ*q⌋₊ : ℝ)
          z < κ^2*q/2 - κ/2 + δ*(1-δ)/(2*q)) :
    ∀ᶠ T : ℝ in atTop, z < distinctPositiveMass T q := by
  let κ := ThmD.HD 1
  let J := ⌊κ*q⌋₊
  let δ := κ*q - (J:ℝ)
  have he : (J:ℝ)*κ - (J:ℝ)*(J+1)/(2*q) =
      κ^2*q/2 - κ/2 + δ*(1-δ)/(2*q) := by
    dsimp only [δ]
    field_simp [hq.ne']
    <;> ring
  apply eventually_distinctPositiveMass_gt_rank_sum hq J
  rw [rankFloor_sum q (ThmD.HD 1) hq J]
  exact lt_of_lt_of_eq hz he.symm

/-- The integrated multiplicity correction is exactly its physical excess
triangle. This includes repeated zero labels at each occupied ordinate. -/
theorem integrated_distinct_gap_correction {T R : ℝ} (hT : 1 < T) (hR : 0 ≤ R) :
    let h := R / (Real.log T / (2*Real.pi))
    2*(∫ u in (0:ℝ)..R, positiveGapMass T u) -
      2*(∫ u in (0:ℝ)..R, distinctPositiveMass T u) =
        multiplicityOffDiagonalTriangleExcess T h / T := by
  classical
  let L := Real.log T / (2*Real.pi)
  let h := R/L
  let kernel := distinctTriangleKernel h
  have ho := integrated_strict_gap_triangle Finset.univ (copyOrdinate T) hT hR
  have hd := integrated_strict_gap_triangle (actualOrdinateSupport T) id hT hR
  change 2*(∫ u in (0:ℝ)..R, positiveGapMass T u) =
    (∑ i : Copies T, ∑ j : Copies T, kernel (copyOrdinate T i) (copyOrdinate T j)) / T at ho
  have hs (u : ℝ) : distinctPositiveMass T u =
      (∑ a ∈ actualOrdinateSupport T, ∑ b ∈ actualOrdinateSupport T, gapIndicator T u a b) /
        normalizer T := by
    unfold distinctPositiveMass ProjectedDistinctSpacing.distinctPairTest
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases he : a=b
    · subst b; simp [gapIndicator]
    · simp [he]
  change 2*(∫ u in (0:ℝ)..R, (∑ a ∈ actualOrdinateSupport T, ∑ b ∈ actualOrdinateSupport T,
    gapIndicator T u a b) / normalizer T) =
    (∑ a ∈ actualOrdinateSupport T, ∑ b ∈ actualOrdinateSupport T, kernel a b) / T at hd
  simp_rw [← hs] at hd
  rw [actualSupport_eq_distinct] at hd
  change 2*(∫ u in (0:ℝ)..R, positiveGapMass T u) -
    2*(∫ u in (0:ℝ)..R, distinctPositiveMass T u) = (_ - _)/T
  rw [ho,hd,sub_div] <;> rfl

/-- The exact occupied-height primitive with one copy per ordinate has only
the integer-window remainder. Extending origins by one physical window
length includes every contribution at the cutoff. -/
theorem integrated_distinct_gap_lattice_exact {T R : ℝ} (hT : 1 < T) (hR : 0 ≤ R) (k : ℕ) :
    let D := unfoldedCutoff T
    let h := R/(Real.log T/(2*Real.pi))
    2*(∫ u in (0:ℝ)..R, distinctPositiveMass T u) =
      2*(k:ℝ)*R*((distinctOrdinates T).card:ℝ)/D - (k:ℝ)*(k+1)*(1+R/D) +
        distinctWindowLatticeExcess T h h k/T := by
  let h := R/(Real.log T/(2*Real.pi))
  have ht := zero_lt_one.trans hT
  have hh : 0 ≤ h := div_nonneg hR (div_nonneg (Real.log_pos hT).le (by positivity))
  have hs (x : ℝ) (hx : x ∈ distinctOrdinates T) : h ≤ x+h ∧ x+h ≤ T+h := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have hv := (mem_cutoff.mp hz).2
    constructor <;> linarith only [hv.1,hv.2]
  have hid := integrated_gap_distinct_lattice_shift_exact hT hR hh hs k
  have hc := integrated_distinct_gap_correction hT hR
  have he : R/unfoldedCutoff T=h/T := by
    dsimp only [unfoldedCutoff,h]
    field_simp [ht.ne',(Real.log_pos hT).ne',Real.pi_ne_zero] <;> ring
  dsimp only at hid hc ⊢
  rw [he]
  dsimp only [h] at hid ⊢
  linarith only [hid,hc]

/-- Finite census bound for distinct heights, valid for all widths. -/
theorem integrated_distinct_gap_census_lower {T R : ℝ} (hT : 1 < T) (hR : 0 ≤ R) (k : ℕ) :
    let D := unfoldedCutoff T
    2*(k:ℝ)*R*((distinctOrdinates T).card:ℝ)/D - (k:ℝ)*(k+1)*(1+R/D) ≤
      2*(∫ u in (0:ℝ)..R, distinctPositiveMass T u) := by
  rw [integrated_distinct_gap_lattice_exact hT hR k]
  exact le_add_of_nonneg_right
    (div_nonneg (distinctWindowLatticeExcess_nonneg T _ _ k) (zero_lt_one.trans hT).le)

/-- A published lower proportion on occupied heights gives a uniform
triangular floor over each bounded width interval. Only the census is an
analytic premise; no regular spacing or multiplicity correction is assumed. -/
theorem eventually_integrated_distinct_gap_census_floor {κ c : ℝ}
    (hκ : CumulativeDistinctOrdinateProportion κ) (hc : c < κ) (B : ℝ) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ R ∈ Icc (0:ℝ) B,
      2*(k:ℝ)*R*c - (k:ℝ)*(k+1) ≤ 2*(∫ u in (0:ℝ)..R, distinctPositiveMass T u) := by
  filter_upwards [ZeroDPPCorrelation.eventually_supported_width B,
    eventually_gt_atTop (1:ℝ), eventually_distinct_scaled_gt hκ hc]
    with T hsupport hT hfrac R hR
  obtain ⟨_,hw⟩ := hsupport R hR.1 hR.2
  have hs (x : ℝ) (hx : x ∈ distinctOrdinates T) :
      R/(Real.log T/(2*Real.pi)) ≤ x ∧ x ≤ T := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    let j : Copies T := ⟨⟨z,hz⟩,⟨0,multiplicity_pos hz⟩⟩
    exact ⟨hw j,(mem_cutoff.mp hz).2.2⟩
  have hid := integrated_gap_distinct_lattice_exact hT hR.1 hs k
  have hcor := integrated_distinct_gap_correction hT hR.1
  have hX := div_nonneg (distinctWindowLatticeExcess_nonneg T
    (R/(Real.log T/(2*Real.pi))) 0 k) (zero_lt_one.trans hT).le
  have hmul := mul_le_mul_of_nonneg_left hfrac.le
    (show 0 ≤ 2*(k:ℝ)*R from mul_nonneg (by positivity) hR.1)
  dsimp only at hid hcor
  rw [← mul_div_assoc] at hmul
  linarith only [hid,hcor,hX,hmul]

/-- At unfolded width 2 a census lower strictly above 1345001/2000000 forces a
distinct-height triangular mass strictly above 345001/1000000. Lamzouri's or Ye's
independent proportion of simple critical-line zeros supplies this census.
See Lamzouri, Theorem 1.1, <https://arxiv.org/abs/2609.02882>, or Ye,
Theorem 1, <https://arxiv.org/abs/2611.31915>. -/
theorem eventually_integrated_distinct_gap_two {κ : ℝ}
    (hκ : CumulativeDistinctOrdinateProportion κ) (hnum : (1345001/2000000:ℝ) < κ) :
    ∀ᶠ T : ℝ in atTop, (345001/1000000:ℝ) < ∫ u in (0:ℝ)..2, distinctPositiveMass T u := by
  let c := ((1345001/2000000:ℝ)+κ)/2
  have hc : c < κ := by dsimp [c]; linarith
  filter_upwards [eventually_integrated_distinct_gap_census_floor hκ hc 2 1] with T hT
  have hi := hT 2 ⟨by norm_num, le_rfl⟩
  dsimp only [c] at hi
  norm_num at hi
  linarith only [hnum,hi]

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.integrated_distinct_gap_lattice_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrated_distinct_gap_lattice_exact

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.eventually_integrated_distinct_gap_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_integrated_distinct_gap_two

end RiemannResearch.Analysis.MontgomeryPositiveGap
