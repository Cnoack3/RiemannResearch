import RiemannResearch.Analysis.PrimeGapBandLocalization
import RiemannResearch.Analysis.ActualConsecutiveTieDensity

/-!
# Simple critical-line density and genuine consecutive ties in the Ingham band

We count ties between consecutive original occurrences after requiring both
endpoints to belong to the band. Removing an occurrence never creates a new
edge in this definition. The exterior bound eliminates its contribution to
density. Vanishing of the tie fraction within the band remains an arithmetic
condition.
-/

noncomputable section
open Filter Zeta23
open scoped Topology Classical BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus

open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap

/-- The genuine interior edges of zero length in the original chronological list. -/
def originalTieEdges (T : ℝ) : Finset ℕ :=
  (Finset.range (Ncount 0 T - 1)).filter (fun j => cutoffGap T j = 0)

theorem originalTieEdges_card (T : ℝ) :
    (originalTieEdges T).card = zeroInteriorGapCount T := rfl

/-- Both endpoints of each counted original tie survive the horizontal restriction. -/
def originalBandTieCount (T g : ℝ) : ℕ :=
  (originalTieEdges T \ touchedStarts T 1 (Finset.univ \ wideInghamPairBand T g)).card

theorem originalBandTieCount_bounds (T g : ℝ) :
    originalBandTieCount T g ≤ zeroInteriorGapCount T ∧
    zeroInteriorGapCount T ≤ originalBandTieCount T g +
      2 * (Finset.univ \ wideInghamPairBand T g).card := by
  classical
  let S := originalTieEdges T
  let E := Finset.univ \ wideInghamPairBand T g
  let B := touchedStarts T 1 E
  change (S \ B).card ≤ S.card ∧ S.card ≤ (S \ B).card + 2 * E.card
  constructor
  · exact Finset.card_le_card fun _ h => (Finset.mem_sdiff.mp h).1
  · have hs : S ⊆ (S \ B) ∪ B := by
      intro j hj
      by_cases hb : j ∈ B
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hb⟩)
    have hb : B.card ≤ 2 * E.card := by
      simpa only [B] using touchedStarts_card_le T 1 E
    exact (Finset.card_le_card hs).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hb _))

/-- The wide Ingham band contains density one of all occurrences, even at g=0. -/
theorem wideIngham_exterior_fraction_zero (g : ℝ → ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    Tendsto (fun T : ℝ => ((Finset.univ \ wideInghamPairBand T (g T)).card : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hfar⟩ := wideInghamBand_exterior_bound
  have hu := tendsto_height_div_zero_count.const_mul C
  simp only [mul_zero] at hu
  apply squeeze_zero' (Eventually.of_forall (fun T => by positivity)) _ hu
  filter_upwards [hfar, hg, eventually_ge_atTop (0 : ℝ)] with T he hm ht
  have hexp : Real.exp (-(g T)) ≤ 1 := by
    simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (neg_nonpos.mpr hm))
  have hb := (he (g T) hm).trans
    (mul_le_of_le_one_right (mul_nonneg hC ht) hexp)
  calc
    _ ≤ (C*T)/(Ncount 0 T : ℝ) := div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
    _ = _ := by ring

theorem wideIngham_inside_fraction_one (g : ℝ → ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    Tendsto (fun T : ℝ => ((wideInghamPairBand T (g T)).card : ℝ) /
       (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub (wideIngham_exterior_fraction_zero g hg)
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_count_pos] with T hN
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hpart : (Finset.univ \ wideInghamPairBand T (g T)).card +
      (wideInghamPairBand T (g T)).card = Ncount 0 T := by
    rw [← card_copies, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hpart' : ((Finset.univ \ wideInghamPairBand T (g T)).card : ℝ) +
      ((wideInghamPairBand T (g T)).card : ℝ) = (Ncount 0 T : ℝ) := by exact_mod_cast hpart
  change 1 - ((Finset.univ \ wideInghamPairBand T (g T)).card : ℝ) / _ = _
  field_simp [hn] <;> linarith only [hpart']

/-- Equality of real parts is still required along with simplicity.
The only remaining density input in this equivalence concerns original ties
whose two endpoints lie in the wide Ingham band. -/
theorem simpleCritical_density_iff_originalBandTieDensity (g : ℝ → ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    Tendsto (fun T : ℝ => (originalBandTieCount T (g T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  rw [← zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one]
  constructor
  · intro hfull
    apply squeeze_zero' (Eventually.of_forall (fun T => by positivity)) _ hfull
    filter_upwards with T
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (originalBandTieCount_bounds T (g T)).1
  · intro hin
    have he := (wideIngham_exterior_fraction_zero g hg).const_mul 2
    have hlim := hin.add he
    simp only [mul_zero, add_zero] at hlim
    apply squeeze_zero' (Eventually.of_forall (fun T => by positivity)) _ hlim
    filter_upwards with T
    have h : (zeroInteriorGapCount T : ℝ) ≤ (originalBandTieCount T (g T) : ℝ) +
        2 * ((Finset.univ \ wideInghamPairBand T (g T)).card : ℝ) := by
      exact_mod_cast (originalBandTieCount_bounds T (g T)).2
    calc
      _ ≤ ((originalBandTieCount T (g T) : ℝ) +
            2 * ((Finset.univ \ wideInghamPairBand T (g T)).card : ℝ)) / (Ncount 0 T : ℝ) :=
        div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
      _ = _ := by ring

/-- Retain each original adjacent edge if both of its endpoints lie in the band. -/
def originalBandEdges (T g : ℝ) : Finset ℕ :=
  Finset.range (Ncount 0 T - 1) \ touchedStarts T 1 (Finset.univ \ wideInghamPairBand T g)

/-- Adjacent put payoffs on the global microscopic scale per occurrence, keeping ties. -/
def originalBandShortfall (T g q : ℝ) : ℝ :=
  (∑ j ∈ originalBandEdges T g, max (q - unfoldingScale T * cutoffGap T j) 0) /
    (Ncount 0 T : ℝ)

private theorem originalBandTie_filter (T g : ℝ) :
    ((originalBandEdges T g).filter (fun j => cutoffGap T j = 0)).card =
      originalBandTieCount T g := by
  classical
  unfold originalBandTieCount
  congr 1
  ext j
  simp only [originalBandEdges, originalTieEdges, Finset.mem_filter, Finset.mem_sdiff]
  tauto

private theorem originalBandShortfall_tied_sum (T g q : ℝ) (hq : 0 ≤ q) :
    (∑ j ∈ (originalBandEdges T g).filter (fun j => cutoffGap T j = 0),
      max (q - unfoldingScale T * cutoffGap T j) 0) =
    (originalBandTieCount T g : ℝ) * q := by
  classical
  calc
    _ = ∑ _j ∈ (originalBandEdges T g).filter (fun j => cutoffGap T j = 0), q := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [(Finset.mem_filter.mp hj).2, mul_zero, sub_zero, max_eq_left hq]
    _ = _ := by simp [originalBandTie_filter, nsmul_eq_mul]

/-- A genuine tie contributes the whole strike under the occurrence normalization. -/
theorem originalBandTieFraction_mul_le_shortfall (T g q : ℝ) (hq : 0 ≤ q) :
    ((originalBandTieCount T g : ℝ) / (Ncount 0 T : ℝ)) * q ≤
      originalBandShortfall T g q := by
  classical
  rw [div_mul_eq_mul_div, originalBandShortfall, ← originalBandShortfall_tied_sum T g q hq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => le_max_right _ 0)

/-- At fixed height the right-hand slope at zero sees precisely the original band ties. -/
theorem originalBandShortfall_eventually_zeroStrike {T : ℝ} (hT : 1 < T) (g : ℝ) :
    ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), originalBandShortfall T g q / q =
      (originalBandTieCount T g : ℝ) / (Ncount 0 T : ℝ) := by
  classical
  let I := originalBandEdges T g
  have hscale : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hkeep : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), ∀ j ∈ I, cutoffGap T j ≠ 0 →
      q < unfoldingScale T * cutoffGap T j := by
    apply (Filter.eventually_all_finset I).mpr
    intro j _
    by_cases hj : cutoffGap T j = 0
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · have hp := mul_pos hscale (lt_of_le_of_ne (cutoffGap_nonneg T j) (Ne.symm hj))
      exact ((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  filter_upwards [hkeep, self_mem_nhdsWithin] with q hsmall hmem
  have hq : 0 < q := hmem
  have he : (∑ j ∈ I.filter (fun j => cutoffGap T j = 0),
      max (q - unfoldingScale T * cutoffGap T j) 0) =
      ∑ j ∈ I, max (q - unfoldingScale T * cutoffGap T j) 0 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hj'
    have hn : cutoffGap T j ≠ 0 := fun h => hj' (Finset.mem_filter.mpr ⟨hj,h⟩)
    exact max_eq_right (sub_nonpos.mpr (hsmall j hj hn).le)
  change ((∑ j ∈ I, max (q - unfoldingScale T * cutoffGap T j) 0) / (Ncount 0 T : ℝ)) / q = _
  rw [← he]
  change ((∑ j ∈ (originalBandEdges T g).filter (fun j => cutoffGap T j = 0),
      max (q - unfoldingScale T * cutoffGap T j) 0) / (Ncount 0 T : ℝ)) / q = _
  rw [originalBandShortfall_tied_sum T g q hq.le]
  apply (div_eq_iff hq.ne').2
  ring

/-- A fixed microscopic strike may be chosen for each tolerance, before the
height cutoff tends to infinity. Only ties in the surviving band need control. -/
theorem simpleCritical_density_of_originalBandShortfall (g : ℝ → ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T)
    (hput : ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧
      ∀ᶠ T : ℝ in atTop, originalBandShortfall T (g T) q ≤ ε*q) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply (simpleCritical_density_iff_originalBandTieDensity g hg).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q, hq, hb⟩ := hput (ε/2) (half_pos hε)
  filter_upwards [hb] with T ht
  have hmul := (originalBandTieFraction_mul_le_shortfall T (g T) q hq.le).trans ht
  have hle : (originalBandTieCount T (g T) : ℝ) / (Ncount 0 T : ℝ) ≤ ε/2 := by
    apply le_of_not_gt
    intro hh
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hh hq)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hle.trans_lt (half_lt_self hε)

/-- The adjacent put restricted to unequal ordinates. Physical gaps are
nonnegative, so the retained edges are exactly the strictly positive gaps. -/
def strictOriginalBandShortfall (T g q : ℝ) : ℝ :=
  (∑ j ∈ (originalBandEdges T g).filter (fun j => cutoffGap T j ≠ 0),
    max (q - unfoldingScale T * cutoffGap T j) 0) / (Ncount 0 T : ℝ)

/-- At every strike the inclusive and strictly positive puts differ by
exactly the strike times the adjacent-tie fraction. -/
theorem originalBandShortfall_split (T g q : ℝ) (hq : 0 ≤ q) :
    originalBandShortfall T g q = strictOriginalBandShortfall T g q +
      q * ((originalBandTieCount T g : ℝ) / Ncount 0 T) := by
  classical
  have hsum := Finset.sum_filter_add_sum_filter_not (originalBandEdges T g)
    (fun j => cutoffGap T j = 0) (fun j => max (q - unfoldingScale T * cutoffGap T j) 0)
  rw [originalBandShortfall_tied_sum T g q hq] at hsum
  unfold originalBandShortfall strictOriginalBandShortfall
  rw [← hsum, add_div]
  ring

/-- Put-call parity on the strictly positive original band gaps. The last
summand is the call payoff retained by the exact equality. -/
theorem strictOriginalBandShortfall_parity (T g q : ℝ) :
    let s := (originalBandEdges T g).filter (fun j => cutoffGap T j ≠ 0)
    let u := fun j => unfoldingScale T * cutoffGap T j
    strictOriginalBandShortfall T g q =
      (q * (s.card : ℝ) - (∑ j ∈ s, u j) + ∑ j ∈ s, max (u j - q) 0) /
        (Ncount 0 T : ℝ) := by
  classical
  dsimp only
  unfold strictOriginalBandShortfall
  congr 1
  let s := (originalBandEdges T g).filter (fun j => cutoffGap T j ≠ 0)
  let u := fun j => unfoldingScale T * cutoffGap T j
  change (∑ j ∈ s, max (q-u j) 0) =
    q * (s.card : ℝ) - (∑ j ∈ s, u j) + ∑ j ∈ s, max (u j-q) 0
  calc
    _ = ∑ j ∈ s, (q-u j + max (u j-q) 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : u j ≤ q
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero]
      · have h' := (lt_of_not_ge h).le
        rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
        ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm q]

/-- At one fixed positive strike, a lower bound matching the inclusive
adjacent put to arbitrarily small linear error characterizes density one. -/
theorem density_iff_strictOriginalBandShortfall_lower (g : ℝ → ℝ)
    (hg : ∀ᶠ T in atTop, 0 ≤ g T) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / Ncount 0 T) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        originalBandShortfall T (g T) q - ε*q ≤ strictOriginalBandShortfall T (g T) q := by
  rw [simpleCritical_density_iff_originalBandTieDensity g hg]
  constructor
  · intro h ε hε
    filter_upwards [h.eventually_lt_const hε] with T hT
    rw [originalBandShortfall_split T (g T) q hq.le]
    linarith only [mul_lt_mul_of_pos_left hT hq]
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h (ε/2) (half_pos hε)] with T hT
    rw [originalBandShortfall_split T (g T) q hq.le] at hT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hr : (originalBandTieCount T (g T) : ℝ) / Ncount 0 T ≤ ε/2 := by
      apply le_of_mul_le_mul_left _ hq
      linarith only [hT]
    exact hr.trans_lt (half_lt_self hε)

#print axioms originalBandShortfall_eventually_zeroStrike
#print axioms simpleCritical_density_of_originalBandShortfall

#print axioms wideIngham_inside_fraction_one
#print axioms simpleCritical_density_iff_originalBandTieDensity
end RiemannResearch.Analysis.ActualInfinitePrimeTorus
