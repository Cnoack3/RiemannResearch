import RiemannResearch.Analysis.ReciprocalMellinPrefix
import RiemannResearch.Analysis.ReciprocalMellinCutoffs
import RiemannResearch.Analysis.CoshTaylorRemainder
import RiemannResearch.Analysis.FiniteStrictTail
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.SplitXiPrimeHeightBudget

/-!
# The total energy seen by the reciprocal signed Mellin contour

The signed rectangle at frequency 1/T can be compared to the unmarked
zero-frequency prime counts at all lower heights. The scaled residual along
regular heights converges to half the total horizontal energy, allowing an
infinite limit. The finite-height prime budget gives exact cancellation
through 451/25. Vanishing of the all-height energy is the remaining
arithmetic assertion.

The inputs are the signed rectangle identity in LowFrequencyMellinPrimeDetector,
the fixed-height lower bound in ReciprocalMellinPrefix, and the finite Abel
identity in FiniteStrictTail. All counts use analytic multiplicity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open ActualZeroOrdinate PrimeCountingWindow ZeroOrdinate

/-- A uniform upper bound with the limiting coefficient 1/2. The explicit
error comes from the Taylor tail of cosh beyond degree two. -/
theorem scaled_contourResidual_le_horizontalEnergy {A T : ℝ} (hA : 0 < A)
    (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (hT : 1 ≤ T) :
    T ^ 2 * contourResidual A T T⁻¹ ≤
      (1/2 + 4 * Real.coshTaylorRemainder 1 (1/2) * (T⁻¹)^2) * horizontalEnergy T := by
  have hp : 0 < T := zero_lt_one.trans_le hT
  have hi : 0 ≤ T⁻¹ := inv_nonneg.mpr hp.le
  have hi1 : T⁻¹ ≤ 1 := by simpa [one_div] using (div_le_one hp).mpr hT
  have hsum : contourResidual A T T⁻¹ ≤ ActualZeroCoshMass.coshMass T T⁻¹ := by
    rw [contourResidual_eq hA hAT hb hreg]
    apply realSum_mono
    intro ρ _
    exact (mul_le_mul_of_nonneg_right (Real.cos_le_one _)
      (sub_nonneg.mpr (Real.one_le_cosh _))).trans_eq (one_mul _)
  have hsharp := ActualZeroCoshMass.coshMass_le_horizontalEnergy_sharp T T⁻¹
  rw [abs_of_nonneg hi] at hsharp
  have htail := Real.coshTaylorRemainder_mul_le 1 T⁻¹ (1/2) hi hi1
  change Real.coshTaylorRemainder 1 (T⁻¹ * (1/2)) ≤
    (T⁻¹)^4 * Real.coshTaylorRemainder 1 (1/2) at htail
  rw [show T⁻¹ * (1/2 : ℝ) = T⁻¹ / 2 by ring, Real.coshTaylorRemainder_one] at htail
  have hfac : T ^ 2 * (4 * (Real.cosh (T⁻¹/2) - 1)) ≤
      1/2 + 4 * Real.coshTaylorRemainder 1 (1/2) * (T⁻¹)^2 := by
    calc
      _ ≤ T^2 * (4 * ((T⁻¹/2)^2 / 2 + (T⁻¹)^4 * Real.coshTaylorRemainder 1 (1/2))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg T)
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
        linarith only [htail]
      _ = _ := by
        field_simp [hp.ne']
        ring
  calc
    _ ≤ T^2 * ((4 * (Real.cosh (T⁻¹/2)-1)) * horizontalEnergy T) :=
      mul_le_mul_of_nonneg_left (hsum.trans hsharp) (sq_nonneg T)
    _ = (T^2 * (4 * (Real.cosh (T⁻¹/2)-1))) * horizontalEnergy T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfac (horizontalEnergy_nonneg T)

/-- Along every sequence of regular heights the scaled residual recovers half
the supremum of the finite horizontal energies when that supremum is finite. -/
theorem tendsto_scaled_contourResidual_of_isLUB {A L : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hL : IsLUB (Set.range horizontalEnergy) L)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l atTop)
    (hreg : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => (t i)^2 * contourResidual A (t i) (t i)⁻¹) l (𝓝 (L/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hbL
    have hex : ∃ H : ℝ, b < horizontalEnergy H / 2 := by
      by_contra! h
      have hu : 2 * b ∈ upperBounds (Set.range horizontalEnergy) := by
        rintro _ ⟨H, rfl⟩
        linarith only [h H]
      linarith only [hbL, hL.2 hu]
    obtain ⟨H,hH⟩ := hex
    filter_upwards [ht.eventually (eventually_prefixWitness_lt_scaled_contourResidual hA hb hH),
      hreg] with i hi hr using hi hr
  · intro b hLb
    let C := 4 * Real.coshTaylorRemainder 1 (1/2)
    have hc : 0 ≤ C := mul_nonneg (by norm_num) (Real.coshTaylorRemainder_nonneg _ _)
    have hl : Tendsto (fun T : ℝ => (1/2 + C * (T⁻¹)^2) * L) atTop (𝓝 (L/2)) := by
      have hi : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h := (((hi.pow 2).const_mul C).const_add (1 / 2 : ℝ)).mul_const L
      simpa [div_eq_mul_inv, mul_comm] using h
    filter_upwards [ht.eventually_ge_atTop A, ht.eventually_ge_atTop 1, hreg,
      (hl.comp ht).eventually (gt_mem_nhds hLb)] with i hiA hi hr he
    apply lt_of_le_of_lt _ he
    apply (scaled_contourResidual_le_horizontalEnergy hA hiA hb hr hi).trans
    exact mul_le_mul_of_nonneg_left (hL.1 (Set.mem_range_self (t i)))
      (add_nonneg (by norm_num) (mul_nonneg hc (sq_nonneg _)))

/-- Unbounded prefix energy forces divergence along every sequence of
regular heights. This also covers infinitely many sparse horizontal marks. -/
theorem tendsto_scaled_contourResidual_of_unbounded (A : ℝ) (hA : 0 < A)
    (hb : cutoff A = ∅) (hu : ¬ BddAbove (Set.range horizontalEnergy))
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l atTop)
    (hreg : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => (t i)^2 * contourResidual A (t i) (t i)⁻¹) l atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hex : ∃ H : ℝ, b < horizontalEnergy H / 2 := by
    by_contra! h
    apply hu
    refine ⟨2*b, ?_⟩
    rintro _ ⟨H,rfl⟩
    linarith only [h H]
  obtain ⟨H,hH⟩ := hex
  filter_upwards [ht.eventually (eventually_prefixWitness_lt_scaled_contourResidual hA hb hH),
    hreg] with i hi hr using (hi hr).le

/-- The finite signed rectangle is exactly equal to its decoded ordinate
reading at every regular height covered by the rational split prime budget. -/
theorem contourResidual_zero_through_451_div_25 {A T : ℝ} (hA : 0 < A)
    (hAT : A ≤ T) (hb : cutoff A = ∅) (hT : T ≤ 451 / 25)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    contourResidual A T u = 0 := by
  classical
  have hfirst : 0 < Ncount 0 15 := by
    rw [XiFirstOrdinateCertificate.count_through_fifteen_eq_one]
    decide
  rw [contourResidual_eq hA hAT hb hreg, realSum]
  apply Finset.sum_eq_zero
  intro ρ hρ
  have hline := (SplitXiPrimeHeightBudget.simple_on_line_through_451_div_25_of_count_pos
    hfirst (ActualZeroCoshMass.cutoff_subset_of_le hT hρ)).2
  simp [hline]

/-- The inverse-label phase reading is obtained from the prime counts at
all lower heights by finite summation by parts, with the endpoint retained. -/
theorem decodedPhaseSum_re_eq_primePrefix_integral {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 0 ≤ T) (u : ℝ) :
    (decodedPhaseSum A T u).re = primePrefix A T +
      ∫ t in (0:ℝ)..T, (primePrefix A T - primePrefix A t) * (-u * Real.sin (u*t)) := by
  classical
  let s := Finset.range (Ncount 0 T)
  let x := cutoffOrdinate T
  have hx (i : ℕ) (hi : i ∈ s) : 0 < x i ∧ x i ≤ T :=
    cutoffOrdinate_bounds (Finset.mem_range.mp hi)
  have htail (t : ℝ) (ht : t ≤ T) : FiniteStrictTail.tail s x t =
      primePrefix A T - primePrefix A t := by
    rw [primePrefix_eq_count hA hb, primePrefix_eq_count hA hb]
    have hn := (cutoffPrefixCount_eq T t).symm
    rw [min_eq_right ht, Finset.card_filter] at hn
    have hc : (Ncount 0 t : ℝ) = ∑ i ∈ s, if x i ≤ t then (1:ℝ) else 0 := by
      exact_mod_cast hn
    rw [hc]
    apply eq_sub_iff_add_eq.mpr
    rw [FiniteStrictTail.tail, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ s, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : x i ≤ t
        · simp [hi, not_lt.mpr hi]
        · simp [hi, lt_of_not_ge hi]
      _ = _ := by simp [s]
  have hzero : FiniteStrictTail.tail s x 0 = (Ncount 0 T : ℝ) := by
    unfold FiniteStrictTail.tail
    calc
      _ = ∑ _i ∈ s, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact if_pos (hx i hi).1
      _ = _ := by simp [s]
  have hread : FiniteStrictTail.badSum s x (fun y => Real.cos (u*y)) 0 =
      (decodedPhaseSum A T u).re := by
    rw [decodedPhaseSum, primePrefix_eq_count hA hb, Nat.floor_natCast, Complex.re_sum]
    unfold FiniteStrictTail.badSum
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (hx i hi).1, primeLabelHeight_eq_cutoffOrdinate hA hb (Finset.mem_range.mp hi)]
    simp [x, ZeroOrdinate.phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have h := FiniteStrictTail.layerCake s x (fun t => Real.cos (u*t))
    (fun t => -u * Real.sin (u*t)) (by fun_prop) (by
      intro t
      simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
        (Real.hasDerivAt_cos (u*t)).comp t ((hasDerivAt_id t).const_mul u))
    0 T hT (fun i hi => (hx i hi).2)
  rw [hread,hzero] at h
  simp only [mul_zero, Real.cos_zero, one_mul] at h
  rw [h, primePrefix_eq_count hA hb T]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hT
  intro t ht
  change FiniteStrictTail.tail s x t * _ = ((Ncount 0 T : ℝ) - primePrefix A t) * _
  rw [htail t ht.2.le, primePrefix_eq_count hA hb T]

/-- A prime-side residual involving the marked rectangle and zero-frequency
prefix counts only. No inverse-label observable occurs on the right. -/
theorem contourResidual_eq_primePrefix_integral {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 0 ≤ T) (u : ℝ) :
    contourResidual A T u = (primeRectangleAmplitude A T u).re - (primePrefix A T +
      ∫ t in (0:ℝ)..T, (primePrefix A T - primePrefix A t) * (-u * Real.sin (u*t))) := by
  rw [contourResidual, Complex.sub_re, decodedPhaseSum_re_eq_primePrefix_integral hA hb hT]

/-- The remaining absolute upper bound can be stated using only the signed
rectangle and the zero-frequency prime prefixes at smaller heights. -/
theorem cofinal_primePrefix_integral_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧
      T ^ 2 * ((primeRectangleAmplitude A T T⁻¹).re - (primePrefix A T +
        ∫ t in (0:ℝ)..T, (primePrefix A T - primePrefix A t) *
          (-T⁻¹ * Real.sin (T⁻¹ * t)))) < ε) ↔ RiemannHypothesis := by
  refine Iff.trans ?_ (cofinal_reciprocal_residual_iff_RH hA hb)
  constructor <;> intro h ε hε B
  · obtain ⟨T, hB, hAT, hreg, hscore⟩ := h ε hε B
    exact ⟨T, hB, hAT, hreg, by
      rwa [contourResidual_eq_primePrefix_integral hA hb (hA.le.trans hAT)]⟩
  · obtain ⟨T, hB, hAT, hreg, hscore⟩ := h ε hε B
    exact ⟨T, hB, hAT, hreg, by
      rwa [← contourResidual_eq_primePrefix_integral hA hb (hA.le.trans hAT)]⟩

/-- The subquadratic prime truncation has the same limiting energy. -/
theorem tendsto_subquadraticScore_of_isLUB {A L : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hL : IsLUB (Set.range horizontalEnergy) L)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l atTop)
    (hreg : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => truncatedReciprocalScore A (t i) ⌈(t i)^2 / Real.sqrt (Real.log (t i))⌉₊)
      l (𝓝 (L/2)) := by
  have hlim := tendsto_scaled_contourResidual_of_isLUB hA hb hL ht hreg
  have hr := ((tendsto_const_nhds (x := chebyshevTailFactor)).div_atTop
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hlim.sub hr) (by simpa using hlim.add hr)
  · filter_upwards [ht.eventually_ge_atTop A, ht.eventually_ge_atTop 2] with i hAT hi
    linarith only [(abs_le.mp (reciprocal_error_subquadratic_le hAT hi)).2]
  · filter_upwards [ht.eventually_ge_atTop A, ht.eventually_ge_atTop 2] with i hAT hi
    linarith only [(abs_le.mp (reciprocal_error_subquadratic_le hAT hi)).1]

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.tendsto_scaled_contourResidual_of_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_scaled_contourResidual_of_isLUB
/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.tendsto_scaled_contourResidual_of_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_scaled_contourResidual_of_unbounded
/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.contourResidual_eq_primePrefix_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourResidual_eq_primePrefix_integral
/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.contourResidual_zero_through_451_div_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourResidual_zero_through_451_div_25

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.cofinal_primePrefix_integral_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_primePrefix_integral_iff_RH
/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.tendsto_subquadraticScore_of_isLUB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_subquadraticScore_of_isLUB

end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
