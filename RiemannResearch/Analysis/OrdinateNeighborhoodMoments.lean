import RiemannResearch.Analysis.PrimeWindowCollisionStrip
import RiemannResearch.Analysis.MontgomeryExceptionalPairs
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import Mathlib.Analysis.MeanInequalities

/-!
# Cubic moments at actual occurrence labels

Source: user-provided fourth-power counting-window argument. The radius is in
physical height units in the finite comparison and in mean spacings in the
asymptotic theorem. Goldston, *Notes on pair correlation of zeros and prime
numbers*, Theorem 8 (10.5), supplies the stated Selberg approximation premise.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open ActualZeroCollisionCertificate OrdinateCollisionCertificate MontgomeryPositiveGap
open MicroscopicRankCover

/-- Closed physical neighborhood of an occurrence, counting every copy including itself. -/
def ordinateNeighborhoodCard (T r : ℝ) (i : Copies T) : ℕ :=
  (Finset.univ.filter (fun j : Copies T => |copyOrdinate T j - copyOrdinate T i| ≤ r)).card

theorem ordinateNeighborhoodCard_zero (T : ℝ) (i : Copies T) :
    ordinateNeighborhoodCard T 0 i = actualOrdinateMultiplicity T (copyOrdinate T i) := by
  classical
  simp [ordinateNeighborhoodCard, actualOrdinateMultiplicity,
    OrdinateCollisionCertificate.ordinateMultiplicity, sub_eq_zero]

private theorem pulse_nonneg (T h y t : ℝ) : 0 ≤ windowPulse T h y t := by
  by_cases ht : t ∈ Ioc (max 0 (y-h)) (min T y) <;> simp [windowPulse, pulse, ht]

/-- Sliding the starting point through a length-h interval just before the
left edge of a label's neighborhood keeps the whole neighborhood in the window. -/
theorem neighborhood_cube_le_window_fourth {T h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hfloor : ∀ i : Copies T, h+r ≤ copyOrdinate T i) :
    h * (∑ i : Copies T, (ordinateNeighborhoodCard T r i : ℝ)^3) ≤
      ∫ t : ℝ, actualWindowCount T (h+2*r) t ^ 4 := by
  classical
  let y := copyOrdinate T
  let P := fun (i : Copies T) => windowPulse T h (y i-r)
  let W := actualWindowCount T (h+2*r)
  let n := fun i : Copies T => (ordinateNeighborhoodCard T r i : ℝ)
  have hy (i : Copies T) : y i ≤ T := (mem_cutoff.mp i.1.2).2.2
  have hP (i : Copies T) : (∫ t : ℝ, P i t) = h := by
    have hbot : 0 ≤ y i-r-h := by linarith only [hfloor i]
    simp only [P, windowPulse, integral_pulse, min_eq_right (by linarith [hy i] : y i-r ≤ T),
      max_eq_right hbot, sub_sub_cancel, max_eq_left hh]
  have hi : ∀ i : Copies T, Integrable (fun t => P i t * n i^3) :=
    fun i => (windowPulse_integrable T h (y i-r)).mul_const _
  have hmass : (∫ t : ℝ, ∑ i : Copies T, P i t * n i^3) = h * ∑ i, n i^3 := by
    rw [integral_finsetSum Finset.univ (fun i _ => hi i), Finset.mul_sum]
    simp only [integral_mul_const, hP]
  change h * (∑ i, n i ^ 3) ≤ ∫ t : ℝ, W t ^ 4
  rw [← hmass]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    (actual_window_pow_add_two_integrable T (h+2*r) 2)
  intro t
  let active := fun i : Copies T => t ∈ Ioc (max 0 (y i-r-h)) (min T (y i-r))
  have hpulse {i j : Copies T} (ha : active i) (hd : |y j-y i| ≤ r) :
      windowPulse T (h+2*r) (y j) t = 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hd
    obtain ⟨hb, he⟩ := ha
    have ht := (max_lt_iff.mp hb).2
    have ht' := he.trans (min_le_right _ _)
    apply indicator_of_mem
    exact ⟨max_lt ((max_lt_iff.mp hb).1) (by linarith),
      le_min (he.trans (min_le_left _ _)) (by linarith)⟩
  have hn (i : Copies T) (ha : active i) : n i ≤ W t := by
    change (((Finset.univ.filter (fun j : Copies T => |y j-y i| ≤ r)).card : ℕ) : ℝ) ≤
      ∑ j : Copies T, windowPulse T (h+2*r) (y j) t
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    by_cases hd : |y j-y i| ≤ r
    · simp [hd, hpulse ha hd]
    · simpa [hd] using pulse_nonneg T (h+2*r) (y j) t
  have hpoint (i : Copies T) : P i t * n i^3 ≤ windowPulse T (h+2*r) (y i) t * W t^3 := by
    by_cases ha : active i
    · have h1 : P i t = 1 := indicator_of_mem ha (fun _ => (1:ℝ))
      rw [h1, hpulse ha (by simpa using hr : |y i-y i| ≤ r), one_mul, one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hn i ha) 3
    · have h0 : P i t = 0 := indicator_of_notMem ha (fun _ => (1:ℝ))
      rw [h0, zero_mul]
      exact mul_nonneg (pulse_nonneg _ _ _ _) (pow_nonneg (actual_window_nonneg _ _ _) _)
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = W t^4 := by
      rw [← Finset.sum_mul]
      change W t * W t^3 = W t^4
      ring

/-- The third moment under occurrence sampling counts four copies at a height. -/
theorem sum_label_cube_eq_sum_ordinate_fourth (T : ℝ) :
    (∑ i : Copies T, (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ)^3) =
      ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^4 := by
  classical
  have hm : ∀ i ∈ (Finset.univ : Finset (Copies T)), copyOrdinate T i ∈ actualOrdinateSupport T :=
    fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have H := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Copies T)))
    (t := actualOrdinateSupport T) (g := copyOrdinate T) hm
    (fun τ => (actualOrdinateMultiplicity T τ : ℝ)^3)
  rw [← H]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (actualOrdinateMultiplicity T τ : ℝ) * _ = _
  ring

/-- The equal-height fourth-power contribution, with coefficient exactly h. -/
theorem ordinate_fourth_le_window_fourth {T h : ℝ} (hh : 0 ≤ h)
    (hfloor : ∀ i : Copies T, h ≤ copyOrdinate T i) :
    h * (∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^4) ≤
      ∫ t : ℝ, actualWindowCount T h t ^ 4 := by
  simpa only [ordinateNeighborhoodCard_zero, sum_label_cube_eq_sum_ordinate_fourth,
    mul_zero, add_zero] using
    (neighborhood_cube_le_window_fourth (r := 0) hh le_rfl (by simpa using hfloor))

/-- At any fixed radius in mean spacings, Selberg's fourth moment bounds the
third moment of the hard neighborhood count as seen from a uniform occurrence. -/
theorem eventually_neighborhood_cube_of_selberg (hs : UnshiftedSelbergFourthMoment)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, (ordinateNeighborhoodCard T (R / (Real.log T / (2*Real.pi))) i : ℝ)^3) /
        (Ncount 0 T : ℝ) ≤ C := by
  obtain ⟨V,hV,hwin⟩ := boundedRankWindowMoment_of_unshifted_fourth
    (r := 1+2*R) (by linarith) hs
  refine ⟨8*V, by positivity, ?_⟩
  filter_upwards [hwin, ZeroDPPCorrelation.eventually_supported_width (1+R),
    eventually_count_ge_log, eventually_gt_atTop (1:ℝ)] with T hw hsupport hN hT
  let L := Real.log T / (2*Real.pi)
  let h := 1/L
  let r := R/L
  have hlog := Real.log_pos hT
  have hTp := zero_lt_one.trans hT
  have hL : 0 < L := div_pos hlog (by positivity)
  have hh : 0 < h := one_div_pos.mpr hL
  have hr : 0 ≤ r := div_nonneg hR hL.le
  have hf := (hsupport (1+R) (by linarith) le_rfl).2
  have hfloor (i : Copies T) : h+r ≤ copyOrdinate T i := by
    dsimp only [h, r, L]
    rw [← add_div]
    exact hf i
  have H := neighborhood_cube_le_window_fourth hh.le hr hfloor
  have hwidth : h+2*r = (1+2*R)/L := by dsimp only [h,r]; ring
  rw [hwidth] at H
  change (∫ t : ℝ, actualWindowCount T ((1+2*R)/L) t^4)/T ≤ V at hw
  have hNp : 0 < (Ncount 0 T : ℝ) := (mul_pos (mul_pos (by positivity) hTp) hlog).trans_le hN
  have hTN : T ≤ 8*h*(Ncount 0 T : ℝ) := by
    calc
      T = 8*h*((1/(16*Real.pi))*T*Real.log T) := by
        dsimp only [h,L]
        field_simp [Real.pi_ne_zero,hlog.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  apply (div_le_iff₀ hNp).mpr
  refine le_of_mul_le_mul_left ?_ hh
  calc
    _ ≤ _ := H
    _ ≤ V*T := (div_le_iff₀ hTp).mp hw
    _ ≤ V*(8*h*(Ncount 0 T : ℝ)) := mul_le_mul_of_nonneg_left hTN hV
    _ = _ := by ring

theorem eventually_ordinateMultiplicity_cube_of_selberg (hs : UnshiftedSelbergFourthMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ)^3) /
        (Ncount 0 T : ℝ) ≤ C := by
  simpa only [zero_div, ordinateNeighborhoodCard_zero] using
    (eventually_neighborhood_cube_of_selberg hs (R := 0) le_rfl)

private theorem tiedNeighbors_le_multiplicity (T : ℝ) (i : Copies T) :
    tiedNeighbors T i ≤ actualOrdinateMultiplicity T (copyOrdinate T i) := by
  classical
  rw [actualOrdinateMultiplicity, ← collision_row_eq_ordinateMultiplicity]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i ≠ j ∧ copyOrdinate T i = copyOrdinate T j
  · simp [h]
  · simp [h]

/-- Finite Hölder with the actual empirical third multiplicity moment.
Only labels at repeated heights enter the first moment of the excess. -/
theorem excess_le_repeatedFraction_two_thirds (T : ℝ) :
    (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) ≤
      repeatedLabelFraction T ^ (2/3 : ℝ) *
      (((∑ i : Copies T, (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ)^3) /
        (Ncount 0 T : ℝ)) ^ (1/3 : ℝ)) := by
  classical
  let m := (Ncount 0 T : ℝ)⁻¹
  let d := fun i : Copies T => (tiedNeighbors T i : ℝ)
  let w := fun i : Copies T => if tiedNeighbors T i = 0 then (0 : ℝ) else m
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hw (i : Copies T) : 0 ≤ w i := by dsimp only [w]; split_ifs <;> positivity
  have hd (i : Copies T) : 0 ≤ d i := Nat.cast_nonneg _
  have hmass : ∑ i, w i = repeatedLabelFraction T := by
    rw [repeatedLabelFraction, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : tiedNeighbors T i = 0 <;> simp [w,m,hi,one_div]
  have hfirst : (∑ i, w i * d i) =
      (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) := by
    rw [excess_eq_sum_tiedNeighbors, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : tiedNeighbors T i = 0 <;> simp [w,m,d,hi,div_eq_mul_inv,mul_comm]
  have hthird : (∑ i, w i * d i ^ (3 : ℝ)) ≤
      (∑ i : Copies T, (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ)^3) /
        (Ncount 0 T : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hdle : d i ≤ (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ) := by
      dsimp only [d]
      exact_mod_cast tiedNeighbors_le_multiplicity T i
    have hwle : w i ≤ m := by dsimp only [w]; split_ifs <;> first | exact hm | exact le_rfl
    rw [show d i ^ (3 : ℝ) = d i ^ 3 from Real.rpow_natCast _ 3, div_eq_inv_mul]
    exact mul_le_mul hwle (pow_le_pow_left₀ (hd i) hdle 3) (pow_nonneg (hd i) _) hm
  have H := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.univ : Finset (Copies T))
    (by norm_num : (1:ℝ) ≤ 3) w d hw hd
  rw [hfirst, hmass, show 1-(3:ℝ)⁻¹ = 2/3 by norm_num,
    show (3:ℝ)⁻¹ = 1/3 by norm_num] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i)
      (Real.rpow_nonneg (hd i) _))) hthird (by norm_num))
    (Real.rpow_nonneg (repeatedLabelFraction_nonneg T) _))

theorem eventually_excess_le_repeatedFraction_two_thirds (hs : UnshiftedSelbergFourthMoment) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) ≤
        repeatedLabelFraction T ^ (2/3 : ℝ) * B := by
  obtain ⟨C,hC,hb⟩ := eventually_ordinateMultiplicity_cube_of_selberg hs
  refine ⟨C^(1/3 : ℝ), Real.rpow_nonneg hC _, ?_⟩
  filter_upwards [hb] with T ht
  exact (excess_le_repeatedFraction_two_thirds T).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ht (by norm_num))
    (Real.rpow_nonneg (repeatedLabelFraction_nonneg T) _))

/-- Ties touching a deleted set pay at most two endpoint contributions.
The moment here is for total multiplicity at the same height. -/
theorem tie_deletion_le_multiplicity_cube (T : ℝ) (s : Finset (Copies T)) :
    |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) - normalizedTiesOn T s| ≤
      2 * (((Finset.univ \ s).card : ℝ) / (Ncount 0 T : ℝ)) ^ (2/3 : ℝ) *
        (((∑ i : Copies T, (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ)^3) /
          (Ncount 0 T : ℝ)) ^ (1/3 : ℝ)) := by
  classical
  let m := (Ncount 0 T : ℝ)⁻¹
  let K := fun i j : Copies T =>
    if i ≠ j ∧ copyOrdinate T i = copyOrdinate T j then (1:ℝ) else 0
  let E := Finset.univ \ s
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hK (i j : Copies T) : 0 ≤ K i j := by dsimp only [K]; split_ifs <;> norm_num
  have hsym (i j : Copies T) : K i j = K j i := by
    by_cases hij : i ≠ j ∧ copyOrdinate T i = copyOrdinate T j
    · have hji : j ≠ i ∧ copyOrdinate T j = copyOrdinate T i := ⟨hij.1.symm, hij.2.symm⟩
      simp only [K, if_pos hij, if_pos hji]
    · have hji : ¬ (j ≠ i ∧ copyOrdinate T j = copyOrdinate T i) :=
        fun h => hij ⟨h.1.symm, h.2.symm⟩
      simp only [K, if_neg hij, if_neg hji]
  have hweight (e : Copies T × Copies T) : tieWeight T e = m * K e.1 e.2 := by
    dsimp only [tieWeight,K,m]
    split_ifs <;> simp
  have hrow (i : Copies T) : MontgomeryExceptionalPairs.rowMass Finset.univ K i =
      (tiedNeighbors T i : ℝ) := by
    simp [MontgomeryExceptionalPairs.rowMass, K, tiedNeighbors]
  have hthree : (∑ i : Copies T, m * (MontgomeryExceptionalPairs.rowMass Finset.univ K i) ^ (3:ℝ)) ≤
      (∑ i : Copies T, (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ)^3) /
        (Ncount 0 T : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [hrow, show (tiedNeighbors T i : ℝ)^(3:ℝ) = (tiedNeighbors T i : ℝ)^3 from
      Real.rpow_natCast _ 3, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast tiedNeighbors_le_multiplicity T i) 3) hm
  have he : Finset.univ \ E = s := by ext i; simp [E]
  have hi := MontgomeryExceptionalPairs.signed_deletion_identity
    Finset.univ E (Finset.subset_univ _) (tieWeight T)
  rw [he] at hi
  rw [← normalizedTiesOn_univ, normalizedTiesOn, normalizedTiesOn, hi]
  simp only [hweight]
  rw [abs_of_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg hm (hK e.1 e.2))]
  have hfrac : (∑ _i ∈ E, m) ≤ (E.card : ℝ) / (Ncount 0 T : ℝ) := by
    simp [m, div_eq_mul_inv]
  have H := MontgomeryExceptionalPairs.incident_mass_le Finset.univ E (Finset.subset_univ _) K
    hK hsym hm (by norm_num : (1:ℝ) ≤ 3) hfrac hthree
  rw [show 1-(3:ℝ)⁻¹ = 2/3 by norm_num, show (3:ℝ)⁻¹ = 1/3 by norm_num] at H
  exact H

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.eventually_excess_le_repeatedFraction_two_thirds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_excess_le_repeatedFraction_two_thirds

end RiemannResearch.Analysis.PrimeCountingWindow
