import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.MontgomeryWindowCountLaw
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.PrimeFactorialWindowCrowding
import RiemannResearch.Analysis.SelbergCollisionMultiplicity
import RiemannResearch.Analysis.SinePalmWindowMoment
import RiemannResearch.Analysis.MontgomeryLatticeSineComparison
import RiemannResearch.Analysis.MontgomeryFactorialDeweighting

/-!
# The order-two clipped contour observable and the Montgomery bandwidth

The all-width assertion is equivalent to positive-gap PCC together with the
vanishing distinct-label tie atom. Subtracting any test with a known limit
leaves an exact residual for each prescribed width. An atom-free-at-zero
first-gap limit gives density one for simple critical occurrences. Selberg's
fourth moment then makes the ordered tie proportion tend to zero. Under RH
Montgomery's 1973 theorem supplies smooth tests in its Fourier band. The
discrete sine process of Lagarias and Rodgers (arXiv:1907.03391, Theorem 1.8(i))
agrees there. The spectral aliases and the window discrepancy at every positive
width below one half are checked below.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open OrdinateCollisionCertificate MontgomeryPositiveGap SinePalmGapBlockSieve
open ActualZeroCollisionCertificate

/-- Exact match between the binomial moment and the signed contour. -/
theorem windowBinomialMoment_two_primeFactorial {A T h : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hh : 0 < h) :
    windowBinomialMoment T h 2 = h * primeWindowFactorial A T h / (2 * T) := by
  classical
  let c := primeWindow A T h
  have he := primeWindow_eq_actual_ae hA hb T hh.le
  have ha : Integrable (actualWindowCount T h) := windowCount_integrable _ _ _ _
  have ha2 : Integrable (fun t => actualWindowCount T h t ^ 2) :=
    windowCount_sq_integrable _ _ _ _
  have hi : Integrable c := ha.congr (he.mono fun _ e => e.symm)
  have hi2 : Integrable (fun t => c t ^ 2) :=
    ha2.congr (he.mono fun _ e => congrArg (fun x : ℝ => x ^ 2) e.symm)
  have choose (n : ℕ) : (n.choose 2 : ℝ) = ((n : ℝ) ^ 2 - n) / 2 := by
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      have h := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 2
      norm_num [Nat.descFactorial_succ, Nat.factorial] at h
      have e := congrArg (fun k : ℕ => (k : ℝ)) h
      push_cast at e ⊢
      nlinarith only [e]
  have eqFun : (Ioc 0 T).indicator (fun t => ((clippedLabelCount T h t).choose 2 : ℝ)) =
      fun t => (c t ^ 2 - c t) / 2 := by
    funext t
    by_cases ht : t ∈ Ioc 0 T
    · rw [indicator_of_mem ht, choose, clippedLabelCount_primeWindow hA hb hh.le ht]
    · simp [c, primeWindow, ht]
  unfold windowBinomialMoment primeWindowFactorial
  rw [← integral_indicator measurableSet_Ioc, eqFun, integral_div, integral_sub hi2 hi]
  dsimp [c]
  field_simp [hh.ne']

/-- Genuine ties contribute q times the ordered excess divided by twice the
unfolded observation length. The remaining integral uses strictly positive gaps. -/
theorem windowBinomialMoment_two_split {A T q : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 1 < T) (hq : 0 < q) (hc : q / unfoldingScale T ≤ A) :
    windowBinomialMoment T (q / unfoldingScale T) 2 =
      q * (occurrenceExcess (copyOrdinate T) : ℝ) / (2 * T * unfoldingScale T) +
        ∫ u in (0 : ℝ)..q, positiveGapMass T u := by
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  rw [windowBinomialMoment_two_primeFactorial hA hb (div_pos hq hs)]
  have H := primeFactorialSlope_eq_ties_add_positiveGaps hA hb hT hq hc
  field_simp [hs.ne', (zero_lt_one.trans hT).ne', hq.ne'] at H ⊢
  linarith only [H]

private theorem eventually_two_eq_excess {A q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hq : 0 < q) : ∀ᶠ T : ℝ in atTop,
    windowBinomialMoment T (q / unfoldingScale T) 2 =
      (unfoldedWindowEnergy T q - unfoldedWindowMean T q) / 2 := by
  have hw : Tendsto (fun T : ℝ => q / unfoldingScale T) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (q * (2 * Real.pi))
    simpa [unfoldingScale, div_div_eq_mul_div, div_eq_mul_inv, mul_assoc] using h
  filter_upwards [hw.eventually_lt_const hA, eventually_gt_atTop (1 : ℝ)] with T hc hT
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  rw [windowBinomialMoment_two_primeFactorial hA hb (div_pos hq hs)]
  have H := primeFactorialSlope_eq_window_excess hA hb hT hq hc.le
  field_simp [hs.ne', (zero_lt_one.trans hT).ne', hq.ne'] at H ⊢
  linarith only [H]

/-- The requested sharp comparison at every fixed positive width. -/
def SharpSecondFactorialComparison : Prop :=
  ∀ q : ℝ, 0 < q → Tendsto (fun T => windowBinomialMoment T (q / unfoldingScale T) 2)
    atTop (𝓝 (∫ u in (0 : ℝ)..q, sineGapMass u))

theorem sharpSecondFactorial_iff_positiveGapPCC_and_ties {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) :
    SharpSecondFactorialComparison ↔ PositiveGapPCC ∧ Tendsto firstCoeffTieMass atTop (𝓝 0) := by
  rw [← firstCoeff_transfer_iff_positiveGapPCC_and_ties, firstCoeffTransfer_iff_sineWindowMoment]
  constructor
  · intro h q hq
    have H := ((h q hq).const_mul 2).add (unfoldedWindowMean_tendsto q)
    rw [sineWindowEnergy, add_comm q]
    apply H.congr'
    filter_upwards [eventually_two_eq_excess hA hb hq] with T ht
    rw [ht]; ring
  · intro h q hq
    have H := ((h q hq).sub (unfoldedWindowMean_tendsto q)).div_const 2
    rw [show (sineWindowEnergy q - q) / 2 = ∫ u in (0 : ℝ)..q, sineGapMass u by
      unfold sineWindowEnergy; ring] at H
    exact H.congr' ((eventually_two_eq_excess hA hb hq).mono fun _ e => e.symm)

/-- A typical occurrence converges in the multiplicity and real-part marks to
(1,1/2) whenever its unfolded first-gap law converges to a law without a zero
atom. Bounded tests need no regularity because the good marks are exact. -/
theorem markedLaw_of_firstGapLaw {u : ℝ → ℝ} {μ : FiniteMeasure ℝ}
    (hw : Tendsto (firstGapLaw u) atTop (𝓝 μ)) (h0 : (μ : Measure ℝ) {0} = 0)
    (f : ℕ → ℝ → ℝ) {B : ℝ} (hB : ∀ m β, |f m β| ≤ B) :
    Tendsto (fun T : ℝ => (∑ i : Copies T, f (zeroMult i.1.1) i.1.1.re) / (Ncount 0 T : ℝ))
      atTop (𝓝 (f 1 (1/2))) := by
  classical
  have hmass := (singleton_and_simpleCritical_density_of_firstGapLaw hw h0).2
  let z := f 1 (1/2)
  let av := fun T : ℝ => (∑ i : Copies T, f (zeroMult i.1.1) i.1.1.re) / (Ncount 0 T : ℝ)
  have hlim : Tendsto (fun T : ℝ =>
      2 * B * (1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub hmass).const_mul (2*B)
  have herr : Tendsto (fun T => av T - z) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_count_pos] with T hN
    let g := fun i : Copies T => f (zeroMult i.1.1) i.1.1.re
    let G := simpleCriticalCopies T
    have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
    have row (i : Copies T) : |g i - z| ≤ if i ∈ G then 0 else 2 * B := by
      by_cases h : i ∈ G
      · obtain ⟨hβ,hm⟩ := (Finset.mem_filter.mp (show i ∈ simpleCriticalCopies T from h)).2
        simp [h,g,z,hβ,hm]
      · rw [if_neg h]
        calc
          |g i - z| ≤ |g i| + |z| := abs_sub _ _
          _ ≤ 2 * B := by linarith [hB (zeroMult i.1.1) i.1.1.re, hB 1 (1/2)]
    have hsum := (Finset.abs_sum_le_sum_abs (fun i => g i - z) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => row i)
    have hc : ((Finset.univ \ G).card : ℝ) = (Ncount 0 T : ℝ) - (simpleCriticalCount T : ℝ) := by
      have H := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
      rw [Finset.card_univ, card_copies] at H
      have H' := congrArg (fun x : ℕ => (x : ℝ)) H
      push_cast at H'
      change _ = _ - (G.card : ℝ)
      linarith
    have hbad : (∑ i : Copies T, if i ∈ G then (0:ℝ) else 2 * B) =
        ((Finset.univ \ G).card : ℝ) * (2 * B) := by
      have hfilter : Finset.univ.filter (fun i : Copies T => i ∉ G) = Finset.univ \ G := by
        ext i
        simp
      calc
        _ = ∑ i : Copies T, if i ∉ G then 2 * B else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ G <;> simp [hi]
        _ = _ := by
          rw [← Finset.sum_filter, hfilter]
          simp [nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_copies,
      nsmul_eq_mul, hbad, hc] at hsum
    rw [Real.norm_eq_abs]
    change |(∑ i, g i) / (Ncount 0 T : ℝ) - z| ≤ _
    rw [show (∑ i, g i) / (Ncount 0 T : ℝ) - z =
      ((∑ i, g i) - (Ncount 0 T : ℝ) * z) / (Ncount 0 T : ℝ) by field_simp,
      abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact hsum.trans_eq (by field_simp)
  simpa only [sub_add_cancel, zero_add, av, z] using herr.add_const z

private theorem tiedNeighbors_add_one (T : ℝ) (i : Copies T) :
    tiedNeighbors T i + 1 = actualOrdinateMultiplicity T (copyOrdinate T i) := by
  classical
  unfold actualOrdinateMultiplicity
  rw [← collision_row_eq_ordinateMultiplicity (copyOrdinate T) i]
  unfold tiedNeighbors
  have hdiag : (∑ j : Copies T, if i = j then (1 : ℕ) else 0) = 1 := by simp
  conv_lhs => rhs; rw [← hdiag]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

/-- A repeated label is precisely an occurrence outside the singleton fibres.
The totalized quotient also covers empty cutoffs. -/
theorem repeatedLabelFraction_eq_singleton_deficit (T : ℝ) :
    repeatedLabelFraction T =
      ((Ncount 0 T : ℝ) - (singletonOrdinateCount T : ℝ)) / (Ncount 0 T : ℝ) := by
  classical
  let w := fun τ : ℝ => if actualOrdinateMultiplicity T τ = 1 then (1 : ℝ) else 0
  have maps (i : Copies T) (_ : i ∈ Finset.univ) : copyOrdinate T i ∈ actualOrdinateSupport T :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have singles : (∑ i : Copies T, w (copyOrdinate T i)) = (singletonOrdinateCount T : ℝ) := by
    calc
      _ = ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) * w τ := by
        simpa only [Finset.sum_const, nsmul_eq_mul, actualOrdinateMultiplicity,
          OrdinateCollisionCertificate.ordinateMultiplicity] using (Finset.sum_fiberwise_of_maps_to' maps w).symm
      _ = ∑ τ ∈ actualOrdinateSupport T, w τ := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases h : actualOrdinateMultiplicity T τ = 1 <;> simp [w, h]
      _ = _ := by
        dsimp only [w, singletonOrdinateCount]
        rw [← Finset.sum_filter]
        simp
  have row (i : Copies T) :
      (if tiedNeighbors T i = 0 then (0 : ℝ) else 1) = 1 - w (copyOrdinate T i) := by
    have he := tiedNeighbors_add_one T i
    have h : actualOrdinateMultiplicity T (copyOrdinate T i) = 1 ↔ tiedNeighbors T i = 0 := by
      omega
    by_cases hz : tiedNeighbors T i = 0 <;> simp [w, h, hz]
  unfold repeatedLabelFraction
  simp_rw [row]
  rw [Finset.sum_sub_distrib, singles]
  rw [Finset.sum_const, Finset.card_univ, card_copies]
  simp only [nsmul_eq_mul, mul_one]

/-- Reflection gives three or more labels at a shared simple critical height.
Consequently the fraction of labels in repeated fibres costs at most 3/2
times the fraction outside the simple critical set. -/
theorem twice_repeatedLabelFraction_le {T : ℝ} (hN : 0 < Ncount 0 T) :
    2 * repeatedLabelFraction T ≤
      3 * (1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) := by
  rw [repeatedLabelFraction_eq_singleton_deficit]
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have h : 3 * (simpleCriticalCount T : ℝ) ≤
      (Ncount 0 T : ℝ) + 2 * (singletonOrdinateCount T : ℝ) := by
    exact_mod_cast three_mul_simpleCriticalCount_le T
  field_simp [hn]
  linarith only [h]

/-- Bound the squared ordered tie proportion at each nonempty cutoff by the
simple-critical deficit times the observed second moment of tied neighbors. -/
theorem orderedTieFraction_sq_le_simpleCritical_deficit {T : ℝ} (hN : 0 < Ncount 0 T) :
    ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ)) ^ 2 ≤
      ((3 / 2 : ℝ) * (1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))) *
        ((∑ i : Copies T, (tiedNeighbors T i : ℝ) ^ 2) / (Ncount 0 T : ℝ)) := by
  apply (excess_sq_le_repeatedFraction_mul_tieMoment T).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [twice_repeatedLabelFraction_le hN]

/-- Selberg's one-width fourth-moment input controls the quadratic weighting
of rare tied labels. All analytic copies and all reflected companions are retained. -/
theorem orderedTieFraction_tendsto_of_simpleCritical_density
    (hs : UnshiftedSelbergFourthMoment)
    (hd : Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  apply (collision_density_iff_repeatedLabelFraction_of_selberg hs).mpr
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hd).const_mul (3 / 2 : ℝ)
  simp only [sub_self, mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall repeatedLabelFraction_nonneg) _ hlim
  filter_upwards [eventually_count_pos] with T hN
  linarith only [twice_repeatedLabelFraction_le hN]

/-- For an atom-free-at-zero first-gap limit, the all-width sharp contour
comparison now requires precisely the positive-gap pair correlation conjecture.
Selberg (Goldston, Theorem 8, (10.5), arXiv:math/0412313) is the external
moment input controlling the ordered tie excess. -/
theorem sharpSecondFactorial_iff_positiveGapPCC_of_firstGapLaw
    (hs : UnshiftedSelbergFourthMoment) {u : ℝ → ℝ} {μ : FiniteMeasure ℝ}
    (hw : Tendsto (firstGapLaw u) atTop (𝓝 μ)) (h0 : (μ : Measure ℝ) {0} = 0) :
    SharpSecondFactorialComparison ↔ PositiveGapPCC := by
  obtain ⟨A, hA, _, hb⟩ := exists_empty_lower_landau_cutoff
  have hd := (singleton_and_simpleCritical_density_of_firstGapLaw hw h0).2
  have h := (orderedTieFraction_tendsto_of_simpleCritical_density hs hd).div_const 2
  have ht : Tendsto firstCoeffTieMass atTop (𝓝 0) := by
    change Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (2 * (Ncount 0 T : ℝ))) atTop (𝓝 0)
    simpa only [zero_div, div_div, mul_comm (Ncount 0 _ : ℝ) 2] using h
  rw [sharpSecondFactorial_iff_positiveGapPCC_and_ties hA hb, and_iff_left ht]

/-- Weak convergence of the translated count itself, with square-tail control,
gives its factorial moment. The limiting law must supply its second moment. -/
theorem windowBinomialMoment_two_of_countLaw {A q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hq : 0 < q) {ν : Measure ℝ} (hw : WindowCountWeakLimit q ν)
    (hf : MicroscopicCountTail.BoundedTranslatedFourthMoment q)
    (hi : Integrable (fun x : ℝ => x^2) ν) :
    Tendsto (fun T => windowBinomialMoment T (q / unfoldingScale T) 2)
      atTop (𝓝 (((∫ x : ℝ, x^2 ∂ν) - q) / 2)) := by
  have henergy := window_energy_of_weak_count_limit hw hf hi
  have H := (henergy.sub (unfoldedWindowMean_tendsto q)).div_const 2
  exact H.congr' ((eventually_two_eq_excess hA hb hq).mono fun _ e => e.symm)

/-- The triangle used by a pair of occurrence labels in a translated window. -/
def pairWindowTent (q x : ℝ) : ℝ := max (q - |x|) 0

private theorem integral_pairWindowTent {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    (∫ x, pairWindowTent q x ∂(factorialGapMeasure T (unfoldingScale T))) =
      (T * unfoldingScale T * unfoldedWindowEnergy T q - (Ncount 0 T : ℝ) * q) /
        (Ncount 0 T : ℝ) := by
  classical
  let s := unfoldingScale T
  let d := fun i j : Copies T => copyOrdinate T i - copyOrdinate T j
  let F := fun i j => pairWindowTent q (s * d i j)
  have hs : 0 < s := div_pos (Real.log_pos hT) (by positivity)
  have diag (i : Copies T) : F i i = q := by simp [F, d, pairWindowTent, hq]
  have row (i : Copies T) :
      (∑ j ∈ Finset.univ.erase i, F i j) = (∑ j, F i j) - q := by
    have H := Finset.sum_erase_add Finset.univ (F i) (Finset.mem_univ i)
    rw [diag] at H
    linarith
  have phys (i j : Copies T) : F i j = s * max (q / s - |d i j|) 0 := by
    unfold F pairWindowTent
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero, abs_mul, abs_of_pos hs, mul_sub,
      mul_div_cancel₀ q hs.ne']
  rw [(integral_factorialGapMeasure T s _).2]
  change (∑ i : Copies T, ∑ j ∈ Finset.univ.erase i, F i j) / _ = _
  simp_rw [row, phys]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul,
    ← Finset.mul_sum]
  unfold unfoldedWindowEnergy actualPhysicalTriangleEnergy
  change (s * _ - _) / _ = (T * s * ((∑ i : Copies T, ∑ j : Copies T,
    max (q / s - |d i j|) 0) / T) - _) / _
  have cancel (v : ℝ) : T * s * (v / T) = s * v := by
    field_simp [(zero_lt_one.trans hT).ne']
  rw [cancel]

/-- Given the deweighted Montgomery limit for a smooth in-band test f, the
missing comparison at q is exactly the limit for the remaining test tent - f. -/
theorem secondFactorial_iff_residual {A q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hq : 0 < q) (f : ℝ → ℝ) {c : ℝ}
    (hf : Tendsto (fun T => ∫ x, f x ∂(factorialGapMeasure T (unfoldingScale T))) atTop (𝓝 c)) :
    Tendsto (fun T => windowBinomialMoment T (q / unfoldingScale T) 2)
      atTop (𝓝 (∫ u in (0 : ℝ)..q, sineGapMass u)) ↔
    Tendsto (fun T => ∫ x, pairWindowTent q x - f x ∂(factorialGapMeasure T (unfoldingScale T)))
      atTop (𝓝 (2 * (∫ u in (0 : ℝ)..q, sineGapMass u) - c)) := by
  let g := fun T => ∫ x, pairWindowTent q x ∂(factorialGapMeasure T (unfoldingScale T))
  let ratio := fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)
  have hn : Tendsto ratio atTop (𝓝 1) := by
    simpa only [ratio, unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have exactPair : ∀ᶠ T : ℝ in atTop,
      ratio T * g T = 2 * windowBinomialMoment T (q / unfoldingScale T) 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos,
      eventually_two_eq_excess hA hb hq] with T hT hN e
    dsimp only [ratio, g]
    rw [integral_pairWindowTent hT hq.le, e, unfoldedWindowMean]
    have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
    change _ = 2 * ((unfoldedWindowEnergy T q -
      (Ncount 0 T : ℝ) * (q / unfoldingScale T) / T) / 2)
    have hn' : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
    field_simp [hs.ne', (zero_lt_one.trans hT).ne', hn'.ne']
  have subTest (T : ℝ) := integral_sub (integral_factorialGapMeasure T (unfoldingScale T)
    (pairWindowTent q)).1 (integral_factorialGapMeasure T (unfoldingScale T) f).1
  simp_rw [subTest]
  constructor
  · intro h
    have H := (h.const_mul 2).div hn (by norm_num)
    simp only [div_one] at H
    apply (show Tendsto g atTop _ from H.congr' ?_).sub hf
    filter_upwards [exactPair, hn.eventually_const_lt zero_lt_one] with T e hp
    change 2 * windowBinomialMoment T (q / unfoldingScale T) 2 / ratio T = g T
    rw [← e, mul_div_cancel_left₀ _ hp.ne']
  · intro h
    have H := h.add hf
    simp only [sub_add_cancel] at H
    have H' := (hn.mul H).div_const 2
    simp only [one_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at H'
    apply H'.congr'
    filter_upwards [exactPair] with T e
    change (ratio T * g T) / 2 = _
    rw [e]; ring

end RiemannResearch.Analysis.PrimeCountingWindow

namespace RiemannResearch.Analysis.MontgomeryLatticeSine
open MontgomeryPositiveGap

/-- The half-lattice model agrees with the in-band data yet has zero binomial
window coefficient throughout the open interval below its spacing. The sine
coefficient has the explicit quartic lower bound on that same interval. -/
theorem halfLattice_smallWindow_separation {q : ℝ} (hq : 0 < q) (hhalf : q < 1/2) :
    (∫ u in (0 : ℝ)..q, latticeGapMass (1/2) u) = 0 ∧
    q ^ 4 / 12 ≤ ∫ u in (0 : ℝ)..q, sineGapMass u := by
  constructor
  · have hz : Set.EqOn (latticeGapMass (1/2)) (fun _ => 0) (uIcc (0 : ℝ) q) := by
      rw [uIcc_of_le hq.le]
      intro u hu
      exact latticeGapMass_below_spacing (by norm_num) (hu.2.trans_lt hhalf)
    rw [intervalIntegral.integral_congr hz]
    simp
  · have h := intervalIntegral.integral_mono_on (μ := volume) hq.le
      (f := fun u : ℝ => u^3 / 3) (g := sineGapMass)
      ((by fun_prop : Continuous (fun u : ℝ => u^3 / 3)).intervalIntegrable _ _)
      sineGapMass_mono.intervalIntegrable
      (fun _ hu => sineGapMass_lower_cubic hu.1 (hu.2.trans (by linarith)))
    rw [intervalIntegral.integral_div, integral_pow] at h
    norm_num at h
    linarith only [h]

/-- For the half lattice the reciprocal spikes and shifted tents are invisible
in the Montgomery band. Its quarter-window binomial moment is zero, while
the continuous sine coefficient is at least 1/3072. -/
theorem montgomeryBand_quarterWindow_separation :
    (∀ ξ : ℝ, |ξ| < 1 →
      (∑' m : ℤ, max (1 - |ξ - (m : ℝ) / (1/2 : ℝ)|) 0) = max (1 - |ξ|) 0 ∧
      ∀ m : ℤ, m ≠ 0 → ξ ≠ (m : ℝ) / (1/2 : ℝ)) ∧
    (∫ u in (0 : ℝ)..(1/4 : ℝ), latticeGapMass (1/2) u) = 0 ∧
    (1/3072 : ℝ) ≤ ∫ u in (0 : ℝ)..(1/4 : ℝ), sineGapMass u := by
  constructor
  · intro ξ hξ
    have ht : |ξ| < 1 / (1/2 : ℝ) - 1 := by norm_num; exact hξ
    exact ⟨periodized_tent_eq_in_band (by norm_num) ht,
      fun m hm => reciprocal_comb_off_band (by norm_num) ht hm⟩
  obtain ⟨hz, h⟩ := halfLattice_smallWindow_separation (q := 1/4) (by norm_num) (by norm_num)
  refine ⟨hz, ?_⟩
  convert h using 1 <;> norm_num

end RiemannResearch.Analysis.MontgomeryLatticeSine

#print axioms RiemannResearch.Analysis.PrimeCountingWindow.windowBinomialMoment_two_split
#print axioms RiemannResearch.Analysis.PrimeCountingWindow.sharpSecondFactorial_iff_positiveGapPCC_and_ties
#print axioms RiemannResearch.Analysis.PrimeCountingWindow.markedLaw_of_firstGapLaw
#print axioms RiemannResearch.Analysis.PrimeCountingWindow.windowBinomialMoment_two_of_countLaw
#print axioms RiemannResearch.Analysis.PrimeCountingWindow.secondFactorial_iff_residual
#print axioms RiemannResearch.Analysis.MontgomeryLatticeSine.montgomeryBand_quarterWindow_separation

namespace RiemannResearch.Analysis.PrimeCountingWindow
#print axioms orderedTieFraction_sq_le_simpleCritical_deficit
#print axioms orderedTieFraction_tendsto_of_simpleCritical_density
#print axioms sharpSecondFactorial_iff_positiveGapPCC_of_firstGapLaw
end RiemannResearch.Analysis.PrimeCountingWindow

#print axioms RiemannResearch.Analysis.MontgomeryLatticeSine.halfLattice_smallWindow_separation
