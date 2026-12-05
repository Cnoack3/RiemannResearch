import RiemannResearch.Analysis.AriasRodgersPrimeRanks
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.PrimeMellinMarkReadout
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.HMHMicroscopicStopLoss
import RiemannResearch.Analysis.InghamMovingBandDistinctOrdinates

/-!
# A single unordered tied pair in the microscopic stop-loss statistic

Subtracting the strictly positive pair contribution and restoring the occurrence
denominator gives the number of unordered tied pairs at every positive strike.
An upper bound for the inclusive statistic can certify their absence as well.
The finite sine comparison below leaves its one-sided arithmetic error explicit.
-/

noncomputable section

open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate MontgomeryPositiveGap SinePalmGapBlockSieve

/-- Counting unordered tied pairs, without the normalization by the zero count. -/
def rawTiedPairStopLoss (T q : ℝ) : ℝ :=
  (Ncount 0 T : ℝ) * ((pairStopLoss T q - strictPairStopLoss T q) / q)

/-- Every unordered tied pair contributes exactly one unit at every positive strike. -/
theorem rawTiedPairStopLoss_eq {T q : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 < q) :
    rawTiedPairStopLoss T q = (occurrenceExcess (copyOrdinate T) : ℝ) / 2 := by
  rw [rawTiedPairStopLoss, pairStopLoss_sub_strict_div hT hN hq, firstCoeffTieMass]
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp [hn] <;> ring

/-- Each genuine adjacent tie is a distinct unordered tied pair. -/
theorem zeroInteriorGapCount_le_rawTiedPairStopLoss {T q : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 < q) :
    (zeroInteriorGapCount T : ℝ) ≤ rawTiedPairStopLoss T q := by
  rw [rawTiedPairStopLoss_eq hT hN hq]
  have h := twice_retainedZeroGapCount_le_orderedExcess T Finset.univ
  rw [retainedZeroGapCount_univ] at h
  have hr : (2 : ℝ) * (zeroInteriorGapCount T : ℝ) ≤
      (occurrenceExcess (copyOrdinate T) : ℝ) := by exact_mod_cast h
  linarith only [hr]

/-- Cofinal recovery at the scale of a single pair, for any eventually positive strike. -/
theorem rh_and_simple_iff_rawTiedPairStopLoss_lt_one (q : ℝ → ℝ)
    (hq : ∀ᶠ T : ℝ in atTop, 0 < q T) :
    (RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
      ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ 1 < T ∧ 0 < Ncount 0 T ∧
        0 < q T ∧ rawTiedPairStopLoss T (q T) < 1 := by
  constructor
  · intro hg H
    obtain ⟨T, hHT, hT, hN, hqT⟩ := ((eventually_ge_atTop H).and
      ((eventually_gt_atTop (1 : ℝ)).and (eventually_count_pos.and hq))).exists
    refine ⟨T, hHT, hT, hN, hqT, ?_⟩
    rw [rawTiedPairStopLoss, pairStopLoss_sub_strict_div hT hN hqT,
      firstCoeffTieMass_eq_zero_of_rh_simple hg.1 hg.2 T, mul_zero]
    exact zero_lt_one
  · intro hc
    apply rh_and_simple_iff_cofinal_zeroGapCount.mpr
    intro H
    obtain ⟨T, hHT, hT, hN, hqT, hsmall⟩ := hc H
    have hs : (zeroInteriorGapCount T : ℝ) < 1 :=
      (zeroInteriorGapCount_le_rawTiedPairStopLoss hT hN hqT).trans_lt hsmall
    have hn : zeroInteriorGapCount T < 1 := by exact_mod_cast hs
    exact ⟨T, hHT, by omega⟩

/-- The inclusive stop-loss is a one-sided observable requiring no subtraction. -/
theorem rawTiedPairStopLoss_le_inclusive {T q : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 < q) :
    rawTiedPairStopLoss T q ≤ (Ncount 0 T : ℝ) * (pairStopLoss T q / q) := by
  rw [rawTiedPairStopLoss, pairStopLoss_sub_strict_div hT hN hq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := (firstCoeff_stopLoss_secant hT hN (q := 0) (h := q) le_rfl hq).1
  simpa [firstUnfoldedCoeff_zeroStrike, pairStopLoss, zero_mul, sub_zero] using h

/-- A comparison on the original unordered-pair put pays a quartic sine term
and the explicit arithmetic error before restoring the count denominator. -/
theorem rawTiedPairStopLoss_le_sine_budget {T q ε : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 < q)
    (hc : pairStopLoss T q ≤ SineSlitCollision.pairIntegral q + ε) :
    rawTiedPairStopLoss T q ≤
      (Ncount 0 T : ℝ) * ((Real.pi ^ 2 * q ^ 4 / 36 + ε) / q) := by
  apply (rawTiedPairStopLoss_le_inclusive hT hN hq).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right
    (hc.trans (add_le_add (SineSlitCollision.pairIntegral_le hq.le) le_rfl)) hq.le

/-- An actual one-sided sine comparison below one unordered pair on cofinal
cutoffs would rule out every off-line zero and every multiple zero. -/
theorem rh_and_simple_of_cofinal_stopLoss_sine_budget (q ε : ℝ → ℝ)
    (hq : ∀ᶠ T : ℝ in atTop, 0 < q T)
    (hc : ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ 1 < T ∧ 0 < Ncount 0 T ∧ 0 < q T ∧
      pairStopLoss T (q T) ≤ SineSlitCollision.pairIntegral (q T) + ε T ∧
      (Ncount 0 T : ℝ) * ((Real.pi ^ 2 * (q T)^4 / 36 + ε T) / q T) < 1) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply (rh_and_simple_iff_rawTiedPairStopLoss_lt_one q hq).2
  intro H
  obtain ⟨T, hHT, hT, hN, hqT, hcompare, hunit⟩ := hc H
  exact ⟨T, hHT, hT, hN, hqT, (rawTiedPairStopLoss_le_sine_budget hT hN hqT hcompare).trans_lt hunit⟩

/-- Each summand counts the later ranks in a single inverse-count fiber. -/
def primeRankTieReading (A T : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Ncount 0 T),
    (primePrefix A (ThreePrimeFirstGap.contourOrdinate A i) - ((i + 1 : ℕ) : ℝ))

theorem primeRankTieReading_eq_raw {A T q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hq : 0 < q) :
    primeRankTieReading A T = rawTiedPairStopLoss T q := by
  rw [rawTiedPairStopLoss_eq hT hN hq]
  have hn : 2 * (∑ i ∈ Finset.range (Ncount 0 T),
      ((Ncount 0 (cutoffOrdinate T i) - (i + 1) : ℕ) : ℝ)) =
      (occurrenceExcess (copyOrdinate T) : ℝ) := by exact_mod_cast firstCoeff_tied_prefix T
  have he : primeRankTieReading A T = ∑ i ∈ Finset.range (Ncount 0 T),
      ((Ncount 0 (cutoffOrdinate T i) - (i + 1) : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hl : i < Ncount 0 (ThreePrimeFirstGap.ordinate i) :=
      (AriasRodgersHeight.ordinate_le_iff_count i _).mp le_rfl
    rw [ThreePrimeFirstGap.ordinate_eq_cutoff hi'] at hl
    rw [ThreePrimeFirstGap.contourOrdinate_eq hA hb, ThreePrimeFirstGap.ordinate_eq_cutoff hi',
      primePrefix_eq_count hA hb, Nat.cast_sub (by omega : i + 1 ≤ Ncount 0 (cutoffOrdinate T i))]
  linarith only [he, hn]

/-- The explicit finite budget where a single tied pair still has unit mass. -/
theorem rawTiedPairStopLoss_lt_one_of_budget {T q ε a b : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 < q)
    (hc : pairStopLoss T q ≤ SineSlitCollision.pairIntegral q + ε)
    (ha : (Ncount 0 T : ℝ) * q^3 ≤ a) (hb : (Ncount 0 T : ℝ) * (ε/q) ≤ b)
    (hunit : Real.pi^2 / 36 * a + b < 1) : rawTiedPairStopLoss T q < 1 := by
  apply (rawTiedPairStopLoss_le_sine_budget hT hN hq hc).trans_lt
  calc
    _ = Real.pi^2 / 36 * ((Ncount 0 T : ℝ) * q^3) + (Ncount 0 T : ℝ) * (ε/q) := by
      field_simp [hq.ne'] <;> ring
    _ ≤ Real.pi^2 / 36 * a + b := add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hb
    _ < 1 := hunit

/-- An unconditional arithmetic instance at the first certified positive
height. There is exactly one occurrence through 15, so every positive
strike gives the same zero tied-pair count. -/
theorem rawTiedPairStopLoss_fifteen {q : ℝ} (hq : 0 < q) :
    rawTiedPairStopLoss 15 q = 0 := by
  have hc := XiFirstOrdinateCertificate.count_through_fifteen_eq_one
  have hs : Ncount 0 (cutoffOrdinate 15 0) ≤ 1 :=
    (Ncount_mono le_rfl (cutoffOrdinate_le 15 0)).trans_eq hc
  have he := firstCoeff_tied_prefix (15 : ℝ)
  rw [hc, Finset.sum_range_one] at he
  have hz : Ncount 0 (cutoffOrdinate 15 0) - (0+1) = 0 := by omega
  rw [hz] at he
  rw [rawTiedPairStopLoss_eq (by norm_num) (by omega) hq, ← he]
  norm_num

private theorem mem_root_dirac (v a : ℝ × ℕ) :
    v ∈ (MeasureTheory.Measure.dirac a).support ↔ v = a := by
  classical
  rw [MeasureTheory.Measure.support_eq_forall_isOpen]
  change (∀ U : Set (ℝ × ℕ), v ∈ U → IsOpen U → 0 < MeasureTheory.Measure.dirac a U) ↔ _
  constructor
  · intro h
    by_contra hn
    have hu : v ∈ ({a} : Set (ℝ × ℕ))ᶜ := by simpa using hn
    have hc := h _ hu isClosed_singleton.isOpen_compl
    simpa [MeasureTheory.Measure.dirac_apply, isClosed_singleton.isOpen_compl.measurableSet] using hc
  · rintro rfl U ha _
    rw [MeasureTheory.Measure.dirac_apply_of_mem ha]
    exact zero_lt_one

/-- For a root mark concentrated at (0,1), coverage of every actual mark
requires a cofinal bound below one tied pair. This concerns the root marginal. -/
theorem joint_rootMarkCoverage_iff_rawTiedPairStopLoss (μ : MeasureTheory.Measure (ℝ × ℕ))
    (hμ : μ = MeasureTheory.Measure.dirac (0,1)) (q : ℝ → ℝ)
    (hq : ∀ᶠ T : ℝ in atTop, 0 < q T) :
    (∀ T : ℝ, ∀ ρ ∈ cutoff T, (|ρ.re - 1/2|, zeroMult ρ) ∈ μ.support) ↔
      ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ 1 < T ∧ 0 < Ncount 0 T ∧
        0 < q T ∧ rawTiedPairStopLoss T (q T) < 1 := by
  subst μ
  simp only [mem_root_dirac, Prod.mk.injEq, abs_eq_zero, sub_eq_zero]
  rw [← rh_and_simple_iff_rawTiedPairStopLoss_lt_one q hq]
  constructor
  · intro h
    apply rh_and_simple_iff_cofinal_zeroGapCount.mpr
    intro H
    exact ⟨H, le_rfl, (zeroInteriorGapCount_eq_zero_iff H).mpr (h H)⟩
  · rintro ⟨hr, hm⟩ T ρ hρ
    have hcrit := MontgomeryFormFactor.cofinal_fejer_critical_line_iff.mp
      (MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH.mpr hr)
    exact ⟨hcrit T ρ hρ, hm ρ (mem_cutoff.mp hρ).1⟩

#print axioms joint_rootMarkCoverage_iff_rawTiedPairStopLoss

open scoped Classical in
/-- A single inclusive prime count at rank j tells whether rank j+1
has exactly the same height. Count such adjacent ties once each. -/
def primeAdjacentTieCount (A T : ℝ) : ℕ :=
  ((Finset.range (Ncount 0 T - 1)).filter (fun j =>
    ((j+1 : ℕ) : ℝ) < primePrefix A (ThreePrimeFirstGap.contourOrdinate A j))).card

theorem primeAdjacentTieCount_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (T : ℝ) :
    primeAdjacentTieCount A T = zeroInteriorGapCount T := by
  classical
  unfold primeAdjacentTieCount zeroInteriorGapCount
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h0 : j < Ncount 0 T := by omega
  have h1 : j+1 < Ncount 0 T := by omega
  rw [primePrefix_eq_count hA hb, ThreePrimeFirstGap.contourOrdinate_eq hA hb]
  have hcast : ((j+1 : ℕ) : ℝ) < (Ncount 0 (ThreePrimeFirstGap.ordinate j) : ℝ) ↔
      j+1 < Ncount 0 (ThreePrimeFirstGap.ordinate j) := by exact_mod_cast Iff.rfl
  rw [hcast, ← AriasRodgersHeight.ordinate_le_iff_count, ThreePrimeFirstGap.ordinate_eq_cutoff h1,
    ThreePrimeFirstGap.ordinate_eq_cutoff h0, cutoffGap, sub_eq_zero]
  exact ⟨fun h => le_antisymm h (cutoffOrdinate_monotone T (Nat.le_succ j)), fun h => h.le⟩

/-- Density one needs sublinear *adjacent* ties, without any full spacing
law or second moment of the multiplicity. -/
theorem simpleCriticalDensity_iff_primeAdjacentTieDensity {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ => (primeAdjacentTieCount A T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  simp_rw [primeAdjacentTieCount_eq hA hb]
  exact zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.symm

/-- GLSS Part I applies directly to vertical positive-gap PCC. Its published
unconditional Fujii estimate remains visible as an analytic input in Lean. -/
theorem primeAdjacentTieDensity_of_verticalPCC {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hp : PositiveGapPCC) (hf : FujiiArgumentIncrementUpper) :
    Tendsto (fun T : ℝ => (primeAdjacentTieCount A T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  (simpleCriticalDensity_iff_primeAdjacentTieDensity hA hb).mp
    (density_one_of_positiveGapPCC hp (shortWindowUpper_of_fujiiArgumentIncrement hf)).1

#print axioms primeAdjacentTieDensity_of_verticalPCC
#print axioms simpleCriticalDensity_iff_primeAdjacentTieDensity

#print axioms primeRankTieReading_eq_raw

#print axioms rh_and_simple_iff_rawTiedPairStopLoss_lt_one
#print axioms rh_and_simple_of_cofinal_stopLoss_sine_budget

end RiemannResearch.Analysis.PrimeCountingWindow
