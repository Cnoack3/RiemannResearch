import RiemannResearch.Analysis.GLSSCorrectedCentralBin
import RiemannResearch.Analysis.GLSSPrimeTwoBand
import RiemannResearch.Analysis.FujiiRowMomentProvider
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# From consecutive ties to the horizontal second moment

Every horizontal fibre counts all occurrences, including zeros at different
real parts. The cubic bound below is the precise literature input. For its
derivation from Fujii's published short-window estimate (Arias de Reyna and
Rodgers, Corollary 35) see GLSS_WEAK_BIN_AND_PRIME_MODES.md.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GLSSHorizontalThirdMoment

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open GLSSPrimeTwoBand ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs MicroscopicRankCover

def horizontalThird (T : ℝ) : ℝ :=
  ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^3

def CubicUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, horizontalThird T ≤ C * (Ncount 0 T : ℝ)


/-- A single translated third count moment at physical width 2/log T supplies
the horizontal third moment, including fibres containing reflected pairs. -/
theorem cubicUpper_of_thirdWindow (hw : BoundedRankWindowMoment (1 / Real.pi) 1) :
    CubicUpper := by
  classical
  obtain ⟨C, hC, hr⟩ := microscopic_rowMoment_of_windowMoment 1 hw
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [hr,eventually_count_pos] with T ht hN
  have hp : (0:ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
  have hmul (i : Copies T) : (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ) ≤
      rowMass Finset.univ (gapWeight T) i := by
    rw [actualOrdinateMultiplicity, ← collision_row_eq_ordinateMultiplicity, Nat.cast_sum, rowMass]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : copyOrdinate T i = copyOrdinate T j
    · have he : i.1.1.im = j.1.1.im := h
      simp [h,gapWeight,he]
    · simpa [h] using gapWeight_nonneg T i j
  have hm : ∀ i ∈ (Finset.univ : Finset (Copies T)), copyOrdinate T i ∈ actualOrdinateSupport T :=
    fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have hf := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Copies T)))
    (t := actualOrdinateSupport T) (g := copyOrdinate T) hm
    (fun τ => (actualOrdinateMultiplicity T τ : ℝ)^2)
  have hs : (∑ i : Copies T, (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ)^2) =
      horizontalThird T := by
    rw [← hf]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (actualOrdinateMultiplicity T τ : ℝ) * _ = _
    ring
  change ∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ * (rowMass Finset.univ (gapWeight T) i)^2 ≤ C at ht
  rw [← Finset.mul_sum, ← div_eq_inv_mul, div_le_iff₀ hp] at ht
  rw [← hs]
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hmul i) 2).trans
    (ht.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) hp.le))

/-- The squared number of ordered distinct-label ties is at most the number
of tied consecutive gaps times the horizontal third moment. -/
theorem excess_sq_le_ties_mul_third (T : ℝ) :
    (occurrenceExcess (copyOrdinate T) : ℝ)^2 ≤ (zeroInteriorGapCount T : ℝ) * horizontalThird T := by
  classical
  let m := fun τ : ℝ => (actualOrdinateMultiplicity T τ : ℝ)
  let S := actualOrdinateSupport T
  have hpos (τ : ℝ) (hτ : τ ∈ S) : 1 ≤ m τ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hτ
    have hcard : 0 < actualOrdinateMultiplicity T τ := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    dsimp only [m]
    exact_mod_cast (show 1 ≤ actualOrdinateMultiplicity T τ from hcard)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) S
    (r := fun τ => m τ ^ 2 - m τ) (f := fun τ => m τ - 1) (g := fun τ => m τ ^ 3)
    (fun τ hτ => sub_nonneg.mpr (hpos τ hτ)) (fun τ _ => by dsimp [m]; positivity)
    (fun τ hτ => by nlinarith only [mul_nonneg (sq_nonneg (m τ)) (sub_nonneg.mpr (hpos τ hτ))])
  have hn : (Ncount 0 T : ℝ) = ∑ τ ∈ S, m τ := by
    dsimp only [S, m]
    exact_mod_cast actualCount_eq_sum_ordinateMultiplicity T
  have hs : (actualCollision T : ℝ) = ∑ τ ∈ S, m τ ^ 2 := by
    dsimp only [S, m]
    exact_mod_cast actualCollision_eq_sum_multiplicity_sq T
  have he : (actualCollision T : ℝ) = (Ncount 0 T : ℝ) + (occurrenceExcess (copyOrdinate T) : ℝ) := by
    exact_mod_cast (show actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) by
      simpa only [actualCollision, card_copies] using occurrenceCollision_eq_card_add_excess (copyOrdinate T))
  have ha : (zeroInteriorGapCount T : ℝ) + (S.card : ℝ) = (Ncount 0 T : ℝ) := by
    exact_mod_cast zeroInteriorGapCount_add_support T
  have h1 : (∑ τ ∈ S, (m τ ^ 2 - m τ)) = occurrenceExcess (copyOrdinate T) := by
    rw [Finset.sum_sub_distrib, ← hs, ← hn]
    linarith only [he]
  have h2 : (∑ τ ∈ S, (m τ - 1)) = zeroInteriorGapCount T := by
    simp only [Finset.sum_sub_distrib, ← hn, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [ha]
  rw [h1, h2] at hc
  simpa only [horizontalThird, S, m] using hc

/-- The paper's cubic moment bound promotes an adjacent-gap statement to HMH. -/
theorem glss_counts_iff_ties_of_cubic (h3 : CubicUpper) :
    GLSSCountAsymptotics ↔
      Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro h
    apply zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.mpr
    have hp : ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) ≠ 0 :=
      eventually_count_pos.mono fun T hT => (Nat.cast_pos.mpr hT : (0:ℝ) < Ncount 0 T).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hp).mp h.simpleCritical
  · intro ht
    apply glss_counts_of_horizontal_multiplicity
    apply horizontalMultiplicity_iff_excess_ratio.mpr
    obtain ⟨C,hC,hb⟩ := h3
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually_lt_const (div_pos (sq_pos_of_pos hε) hC),hb,eventually_count_pos]
      with T hT hbound hN
    have hp : (0:ℝ) < Ncount 0 T := Nat.cast_pos.mpr hN
    rw [lt_div_iff₀ hC, div_mul_eq_mul_div, div_lt_iff₀ hp] at hT
    have hq := (excess_sq_le_ties_mul_third T).trans
      (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))
    have hl := mul_lt_mul_of_pos_right hT hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
    by_contra! hbad
    have hx := mul_self_le_mul_self (mul_pos hε hp).le hbad
    nlinarith only [hx,hq,hl]

theorem glss_counts_iff_bandScore_of_cubic (h3 : CubicUpper) (g : ℝ → ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    GLSSCountAsymptotics ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
      bandScore T (g T) H / (Ncount 0 T : ℝ) < ε := by
  rw [glss_counts_iff_ties_of_cubic h3, zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one]
  exact density_iff_bandScore g hg

theorem glss_counts_iff_keptScore_of_thirdWindow
    (hw : BoundedRankWindowMoment (1 / Real.pi) 1) (E : (T : ℝ) → Finset (Copies T))
    (hd : Tendsto (fun T => ((E T).card : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    GLSSCountAsymptotics ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
      keptScore T (E T) H / (Ncount 0 T : ℝ) < ε := by
  rw [glss_counts_iff_ties_of_cubic (cubicUpper_of_thirdWindow hw),
    zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one]
  exact density_iff_keptScore E hd

/-- Both GLSS conclusions from one adaptive-width prime-two test and the
published fixed-window input. -/
theorem glss_counts_iff_bandScore_of_thirdWindow
    (hw : BoundedRankWindowMoment (1 / Real.pi) 1) (g : ℝ → ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    GLSSCountAsymptotics ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
      bandScore T (g T) H / (Ncount 0 T : ℝ) < ε :=
  glss_counts_iff_bandScore_of_cubic (cubicUpper_of_thirdWindow hw) g hg

end RiemannResearch.Analysis.GLSSHorizontalThirdMoment
