import RiemannResearch.Analysis.AriasRodgersFirstGapDensity
import RiemannResearch.Analysis.FujiiRowMomentProvider
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Horizontal multiplicity moments from the first zeta spacing

Every analytic occurrence is counted, including reflected off-line pairs
at the same ordinate. The power moment of order one is the ordinary count.
The successive moment differences retain all the weight of repeated
ordinates. A finite Cauchy–Schwarz inequality controls every such difference
by consecutive ties and one higher moment.

For the first spacing law, see Arias de Reyna and Rodgers, Theorem 2(iv),
https://arxiv.org/abs/2311.13441. Their Corollary 35 states the published Fujii
count estimates used as an explicit input to the row-moment provider.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

open ActualZeroCollisionCertificate OrdinateCollisionCertificate
open ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs MicroscopicRankCover

/-- Sum of a fixed power of the horizontal occurrence multiplicity. -/
def horizontalPowerMoment (k : ℕ) (T : ℝ) : ℝ :=
  ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^k

/-- Every extra occurrence in a fibre of size m contributes weight m^p. -/
def adjacentTieMoment (p : ℕ) (T : ℝ) : ℝ :=
  ∑ τ ∈ actualOrdinateSupport T,
    ((actualOrdinateMultiplicity T τ : ℝ) - 1) * (actualOrdinateMultiplicity T τ : ℝ) ^ p

private theorem one_le_horizontal_fibre {T τ : ℝ} (hτ : τ ∈ actualOrdinateSupport T) :
    1 ≤ (actualOrdinateMultiplicity T τ : ℝ) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hτ
  have hpos : 0 < actualOrdinateMultiplicity T τ := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact_mod_cast (show 1 ≤ actualOrdinateMultiplicity T τ from hpos)

theorem adjacentTieMoment_nonneg (p : ℕ) (T : ℝ) : 0 ≤ adjacentTieMoment p T :=
  Finset.sum_nonneg fun _ hτ =>
    mul_nonneg (sub_nonneg.mpr (one_le_horizontal_fibre hτ)) (by positivity)

theorem adjacentTieMoment_eq_sub (p : ℕ) (T : ℝ) :
    adjacentTieMoment p T = horizontalPowerMoment (p + 1) T - horizontalPowerMoment p T := by
  rw [horizontalPowerMoment, horizontalPowerMoment, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  rw [pow_succ]
  ring

theorem horizontalPowerMoment_one (T : ℝ) : horizontalPowerMoment 1 T = (Ncount 0 T : ℝ) := by
  simp only [horizontalPowerMoment, pow_one]
  exact_mod_cast (actualCount_eq_sum_ordinateMultiplicity T).symm

theorem adjacentTieMoment_zero (T : ℝ) : adjacentTieMoment 0 T = (zeroInteriorGapCount T : ℝ) := by
  rw [adjacentTieMoment_eq_sub, zero_add, horizontalPowerMoment_one]
  have h : (zeroInteriorGapCount T : ℝ) + ((actualOrdinateSupport T).card : ℝ) =
      (Ncount 0 T : ℝ) := by exact_mod_cast zeroInteriorGapCount_add_support T
  simp only [horizontalPowerMoment, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith only [h]

/-- The right-hand side uses the weighted excess of order 2p. -/
theorem adjacentTieMoment_sq_le (p : ℕ) (T : ℝ) :
    adjacentTieMoment p T ^ 2 ≤ (zeroInteriorGapCount T : ℝ) * adjacentTieMoment (2 * p) T := by
  let m := fun τ : ℝ => (actualOrdinateMultiplicity T τ : ℝ)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) (actualOrdinateSupport T)
    (r := fun τ => (m τ - 1) * (m τ) ^ p) (f := fun τ => m τ - 1)
    (g := fun τ => (m τ - 1) * (m τ) ^ (2 * p))
    (fun _ hτ => sub_nonneg.mpr (one_le_horizontal_fibre hτ))
    (fun τ hτ => mul_nonneg (sub_nonneg.mpr (one_le_horizontal_fibre hτ)) (by dsimp [m]; positivity))
    (fun τ _ => by rw [mul_pow, ← pow_mul, Nat.mul_comm p 2]; exact le_of_eq (by ring))
  rw [← adjacentTieMoment_zero]
  simpa only [adjacentTieMoment, pow_zero, mul_one, m] using h

private theorem horizontalPowerMoment_succ_le_rowMoment (p : ℕ) (T : ℝ) :
    horizontalPowerMoment (p + 1) T ≤
      ∑ i : Copies T, rowMass Finset.univ (gapWeight T) i ^ p := by
  classical
  have hmul (i : Copies T) : (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ) ≤
      rowMass Finset.univ (gapWeight T) i := by
    rw [actualOrdinateMultiplicity, ← collision_row_eq_ordinateMultiplicity, Nat.cast_sum, rowMass]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : copyOrdinate T i = copyOrdinate T j
    · have he : i.1.1.im = j.1.1.im := h
      simp [h, gapWeight, he]
    · simpa [h] using gapWeight_nonneg T i j
  have hm : ∀ i ∈ (Finset.univ : Finset (Copies T)), copyOrdinate T i ∈ actualOrdinateSupport T :=
    fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hf := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Copies T)))
    (t := actualOrdinateSupport T) (g := copyOrdinate T) hm
    (fun τ => (actualOrdinateMultiplicity T τ : ℝ) ^ p)
  calc
    _ = ∑ i : Copies T, (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ) ^ p := by
      rw [← hf]
      apply Finset.sum_congr rfl
      intro τ _
      simp only [Finset.sum_const, nsmul_eq_mul]
      change _ = (actualOrdinateMultiplicity T τ : ℝ) * _
      rw [pow_succ, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hmul i) _

private theorem adjacentTieMoment_le_power (p : ℕ) (T : ℝ) :
    adjacentTieMoment p T ≤ horizontalPowerMoment (p + 1) T := by
  rw [adjacentTieMoment_eq_sub]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity)

/-- For each p, a bound on the 2p-th row moment suffices to promote
vanishing consecutive tie density to vanishing weighted tie density. -/
theorem adjacentTieMoment_tendsto_zero_of_row_moment {p : ℕ}
    (hrow : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ * (rowMass Finset.univ (gapWeight T) i) ^ (2 * p)) ≤ C)
    (ht : Tendsto (fun T => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T => adjacentTieMoment p T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hrow
  let B := C + 1
  have hB : 0 < B := by dsimp [B]; linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const (div_pos (sq_pos_of_pos hε) hB),
    hbound, eventually_count_pos] with T hT hm hn
  let N : ℝ := Ncount 0 T
  have hN : 0 < N := Nat.cast_pos.mpr hn
  change (zeroInteriorGapCount T : ℝ) / N < ε^2 / B at hT
  change (∑ i : Copies T, N⁻¹ * (rowMass Finset.univ (gapWeight T) i) ^ (2 * p)) ≤ C at hm
  rw [← Finset.mul_sum, ← div_eq_inv_mul, div_le_iff₀ hN] at hm
  have hi : adjacentTieMoment (2 * p) T ≤ B * N :=
    ((adjacentTieMoment_le_power _ _).trans (horizontalPowerMoment_succ_le_rowMoment _ _)).trans
      (hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hN.le))
  have hq := (adjacentTieMoment_sq_le p T).trans
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have hlt : (zeroInteriorGapCount T : ℝ) * (B * N) < (ε * N)^2 := by
    calc
      _ < ((ε^2 / B) * N) * (B * N) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hN).mp hT) (mul_pos hB hN)
      _ = _ := by field_simp [hB.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (adjacentTieMoment_nonneg _ _) hN.le),
    div_lt_iff₀ hN]
  by_contra! hbad
  have hsq : (ε * N)^2 ≤ (adjacentTieMoment p T)^2 := by
    simpa only [pow_two] using mul_self_le_mul_self (mul_pos hε hN).le hbad
  exact (not_lt_of_ge (hsq.trans hq)) hlt

/-- Every fixed horizontal power sum has the same main term as the zero
count once the first-gap tie density vanishes and the microscopic count
moments are bounded. For k = 2 this is HMH. -/
theorem horizontalPowerMoment_tendsto_one_of_zeroGap
    (hrows : FujiiMicroscopicRowMoments)
    (ht : Tendsto (fun T => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun T => horizontalPowerMoment k T / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  induction k with
  | zero =>
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_count_pos] with T hT
    rw [← adjacentTieMoment_zero, adjacentTieMoment_eq_sub, zero_add, horizontalPowerMoment_one,
      sub_div, div_self (Nat.cast_pos.mpr hT : (0 : ℝ) < Ncount 0 T).ne', sub_sub_cancel]
  | succ p ih =>
    have hi : Tendsto (fun T => adjacentTieMoment p T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
      by_cases hp : p = 0
      · subst p
        simpa only [adjacentTieMoment_zero] using ht
      · exact adjacentTieMoment_tendsto_zero_of_row_moment
          (hrows (2 * p) (by omega)) ht
    have h := ih.add hi
    rw [add_zero] at h
    apply h.congr
    intro T
    rw [← add_div, adjacentTieMoment_eq_sub]
    congr 1
    ring

/-- Only the atom at zero of an actual first-spacing limit is used here.
The translated count-moment bounds are the separate Fujii input. -/
theorem horizontalPowerMoment_tendsto_one_of_firstGapLaw {u : ℝ → ℝ} {μ : FiniteMeasure ℝ}
    (hw : Tendsto (firstGapLaw u) atTop (𝓝 μ)) (h0 : (μ : Measure ℝ) {0} = 0)
    (hm : ∀ p : ℕ, BoundedRankWindowMoment (1 / Real.pi) p) (k : ℕ) :
    Tendsto (fun T => horizontalPowerMoment k T / (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  horizontalPowerMoment_tendsto_one_of_zeroGap (fujiiMicroscopicRowMoments_of_fixedWidth hm)
    (zeroGap_proportion_tendsto_of_firstGapLaw hw h0) k

/-- Higher moments of the repeated fibres alone have zero normalized mass. -/
theorem repeatedFibrePowers_tendsto_zero_of_zeroGap
    (hrows : FujiiMicroscopicRowMoments)
    (ht : Tendsto (fun T => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (p : ℕ) :
    Tendsto (fun T =>
      (∑ τ ∈ (actualOrdinateSupport T).filter (fun τ => 1 < actualOrdinateMultiplicity T τ),
        (actualOrdinateMultiplicity T τ : ℝ) ^ (p + 1)) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hz := (horizontalPowerMoment_tendsto_one_of_zeroGap hrows ht (p + 1)).sub
    (horizontalPowerMoment_tendsto_one_of_zeroGap hrows ht p)
  have hi : Tendsto (fun T => 2 * (adjacentTieMoment p T / (Ncount 0 T : ℝ))) atTop (𝓝 0) := by
    have h := hz.const_mul (2 : ℝ)
    simp only [sub_self, mul_zero] at h
    simpa only [← sub_div, ← adjacentTieMoment_eq_sub] using h
  apply squeeze_zero' _ _ hi
  · filter_upwards with T
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
  · filter_upwards with T
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.sum_filter, adjacentTieMoment, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro τ hτ
    by_cases hm : 1 < actualOrdinateMultiplicity T τ
    · have htwo : (2 : ℝ) ≤ actualOrdinateMultiplicity T τ := by
        exact_mod_cast (show 2 ≤ actualOrdinateMultiplicity T τ from hm)
      simp only [if_pos hm, pow_succ]
      calc
        _ ≤ (actualOrdinateMultiplicity T τ : ℝ) ^ p *
            (2 * ((actualOrdinateMultiplicity T τ : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    · simp only [if_neg hm]
      exact mul_nonneg (by norm_num) (mul_nonneg
        (sub_nonneg.mpr (one_le_horizontal_fibre hτ)) (by positivity))

open AriasRodgersSpacing ThreePrimeFirstGap

/-- A limit for the first chronological gap suffices. An atom at zero is the
only part of the limiting law that enters the proof. -/
theorem horizontalPowerMoment_tendsto_one_of_indexed_firstGap {μ : ProbabilityMeasure ℝ}
    (hw : Tendsto (fun N => labelLaw N (fun j => positions j 0)) atTop (𝓝 μ))
    (h0 : (μ : Measure ℝ) {0} = 0)
    (hm : ∀ p : ℕ, BoundedRankWindowMoment (1 / Real.pi) p) (k : ℕ) :
    Tendsto (fun T => horizontalPowerMoment k T / (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  horizontalPowerMoment_tendsto_one_of_zeroGap (fujiiMicroscopicRowMoments_of_fixedWidth hm)
    (tie_density_of_indexed_firstGap hw h0) k

/-- Condition (iv) yields the entire horizontal power moment hierarchy
once the published fixed-width count bounds are supplied. -/
theorem horizontalPowerMoment_tendsto_one_of_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hp : SinePalmForwardLaw P) (hIV : ConditionIV P)
    (hm : ∀ p : ℕ, BoundedRankWindowMoment (1 / Real.pi) p) (k : ℕ) :
    Tendsto (fun T => horizontalPowerMoment k T / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have hzero : (firstPalmLaw P : Measure ℝ) {0} = 0 :=
    measure_mono_null (by simp : ({0} : Set ℝ) ⊆ Set.Iic (0 : ℝ))
      (firstPalmLaw_Iic_zero hp)
  exact horizontalPowerMoment_tendsto_one_of_indexed_firstGap
    (actual_firstGap_tendsto ((gueSpacings_iff_conditionIV hp).mpr hIV)) hzero hm k

/-- Each tied edge contributes at least 2^p to the weighted tie sum. -/
theorem two_pow_mul_zeroGap_le_adjacentTieMoment (p : ℕ) (T : ℝ) :
    (2 : ℝ) ^ p * (zeroInteriorGapCount T : ℝ) ≤ adjacentTieMoment p T := by
  rw [← adjacentTieMoment_zero]
  unfold adjacentTieMoment
  simp only [pow_zero, mul_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro τ hτ
  let m : ℕ := actualOrdinateMultiplicity T τ
  change (2 : ℝ) ^ p * ((m : ℝ) - 1) ≤ ((m : ℝ) - 1) * (m : ℝ) ^ p
  by_cases h : m = 1
  · simp [h]
  · have hp : 1 ≤ (m : ℝ) := one_le_horizontal_fibre hτ
    have hp' : 1 ≤ m := by exact_mod_cast hp
    have htwo : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    rw [mul_comm ((2 : ℝ) ^ p)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) htwo p) (sub_nonneg.mpr hp)

/-- At every power the exact threshold set by a double ordinate
detects the presence of any tie below the cutoff. -/
theorem adjacentTieMoment_lt_two_pow_iff (p : ℕ) (T : ℝ) :
    adjacentTieMoment p T < (2 : ℝ) ^ p ↔ zeroInteriorGapCount T = 0 := by
  constructor
  · intro hl
    by_contra hne
    have h1 : (1 : ℝ) ≤ (zeroInteriorGapCount T : ℝ) := by
      exact_mod_cast (show 1 ≤ zeroInteriorGapCount T from Nat.pos_of_ne_zero hne)
    have hu := two_pow_mul_zeroGap_le_adjacentTieMoment p T
    have hge : (2 : ℝ) ^ p ≤ adjacentTieMoment p T := le_trans
      (le_mul_of_one_le_right (by positivity) h1) hu
    exact (not_lt_of_ge hge) hl
  · intro hz
    have hs : adjacentTieMoment p T ^ 2 ≤ 0 := by
      simpa only [hz, Nat.cast_zero, zero_mul] using adjacentTieMoment_sq_le p T
    have he : adjacentTieMoment p T = 0 := by
      by_contra h
      exact (not_lt_of_ge hs) (sq_pos_of_ne_zero h)
    rw [he]
    positivity

/-- A cofinal bound below the contribution of a single double ordinate
is equivalent to RH and simplicity of every nontrivial zero. -/
theorem rh_and_simple_iff_cofinal_below_tie_moment (p : ℝ → ℕ) :
    (RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
      ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ adjacentTieMoment (p T) T < (2 : ℝ) ^ (p T) := by
  rw [rh_and_simple_iff_cofinal_zeroGapCount]
  simp only [adjacentTieMoment_lt_two_pow_iff]

/-- Decay of the normalized weighted tie moment at growing order would
give the pointwise conclusion once 2^p reaches the zero-count scale. -/
theorem rh_and_simple_of_growing_tie_moment (p : ℝ → ℕ)
    (hscale : ∃ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) ≤ (2 : ℝ) ^ (p T))
    (hlim : Tendsto (fun T => adjacentTieMoment (p T) T / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply (rh_and_simple_iff_cofinal_below_tie_moment p).mpr
  apply frequently_atTop.mp
  apply (hscale.and_eventually
    ((hlim.eventually_lt_const zero_lt_one).and eventually_count_pos)).mono
  rintro T ⟨hT, hl, hn⟩
  have hN : (0 : ℝ) < Ncount 0 T := Nat.cast_pos.mpr hn
  have hh := (div_lt_iff₀ hN).mp hl
  rw [one_mul] at hh
  exact hh.trans_le hT

#print axioms adjacentTieMoment_sq_le
#print axioms horizontalPowerMoment_tendsto_one_of_conditionIV
#print axioms repeatedFibrePowers_tendsto_zero_of_zeroGap
#print axioms rh_and_simple_of_growing_tie_moment

end RiemannResearch.Analysis.ActualZeroOrdinate
