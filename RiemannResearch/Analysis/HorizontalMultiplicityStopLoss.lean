import RiemannResearch.Analysis.GLSSHorizontalThirdMoment

/-! # Truncating horizontal multiplicity at a fixed strike

At ordinate multiplicity m, each of the m-1 consecutive ties carries m
ordered collision pairs. Truncating that mark at K gives a prime-two
criterion with an explicit quadratic tail. The GLSS horizontal multiplicity
convention is that of Goldston, Lee, Schettler and Suriajaya, Part I, §7,
doi:10.1112/mtk.70127.
-/

noncomputable section
open Filter Zeta23 Asymptotics
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GLSSHorizontalThirdMoment
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open GLSSPrimeTwoBand

/-- Strike K applied to the fibre size, once for each consecutive tie in the fibre. -/
def multiplicityStopLoss (T K : ℝ) : ℝ :=
  ∑ τ ∈ actualOrdinateSupport T, ((actualOrdinateMultiplicity T τ : ℝ) - 1) *
    max ((actualOrdinateMultiplicity T τ : ℝ) - K) 0

private theorem fibre_one_le {T τ : ℝ} (hτ : τ ∈ actualOrdinateSupport T) :
    1 ≤ (actualOrdinateMultiplicity T τ : ℝ) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hτ
  have hcard : 0 < actualOrdinateMultiplicity T τ := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact_mod_cast (show 1 ≤ actualOrdinateMultiplicity T τ from hcard)

private theorem excess_fibre_sum (T : ℝ) :
    (occurrenceExcess (copyOrdinate T) : ℝ) =
      ∑ τ ∈ actualOrdinateSupport T,
        ((actualOrdinateMultiplicity T τ : ℝ) - 1) * actualOrdinateMultiplicity T τ := by
  have hn : (Ncount 0 T : ℝ) =
      ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) := by
    exact_mod_cast actualCount_eq_sum_ordinateMultiplicity T
  have hs : (actualCollision T : ℝ) =
      ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2 := by
    exact_mod_cast actualCollision_eq_sum_multiplicity_sq T
  have he : (actualCollision T : ℝ) = (Ncount 0 T : ℝ) +
      (occurrenceExcess (copyOrdinate T) : ℝ) := by
    exact_mod_cast (show actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) by
      simpa only [actualCollision, card_copies] using
        occurrenceCollision_eq_card_add_excess (copyOrdinate T))
  simp_rw [show ∀ m : ℝ, (m-1)*m = m^2-m by intro m; ring]
  rw [Finset.sum_sub_distrib, ← hs, ← hn]
  linarith only [he]

private theorem adjacent_fibre_sum (T : ℝ) :
    (zeroInteriorGapCount T : ℝ) =
      ∑ τ ∈ actualOrdinateSupport T, ((actualOrdinateMultiplicity T τ : ℝ) - 1) := by
  have hn : (Ncount 0 T : ℝ) =
      ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) := by
    exact_mod_cast actualCount_eq_sum_ordinateMultiplicity T
  have ha : (zeroInteriorGapCount T : ℝ) + ((actualOrdinateSupport T).card : ℝ) =
      (Ncount 0 T : ℝ) := by exact_mod_cast zeroInteriorGapCount_add_support T
  simp only [Finset.sum_sub_distrib, ← hn, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith only [ha]

theorem multiplicityStopLoss_nonneg (T K : ℝ) : 0 ≤ multiplicityStopLoss T K :=
  Finset.sum_nonneg fun _ hτ => mul_nonneg (sub_nonneg.mpr (fibre_one_le hτ)) (le_max_right _ _)

/-- Exact finite truncation, including the residual mark paid at every fibre above K. -/
theorem excess_eq_capped_add_stopLoss (T K : ℝ) :
    (occurrenceExcess (copyOrdinate T) : ℝ) =
      (∑ τ ∈ actualOrdinateSupport T, ((actualOrdinateMultiplicity T τ : ℝ) - 1) *
        min (actualOrdinateMultiplicity T τ : ℝ) K) + multiplicityStopLoss T K := by
  rw [excess_fibre_sum, multiplicityStopLoss, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  let m : ℝ := actualOrdinateMultiplicity T τ
  change (m-1)*m = (m-1)*min m K + (m-1)*max (m-K) 0
  by_cases hm : m ≤ K
  · rw [min_eq_left hm, max_eq_right (sub_nonpos.mpr hm)]
    ring
  · rw [min_eq_right (le_of_not_ge hm), max_eq_left (sub_nonneg.mpr (le_of_not_ge hm))]
    ring

/-- Finite stop-loss sandwich, uniform in the height, including empty cutoffs. -/
theorem multiplicityStopLoss_bounds (T : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    multiplicityStopLoss T K ≤ (occurrenceExcess (copyOrdinate T) : ℝ) ∧
    (occurrenceExcess (copyOrdinate T) : ℝ) ≤
      K * (zeroInteriorGapCount T : ℝ) + multiplicityStopLoss T K := by
  rw [excess_eq_capped_add_stopLoss T K, adjacent_fibre_sum, Finset.mul_sum]
  constructor
  · apply le_add_of_nonneg_left
    apply Finset.sum_nonneg
    intro τ hτ
    exact mul_nonneg (sub_nonneg.mpr (fibre_one_le hτ)) (le_min (Nat.cast_nonneg _) hK)
  · refine add_le_add ?_ le_rfl
    apply Finset.sum_le_sum
    intro τ hτ
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr (fibre_one_le hτ))

/-- Quadratic multiplicity tails at fixed strikes, after normalization by the number of labels. -/
def UniformMultiplicityTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
    multiplicityStopLoss T K / (Ncount 0 T : ℝ) < ε

/-- Consecutive ties plus a quadratic tail give precisely the GLSS asymptotics. -/
theorem glss_counts_iff_ties_and_multiplicity_tail :
    GLSSCountAsymptotics ↔ (Tendsto (fun T : ℝ =>
      (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) ∧ UniformMultiplicityTail) := by
  constructor
  · intro hg
    have he := horizontalMultiplicity_iff_excess_ratio.mp hg.horizontal
    have hn : ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) ≠ 0 :=
      eventually_count_pos.mono fun T hT => (Nat.cast_pos.mpr hT : (0:ℝ) < Ncount 0 T).ne'
    refine ⟨zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.mpr
      ((isEquivalent_iff_tendsto_one hn).mp hg.simpleCritical), ?_⟩
    intro ε hε
    refine ⟨1, le_rfl, ?_⟩
    filter_upwards [he.eventually_lt_const hε] with T hT
    exact (div_le_div_of_nonneg_right (multiplicityStopLoss_bounds T zero_le_one).1
      (Nat.cast_nonneg _)).trans_lt hT
  · rintro ⟨ht, htail⟩
    apply glss_counts_of_horizontal_multiplicity
    apply horizontalMultiplicity_iff_excess_ratio.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨K,hK,hw⟩ := htail (ε/2) (half_pos hε)
    have hscaled := ht.const_mul K
    rw [mul_zero] at hscaled
    filter_upwards [hw, hscaled.eventually_lt_const (half_pos hε)] with T hW hS
    have hb := div_le_div_of_nonneg_right
      (multiplicityStopLoss_bounds T (zero_le_one.trans hK)).2 (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))
    rw [add_div, mul_div_assoc] at hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith only [hb, hS, hW]

/-- The original band edges can be used with the quadratic tail in place of a cubic moment. -/
theorem glss_counts_iff_bandScore_and_multiplicity_tail (g : ℝ → ℝ)
    (hg : ∀ᶠ T in atTop, 0 ≤ g T) :
    GLSSCountAsymptotics ↔
      (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
        bandScore T (g T) H / (Ncount 0 T : ℝ) < ε) ∧ UniformMultiplicityTail :=
  glss_counts_iff_ties_and_multiplicity_tail.trans
    (and_congr (zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.trans
      (density_iff_bandScore g hg)) Iff.rfl)

/-- Cauchy–Schwarz needs only the cubic moment above the collision diagonal. -/
theorem excess_sq_le_ties_mul_third_sub_collision (T : ℝ) :
    (occurrenceExcess (copyOrdinate T) : ℝ)^2 ≤ (zeroInteriorGapCount T : ℝ) *
      (horizontalThird T - (actualCollision T : ℝ)) := by
  classical
  let m := fun τ : ℝ => (actualOrdinateMultiplicity T τ : ℝ)
  let S := actualOrdinateSupport T
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) S
    (r := fun τ => (m τ - 1) * m τ) (f := fun τ => m τ - 1)
    (g := fun τ => (m τ - 1) * (m τ)^2)
    (fun τ hτ => sub_nonneg.mpr (fibre_one_le hτ))
    (fun τ hτ => mul_nonneg (sub_nonneg.mpr (fibre_one_le hτ)) (sq_nonneg _))
    (fun τ _ => by apply le_of_eq; ring)
  have hs : (actualCollision T : ℝ) = ∑ τ ∈ S, m τ ^ 2 := by
    dsimp only [S, m]
    exact_mod_cast actualCollision_eq_sum_multiplicity_sq T
  have h3 : (∑ τ ∈ S, (m τ-1)*(m τ)^2) = horizontalThird T - (actualCollision T : ℝ) := by
    rw [hs]
    change _ = (∑ τ ∈ S, (m τ)^3) - _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    ring
  change (∑ τ ∈ S, (m τ-1)*m τ)^2 ≤ (∑ τ ∈ S, (m τ-1)) * _ at hc
  rw [← excess_fibre_sum T, ← adjacent_fibre_sum T, h3] at hc
  exact hc

/-- The optimal pointwise stop-loss bound K·(m−K)₊ ≤ m²/4 gives an
explicit tail estimate in terms of the cubic moment above the diagonal. -/
theorem four_strike_mul_stopLoss_le_third_sub_collision (T K : ℝ) :
    4*K*multiplicityStopLoss T K ≤ horizontalThird T - (actualCollision T : ℝ) := by
  have hs : (actualCollision T : ℝ) =
      ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2 := by
    exact_mod_cast actualCollision_eq_sum_multiplicity_sq T
  rw [hs, horizontalThird, ← Finset.sum_sub_distrib, multiplicityStopLoss, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro τ hτ
  let m : ℝ := actualOrdinateMultiplicity T τ
  have hm : 1 ≤ m := fibre_one_le hτ
  have point : 4*K*max (m-K) 0 ≤ m^2 := by
    by_cases h : K ≤ m
    · rw [max_eq_left (sub_nonneg.mpr h)]
      nlinarith only [sq_nonneg (m-2*K)]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), mul_zero]
      exact sq_nonneg _
  change 4*K*((m-1)*max (m-K) 0) ≤ m^3-m^2
  calc
    _ = (4*K*max (m-K) 0)*(m-1) := by ring
    _ ≤ m^2*(m-1) := mul_le_mul_of_nonneg_right point (sub_nonneg.mpr hm)
    _ = _ := by ring

theorem uniformMultiplicityTail_of_cubic (h3 : CubicUpper) : UniformMultiplicityTail := by
  obtain ⟨C,hC,hb⟩ := h3
  intro ε hε
  let K := max 1 (C/ε)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hCE : C ≤ K*ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  refine ⟨K,hK,?_⟩
  filter_upwards [hb, eventually_count_pos] with T h hN
  have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have htail : 4*K*multiplicityStopLoss T K ≤ C*(Ncount 0 T : ℝ) :=
    (four_strike_mul_stopLoss_le_third_sub_collision T K).trans
      ((sub_le_self _ (Nat.cast_nonneg _)).trans h)
  apply (div_lt_iff₀ hp).mpr
  by_contra! hbad
  have hm := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 4*K by positivity)
  have hc := mul_le_mul_of_nonneg_right hCE hp.le
  have hpos := mul_pos (mul_pos hKpos hε) hp
  nlinarith only [htail, hm, hc, hpos]

#print axioms glss_counts_iff_bandScore_and_multiplicity_tail
#print axioms excess_sq_le_ties_mul_third_sub_collision

end RiemannResearch.Analysis.GLSSHorizontalThirdMoment
