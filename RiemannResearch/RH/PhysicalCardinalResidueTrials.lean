import RiemannResearch.RH.ParetoResidueCeiling
import RiemannResearch.RH.ParetoResidueTrialCertificates
import RiemannResearch.RH.PhysicalCardinalSchur
import RiemannResearch.RH.MixedConductorGramSites
import RiemannResearch.RH.RamanujanSaturationCriteria

/-!
# Positive physical heads from exact rational trials

Source: user-provided trials of ranks 4, 6 and 10, November 2026. All bounds
include the entire Pareto tail. A reflected trial gives a sharper site test using
orthogonality of the projection residual to every legal direction.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary ResidueCeiling

theorem packet_error_le_trial (D : ℕ) (a : List ℤ) :
    1 - packetMass a.length ≤ ‖hilbertOne - trial D a‖ ^ 2 := by
  have hm : trial D a ∈ Submodule.span ℝ (Set.range
      (fun i : Fin a.length => ramanujanPacketHilbert (i.val + 2))) := by
    rw [finitePacket_span_eq]
    exact (finiteSpace a.length).smul_mem _ (rawVector_mem 0 a (by simp))
  rw [← Fintype.range_linearCombination] at hm
  obtain ⟨v, hv⟩ := hm
  rw [← hv, packet_completion]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem normalize_positive (n k : ℕ) (h : 0 < hilbertSequence (projection (n + 1)) k) :
    0 < sectionCoordinate (n + 1) k := by
  rw [sectionCoordinate_eq, packetUnitMean, ← anchoredEvaluationCLM_apply, map_smul]
  simp only [smul_eq_mul, anchoredEvaluationCLM_apply, packetCandidate_eq_projection]
  exact mul_pos (inv_pos.mpr (packetMass_pos _ (Nat.succ_pos n))) h

/-- A trial certificate at a single rank proves positivity at all later ranks. -/
theorem head_positive_of_trial_error {m n k : ℕ} (hm : m ≤ n + 1) (hk : 0 < k)
    (h : 1 - packetMass m < positiveWeight k) : 0 < sectionCoordinate (n + 1) k :=
  normalize_positive n k (site_positive_of_residual_lt_weight hm hk h)

theorem first_four_positive (n k : ℕ) (hn : 4 ≤ n + 1) (hk : 0 < k) (h : k ≤ 4) :
    0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_trial_error hn hk
  have hb := (packet_error_le_trial 100 fourCoefficients).trans four_trial_error
  change 1 - packetMass 4 ≤ _ at hb
  exact hb.trans_lt (by interval_cases k <;> norm_num [positiveWeight])

theorem first_five_positive (n k : ℕ) (hn : 6 ≤ n + 1) (hk : 0 < k) (h : k ≤ 5) :
    0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_trial_error hn hk
  have hb := (packet_error_le_trial 100 sixCoefficients).trans six_trial_error
  change 1 - packetMass 6 ≤ _ at hb
  exact hb.trans_lt (by interval_cases k <;> norm_num [positiveWeight])

theorem first_six_positive (n k : ℕ) (hn : 10 ≤ n + 1) (hk : 0 < k) (h : k ≤ 6) :
    0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_trial_error hn hk
  have hb := (packet_error_le_trial 100 tenCoefficients).trans ten_trial_error
  change 1 - packetMass 10 ≤ _ at hb
  exact hb.trans_lt (by interval_cases k <;> norm_num [positiveWeight])

/-- Reflecting the difference between the target and a legal trial through
the projection space preserves its complete squared norm. -/
theorem reflected_trial_norm (N : ℕ) (f : ThresholdHilbert) (hf : f ∈ finiteSpace N) :
    ‖(projection N - f) - (hilbertOne - projection N)‖ ^ 2 = ‖hilbertOne - f‖ ^ 2 := by
  let e := hilbertOne - projection N
  let y := projection N - f
  have hp : projection N ∈ finiteSpace N :=
    ((finiteSpace N).orthogonalProjectionOnto hilbertOne).property
  have he : e ∈ (finiteSpace N)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have ho : inner ℝ e y = 0 :=
    ((finiteSpace N).mem_orthogonal' e).mp he y ((finiteSpace N).sub_mem hp hf)
  have ho' : inner ℝ y e = 0 := ((finiteSpace N).mem_orthogonal e).mp he y
    ((finiteSpace N).sub_mem hp hf)
  have ha : e + y = hilbertOne - f := by dsimp [e, y]; abel
  change ‖y - e‖ ^ 2 = _
  rw [← ha, norm_sub_sq_real, norm_add_sq_real]
  simp [ho, ho', add_comm]

/-- The reflected ball certifies a sign at any positive site, including sites
beyond the conductor rank. -/
theorem section_positive_of_reflected_trial (n k : ℕ) (f : ThresholdHilbert)
    (hf : f ∈ finiteSpace (n + 1)) (hk : 0 < k) (hp : 0 < 1 + hilbertSequence f k)
    (hc : ‖hilbertOne - f‖ ^ 2 < positiveWeight k * (1 + hilbertSequence f k) ^ 2) :
    0 < sectionCoordinate (n + 1) k := by
  apply normalize_positive
  let p := projection (n + 1)
  let x := (p - f) - (hilbertOne - p)
  have he : ‖x‖ ^ 2 = ‖hilbertOne - f‖ ^ 2 := reflected_trial_norm _ f hf
  have hs := (hilbertSequence_square_summable x).le_tsum k
    (fun j _ => mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _))
  rw [← hilbert_norm_weighted_sq, he] at hs
  have hx : hilbertSequence x k = 2 * hilbertSequence p k - (1 + hilbertSequence f k) := by
    rw [← anchoredEvaluationCLM_apply]
    simp only [x, map_sub, anchoredEvaluationCLM_apply, hilbertOne_sequence,
      zeroAnchor, hk.ne', if_false]
    ring
  by_contra! hneg
  change hilbertSequence p k ≤ 0 at hneg
  have hh : 1 + hilbertSequence f k ≤ -hilbertSequence x k := by linarith only [hx, hneg]
  have hsq : (1 + hilbertSequence f k) ^ 2 ≤ (hilbertSequence x k) ^ 2 := by
    simpa only [neg_sq] using pow_le_pow_left₀ hp.le hh 2
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hsq (positiveWeight_nonneg k)).trans hs)) hc

/-- A quantitative reflected-ball certificate. If the complete trial error is
smaller than the energy needed to place the projected coordinate at or below
`r`, then the normalized section coordinate is strictly larger than `r`. -/
theorem section_gt_of_reflected_trial_margin (n k : ℕ) (f : ThresholdHilbert)
    (hf : f ∈ finiteSpace (n + 1)) (hk : 0 < k) (r : ℝ) (hr : 0 ≤ r)
    (hp : 0 < 1 + hilbertSequence f k - 2 * r)
    (hc : ‖hilbertOne - f‖ ^ 2 <
      positiveWeight k * (1 + hilbertSequence f k - 2 * r) ^ 2) :
    r < sectionCoordinate (n + 1) k := by
  let p := projection (n + 1)
  let x := (p - f) - (hilbertOne - p)
  have he : ‖x‖ ^ 2 = ‖hilbertOne - f‖ ^ 2 := reflected_trial_norm _ f hf
  have hs := (hilbertSequence_square_summable x).le_tsum k
    (fun j _ => mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _))
  rw [← hilbert_norm_weighted_sq, he] at hs
  have hx : hilbertSequence x k =
      2 * hilbertSequence p k - (1 + hilbertSequence f k) := by
    rw [← anchoredEvaluationCLM_apply]
    simp only [x, map_sub, anchoredEvaluationCLM_apply, hilbertOne_sequence,
      zeroAnchor, hk.ne', if_false]
    ring
  have hproj : r < hilbertSequence p k := by
    by_contra! hneg
    have hh : 1 + hilbertSequence f k - 2 * r ≤ -hilbertSequence x k := by
      linarith only [hx, hneg]
    have hsq : (1 + hilbertSequence f k - 2 * r) ^ 2 ≤
        (hilbertSequence x k) ^ 2 := by
      simpa only [neg_sq] using pow_le_pow_left₀ hp.le hh 2
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hsq
      (positiveWeight_nonneg k)).trans hs)) hc
  rw [sectionCoordinate_eq, packetUnitMean, ← anchoredEvaluationCLM_apply, map_smul]
  simp only [smul_eq_mul, anchoredEvaluationCLM_apply, packetCandidate_eq_projection]
  rw [← div_eq_inv_mul]
  apply (lt_div_iff₀ (packetMass_pos _ (Nat.succ_pos n))).2
  exact (mul_le_of_le_one_right hr (packetMass_bounds (n + 1)).2.le).trans_lt hproj

/-- Cost of passing a whole block of reflected tests. For a block of s²
sites (integer s > 1), the inequality simplifies to
(s-1)² C < 4 times the block's Pareto mass. -/
theorem reflected_block_budget (I : Finset ℕ) (hI : I.Nonempty) (hpos : ∀ k ∈ I, 0 < k)
    (f : ThresholdHilbert) (C s : ℝ) (hs : 1 < s) (hC : ‖hilbertOne - f‖ ^ 2 ≤ C)
    (hpass : ∀ k ∈ I, C < positiveWeight k * (1 + hilbertSequence f k) ^ 2) :
    (s - 1) * ((I.card : ℝ) - s) * C < 4 * s * ∑ k ∈ I, positiveWeight k := by
  let e := hilbertOne - f
  have he : ∑ k ∈ I, positiveWeight k * (hilbertSequence e k) ^ 2 ≤ C := by
    apply le_trans _ hC
    rw [hilbert_norm_weighted_sq]
    exact (hilbertSequence_square_summable e).sum_le_tsum I
      (fun k _ => mul_nonneg (positiveWeight_nonneg k) (sq_nonneg _))
  have hp (k : ℕ) (hk : k ∈ I) :
      (s - 1) * C < 4 * s * positiveWeight k + (s * (s - 1)) * (positiveWeight k * (hilbertSequence e k) ^ 2) := by
    have hv : hilbertSequence e k = 1 - hilbertSequence f k := by
      rw [← anchoredEvaluationCLM_apply]
      simp only [e, map_sub, anchoredEvaluationCLM_apply, hilbertOne_sequence, zeroAnchor,
        (hpos k hk).ne', if_false]
    have hpoly (v : ℝ) : (s - 1) * (1 + v) ^ 2 ≤ 4 * s + (s * (s - 1)) * (1 - v) ^ 2 := by
      nlinarith only [sq_nonneg ((s - 1) * (v - 1) - 2)]
    have h₁ := mul_lt_mul_of_pos_left (hpass k hk) (sub_pos.mpr hs)
    rw [hv]
    nlinarith only [h₁, mul_le_mul_of_nonneg_left (hpoly (hilbertSequence f k))
      (positiveWeight_nonneg k)]
  have hsum := Finset.sum_lt_sum_of_nonempty hI hp
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hs' : 0 ≤ s * (s - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hs.le)
  nlinarith only [hsum, mul_le_mul_of_nonneg_left he hs']

/-- Rational sign test for the value delivered by the signed residue recurrence. -/
def reflectedTest (D : ℕ) (a : List ℤ) (C : ℚ) (k : ℕ) : Prop :=
  let v : ℚ := 1 + (rawValue 0 a k : ℚ) / D
  0 < v ∧ C < (1 / ((k : ℚ) * (k + 1))) * v ^ 2

instance (D : ℕ) (a : List ℤ) (C : ℚ) (k : ℕ) : Decidable (reflectedTest D a C k) := by
  unfold reflectedTest
  infer_instance

/-- Exact rational form of a reflected certificate with a prescribed lower
margin `R` for the normalized section coordinate. -/
def reflectedMarginTest (D : ℕ) (a : List ℤ) (C R : ℚ) (k : ℕ) : Prop :=
  let v : ℚ := 1 + (rawValue 0 a k : ℚ) / D
  0 ≤ R ∧ 0 < v - 2 * R ∧
    C < (1 / ((k : ℚ) * (k + 1))) * (v - 2 * R) ^ 2

instance (D : ℕ) (a : List ℤ) (C R : ℚ) (k : ℕ) :
    Decidable (reflectedMarginTest D a C R k) := by
  unfold reflectedMarginTest
  infer_instance

/-- An exact rational margin certificate implies the corresponding strict
lower bound for the normalized finite section. -/
theorem section_gt_of_reflected_margin_test
    (D : ℕ) (a : List ℤ) (C R : ℚ) (n k : ℕ)
    (hn : a.length ≤ n + 1) (hb : ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ))
    (hk : 0 < k) (ht : reflectedMarginTest D a C R k) :
    (R : ℝ) < sectionCoordinate (n + 1) k := by
  obtain ⟨hR, hp, hc⟩ := ht
  have hv : hilbertSequence (trial D a) k = (rawValue 0 a k : ℝ) / D := by
    rw [← anchoredEvaluationCLM_apply]
    simp only [trial, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply, rawVector_apply]
    ring
  apply section_gt_of_reflected_trial_margin n k (trial D a)
    ((finiteSpace (n + 1)).smul_mem _
      (rawVector_mem 0 a (by simpa using hn))) hk (R : ℝ)
  · exact Rat.cast_nonneg.mpr hR
  · rw [hv]
    have hcast : ((0 : ℚ) : ℝ) <
        ((1 + (rawValue 0 a k : ℚ) / D - 2 * R : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hp
    push_cast at hcast
    exact hcast
  · apply hb.trans_lt
    rw [hv, positiveWeight]
    have hcast : (C : ℝ) <
        (((1 / ((k : ℚ) * (k + 1))) *
          (1 + (rawValue 0 a k : ℚ) / D - 2 * R) ^ 2 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hc
    push_cast at hcast
    exact hcast

/-- A rational witness can be chosen specifically for the site being tested. -/
theorem section_positive_of_reflected_test (D : ℕ) (a : List ℤ) (C : ℚ) (n k : ℕ)
    (hn : a.length ≤ n + 1) (hb : ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ))
    (hk : 0 < k) (ht : reflectedTest D a C k) : 0 < sectionCoordinate (n + 1) k := by
  obtain ⟨hp, hc⟩ := ht
  have hv : hilbertSequence (trial D a) k = (rawValue 0 a k : ℝ) / D := by
    rw [← anchoredEvaluationCLM_apply]
    simp only [trial, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply, rawVector_apply]
    ring
  apply section_positive_of_reflected_trial n k (trial D a) ((finiteSpace (n + 1)).smul_mem _
    (rawVector_mem 0 a (by simpa using hn))) hk
  · rw [hv]
    have ht : ((0 : ℚ) : ℝ) < ((1 + (rawValue 0 a k : ℚ) / D : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hp
    push_cast at ht
    exact ht
  · apply hb.trans_lt
    rw [hv, positiveWeight]
    have ht : (C : ℝ) < (((1 / ((k : ℚ) * (k + 1))) * (1 + (rawValue 0 a k : ℚ) / D) ^ 2 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hc
    push_cast at ht
    exact ht

theorem head_positive_of_reflected_tests (D : ℕ) (a : List ℤ) (C : ℚ) (L n : ℕ)
    (hn : a.length ≤ n + 1) (hb : ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ))
    (ht : ∀ j : Fin L, reflectedTest D a C (j.val + 1)) (k : ℕ)
    (hk : 0 < k) (hkL : k ≤ L) : 0 < sectionCoordinate (n + 1) k := by
  let j : Fin L := ⟨k - 1, by omega⟩
  have hj : j.val + 1 = k := by dsimp [j]; omega
  have h := ht j
  rw [hj] at h
  exact section_positive_of_reflected_test D a C n k hn hb hk h

theorem first_five_positive_from_four (n k : ℕ) (hn : 4 ≤ n + 1) (hk : 0 < k) (h : k ≤ 5) :
    0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_reflected_tests 100 fourCoefficients (449594431 / 10100000000) 5 n
    hn _ (by decide +kernel) k hk h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using four_trial_error

theorem first_nine_positive_from_six (n k : ℕ) (hn : 6 ≤ n + 1) (hk : 0 < k) (h : k ≤ 9) :
    0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_reflected_tests 100 sixCoefficients (219573299 / 6700000000) 9 n
    hn _ (by decide +kernel) k hk h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using six_trial_error

theorem first_eleven_positive_from_ten (n k : ℕ) (hn : 10 ≤ n + 1) (hk : 0 < k) (h : k ≤ 11) :
    0 < sectionCoordinate (n + 1) k := by
  apply head_positive_of_reflected_tests 100 tenCoefficients (214092929 / 9100000000) 11 n
    hn _ (by decide +kernel) k hk h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using ten_trial_error

/-- The first omitted site fails each listed trial's reflected inequality
with its stated error allowance. This tests the certificate at that site. -/
theorem first_omitted_reflected_tests :
    ¬ reflectedTest 100 fourCoefficients (449594431 / 10100000000) 6 ∧
    ¬ reflectedTest 100 sixCoefficients (219573299 / 6700000000) 10 ∧
    ¬ reflectedTest 100 tenCoefficients (214092929 / 9100000000) 12 := by
  decide +kernel

/-- Here the repository diagonal at rank `n+1` ends at physical site `n`. -/
theorem diagonalHeadNonnegative_through_eleven (n : ℕ) (hn : n ≤ 11) :
    diagonalHeadNonnegative n := by
  intro k hk hkn
  by_cases h₁ : 10 ≤ n + 1
  · exact (first_eleven_positive_from_ten n k h₁ hk (by omega)).le
  by_cases h₂ : 6 ≤ n + 1
  · exact (first_nine_positive_from_six n k h₂ hk (by omega)).le
  by_cases h₃ : 4 ≤ n + 1
  · exact (first_five_positive_from_four n k h₃ hk (by omega)).le
  have hweight : (1 / 6 : ℝ) ≤ positiveWeight k := by
    have : k ≤ 2 := by omega
    interval_cases k <;> norm_num [positiveWeight]
  exact (head_positive_of_trial_error (m := 2) (by omega) hk
    (two_stage_residual_lt_sixth.trans_le hweight)).le

/-- It suffices to certify each positive physical site separately. The denominator,
coefficient list, rank, and rational error allowance may all depend on the site. -/
theorem riemannHypothesis_of_sitewise_reflected_trials
    (h : ∀ k : ℕ, 0 < k → ∃ (D : ℕ) (a : List ℤ) (C : ℚ), 0 < D ∧
      ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ) ∧ reflectedTest D a C k) :
    RiemannHypothesis := by
  apply CenteredMeanSnake.riemannHypothesis_of_boundary_eq_zero
  apply boundary_eq_zero_iff_cofinal_site_det_sign.mpr
  intro k hk N
  obtain ⟨D, a, C, _, hb, ht⟩ := h k hk
  let n := max N a.length
  have hn : a.length ≤ n + 1 := by
    have : a.length ≤ n := le_max_right _ _
    omega
  have hs := section_positive_of_reflected_test D a C n k hn hb hk ht
  rw [sectionCoordinate_eq, packetUnitMean, ← anchoredEvaluationCLM_apply, map_smul] at hs
  simp only [smul_eq_mul, anchoredEvaluationCLM_apply, packetCandidate_eq_projection] at hs
  have hp := (mul_pos_iff_of_pos_left (inv_pos.mpr (packetMass_pos _ (Nat.succ_pos n)))).mp hs
  refine ⟨n + 1, (le_max_left N a.length).trans (Nat.le_succ n), ?_⟩
  rw [det_siteGram]
  nlinarith only [mul_pos (finitePacketGram_det_pos (n + 1)) hp]

/-- Arbitrarily long certified heads would suffice even if their witness ranks
grew at an unspecified rate. Existence of that family is the open input. -/
theorem riemannHypothesis_of_unbounded_reflected_heads
    (h : ∀ L : ℕ, ∃ (D : ℕ) (a : List ℤ) (C : ℚ), 0 < D ∧
      ‖hilbertOne - trial D a‖ ^ 2 ≤ (C : ℝ) ∧ ∀ j : Fin L, reflectedTest D a C (j.val + 1)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_sitewise_reflected_trials
  intro k hk
  obtain ⟨D, a, C, hD, hb, ht⟩ := h k
  refine ⟨D, a, C, hD, hb, ?_⟩
  have hs := ht ⟨k - 1, by omega⟩
  simpa only [show k - 1 + 1 = k by omega] using hs

#print axioms riemannHypothesis_of_sitewise_reflected_trials
#print axioms section_gt_of_reflected_trial_margin
#print axioms section_gt_of_reflected_margin_test
#print axioms first_eleven_positive_from_ten
#print axioms diagonalHeadNonnegative_through_eleven
#print axioms riemannHypothesis_of_unbounded_reflected_heads

end PhysicalCardinal
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
