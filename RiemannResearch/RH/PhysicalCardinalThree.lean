import RiemannResearch.RH.PhysicalCardinalSchur
import RiemannResearch.RH.ParetoCRTGramTransfer
import RiemannResearch.RH.ParetoPeriodicRegrouping
import RiemannResearch.RH.ParetoProgressionCalculus
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The three physical cardinal functions at conductors 2, 3, 4
Source: user-provided exact rational obstruction, 2026-11-28.
Finite rational certificates below use kernel reduction. The full Gram entries
include infinitely many periods with their true Pareto weights.
-/

noncomputable section
open scoped BigOperators Matrix
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Three

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary
open RiemannResearch.Analysis.FiniteHilbertGram

/-- Rows are the coefficients on the raw residues at 2, 3 and 4. -/
def raw : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1/3, -(1/3); -(1/2), 1/3, 1/6; 0, -(1/3), 1/3]

def profile (i : Fin 3) (k : ℕ) : ℚ :=
  let a : ℚ := (k % 2 : ℕ)
  let b : ℚ := (k % 3 : ℕ)
  let c : ℚ := (k % 4 : ℕ)
  if i = 0 then a + b/3 - c/3 else if i = 1 then -a/2 + b/3 + c/6 else -b/3 + c/3

private theorem profile_raw (i : Fin 3) (k : ℕ) :
    profile i k = ∑ d : Fin 3, raw i d * ((k % (d.val + 2) : ℕ) : ℚ) := by
  have last (a b c : ℚ) : (![a,b,c] : Fin 3 → ℚ) 2 = c := rfl
  fin_cases i <;> norm_num [profile, raw, Fin.sum_univ_three, last] <;> ring

theorem profile_mod (i : Fin 3) (k : ℕ) : profile i (k % 12) = profile i k := by
  simp only [profile, Nat.mod_mod_of_dvd k (by decide : 2 ∣ 12),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 12), Nat.mod_mod_of_dvd k (by decide : 4 ∣ 12)]

theorem cardinal_profile (i : Fin 3) (k : ℕ) :
    hilbertSequence (cardinal 3 i) k = (profile i k : ℝ) := by
  let x := ∑ d : Fin 3, (raw i d : ℝ) • rawResidueAtom d.val
  have hx : x ∈ finiteSpace 3 := by
    apply Submodule.sum_mem
    intro d _
    exact (finiteSpace 3).smul_mem _ ((finiteSpace 3).smul_mem _
      (Submodule.subset_span ⟨d, rfl⟩))
  have hseq (t : ℕ) : hilbertSequence x t = (profile i t : ℝ) := by
    rw [← anchoredEvaluationCLM_apply]
    simp only [x, map_sum, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply,
      rawResidueAtom_sequence, profile_raw, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, residue]
  have hc : ∀ i j : Fin 3, profile i (j.val + 1) = if j = i then 1 else 0 := by decide +kernel
  have hh (j : Fin 3) : hilbertSequence x (j.val + 1) = if j = i then 1 else 0 := by
    rw [hseq, hc]
    split <;> norm_num
  have he := interpolate 3 x hx
  simp only [hh, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at he
  rw [he, hseq]

/-- Includes site zero, whose weight vanishes. -/
def prefixSum (N : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range (N + 1), (1 / ((k : ℚ) * ((k : ℚ) + 1))) * f k

private theorem full_enclosure (N : ℕ) (f : ℕ → ℚ) (C : ℚ) (h : ∀ k, |f k| ≤ C) :
    |paretoMean (fun k => (f k : ℝ)) - (prefixSum N f : ℝ)| ≤ (C : ℝ) / (N + 1) := by
  have hb (k : ℕ) : |(f k : ℝ)| ≤ (C : ℝ) := by exact_mod_cast h k
  have hs := (weighted_summable_of_bounded hb).sum_add_tsum_nat_add (N + 1)
  have ht := paretoInnerTail_abs_le N hb (F := fun k => (f k : ℝ))
    (G := fun _ => (1 : ℝ)) (D := 1) (by intro k; norm_num)
  have hp : (prefixSum N f : ℝ) = ∑ k ∈ Finset.range (N + 1), positiveWeight k * (f k : ℝ) := by
    unfold prefixSum positiveWeight
    push_cast
    rfl
  rw [hp, paretoMean, ← hs, add_sub_cancel_left]
  simpa only [paretoInnerTail, mul_one] using ht

private def prod (i j : Fin 3) (k : ℕ) := profile i k * profile j k

private theorem gram_eq (i j : Fin 3) :
    gram 3 i j = paretoMean (fun k => (prod i j k : ℝ)) := by
  change inner ℝ (cardinal 3 i) (cardinal 3 j) = _
  rw [hilbert_inner_weighted]
  unfold paretoInner paretoMean
  apply tsum_congr
  intro k
  simp only [cardinal_profile, prod, Rat.cast_mul]

private theorem periodic_bound (f : ℕ → ℚ) (C : ℚ)
    (hp : ∀ k, f (k % 12) = f k) (h : ∀ a : Fin 12, |f a.val| ≤ C) (k : ℕ) : |f k| ≤ C := by
  rw [← hp k]
  exact h ⟨k % 12, Nat.mod_lt _ (by decide)⟩

private theorem prod_bound (i j : Fin 3) (hij : i ≠ j) (k : ℕ) : |prod i j k| ≤ 4/9 := by
  apply periodic_bound _ _ (fun k => by simp only [prod, profile_mod]) _ k
  exact (by decide +kernel : ∀ a b : Fin 3, a ≠ b → ∀ t : Fin 12, |prod a b t.val| ≤ 4/9) i j hij

set_option maxRecDepth 100000 in
theorem first_cross_partial : prefixSum 24 (prod 0 1) = 2023135/82372752 := by decide +kernel

private theorem gram_enclosure (N : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    |gram 3 i j - (prefixSum N (prod i j) : ℝ)| ≤ ((4/9 : ℚ) : ℝ) / (N + 1) := by
  rw [gram_eq]
  exact full_enclosure _ _ _ (prod_bound _ _ hij)

/-- The off-diagonal is strictly positive in the complete cardinal Gram. -/
theorem gram12_lower : (1/150 : ℝ) < gram 3 0 1 := by
  have h := (abs_le.mp (gram_enclosure 24 0 1 (by decide))).1
  rw [first_cross_partial] at h
  norm_num at h
  linarith

set_option maxRecDepth 100000 in
private theorem abs_cross_lt (N : ℕ) (i j : Fin 3) (hij : i ≠ j) (b : ℚ)
    (h : |prefixSum N (prod i j)| + (4 / 9) / (N + 1) < b) : |gram 3 i j| < (b : ℝ) := by
  have hc : |(prefixSum N (prod i j) : ℝ)| + ((4/9 : ℚ) : ℝ) / (N + 1) < (b : ℝ) := by
    exact_mod_cast h
  linarith only [abs_sub_abs_le_abs_sub (gram 3 i j) (prefixSum N (prod i j) : ℝ),
    gram_enclosure N i j hij, hc]

set_option maxRecDepth 100000 in
theorem gram13_upper : |gram 3 0 2| < (1/19 : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    abs_cross_lt 24 0 2 (by decide) (1/19) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- The kernel reduces a 120-site rational sum with growing denominators.
theorem gram23_upper : |gram 3 1 2| < (1/125 : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    abs_cross_lt 120 1 2 (by decide) (1/125) (by decide +kernel)

theorem gram33_lower : (1/12 : ℝ) ≤ gram 3 2 2 := by
  have h := (hilbertSequence_square_summable (cardinal 3 2)).le_tsum 3
    (fun k _ => mul_nonneg (positiveWeight_nonneg k) (sq_nonneg _))
  rw [← hilbert_norm_weighted_sq] at h
  have hh := cardinal_head 3 (2 : Fin 3) 2
  change hilbertSequence (cardinal 3 2) 3 = _ at hh
  rw [hh, if_pos rfl] at h
  change _ ≤ inner ℝ (cardinal 3 2) (cardinal 3 2)
  rw [real_inner_self_eq_norm_sq]
  norm_num [positiveWeight] at h ⊢
  linarith

theorem cofactor12_negative :
    gram 3 0 2 * gram 3 1 2 - gram 3 0 1 * gram 3 2 2 < 0 := by
  have hu := mul_lt_mul_of_pos_right gram13_upper (by norm_num : (0:ℝ) < 1/125)
  have hv := mul_le_mul_of_nonneg_left gram23_upper.le (abs_nonneg (gram 3 0 2))
  have hl := mul_le_mul gram12_lower.le gram33_lower (by norm_num) (by linarith [gram12_lower])
  have ha := le_abs_self (gram 3 0 2 * gram 3 1 2)
  rw [abs_mul] at ha
  linarith

/-- Entry (1,2) in physical numbering, (0,1) in Lean. -/
theorem inverse12_negative : (gram 3)⁻¹ 0 1 < 0 := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_three]
  change Ring.inverse (gram 3).det * (-(gram 3 0 1 * gram 3 2 2) +
    gram 3 0 2 * gram 3 2 1) < 0
  have hsym : gram 3 2 1 = gram 3 1 2 := real_inner_comm _ _
  rw [Ring.inverse_eq_inv, hsym]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (gram_det_pos 3))
    (by linarith only [cofactor12_negative])

private def trial : ThresholdHilbert := ∑ i : Fin 3, cardinal 3 i

private def errorProfile (k : ℕ) : ℚ := (1 - (profile 0 k + profile 1 k + profile 2 k)) ^ 2

private theorem trial_error_eq :
    ‖hilbertOne - trial‖ ^ 2 = paretoMean (fun k => (errorProfile k : ℝ)) := by
  rw [hilbert_norm_weighted_sq]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · subst k
    simp [positiveWeight]
  · rw [← anchoredEvaluationCLM_apply, map_sub]
    simp only [trial, map_sum]
    simp only [anchoredEvaluationCLM_apply, hilbertOne_sequence,
      zeroAnchor, hk, if_false, cardinal_profile, errorProfile, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_one, Rat.cast_add, Fin.sum_univ_three]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- Compute the complete rational prefix through site 54 and its tail allowance.
theorem three_packet_error_lt : 1 - packetMass 3 < 1/12 := by
  have hb : ∀ k, |errorProfile k| ≤ 1 := periodic_bound _ _
    (fun k => by simp only [errorProfile, profile_mod]) (by decide +kernel)
  have hc : prefixSum 54 errorProfile + 1/55 < (1/12 : ℚ) := by decide +kernel
  have hreal : (prefixSum 54 errorProfile : ℝ) + 1/55 < (1/12 : ℝ) := by
    have ht : ((prefixSum 54 errorProfile + 1/55 : ℚ) : ℝ) < ((1/12 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hc
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using ht
  have ht := (abs_le.mp (full_enclosure 54 errorProfile 1 hb)).2
  have htrial : ‖hilbertOne - trial‖ ^ 2 < 1/12 := by
    rw [trial_error_eq]
    norm_num at ht
    linarith only [ht, hreal]
  have hmem : trial ∈ Submodule.span ℝ (Set.range
      (fun i : Fin 3 => ramanujanPacketHilbert (i.val + 2))) := by
    rw [finitePacket_span_eq]
    exact (finiteSpace 3).sum_mem (fun i _ => packetSum_mem 3 _)
  rw [← Fintype.range_linearCombination] at hmem
  obtain ⟨a, ha⟩ := hmem
  rw [← ha, packet_completion] at htrial
  linarith only [htrial, sq_nonneg ‖Fintype.linearCombination ℝ
    (fun i : Fin 3 => ramanujanPacketHilbert (i.val + 2)) (a - packetCoefficients 3)‖]

/-- The signed-source solve has strictly positive first three physical sites
throughout the tower starting at conductors 2, 3, 4. -/
theorem first_three_positive (n k : ℕ) (hn : 3 ≤ n + 1) (hk : 0 < k) (hk' : k ≤ 3) :
    0 < sectionCoordinate (n + 1) k := by
  have hweight : (1/12 : ℝ) ≤ positiveWeight k := by
    interval_cases k <;> norm_num [positiveWeight]
  have h := site_positive_of_residual_lt_weight hn hk (three_packet_error_lt.trans_le hweight)
  rw [sectionCoordinate_eq, packetUnitMean, ← anchoredEvaluationCLM_apply, map_smul]
  simp only [smul_eq_mul, anchoredEvaluationCLM_apply, packetCandidate_eq_projection]
  exact mul_pos (inv_pos.mpr (packetMass_pos _ (Nat.succ_pos n))) h

private def crtRows (a b c : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of (fun r d => profile d (![a,b,c] r))

private def withConstant (A : Matrix (Fin 3) (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of (fun r d => if d = 0 then 1 else A r d)

/-- Cauchy–Binet factor of the first Cramer numerator for the constant
target, before multiplication by the three progression weights. -/
def crtFactor (a b c : ℕ) : ℚ := (crtRows a b c).det * (withConstant (crtRows a b c)).det

theorem signed_crt_minors : crtFactor 1 4 6 = 1/9 ∧ crtFactor 4 6 11 = -(1/9) := by
  simp only [crtFactor, Matrix.det_fin_three]
  decide +kernel

def weightedFactor (a b c : ℕ) : ℝ :=
  progressionWeight 12 a * progressionWeight 12 b * progressionWeight 12 c *
    (crtFactor a b c : ℝ)

/-- Opposite signed minors with the same divisor data have a strictly
positive total after their actual infinite progression weights are restored. -/
theorem crt_pair_cancellation :
    weightedFactor 1 4 6 + weightedFactor 4 6 11 =
      progressionWeight 12 4 * progressionWeight 12 6 *
        (progressionWeight 12 1 - progressionWeight 12 11) / 9 ∧
    0 < weightedFactor 1 4 6 + weightedFactor 4 6 11 := by
  have h : progressionWeight 12 11 < progressionWeight 12 1 :=
    progressionWeight_strictAntiOn 12 (by decide)
      (show 1 ∈ Set.Ioi (0 : ℕ) by decide) (show 11 ∈ Set.Ioi (0 : ℕ) by decide) (by decide)
  have he : weightedFactor 1 4 6 + weightedFactor 4 6 11 =
      progressionWeight 12 4 * progressionWeight 12 6 *
        (progressionWeight 12 1 - progressionWeight 12 11) / 9 := by
    simp only [weightedFactor, signed_crt_minors.1, signed_crt_minors.2]
    push_cast
    ring
  refine ⟨he, ?_⟩
  rw [he]
  exact div_pos (mul_pos (mul_pos (progressionWeight_pos 12 4 (by decide) (by decide))
    (progressionWeight_pos 12 6 (by decide) (by decide))) (sub_pos.mpr h)) (by norm_num)

#print axioms gram12_lower
#print axioms inverse12_negative
#print axioms section_inverseGram
#print axioms section_nonneg_iff
#print axioms source_log
#print axioms first_three_positive
#print axioms crt_pair_cancellation

end PhysicalCardinal.Three
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
