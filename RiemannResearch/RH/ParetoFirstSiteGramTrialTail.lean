import RiemannResearch.RH.ParetoFirstSiteGramConductorTail
import RiemannResearch.RH.ReciprocalChargeInnovations

/-! # Reciprocal cancellation in the high-conductor first-site Gram pairing

Above a conductor cutoff, each residue is linear on all earlier physical
sites. The high-conductor coefficient sum with weight 1/d is given by the
repository's bounded, weakly null reciprocal charge paired with the actual
first-site projection. This proves cancellation uniformly over all ranks.
The high-conductor pairing against the moving Möbius trial remains explicit.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis

/-- Reciprocal-weighted coefficients of the projection above the conductor cutoff. -/
def firstSiteGramReciprocalTail (r K : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ \ firstSiteGramConductors r K,
    firstSiteGramCoefficients r i / ((i.val + 2 : ℕ) : ℝ)

/-- Pairing of the full high-conductor part of the fitted vector with a test. -/
def firstSiteGramTailPairing (r K : ℕ) (f : ThresholdHilbert) : ℝ :=
  ∑ i ∈ Finset.univ \ firstSiteGramConductors r K,
    inner ℝ (residueAtom i.val) f * firstSiteGramCoefficients r i

theorem firstSiteGramReciprocalTail_eq_charge (r K : ℕ) (hK : 0 < K) :
    firstSiteGramReciprocalTail r K =
      inner ℝ (reciprocalChargeRiesz K)
        ((finiteSpace r).starProjection (paretoPointHilbert 0)) := by
  have hset : Finset.univ \ firstSiteGramConductors r K =
      Finset.univ.filter (fun i : Fin r => ¬ i.val + 2 ≤ K) := by
    ext i
    simp [firstSiteGramConductors]
  rw [firstSiteGramReciprocalTail, hset, Finset.sum_filter, firstSiteGram_synthesis, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, residueAtom, reciprocalChargeRiesz_inner_residue K _ hK (by omega)]
  by_cases hi : i.val + 2 ≤ K <;> simp [hi, div_eq_mul_inv]

/-- The squared reciprocal tail is controlled by the actual projection energy
gained between any lower eligible rank and the current rank. -/
theorem firstSiteGramReciprocalTail_sq_le_gain (m r K : ℕ) (hmr : m ≤ r) (hmK : m + 1 ≤ K) :
    (firstSiteGramReciprocalTail r K) ^ 2 ≤
      42 * (‖finiteSiteResidual m‖ ^ 2 - ‖finiteSiteResidual r‖ ^ 2) := by
  let e := paretoPointHilbert 0
  let x := fun j => (finiteSpace j).starProjection e
  have hm : inner ℝ (reciprocalChargeRiesz K) (x m) = 0 := by
    rw [real_inner_comm]
    exact ((finiteSpace m).mem_orthogonal _).mp
      (reciprocalChargeRiesz_mem_finiteSpace_orthogonal K m hmK) _
      ((finiteSpace m).starProjection_apply_mem e)
  have hpair : firstSiteGramReciprocalTail r K = inner ℝ (reciprocalChargeRiesz K) (x r - x m) := by
    rw [inner_sub_right, hm, sub_zero, firstSiteGramReciprocalTail_eq_charge r K (by omega)]
  have hgain : ‖x r - x m‖ ^ 2 =
      ‖finiteSiteResidual m‖ ^ 2 - ‖finiteSiteResidual r‖ ^ 2 := by
    have h := ExhaustiveWalk.nested_projection_energy (finiteSpace m) (finiteSpace r)
      (ExhaustiveWalk.walkSpan_mono residueAtom id hmr) e
    simp only [finiteSiteResidual, Submodule.starProjection_orthogonal_val]
    change ‖x r - x m‖ ^ 2 = ‖e - x m‖ ^ 2 - ‖e - x r‖ ^ 2
    linarith only [h]
  have hcs := real_inner_mul_inner_self_le (reciprocalChargeRiesz K) (x r - x m)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  rw [hpair, ← hgain, sq]
  exact hcs.trans (mul_le_mul_of_nonneg_right (reciprocalChargeRiesz_norm_sq_le K) (sq_nonneg _))

/-- The entire reciprocal-weighted tail tends to zero uniformly in the projection rank. -/
theorem firstSiteGramReciprocalTail_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ r : ℕ, |firstSiteGramReciprocalTail r K| < ε := by
  let x := fun r => (finiteSpace r).starProjection (paretoPointHilbert 0)
  let v := closedSpace.starProjection (paretoPointHilbert 0)
  have hx : Tendsto x atTop (𝓝 v) :=
    ExhaustiveWalk.walkProjection_tendsto residueAtom id Function.surjective_id _
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp hx).eventually_lt_const
    (show (0 : ℝ) < ε / 14 by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  have hw : Tendsto (fun K => |inner ℝ v (reciprocalChargeRiesz K)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (reciprocalChargeRiesz_weak_zero v).abs
  filter_upwards [hw.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity),
    eventually_ge_atTop (R + 1)] with K hweak hK
  intro r
  by_cases hr : r < R
  · have hall : firstSiteGramConductors r K = Finset.univ := by
      ext i
      have hi := i.isLt
      simp [firstSiteGramConductors, show i.val + 2 ≤ K by omega]
    simpa [firstSiteGramReciprocalTail, hall] using hε
  · have hdiff : |inner ℝ (x r - v) (reciprocalChargeRiesz K)| ≤ ‖x r - v‖ * 7 :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (reciprocalChargeRiesz_norm_le K) (norm_nonneg _))
    have hxr := hR r (by omega)
    rw [firstSiteGramReciprocalTail_eq_charge r K (by omega), real_inner_comm]
    change |inner ℝ (x r) (reciprocalChargeRiesz K)| < ε
    rw [show inner ℝ (x r) (reciprocalChargeRiesz K) =
        inner ℝ (x r - v) (reciprocalChargeRiesz K) + inner ℝ v (reciprocalChargeRiesz K) by
      rw [inner_sub_left]; ring]
    exact (abs_add_le _ _).trans_lt (by linarith only [hdiff, hxr, hweak])

theorem firstSiteGramReciprocalTail_tendsto (r : ℕ → ℕ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    Tendsto (fun N => firstSiteGramReciprocalTail (r N) (K N)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hK.eventually (firstSiteGramReciprocalTail_uniform hε)] with N hN
  simpa only [Real.dist_eq, sub_zero] using hN (r N)

private theorem residue_inner_small_point (i k : ℕ) (hk : k + 1 < i + 2) :
    inner ℝ (residueAtom i) (paretoPointHilbert k) =
      1 / (((k : ℝ) + 2) * ((i + 2 : ℕ) : ℝ)) := by
  rw [inner_paretoPoint, hilbertGibbsPhysical_eq, residueAtom, normalizedResidueHilbert_sequence]
  simp only [ArithmeticCumulative.residueFraction, Nat.mod_eq_of_lt hk, paretoWeight,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hd : (i : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Every physical point at or below the cutoff sees the same reciprocal tail,
with the exact Pareto factor 1/(k+2) at physical site k+1. -/
theorem firstSiteGramTailPairing_point (r K k : ℕ) (hk : k + 1 ≤ K) :
    firstSiteGramTailPairing r K (paretoPointHilbert k) =
      (1 / ((k : ℝ) + 2)) * firstSiteGramReciprocalTail r K := by
  rw [firstSiteGramTailPairing, firstSiteGramReciprocalTail, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hnot := (Finset.mem_sdiff.mp hi).2
  have hd : K < i.val + 2 := by
    by_contra! h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [residue_inner_small_point _ _ (by omega)]
  field_simp [show (k : ℝ) + 2 ≠ 0 by positivity,
    show ((i.val + 2 : ℕ) : ℝ) ≠ 0 by positivity] <;> ring

/-- The exact high-conductor pairing splits into its point source and its moving legal trial. -/
theorem firstSiteGramTail_eq_reciprocal_sub_trial (N r K : ℕ) (hK : 0 < K) :
    firstSiteGramTail N r K = (1 / 2) * firstSiteGramReciprocalTail r K -
      firstSiteGramTailPairing r K (firstSiteMobiusTrial N) := by
  have h : firstSiteGramTail N r K = firstSiteGramTailPairing r K (paretoPointHilbert 0) -
      firstSiteGramTailPairing r K (firstSiteMobiusTrial N) := by
    simp only [firstSiteGramTail, firstSiteGramTailPairing, firstSiteGramTerm, firstSiteMobiusError,
      inner_sub_right, sub_mul, Finset.sum_sub_distrib]
  rw [h, firstSiteGramTailPairing_point r K 0 (by omega)]
  norm_num

/-- Once both verified cancellations are removed, the high-conductor contribution
of the moving trial alone tends to the squared first-site defect. -/
theorem firstSiteGram_moving_trial_tail_limit :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun N => firstSiteGramTailPairing (2 * N + 1)
      (firstSiteConductorCutoff b N) (firstSiteMobiusTrial N)) atTop
        (𝓝 (‖firstSiteResidual‖ ^ 2)) := by
  obtain ⟨b, hb, _, htail⟩ := firstSiteGram_moving_tail_limit
  refine ⟨b, hb, ?_⟩
  have hK := firstSiteConductorCutoff_tendsto hb
  have hrec := firstSiteGramReciprocalTail_tendsto (fun N => 2 * N + 1) hK
  have hdiff := (hrec.const_mul (1 / 2 : ℝ)).sub htail
  rw [mul_zero, zero_sub, neg_neg] at hdiff
  apply hdiff.congr'
  filter_upwards [hK.eventually_gt_atTop 0] with N hN
  rw [firstSiteGramTail_eq_reciprocal_sub_trial _ _ _ hN]
  ring

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteGram_moving_trial_tail_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteGram_moving_trial_tail_limit

end RiemannResearch.RH.Pareto.OrdinateCosine
