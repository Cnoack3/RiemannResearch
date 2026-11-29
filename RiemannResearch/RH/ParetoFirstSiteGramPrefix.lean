import RiemannResearch.RH.MobiusColumnPairing
import RiemannResearch.RH.ParetoFirstSiteGramConductorTail
import RiemannResearch.RH.ExactHeadResidualTail

/-! # Uniform conductor prefixes of the first-site Gram coefficients

Source: user-provided divisor-counting and physical tail tightness argument.
The available conductors at rank r are 2 through r+1.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis

/-- First-site projection at the rank used to compute the inverse Gram vector. -/
abbrev firstSiteGramProjection (r : ℕ) : ThresholdHilbert :=
  (finiteSpace r).starProjection (paretoPointHilbert 0)

theorem firstSiteGramCoefficient_eq_mobius (r : ℕ) (i : Fin r) :
    firstSiteGramCoefficients r i =
      -mobiusDifference (i.val + 2) (hilbertSequence (firstSiteGramProjection r)) := by
  have h : coefficientCLM (i.val + 2) (firstSiteGramProjection r) =
      firstSiteGramCoefficients r i := by
    rw [firstSiteGramProjection, firstSiteGram_synthesis, coefficient_finite_sum]
  simpa only [coefficientCLM, neg_apply, mobiusDifferenceCLM_apply] using h.symm

/-- Exact signed transposition for any selection of conductors and any real
loads. Set R = r+1 and select d > K to obtain the high-conductor formula. -/
theorem firstSiteGram_mobius_transpose {r R : ℕ} (S : Finset (Fin r))
    (hS : ∀ i ∈ S, i.val + 2 ≤ R) (w : Fin r → ℝ) :
    ∑ i ∈ S, w i * firstSiteGramCoefficients r i =
      -(∑ k ∈ Finset.range R, hilbertSequence (firstSiteGramProjection r) (k + 1) *
        (mobiusLoadColumn S w (k + 1) - mobiusLoadColumn S w (k + 2))) := by
  rw [← mobiusColumn_pairing S hS w (firstSiteGramProjection r)]
  apply Finset.sum_congr rfl
  intro i _
  rw [firstSiteGramCoefficient_eq_mobius, coefficientCLM, neg_apply, mobiusDifferenceCLM_apply]


/-- The coefficient mass of the available conductor prefix. -/
def firstSiteGramPrefixMass (r K : ℕ) : ℝ :=
  ∑ i ∈ firstSiteGramConductors r K, |firstSiteGramCoefficients r i|

private theorem prefix_polarization (r K : ℕ) :
    ∃ w : Fin r → ℝ, (∀ i ∈ firstSiteGramConductors r K, |w i| ≤ 1) ∧
      firstSiteGramPrefixMass r K = ∑ i ∈ firstSiteGramConductors r K,
        w i * firstSiteGramCoefficients r i := by
  let S := firstSiteGramConductors r K
  let w : Fin r → ℝ := fun i => if 0 ≤ firstSiteGramCoefficients r i then 1 else -1
  have hw (i : Fin r) (_ : i ∈ S) : |w i| ≤ 1 := by dsimp [w]; split_ifs <;> norm_num
  have he (i : Fin r) : |firstSiteGramCoefficients r i| = w i * firstSiteGramCoefficients r i := by
    dsimp only [w]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  exact ⟨w, hw, Finset.sum_congr rfl (fun i _ => he i)⟩

/-- Count the multiples of each physical index before estimating the jumps. -/
theorem firstSiteGramPrefixMass_le_jumps (r K : ℕ) :
    firstSiteGramPrefixMass r K ≤ (K : ℝ) * ∑ k ∈ Finset.range K,
      |hilbertSequence (firstSiteGramProjection r) (k+1) -
        hilbertSequence (firstSiteGramProjection r) k| / ((k : ℝ)+1) := by
  let S := firstSiteGramConductors r K
  have hS (i : Fin r) (hi : i ∈ S) : i.val + 2 ≤ K := (Finset.mem_filter.mp hi).2
  obtain ⟨w, hw, he⟩ := prefix_polarization r K
  let B := mobiusLoadColumn S w
  let x := hilbertSequence (firstSiteGramProjection r)
  have hs := sum_jumps_mul_eq_sum_mul_differences x B K (hilbertSequence_zero _)
    (mobiusLoadColumn_zero_above hS w (by omega))
  have hnon : 0 ≤ firstSiteGramPrefixMass r K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← abs_of_nonneg hnon, he, firstSiteGram_mobius_transpose S hS w, abs_neg, ← hs,
    Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  have h := mobiusLoadColumn_abs_le S hS w hw (k+1) (by omega)
  push_cast at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by dsimp only [x]; ring)

theorem firstSiteGramPrefixMass_le_physical (r K : ℕ) :
    firstSiteGramPrefixMass r K ≤ 2 * K * ∑ k ∈ Finset.range K,
      |hilbertSequence (firstSiteGramProjection r) (k + 1)| / ((k : ℝ) + 1) := by
  let S := firstSiteGramConductors r K
  have hS (i : Fin r) (hi : i ∈ S) : i.val + 2 ≤ K := (Finset.mem_filter.mp hi).2
  obtain ⟨w, hw, he⟩ := prefix_polarization r K
  let B := mobiusLoadColumn S w
  have hb (k : ℕ) : |B (k+1) - B (k+2)| ≤ 2 * ((K : ℝ) / (k+1)) := by
    have h1 := mobiusLoadColumn_abs_le S hS w hw (k+1) (by omega)
    have h2 := mobiusLoadColumn_abs_le S hS w hw (k+2) (by omega)
    push_cast at h1 h2
    have h3 : (K : ℝ) / (k+2) ≤ (K : ℝ) / (k+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact (abs_sub _ _).trans (by dsimp only [B]; linarith)
  have hnon : 0 ≤ firstSiteGramPrefixMass r K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← abs_of_nonneg hnon, he, firstSiteGram_mobius_transpose S hS w, abs_neg, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)).trans_eq (by ring)

private theorem physical_div_succ_le (f : ThresholdHilbert) (k : ℕ) :
    |hilbertSequence f (k+1)| / ((k : ℝ)+1) ≤ Real.sqrt 2 * |f k| := by
  have hw := hilbertSequence_weighted_square f k
  rw [positiveWeight_succ, paretoWeight] at hw
  have h1 : (0 : ℝ) < k+1 := by positivity
  have h2 : (0 : ℝ) < k+2 := by positivity
  field_simp at hw
  apply (div_le_iff₀ h1).mpr
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs, sq_abs]
  nlinarith [mul_nonneg (sq_nonneg (f k)) (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h1.le)]

private theorem sum_abs_coordinates_le (f : ThresholdHilbert) (K : ℕ) :
    ∑ k ∈ Finset.range K, |f k| ≤ Real.sqrt K * ‖f‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) (fun _ => (1:ℝ))
    (fun k => |f k|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hs := (hilbert_coordinate_square_summable f).sum_le_tsum (Finset.range K)
    (fun i _ => sq_nonneg (f i))
  rw [← hilbert_norm_sq] at hs
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  exact hcs.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K))

private theorem prefix_le_l1 (r K : ℕ) :
    firstSiteGramPrefixMass r K ≤ 2 * K * Real.sqrt 2 *
      ∑ k ∈ Finset.range K, |firstSiteGramProjection r k| := by
  apply (firstSiteGramPrefixMass_le_physical r K).trans
  calc
    _ ≤ 2 * (K : ℝ) * (∑ k ∈ Finset.range K, Real.sqrt 2 * |firstSiteGramProjection r k|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        physical_div_succ_le (firstSiteGramProjection r) k) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem firstSiteGramPrefixMass_le (r K : ℕ) :
    firstSiteGramPrefixMass r K ≤
      2 * Real.sqrt 2 * ((K : ℝ) * Real.sqrt K) * ‖firstSiteGramProjection r‖ := by
  exact (prefix_le_l1 r K).trans ((mul_le_mul_of_nonneg_left
    (sum_abs_coordinates_le _ K) (by positivity)).trans_eq (by ring))

private theorem tail_shift_norm_le (f : ThresholdHilbert) (H : ℕ) :
    ‖hilbertTailShift f H‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hilbertTailShift_norm_sq]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem tail_shift_small (f : ThresholdHilbert) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ H : ℕ in atTop, ‖hilbertTailShift f H‖ < t := by
  filter_upwards [(hilbertTailShift_energy_tendsto_zero f).eventually_lt_const (sq_pos_of_pos ht)]
    with H hH
  exact (sq_lt_sq₀ (norm_nonneg _) ht.le).mp hH

/-- Uniform physical energy tightness of the entire sequence of Gram fits. -/
theorem firstSiteGramProjection_uniform_tails {t : ℝ} (ht : 0 < t) :
    ∀ᶠ H : ℕ in atTop, ∀ r, ‖hilbertTailShift (firstSiteGramProjection r) H‖ < t := by
  let v := closedSpace.starProjection (paretoPointHilbert 0)
  have hx : Tendsto firstSiteGramProjection atTop (𝓝 v) :=
    ExhaustiveWalk.walkProjection_tendsto residueAtom id Function.surjective_id _
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hx).eventually_lt_const (half_pos ht))
  have hfinite : ∀ᶠ H : ℕ in atTop, ∀ r ∈ Finset.range R,
      ‖hilbertTailShift (firstSiteGramProjection r) H‖ < t :=
    (Finset.eventually_all _).mpr fun r _ => tail_shift_small _ ht
  filter_upwards [hfinite, tail_shift_small v (half_pos ht)] with H hfin hv
  intro r
  by_cases hr : r < R
  · exact hfin r (Finset.mem_range.mpr hr)
  · have he : hilbertTailShift (firstSiteGramProjection r) H =
        hilbertTailShift (firstSiteGramProjection r - v) H + hilbertTailShift v H := by
      ext k
      change firstSiteGramProjection r (k+H) =
        (firstSiteGramProjection r (k+H) - v (k+H)) + v (k+H)
      ring
    rw [he]
    have hb := tail_shift_norm_le (firstSiteGramProjection r - v) H
    have hc := hR r (by omega)
    exact (norm_add_le _ _).trans_lt (by linarith only [hb, hc, hv])

private theorem sum_abs_coordinates_split (f : ThresholdHilbert) (K H : ℕ) :
    ∑ k ∈ Finset.range K, |f k| ≤
      Real.sqrt H * ‖f‖ + Real.sqrt K * ‖hilbertTailShift f H‖ := by
  have hs : Finset.range K ⊆ Finset.range (H+K) := Finset.range_mono (by omega)
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => abs_nonneg (f j))).trans
  rw [Finset.sum_range_add]
  apply add_le_add (sum_abs_coordinates_le f H)
  simpa only [hilbertTailShift, Nat.add_comm H] using
    sum_abs_coordinates_le (hilbertTailShift f H) K

/-- Uniform little-o with K independent of the rank, including ranks smaller
than K. The scale K times its square root equals K to the power 3/2. -/
theorem firstSiteGramPrefixMass_uniform_little_o {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ r, firstSiteGramPrefixMass r K ≤ ε * ((K : ℝ) * Real.sqrt K) := by
  let t := ε / (4 * Real.sqrt 2)
  have ht : 0 < t := by dsimp only [t]; positivity
  obtain ⟨H, hH⟩ := (firstSiteGramProjection_uniform_tails ht).exists
  have hg := (Tendsto.const_mul_atTop ht
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop
      (Real.sqrt H * ‖paretoPointHilbert 0‖)
  filter_upwards [hg] with K hk
  intro r
  have hp := (finiteSpace r).norm_starProjection_apply_le (paretoPointHilbert 0)
  have hhead : Real.sqrt H * ‖firstSiteGramProjection r‖ ≤ t * Real.sqrt K :=
    (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans hk
  have htail : Real.sqrt K * ‖hilbertTailShift (firstSiteGramProjection r) H‖ ≤
      Real.sqrt K * t := mul_le_mul_of_nonneg_left (hH r).le (Real.sqrt_nonneg _)
  have h := (sum_abs_coordinates_split (firstSiteGramProjection r) K H).trans
    (add_le_add hhead htail)
  apply (prefix_le_l1 r K).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
  dsimp only [t]
  field_simp
  ring

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.firstSiteGramPrefixMass_uniform_little_o' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firstSiteGramPrefixMass_uniform_little_o

end RiemannResearch.RH.Pareto.OrdinateCosine
