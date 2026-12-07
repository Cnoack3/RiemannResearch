import RiemannResearch.Analysis.FiniteGramBessel
import RiemannResearch.RH.ThresholdHilbertMean
import RiemannResearch.RH.NearbyDilationGram
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Gram bounds for normalized dyadic Pareto dilations

Source: the user's geometric dilation argument. The zero physical anchor
removes the entire head below the later dilation. The remaining Pareto
mass is exactly the reciprocal of that dilation.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.RH.Pareto

theorem hilbertNormalizedDilation_sequence (f : ThresholdHilbert)
    (m : ℕ) (hm : 0 < m) (j : ℕ) :
    hilbertSequence (hilbertNormalizedDilation m hm f) j =
      Real.sqrt m * hilbertSequence f (j / m) := by
  change hilbertSequence ((1 / Real.sqrt m) • hilbertDilation m hm f) j = _
  rw [hilbertSequence_smul, hilbertDilation_sequence]
  change 1 / Real.sqrt m * (m * hilbertSequence f (j / m)) = _
  have hpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Exact signed cross-Gram tail, valid for any pair of physical vectors. -/
theorem normalizedDilation_inner_tail (f g : ThresholdHilbert)
    (m l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    inner ℝ (hilbertNormalizedDilation m hm f) (hilbertNormalizedDilation l hl g) =
      ∑' j : ℕ, positiveWeight (j + l) *
      ((Real.sqrt m * hilbertSequence f ((j + l) / m)) *
       (Real.sqrt l * hilbertSequence g ((j + l) / l))) := by
  let u := hilbertNormalizedDilation m hm f
  let v := hilbertNormalizedDilation l hl g
  have hs := weighted_product_summable_of_square
    (hilbertSequence_square_summable u) (hilbertSequence_square_summable v)
  change inner ℝ u v = _
  rw [hilbert_inner_weighted, paretoInner, ← hs.sum_add_tsum_nat_add l]
  have hz : (∑ j ∈ Finset.range l, positiveWeight j *
      (hilbertSequence u j * hilbertSequence v j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [v, hilbertNormalizedDilation_sequence, Nat.div_eq_of_lt (Finset.mem_range.mp hj)]
  rw [hz, zero_add]
  simp only [u, v, hilbertNormalizedDilation_sequence]

/-- For ordered dilations this is the geometric cross-Gram bound.
The signed tail identity also gives the displayed one-sided estimate for
arbitrary positive m and l. Interchanging the two vectors bounds the other side. -/
theorem normalizedDilation_crossGram_le (f g : ThresholdHilbert) {B D : ℝ}
    (hf : ∀ j, |hilbertSequence f j| ≤ B) (hg : ∀ j, |hilbertSequence g j| ≤ D)
    (m l : ℕ) (hm : 0 < m) (hl : 0 < l) :
    |inner ℝ (hilbertNormalizedDilation m hm f) (hilbertNormalizedDilation l hl g)| ≤
      B * D * (Real.sqrt m / Real.sqrt l) := by
  let a (j : ℕ) := positiveWeight (j + l) *
      ((Real.sqrt m * hilbertSequence f ((j + l) / m)) *
       (Real.sqrt l * hilbertSequence g ((j + l) / l)))
  let A := (Real.sqrt m * B) * (Real.sqrt l * D)
  have hw := (summable_nat_add_iff l).mpr positiveWeight_summable
  have hA (j : ℕ) : |a j| ≤ positiveWeight (j + l) * A := by
    simp only [a, A, abs_mul, abs_of_nonneg (positiveWeight_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (positiveWeight_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf _) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (hg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans (hf 0)))
  have hs : Summable a := Summable.of_norm_bounded (hw.mul_right A) hA
  rw [normalizedDilation_inner_tail]
  calc
    |∑' j, a j| ≤ ∑' j, |a j| := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' j : ℕ, positiveWeight (j + l) * A := hs.abs.tsum_le_tsum hA (hw.mul_right A)
    _ = _ := by
      rw [hw.tsum_mul_right, positiveWeight_tail_tsum l hl]
      have hlr : (0 : ℝ) < l := by exact_mod_cast hl
      have hr : Real.sqrt (l : ℝ) / l = 1 / Real.sqrt (l : ℝ) := by
        apply (div_eq_div_iff hlr.ne' (Real.sqrt_pos.mpr hlr).ne').mpr
        simpa only [← pow_two, one_mul] using Real.sq_sqrt hlr.le
      calc
        _ = (B * D * Real.sqrt m) * (Real.sqrt l / l) := by dsimp [A]; ring
        _ = _ := by rw [hr]; ring

/-- Decay per dyadic step. -/
def dyadicGramRatio : ℝ := (Real.sqrt 2)⁻¹

theorem dyadicGramRatio_pos : 0 < dyadicGramRatio := by unfold dyadicGramRatio; positivity

theorem dyadicGramRatio_lt_one : dyadicGramRatio < 1 := by
  unfold dyadicGramRatio
  apply inv_lt_one_of_one_lt₀
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Uniform row-sum constant for a physical bound B. -/
def dyadicGramBound (B : ℝ) : ℝ :=
  B ^ 2 * (1 + dyadicGramRatio) / (1 - dyadicGramRatio)

def dyadicDilation (f : ThresholdHilbert) (i : ℕ) : ThresholdHilbert :=
  hilbertNormalizedDilation (2 ^ i) (by positivity) f

private theorem dyadic_ratio {i j : ℕ} (h : i ≤ j) :
    Real.sqrt ((2 ^ i : ℕ) : ℝ) / Real.sqrt ((2 ^ j : ℕ) : ℝ) =
      dyadicGramRatio ^ (j - i) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hs (e : ℕ) : Real.sqrt ((2 : ℝ) ^ e) = (Real.sqrt 2) ^ e := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.add_sub_cancel_left, dyadicGramRatio]
  rw [hs i, hs (i + d), pow_add, inv_pow]
  field_simp


theorem dyadicDilation_inner_le (f : ThresholdHilbert) {B : ℝ}
    (hf : ∀ j, |hilbertSequence f j| ≤ B) (i j : ℕ) :
    |inner ℝ (dyadicDilation f i) (dyadicDilation f j)| ≤
      B ^ 2 * dyadicGramRatio ^ ((i - j) + (j - i)) := by
  rcases le_total i j with h | h
  · simpa only [dyadicDilation, dyadic_ratio h, Nat.sub_eq_zero_of_le h, zero_add, pow_two]
      using normalizedDilation_crossGram_le f f hf hf (2 ^ i) (2 ^ j)
        (by positivity) (by positivity)
  · rw [real_inner_comm]
    simpa only [dyadicDilation, dyadic_ratio h, Nat.sub_eq_zero_of_le h, add_zero, pow_two]
      using normalizedDilation_crossGram_le f f hf hf (2 ^ j) (2 ^ i)
        (by positivity) (by positivity)

private theorem sum_geometric_dist_le (k : ℕ) (i : Fin k) :
    (∑ j : Fin k, dyadicGramRatio ^ ((i.val - j.val) + (j.val - i.val))) ≤
      (1 + dyadicGramRatio) / (1 - dyadicGramRatio) := by
  let q := dyadicGramRatio
  have hq : 0 ≤ q := dyadicGramRatio_pos.le
  have hlt : q < 1 := dyadicGramRatio_lt_one
  have hg (r : ℕ) : (∑ j ∈ Finset.range r, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hlt]
    exact (summable_geometric_of_lt_one hq hlt).sum_le_tsum _ (fun j _ => pow_nonneg hq j)
  let a := i.val
  let b := k - (a + 1)
  have hab : a + 1 + b = k := by dsimp [a,b]; omega
  rw [Fin.sum_univ_eq_sum_range (fun j => q ^ ((a - j) + (j - a))) k, ← hab,
    Finset.sum_range_add]
  have hleft : (∑ j ∈ Finset.range (a + 1), q ^ ((a - j) + (j - a))) =
      ∑ j ∈ Finset.range (a + 1), q ^ j := by
    rw [← Finset.sum_range_reflect (fun j => q ^ j) (a + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    congr 1
    omega
  have hright : (∑ j ∈ Finset.range b, q ^ ((a - (a + 1 + j)) + (a + 1 + j - a))) =
      q * ∑ j ∈ Finset.range b, q ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show a - (a + 1 + j) + (a + 1 + j - a) = j + 1 by omega, pow_succ, mul_comm]
  rw [hleft, hright]
  calc
    _ ≤ (1 - q)⁻¹ + q * (1 - q)⁻¹ := add_le_add (hg _) (mul_le_mul_of_nonneg_left (hg _) hq)
    _ = _ := by change _ = (1 + q) / (1 - q); ring

theorem dyadicDilation_gram_row_le (f : ThresholdHilbert) {B : ℝ}
    (hf : ∀ j, |hilbertSequence f j| ≤ B) (k : ℕ) (i : Fin k) :
    (∑ j : Fin k, |inner ℝ (dyadicDilation f i.val) (dyadicDilation f j.val)|) ≤
      dyadicGramBound B := by
  calc
    _ ≤ ∑ j : Fin k, B ^ 2 * dyadicGramRatio ^ ((i.val - j.val) + (j.val - i.val)) :=
      Finset.sum_le_sum fun j _ => dyadicDilation_inner_le f hf _ _
    _ ≤ _ := by
      rw [← Finset.mul_sum, dyadicGramBound, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (sum_geometric_dist_le k i) (sq_nonneg _)

theorem dyadicDilation_bessel (f : ThresholdHilbert) {B : ℝ}
    (hf : ∀ j, |hilbertSequence f j| ≤ B) (k : ℕ) (w : ThresholdHilbert) :
    (∑ i : Fin k, (inner ℝ w (dyadicDilation f i.val)) ^ 2) ≤ dyadicGramBound B * ‖w‖ ^ 2 := by
  apply RiemannResearch.Analysis.FiniteGramBessel.bessel_of_gram_rows _ _
    (dyadicDilation_gram_row_le f hf k)
  exact div_nonneg (mul_nonneg (sq_nonneg B) (by linarith [dyadicGramRatio_pos]))
    (sub_pos.mpr dyadicGramRatio_lt_one).le

end RiemannResearch.RH.Pareto

/--
info: 'RiemannResearch.RH.Pareto.dyadicDilation_bessel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.dyadicDilation_bessel
