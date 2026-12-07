import RiemannResearch.RH.FiniteResidueTrialTail

/-!
# Rational enclosures for the complete energy of an integer residue trial

Source: Christian Noack's sitewise reflected trials, December 2026.
The exact norm decomposition keeps the shifted infinite tail. The executable
bound rounds each head term up and uses the signed covariance theorem on the tail.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.ResidueCeiling

/-- If the energy unit is `1/S` and `D² = S * q`, this is the rounded
numerator of the weighted square at the positive site `k`. -/
def roundedTerm (q : ℕ) (E : ℕ → ℤ) (k : ℕ) : ℕ :=
  let b := q * k * (k + 1)
  ((E k).natAbs ^ 2 + b - 1) / b

/-- Sum over the physical sites `lo + 1,...,lo + len`. -/
def roundedBlock (q : ℕ) (E : ℕ → ℤ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => roundedBlock q E lo len + roundedTerm q E (lo + len + 1)

theorem roundedBlock_add (q : ℕ) (E : ℕ → ℤ) (H L : ℕ) :
    roundedBlock q E 0 (H + L) = roundedBlock q E 0 H + roundedBlock q E H L := by
  induction L with
  | zero => simp [roundedBlock]
  | succ L ih =>
      rw [Nat.add_succ, roundedBlock, roundedBlock, ih, Nat.zero_add, Nat.add_assoc]

private theorem errorNumerator_div (D : ℕ) (a : List ℤ) (k : ℕ) (hD : 0 < D) :
    (errorNumerator D a k : ℝ) / D = 1 - (rawValue 0 a k : ℝ) / D := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [errorNumerator, Int.cast_sub, Int.cast_natCast, sub_div, div_self hd]

private theorem roundedTerm_bound (D S q k : ℕ) (E : ℕ → ℤ)
    (hD : 0 < D) (hS : 0 < S) (hq : 0 < q) (hk : 0 < k) (hscale : S * q = D ^ 2) :
    positiveWeight k * ((E k : ℝ) / D) ^ 2 ≤ (roundedTerm q E k : ℝ) / S := by
  let b := q * k * (k + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hnat : (E k).natAbs ^ 2 ≤ roundedTerm q E k * b := by
    have hm := Nat.mod_add_div ((E k).natAbs ^ 2 + b - 1) b
    have hl := Nat.mod_lt ((E k).natAbs ^ 2 + b - 1) hb
    change _ ≤ (((E k).natAbs ^ 2 + b - 1) / b) * b
    rw [Nat.mul_comm b] at hm
    omega
  have hsquare : ((E k).natAbs : ℝ) ^ 2 = (E k : ℝ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_sq (E k))
  have hr : ((E k).natAbs : ℝ) ^ 2 ≤
      (roundedTerm q E k : ℝ) * ((q : ℝ) * k * (k + 1)) := by exact_mod_cast hnat
  rw [hsquare] at hr
  have hscale' : (S : ℝ) * q = (D : ℝ) ^ 2 := by exact_mod_cast hscale
  rw [positiveWeight, div_pow, div_mul_div_comm, one_mul,
    div_le_div_iff₀ (by positivity) (by positivity), ← hscale']
  nlinarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) S)]

/-- Exact split at the physical site `H`, retaining the complete shifted tail. -/
theorem trial_energy_eq_head_add_signed_tail (D H : ℕ) (a : List ℤ) (hD : 0 < D) :
    ‖hilbertOne - trial D a‖ ^ 2 =
      (∑ k ∈ Finset.range (H + 1),
        positiveWeight k * ((errorNumerator D a k : ℝ) / D) ^ 2) +
      listResidueTrialSquareTail 0 D a H := by
  let x := hilbertOne - trial D a
  let g (k : ℕ) := positiveWeight k * ((errorNumerator D a k : ℝ) / D) ^ 2
  have term (k : ℕ) : positiveWeight k * (hilbertSequence x k) ^ 2 = g k := by
    by_cases hk : k = 0
    · simp [g, hk, positiveWeight]
    · dsimp only [x, g]
      rw [errorNumerator_div D a k hD, ← anchoredEvaluationCLM_apply, map_sub]
      simp only [trial, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply,
        rawVector_apply, hilbertOne_sequence, zeroAnchor, hk, if_false]
      ring
  have hg : Summable g := (hilbertSequence_square_summable x).congr term
  change ‖x‖ ^ 2 = _
  rw [hilbert_norm_weighted_sq, tsum_congr term, ← hg.sum_add_tsum_nat_add (H + 1)]
  apply congrArg ((∑ k ∈ Finset.range (H + 1), g k) + ·)
  unfold listResidueTrialSquareTail
  apply tsum_congr
  intro i
  simp only [g, errorNumerator_div D a _ hD]

/-- Rational evaluation of the signed mean and the two explicit Abel error terms. -/
def covarianceTailBound (D H : ℕ) (a : List ℤ) : ℚ :=
  let s := listResidueTrialSupport 0 a
  let u (d : ℕ) : ℚ := (a.getD (d - 2) 0 : ℚ) / D
  let c (d : ℕ) : ℚ := d * u d
  let m : ℚ := 1 - ∑ d ∈ s, u d * ((d - 1 : ℚ) / 2)
  let v (d e : ℕ) : ℚ := ((Nat.gcd d e : ℚ) ^ 2 - 1) / 12
  let mean := m ^ 2 + ∑ d ∈ s, ∑ e ∈ s, c d * c e * (v d e / ((d : ℚ) * e))
  let lin := (∑ d ∈ s, |c d| * (d : ℚ)) / 8
  let quad := ∑ d ∈ s, ∑ e ∈ s,
    |c d * c e / ((d : ℚ) * e)| * ((Nat.lcm d e : ℚ) * ((d : ℚ) * e + |v d e|))
  mean / ((H : ℚ) + 1) + (2 * |m| * lin + quad) / (((H : ℚ) + 1) * ((H : ℚ) + 2))

theorem listTail_le_covarianceTailBound (D H : ℕ) (a : List ℤ) (hD : 0 < D) :
    listResidueTrialSquareTail 0 D a H ≤ (covarianceTailBound D H a : ℝ) := by
  have h := listResidueTrialSquareTail_le 0 D a H hD
  unfold covarianceTailBound
  push_cast
  simpa only [centeredResidueCombinationMeanSquare, centeredResidueCombinationDefectEnvelope,
    centeredResidueCombinationLinearEnvelope, centeredResidueCombinationQuadraticEnvelope,
    centeredResidueProductDefectEnvelope, centeredResidueCovariance, finiteResidueTrialMean,
    finiteResidueTrialCenteredCoefficient, listResidueTrialCoefficient, Nat.zero_add] using h

/-- A rounded finite head and the exact covariance-tail enclosure certify the full norm. -/
theorem trial_error_le_rounded_covariance (D S q H : ℕ) (a : List ℤ)
    (hD : 0 < D) (hS : 0 < S) (hq : 0 < q) (hscale : S * q = D ^ 2) :
    ‖hilbertOne - trial D a‖ ^ 2 ≤
      (((roundedBlock q (errorNumerator D a) 0 H : ℚ) / S +
        covarianceTailBound D H a : ℚ) : ℝ) := by
  have head (m : ℕ) :
      (∑ k ∈ Finset.range (m + 1), positiveWeight k * ((errorNumerator D a k : ℝ) / D) ^ 2) ≤
        (roundedBlock q (errorNumerator D a) 0 m : ℝ) / S := by
    induction m with
    | zero => simp [roundedBlock, positiveWeight]
    | succ m ih =>
        rw [Finset.sum_range_succ, roundedBlock, Nat.cast_add, add_div, Nat.zero_add]
        exact add_le_add ih (roundedTerm_bound D S q (m + 1) _ hD hS hq (by omega) hscale)
  rw [trial_energy_eq_head_add_signed_tail D H a hD]
  push_cast
  exact add_le_add (head H) (listTail_le_covarianceTailBound D H a hD)

end RiemannResearch.RH.Pareto.ResidueCeiling
