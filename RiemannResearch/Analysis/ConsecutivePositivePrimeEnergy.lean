import RiemannResearch.Analysis.DyadicOrdinateBlockTransfer
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps

/-! # The energy of two positive prime frequencies on consecutive actual ordinates

For fixed primes p and q both coefficients have positive sign. The limit is two,
also when p=q. The sample retains tied occurrences, sums genuine consecutive
pairs, and divides by the total zero count. The diagonal replacement has an
explicit bound uniform in the first frequency.
-/

noncomputable section
open Filter Finset MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ConsecutivePositivePrimeEnergy
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactCharacter CompactGaugeOrbitLaw
open OrdinateLagPhase DyadicOrdinateBlockTransfer

/-- The two frequencies multiply the two heights before the phase is taken. -/
def energy (a b x y : ℝ) : ℝ := ‖(1 : ℂ) - phase 1 (a*x + b*y)‖^2

/-- Removing the observed base phase leaves exactly the second-prime gap angle. -/
theorem phase_factor (a b x y : ℝ) :
    phase 1 (a*x+b*y) = phase 1 ((a+b)*x) * phase 1 (b*(y-x)) := by
  simp only [OrdinateLagPhase.phase, one_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem energy_eq (a b x y : ℝ) :
    energy a b x y = 2 - 2*(phase 1 (a*x + b*y)).re := by
  rw [energy, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  simp [Complex.normSq_eq_norm_sq, norm_phase] <;> ring

theorem energy_bounds (a b x y : ℝ) : 0 ≤ energy a b x y ∧ energy a b x y ≤ 4 := by
  constructor
  · exact sq_nonneg _
  · rw [energy_eq]
    have h := Complex.abs_re_le_norm (phase 1 (a*x+b*y))
    rw [norm_phase] at h
    linarith [(abs_le.mp h).1]

/-- A uniform modulus in the second physical ordinate, independent of x and a. -/
theorem energy_move_second (a b x y z : ℝ) :
    |energy a b x y - energy a b x z| ≤ 2*|b| * |y-z| := by
  rw [energy_eq, energy_eq, show 2-2*(phase 1 (a*x+b*y)).re - (2-2*(phase 1 (a*x+b*z)).re) =
    -2*((phase 1 (a*x+b*y) - phase 1 (a*x+b*z)).re) by simp only [Complex.sub_re]; ring,
    abs_mul, show |(-2 : ℝ)| = 2 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [abs_one, one_mul, show a*x+b*y-(a*x+b*z) = b*(y-z) by ring, abs_mul]
    using phase_norm_sub_le 1 (a*x+b*y) (a*x+b*z)

def prefixEnergy (a b T : ℝ) : ℝ :=
  (∑ j ∈ range (Ncount 0 T - 1),
    energy a b (cutoffOrdinate T j) (cutoffOrdinate T (j+1))) / (Ncount 0 T : ℝ)

def diagonalEnergy (a b T : ℝ) : ℝ :=
  (∑ j ∈ range (Ncount 0 T - 1),
    energy a b (cutoffOrdinate T j) (cutoffOrdinate T j)) / (Ncount 0 T : ℝ)

/-- The endpoint error on the physical height scale, with denominator N(T). -/
theorem prefix_diagonal_error {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    |prefixEnergy a b T - diagonalEnergy a b T| ≤ 2*|b| * T / (Ncount 0 T : ℝ) := by
  have h0 : 0 ≤ cutoffOrdinate T 0 := by
    by_cases h : 0 < Ncount 0 T
    · exact (cutoffOrdinate_bounds h).1.le
    · simpa [cutoffOrdinate_of_count_le (Nat.le_of_not_gt h)] using hT
  have hsum : ∑ j ∈ range (Ncount 0 T-1), cutoffGap T j ≤ T := by
    have he := lag_gap_sum_le (cutoffOrdinate T) (cutoffOrdinate_monotone T) (Ncount 0 T-1) 1
    simp only [Nat.cast_one, one_mul] at he
    unfold cutoffGap
    linarith [cutoffOrdinate_le T (Ncount 0 T - 1 + 1)]
  unfold prefixEnergy diagonalEnergy
  rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (Ncount 0 T-1), (2*|b|)*cutoffGap T j := by
      apply sum_le_sum
      intro j _
      have hz : 0 ≤ cutoffOrdinate T (j+1)-cutoffOrdinate T j := cutoffGap_nonneg T j
      simpa only [cutoffGap, abs_of_nonneg hz] using
        energy_move_second a b (cutoffOrdinate T j) (cutoffOrdinate T (j+1)) (cutoffOrdinate T j)
    _ = (2*|b|)*(∑ j ∈ range (Ncount 0 T-1), cutoffGap T j) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

theorem prefix_diagonal_error_tendsto (a b : ℝ) :
    Tendsto (fun T => |prefixEnergy a b T - diagonalEnergy a b T|) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
    (by simpa only [mul_zero, mul_div_assoc] using
      (tendsto_const_nhds (x := 2*|b|)).mul tendsto_height_div_zero_count)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  simpa only [mul_div_assoc] using prefix_diagonal_error hT a b

theorem pairWord_phase (s t : PrimeWord) (x y : ℝ) :
    pairWord s t (phasePoint x, phasePoint y) =
      phase 1 (wordFrequency s*x + wordFrequency t*y) := by
  simp only [pairWord, ContinuousMap.coe_mk, character_phasePoint, ZeroOrdinate.phase,
    OrdinateLagPhase.phase, one_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Fixed signed prime words give a two-case limit according to their total
frequency. This includes same-prime words on both consecutive indices. -/
theorem tendsto_prefix_word_energy (s t : PrimeWord) :
    Tendsto (prefixEnergy (wordFrequency s) (wordFrequency t)) atTop
      (𝓝 (if wordFrequency s + wordFrequency t = 0 then 0 else 2)) := by
  let F := pairWord s t
  have hlag : Tendsto (fun T : ℝ => ((1 : ℕ) : ℝ) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h := tendsto_chronologicalPairAverage (fun _ => 1) hlag F
  dsimp only [F] at h
  rw [diagonalHaar_pairWord] at h
  have hc := Complex.continuous_re.continuousAt.tendsto.comp h
  have hv := validFraction_tendsto (fun _ => 1) hlag
  have e (T : ℝ) : prefixEnergy (wordFrequency s) (wordFrequency t) T =
      2*validFraction T 1 - 2*(chronologicalPairAverage T 1 F).re := by
    simp only [prefixEnergy, energy_eq, chronologicalPairAverage, F, pairWord_phase, validFraction,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum,
      show (Ncount 0 T : ℂ) = ((Ncount 0 T : ℝ) : ℂ) by simp,
      Complex.div_ofReal_re, Complex.re_sum]
    ring
  have hlim := ((tendsto_const_nhds (x := (2 : ℝ))).mul hv).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hc)
  have hm := hlim.congr (fun T => (e T).symm)
  by_cases hb : wordFrequency s + wordFrequency t = 0
  · simpa [hb] using hm
  · simpa [hb] using hm

/-- The requested positive frequencies ln p, ln q have mean energy two.
No restriction p≠q, RH, simplicity, or GUE enters the statement. -/
theorem positive_prime_energy_tendsto_two (p q : Nat.Primes) :
    Tendsto (prefixEnergy (Real.log (p:ℕ)) (Real.log (q:ℕ))) atTop (𝓝 2) := by
  have hp := Real.log_pos (show (1:ℝ)<(p:ℕ) by exact_mod_cast p.property.one_lt)
  have hq := Real.log_pos (show (1:ℝ)<(q:ℕ) by exact_mod_cast q.property.one_lt)
  simpa [wordFrequency, ne_of_gt (add_pos hp hq)] using
    tendsto_prefix_word_energy [(p,1)] [(q,1)]

/-- The same energy limit for a uniform genuine pair entirely in (T,2T]. -/
theorem dyadic_positive_prime_energy_tendsto_two (p q : Nat.Primes) :
    Tendsto (fun T => blockMean (fun j => energy (Real.log (p:ℕ)) (Real.log (q:ℕ))
      (ThreePrimeFirstGap.ordinate j) (ThreePrimeFirstGap.ordinate (j+1)))
      (Ncount 0 T) (validStarts T 1)) atTop (𝓝 2) := by
  let a := Real.log (p:ℕ)
  let b := Real.log (q:ℕ)
  let f j := energy a b (ThreePrimeFirstGap.ordinate j) (ThreePrimeFirstGap.ordinate (j+1))
  apply dyadic_mean_of_cutoff_blocks (f := f) (B := 4) _ 1
  · have hv := validFraction_tendsto (fun _ => 1)
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have h := (positive_prime_energy_tendsto_two p q).div hv (by norm_num)
    rw [div_one] at h
    apply h.congr'
    filter_upwards [valid_eventually (fun _ => 1) hv] with T hT
    have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast (show Ncount 0 T ≠ 0 by omega)
    change prefixEnergy a b T / validFraction T 1 = prefixMean f (Ncount 0 T-1)
    unfold prefixEnergy validFraction prefixMean
    rw [div_div_div_cancel_right₀ hn]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hjj := mem_range.mp hj
    dsimp only [f]
    rw [ThreePrimeFirstGap.ordinate_eq_cutoff (T := T) (by omega : j < Ncount 0 T),
      ThreePrimeFirstGap.ordinate_eq_cutoff (T := T) (by omega : j+1 < Ncount 0 T)]
  · intro j
    dsimp only [f]
    rw [abs_of_nonneg (energy_bounds ..).1]
    exact (energy_bounds ..).2

/-- Each nonzero harmonic of the positive prime product cancels. Thus the
limiting circle law is Haar, even for two copies of the same prime. -/
theorem nonzero_prime_product_harmonic (p q : Nat.Primes) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun T => (∑ j ∈ range (Ncount 0 T-1),
      phase 1 ((k:ℝ)*(Real.log (p:ℕ)*cutoffOrdinate T j +
        Real.log (q:ℕ)*cutoffOrdinate T (j+1)))) / (Ncount 0 T : ℂ))
      atTop (𝓝 0) := by
  have hp := Real.log_pos (show (1:ℝ)<(p:ℕ) by exact_mod_cast p.property.one_lt)
  have hq := Real.log_pos (show (1:ℝ)<(q:ℕ) by exact_mod_cast q.property.one_lt)
  have hw : wordFrequency [(p,k)] + wordFrequency [(q,k)] ≠ 0 := by
    simpa only [wordFrequency, add_zero, ← mul_add] using
      mul_ne_zero (show (k:ℝ) ≠ 0 by exact_mod_cast hk) (add_pos hp hq).ne'
  have h := tendsto_chronologicalPairAverage (fun _ => 1)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop) (pairWord [(p,k)] [(q,k)])
  rw [diagonalHaar_pairWord, if_neg hw] at h
  simpa only [chronologicalPairAverage, pairWord_phase, wordFrequency, add_zero,
    mul_add, mul_assoc] using h

/-- A probability-normalized moment of two original consecutive ranks. -/
def validWordMean (s t : PrimeWord) (T : ℝ) : ℂ :=
  chronologicalPairAverage T 1 (pairWord s t) / (validFraction T 1 : ℂ)

theorem validWordMean_eq (s t : PrimeWord) {T : ℝ} (h : 0 < Ncount 0 T) :
    validWordMean s t T = (∑ j ∈ range (Ncount 0 T-1),
      phase 1 (wordFrequency s*cutoffOrdinate T j + wordFrequency t*cutoffOrdinate T (j+1))) /
      ((Ncount 0 T-1 : ℕ) : ℂ) := by
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [validWordMean, chronologicalPairAverage, pairWord_phase, validFraction,
    Complex.ofReal_div, Complex.ofReal_natCast]
  exact div_div_div_cancel_right₀ hn _ _

theorem validWordMean_tendsto (s t : PrimeWord) :
    Tendsto (validWordMean s t) atTop (𝓝 (if wordFrequency s + wordFrequency t = 0 then 1 else 0)) := by
  have hlag : Tendsto (fun T : ℝ => ((1 : ℕ) : ℝ) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hv := validFraction_tendsto (fun _ => 1) hlag
  have hvc : Tendsto (fun T => (validFraction T 1 : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1:ℝ)).comp hv
  have h := tendsto_chronologicalPairAverage (fun _ => 1) hlag (pairWord s t)
  rw [diagonalHaar_pairWord] at h
  simpa only [div_one] using (h.div hvc (by norm_num)).congr (fun T => (rfl : _ = validWordMean s t T))

/-- Centering uses the two marginals of the same valid-start probability.
A negative exponent in the second word conjugates the second factor. -/
def centeredWordProduct (s t : PrimeWord) (T : ℝ) : ℂ :=
  validWordMean s t T - validWordMean s [] T * validWordMean [] t T

theorem centeredWordProduct_tendsto {s t : PrimeWord}
    (hs : wordFrequency s ≠ 0) (ht : wordFrequency t ≠ 0) :
    Tendsto (centeredWordProduct s t) atTop
      (𝓝 (if wordFrequency s + wordFrequency t = 0 then 1 else 0)) := by
  have h := (validWordMean_tendsto s t).sub ((validWordMean_tendsto s []).mul (validWordMean_tendsto [] t))
  simpa only [centeredWordProduct, wordFrequency, zero_add, add_zero, if_neg hs, if_neg ht,
    zero_mul, sub_zero] using h.congr (fun T => (rfl : _ = centeredWordProduct s t T))

/-- The Hermitian covariance of fixed prime phases on consecutive labels
has limit one at the same prime and zero at distinct primes. -/
theorem hermitian_prime_covariance (p q : Nat.Primes) :
    Tendsto (centeredWordProduct [(p,1)] [(q,-1)]) atTop (𝓝 (if p=q then 1 else 0)) := by
  have hp := Real.log_pos (show (1:ℝ)<(p:ℕ) by exact_mod_cast p.property.one_lt)
  have hq := Real.log_pos (show (1:ℝ)<(q:ℕ) by exact_mod_cast q.property.one_lt)
  have he : Real.log (p:ℕ) = Real.log (q:ℕ) ↔ p=q := by
    constructor
    · intro h
      have h' := congrArg Real.exp h
      rw [Real.exp_log (by exact_mod_cast p.property.pos), Real.exp_log (by exact_mod_cast q.property.pos)] at h'
      apply Subtype.ext
      exact_mod_cast h'
    · rintro rfl
      rfl
  have h := centeredWordProduct_tendsto (s := [(p,1)]) (t := [(q,-1)])
    (by simpa [wordFrequency] using hp.ne') (by simpa [wordFrequency] using hq.ne')
  simpa [wordFrequency, ← sub_eq_add_neg, sub_eq_zero, he] using h

/-- With both signs positive the centered product vanishes, even at p=q. -/
theorem complementary_prime_covariance (p q : Nat.Primes) :
    Tendsto (centeredWordProduct [(p,1)] [(q,1)]) atTop (𝓝 0) := by
  have hp := Real.log_pos (show (1:ℝ)<(p:ℕ) by exact_mod_cast p.property.one_lt)
  have hq := Real.log_pos (show (1:ℝ)<(q:ℕ) by exact_mod_cast q.property.one_lt)
  simpa [wordFrequency, (add_pos hp hq).ne'] using
    centeredWordProduct_tendsto (s := [(p,1)]) (t := [(q,1)])
      (by simpa [wordFrequency] using hp.ne') (by simpa [wordFrequency] using hq.ne')

#print axioms hermitian_prime_covariance
#print axioms complementary_prime_covariance

#print axioms nonzero_prime_product_harmonic
#print axioms positive_prime_energy_tendsto_two
#print axioms dyadic_positive_prime_energy_tendsto_two
#print axioms prefix_diagonal_error

end RiemannResearch.Analysis.ConsecutivePositivePrimeEnergy
