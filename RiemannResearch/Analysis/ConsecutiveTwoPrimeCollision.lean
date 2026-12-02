import RiemannResearch.Analysis.TwoPrimeCompactCollision
import RiemannResearch.Analysis.ActualConsecutiveGapCriterion
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.TorusCollisionReconstruction
import RiemannResearch.Analysis.PrimePhaseTorus
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-prime Fejér tests on consecutive zeta zeros

At width `M > 0` the test averages exponents from zero through `M-1` at
both 2 and 3. The chronological list includes every analytic multiplicity
copy. Only genuine adjacent gaps enter the score. The criterion follows the
user's argument and the finite character reconstruction in this project.
For the explicit formula summed over individual zeros see
S. M. Gonek, *A Formula of Landau and Mean Values of ζ(s)* (1985), Theorem 1.
The growing-window error allowance used below is the project's rational Landau estimate.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision

open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryFormFactor
open PrimePhaseTorus TorusCollisionReconstruction TwoPrimeCompactCollision

/-- Squared normalized geometric sum at a physical gap. -/
def primeKernel (p M : ℕ) (d : ℝ) : ℝ :=
  Complex.normSq ((∑ a ∈ Finset.range M, unitPhase p d ^ a) / (M : ℂ))

/-- Product of the positive tests at 2 and 3. -/
def gapKernel (M : ℕ) (d : ℝ) : ℝ := primeKernel 2 M d * primeKernel 3 M d

/-- Unnormalized score on the interior edges of the occurrence list. -/
def score (T : ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (Ncount 0 T - 1), gapKernel M (cutoffGap T k)

private theorem unitPhase_zero (p : ℕ) : unitPhase p 0 = 1 := by
  rw [unitPhase, fourier_primePhase]
  simp

private theorem primeKernel_succ (p m : ℕ) (d : ℝ) :
    primeKernel p (m + 1) d = Complex.normSq (modeMean m (unitPhase p d)) := rfl

private theorem kernel_zero {M : ℕ} (hM : 0 < M) : gapKernel M 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM)
  simp [gapKernel, primeKernel_succ, unitPhase_zero]

private theorem gapKernel_nonneg (M : ℕ) (d : ℝ) : 0 ≤ gapKernel M d :=
  mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- At fixed gap the two coordinates have no common nonzero period. -/
theorem tendsto_gapKernel (d : ℝ) :
    Tendsto (fun m : ℕ => gapKernel (m + 1) d) atTop (𝓝 (if d = 0 then 1 else 0)) := by
  have h (p : ℕ) := Complex.continuous_normSq.continuousAt.tendsto.comp
    (modeMean_tendsto (unitPhase p d) (norm_unitPhase p d))
  have hsep := unitPhase_eq_iff Nat.prime_two Nat.prime_three (by decide : (2 : ℕ) ≠ 3) d 0
  simp only [unitPhase_zero] at hsep
  by_cases hd : d = 0
  · subst d
    simp [kernel_zero (Nat.succ_pos _)]
  · by_cases ha : unitPhase 2 d = 1
    · have hb : unitPhase 3 d ≠ 1 := fun hb => hd (hsep.mp ⟨ha, hb⟩)
      simpa [Function.comp_def, gapKernel, primeKernel_succ, hd, ha, hb] using (h 2).mul (h 3)
    · by_cases hb : unitPhase 3 d = 1 <;>
        simpa [Function.comp_def, gapKernel, primeKernel_succ, hd, ha, hb] using (h 2).mul (h 3)

private theorem zeroGapCount_sum (T : ℝ) :
    (zeroInteriorGapCount T : ℝ) =
      ∑ k ∈ Finset.range (Ncount 0 T - 1), if cutoffGap T k = 0 then (1 : ℝ) else 0 := by
  classical
  rw [zeroInteriorGapCount, ← Finset.sum_filter]
  simp

/-- Fixed-height reconstruction of the number of tied consecutive occurrences. -/
theorem tendsto_score (T : ℝ) :
    Tendsto (fun m : ℕ => score T (m + 1)) atTop (𝓝 (zeroInteriorGapCount T : ℝ)) := by
  rw [zeroGapCount_sum]
  exact tendsto_finsetSum _ (fun k _ => tendsto_gapKernel (cutoffGap T k))

/-- Every tied consecutive pair contributes one at every positive width. -/
theorem zeroGapCount_le_score (T : ℝ) {M : ℕ} (hM : 0 < M) :
    (zeroInteriorGapCount T : ℝ) ≤ score T M := by
  rw [zeroGapCount_sum, score]
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hk
  · rw [hk, kernel_zero hM]
  · exact gapKernel_nonneg _ _

/-- The integer excess counts all ordered pairs of distinct labels at one ordinate. -/
theorem excess_lt_two_iff_exists_score (T : ℝ) :
    (∑ τ ∈ actualOrdinateSupport T,
      actualOrdinateMultiplicity T τ * (actualOrdinateMultiplicity T τ - 1)) < 2 ↔
    ∃ M : ℕ, 0 < M ∧ score T M < 1 := by
  have hcount := actualCollision_eq_count_add_excess T
  obtain ⟨j, hj⟩ := actualCollision_sub_count_even T
  constructor
  · intro he
    have heq : actualCollision T = Ncount 0 T := by omega
    have hzero := (zeroInteriorGapCount_eq_zero_iff T).mpr ((actualCollision_eq_count_iff T).mp heq)
    have hlt : (zeroInteriorGapCount T : ℝ) < 1 := by simp [hzero]
    obtain ⟨m, hm⟩ := ((tendsto_score T).eventually_lt_const hlt).exists
    exact ⟨m + 1, Nat.succ_pos _, hm⟩
  · rintro ⟨M, hM, hs⟩
    have hlt : (zeroInteriorGapCount T : ℝ) < 1 := (zeroGapCount_le_score T hM).trans_lt hs
    have hn : zeroInteriorGapCount T < 1 := by exact_mod_cast hlt
    have hall := (zeroInteriorGapCount_eq_zero_iff T).mp (by omega)
    have heq := (actualCollision_eq_count_iff T).mpr hall
    omega

/-- Cofinal positive widths with score strictly below one characterize RH and
analytic simplicity of every nontrivial zero. -/
theorem cofinal_score_iff_global :
    (∃ᶠ T : ℝ in atTop, ∃ M : ℕ, 0 < M ∧ score T M < 1) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← frequently_collision_lt_count_add_two_iff_global]
  apply Filter.frequently_congr
  filter_upwards with T
  rw [← excess_lt_two_iff_exists_score, actualCollision_eq_count_add_excess]
  omega

open OrdinateCollisionCertificate

private theorem wordAmplitude (m : ℕ) (d : ℝ) :
    occurrenceAmplitude (wordFrequency (M := m)) d =
    (∑ a ∈ Finset.range (m + 1), unitPhase 2 d ^ a) *
      (∑ b ∈ Finset.range (m + 1), unitPhase 3 d ^ b) := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => unitPhase 2 d ^ a),
    ← Fin.sum_univ_eq_sum_range (fun b => unitPhase 3 d ^ b)]
  simp only [occurrenceAmplitude, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [unitPhase_powers]
  simp only [wordFrequency, occurrencePhase, Nat.cast_ofNat, mul_comm d]

private theorem gapKernel_eq_cosineSum (m : ℕ) (d : ℝ) :
    gapKernel (m + 1) d =
    (∑ a : Fin (m + 1) × Fin (m + 1), ∑ b : Fin (m + 1) × Fin (m + 1),
      Real.cos ((wordFrequency a - wordFrequency b) * d)) / ((m + 1 : ℕ) : ℝ) ^ 4 := by
  rw [← occurrenceAmplitude_normSq, wordAmplitude]
  simp only [gapKernel, primeKernel, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_natCast]
  simp only [div_eq_mul_inv]
  ring

/-- Exact signed Fourier expression for the adjacent test: each word
difference is evaluated on consecutive physical gaps, including zero gaps. -/
theorem score_eq_adjacent_cosine_trace (T : ℝ) (m : ℕ) :
    score T (m + 1) =
    (∑ a : Fin (m + 1) × Fin (m + 1), ∑ b : Fin (m + 1) × Fin (m + 1),
      ∑ k ∈ Finset.range (Ncount 0 T - 1),
        Real.cos ((wordFrequency a - wordFrequency b) * cutoffGap T k)) /
      ((m + 1 : ℕ) : ℝ) ^ 4 := by
  simp only [score, gapKernel_eq_cosineSum, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

private theorem wordFrequency_bounds {m : ℕ} (a : Fin (m + 1) × Fin (m + 1)) :
    0 ≤ wordFrequency a ∧ wordFrequency a ≤ (m : ℝ) * (Real.log 2 + Real.log 3) := by
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₃ : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have ha : (a.1.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ a.1.isLt
  have hb : (a.2.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ a.2.isLt
  unfold wordFrequency
  constructor
  · positivity
  · rw [mul_add]
    gcongr

private theorem gapKernel_lower (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    1 - (m : ℝ) * (Real.log 2 + Real.log 3) * d ≤ gapKernel (m + 1) d := by
  let B := (m : ℝ) * (Real.log 2 + Real.log 3)
  have hcos (a b : Fin (m + 1) × Fin (m + 1)) :
      1 - B * d ≤ Real.cos ((wordFrequency a - wordFrequency b) * d) := by
    have ha := wordFrequency_bounds a
    have hb := wordFrequency_bounds b
    have hab : |wordFrequency a - wordFrequency b| ≤ B := abs_le.mpr ⟨by dsimp [B]; linarith,
      by dsimp [B]; linarith⟩
    have h := Real.abs_cos_sub_cos_le 0 ((wordFrequency a - wordFrequency b) * d)
    rw [Real.cos_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hd] at h
    have := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hab hd))
    linarith
  rw [gapKernel_eq_cosineSum, le_div_iff₀ (by positivity)]
  calc
    _ = ∑ a : Fin (m + 1) × Fin (m + 1), ∑ b : Fin (m + 1) × Fin (m + 1), (1 - B * d) := by
      simp [B, nsmul_eq_mul, Fintype.card_prod]
      ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hcos a b

/-- Unconditional obstruction to a low-width certificate. The actual sum of
interior gaps telescopes to at most the cutoff height. -/
theorem count_sub_score_le {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    ((Ncount 0 T - 1 : ℕ) : ℝ) - score T (m + 1) ≤
      (m : ℝ) * (Real.log 2 + Real.log 3) * T := by
  let B := (m : ℝ) * (Real.log 2 + Real.log 3)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgap : ∑ k ∈ Finset.range (Ncount 0 T - 1), cutoffGap T k ≤ T := by
    rw [show (fun k => cutoffGap T k) = (fun k => cutoffOrdinate T (k + 1) - cutoffOrdinate T k)
      from rfl, Finset.sum_range_sub]
    have h0 : 0 ≤ cutoffOrdinate T 0 := by
      by_cases hn : 0 < Ncount 0 T
      · exact (cutoffOrdinate_bounds hn).1.le
      · rw [cutoffOrdinate_of_count_le (le_of_not_gt hn)]
        exact hT
    linarith [cutoffOrdinate_le T (Ncount 0 T - 1)]
  have h := Finset.sum_le_sum (s := Finset.range (Ncount 0 T - 1))
    (fun k _ => gapKernel_lower m (cutoffGap_nonneg T k))
  change (∑ k ∈ Finset.range (Ncount 0 T - 1), (1 - B * cutoffGap T k)) ≤ score T (m + 1) at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  change _ ≤ B * T
  linarith [mul_le_mul_of_nonneg_left hgap hB]

/-- Any word rectangle whose largest logarithm is at most `b log T` with
`b < 1/(2π)` eventually fails the consecutive strict certificate. In
particular this covers the uniform inverse-logarithmic Landau band
`log n ≤ (log T)/8` in `ActualRationalLandauLogPowers`. -/
theorem eventually_score_ge_one_in_log_band {b : ℝ} (hb : b < 1 / (2 * Real.pi)) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ,
      (m : ℝ) * (Real.log 2 + Real.log 3) ≤ b * Real.log T → 1 ≤ score T (m + 1) := by
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  have hdiff : 0 < c - b := sub_pos.mpr hbc
  filter_upwards [eventually_count_ge_log_of_lt hc, eventually_ge_atTop (2 / (c - b)),
    eventually_ge_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hN hT hpos hlog
  intro m hm
  have ht : 2 ≤ (c - b) * T := by simpa only [mul_comm] using (div_le_iff₀ hdiff).mp hT
  have htlog : 2 ≤ ((c - b) * T) * Real.log T :=
    ht.trans (le_mul_of_one_le_right (mul_nonneg hdiff.le hpos) hlog)
  have htrunc : (Ncount 0 T : ℝ) ≤ ((Ncount 0 T - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show Ncount 0 T ≤ (Ncount 0 T - 1) + 1 by omega)
  linarith only [count_sub_score_le hpos m, hN, htrunc, mul_le_mul_of_nonneg_right hm hpos, htlog]

/-- A normalized Fejér kernel is at most one on each genuine gap. -/
theorem score_le_interior_count (T : ℝ) (m : ℕ) :
    score T (m + 1) ≤ ((Ncount 0 T - 1 : ℕ) : ℝ) := by
  have h (d : ℝ) : gapKernel (m + 1) d ≤ 1 := by
    rw [gapKernel_eq_cosineSum, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ a : Fin (m + 1) × Fin (m + 1), ∑ b : Fin (m + 1) × Fin (m + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Real.cos_le_one _
      _ = _ := by
        simp [nsmul_eq_mul, Fintype.card_prod]
        ring
  calc
    score T (m + 1) ≤ ∑ k ∈ Finset.range (Ncount 0 T - 1), (1 : ℝ) :=
      Finset.sum_le_sum fun k _ => h (cutoffGap T k)
    _ = _ := by simp

private theorem diagonal_adjacent_le (N : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 1) :
    (N : ℝ) + 2 * (∑ i ∈ Finset.range (N - 1), f i (i + 1)) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j := by
  induction N with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [hd]
    | succ n =>
      let s := Finset.range (n + 1)
      have hn : n ∈ s := Finset.mem_range.mpr (Nat.lt_succ_self n)
      have hcol : f n (n + 1) ≤ ∑ i ∈ s, f i (n + 1) :=
        Finset.single_le_sum (fun i _ => hf i (n + 1)) hn
      have hrow : f n (n + 1) ≤ ∑ j ∈ s, f (n + 1) j := by
        rw [hs n (n + 1)]
        exact Finset.single_le_sum (fun j _ => hf (n + 1) j) hn
      change ((n + 1 + 1 : ℕ) : ℝ) + 2 * (∑ i ∈ Finset.range (n + 1), f i (i + 1)) ≤ _
      rw [Finset.sum_range_succ (fun i => f i (i + 1)),
        Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (n + 1 + 1), f i j)]
      simp only [Finset.sum_range_succ (n := n + 1), Finset.sum_add_distrib, hd]
      change ((n + 1 : ℕ) : ℝ) + 2 * (∑ i ∈ Finset.range n, f i (i + 1)) ≤
        ∑ i ∈ s, ∑ j ∈ s, f i j at ih
      dsimp [s] at *
      push_cast at *
      linarith

private theorem unitPhase_sub (p : ℕ) (s t : ℝ) :
    unitPhase p (s - t) = unitPhase p s * star (unitPhase p t) := by
  have h (x : ℝ) : unitPhase p x = occurrencePhase (Real.log p) x := by
    simp only [unitPhase, fourier_primePhase, Int.cast_one, one_mul, occurrencePhase,
      mul_comm Complex.I]
  simp only [h, occurrencePhase_mul_conj]

/-- Keeping the diagonal and both orientations of every consecutive edge in
the all-pair positive kernel gives an upper bound at the same width. -/
theorem count_add_twice_score_le_compactEnergy (T : ℝ) (m : ℕ) :
    (Ncount 0 T : ℝ) + 2 * score T (m + 1) ≤ compactEnergy (copyOrdinate T) m := by
  let f (s t : ℝ) := gapKernel (m + 1) (t - s)
  have hs (s t : ℝ) : f s t = f t s := by
    simp only [f, gapKernel_eq_cosineSum, show s - t = -(t - s) by ring, mul_neg, Real.cos_neg]
  have hh := diagonal_adjacent_le (Ncount 0 T)
    (fun i j => f (cutoffOrdinate T i) (cutoffOrdinate T j))
    (fun _ _ => gapKernel_nonneg _ _) (fun _ _ => hs _ _)
    (fun i => by simp [f, kernel_zero (Nat.succ_pos _)])
  refine hh.trans_eq ?_
  rw [cutoffOrdinate_sum T (fun s => ∑ j ∈ Finset.range (Ncount 0 T), f s (cutoffOrdinate T j))]
  simp_rw [cutoffOrdinate_sum T (f _)]
  rw [compactEnergy, fejerEnergy_eq_pair_kernel]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs]
  simp only [f, gapKernel, primeKernel_succ, unitPhase_sub, Complex.star_def]

/-- The extreme word in the all-pair explicit-formula approach is the integer
`6^m`. Its squared uniform Landau error allowance alone, divided by the
rectangular normalization, exceeds the all-pair budget at every sufficiently
large width satisfying the necessary zero-word bound. The allowance is the
leading monomial of
`ActualZeroOrdinate.exists_uniform_rational_landau_rpow_bound`.
The actual amplitude may be much smaller. -/
theorem extreme_word_landau_budget {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℝ, 0 ≤ N →
      N ^ 2 < (N + 2) * ((m + 1 : ℕ) : ℝ) ^ 2 →
      N + 2 < (C ^ 2 * ((6 : ℝ) ^ m) ^ 5) / ((m + 1 : ℕ) : ℝ) ^ 4 := by
  have hword (m : ℕ) : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (6 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ (6 : ℝ) m]
      push_cast at *
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith [sq_nonneg (m : ℝ)]
  have hwlim : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hwlim.eventually_ge_atTop 2, hwlim.eventually_ge_atTop (2 / C)] with m hw hc
  intro N hN hfloor
  let w : ℝ := ((m + 1 : ℕ) : ℝ)
  change 2 ≤ w at hw
  change 2 / C ≤ w at hc
  change N ^ 2 < (N + 2) * w ^ 2 at hfloor
  change N + 2 < (C ^ 2 * ((6 : ℝ) ^ m) ^ 5) / w ^ 4
  have hc' : 2 ≤ C * w := by simpa only [mul_comm] using (div_le_iff₀ hC).mp hc
  have hN' : N < w ^ 2 + 2 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ N + 2 by linarith) (show 0 ≤ N - 2 - w ^ 2 by linarith)]
  have hw2 : 4 ≤ w ^ 2 := by nlinarith [sq_nonneg (w - 2)]
  have hCw : 2 ≤ C * w ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ C * w by positivity) (show 0 ≤ w - 1 by linarith)]
  have hCw2 : (2 : ℝ) ^ 2 ≤ (C * w ^ 2) ^ 2 := by gcongr
  apply (lt_div_iff₀ (by positivity : 0 < w ^ 4)).mpr
  calc
    (N + 2) * w ^ 4 < (4 * w ^ 2) * w ^ 4 := by gcongr <;> linarith
    _ = 2 ^ 2 * w ^ 6 := by ring
    _ ≤ (C * w ^ 2) ^ 2 * w ^ 6 := by gcongr
    _ = C ^ 2 * (w ^ 2) ^ 5 := by ring
    _ ≤ C ^ 2 * ((6 : ℝ) ^ m) ^ 5 := by gcongr; exact hword m

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.excess_lt_two_iff_exists_score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms excess_lt_two_iff_exists_score

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.cofinal_score_iff_global' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_score_iff_global

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.eventually_score_ge_one_in_log_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_score_ge_one_in_log_band

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.count_add_twice_score_le_compactEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms count_add_twice_score_le_compactEnergy

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.extreme_word_landau_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extreme_word_landau_budget

end RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision
