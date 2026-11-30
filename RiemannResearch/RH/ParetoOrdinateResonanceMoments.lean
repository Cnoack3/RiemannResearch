import RiemannResearch.RH.ParetoFirstSiteFourierGram

/-! # Centered moments sampled across actual zero ordinates

Multiplying by a cosine shifts the probe frequency in both directions.
Iterating this identity and using fixed-frequency equidistribution retains every
signed multiplicative resonance. The projection support bound limits the
growth of these moments at every rank, cutoff and height.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis.ActualZeroOrdinate

private def logSite (i : ℕ) : ℝ := Real.log ((i : ℝ) + 2)

/-- Finite cosine polynomial on physical sites two through m+1. -/
def centeredHead (a : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, a i * Real.cos (logSite i * t)

/-- Full resonance sum. The base tests the terminal signed log frequency for zero. -/
def resonanceMoment (a : ℕ → ℝ) (m : ℕ) : ℕ → ℝ → ℝ
  | 0, u => if u = 0 then 1 else 0
  | k+1, u => ∑ i ∈ Finset.range m, (a i / 2) *
      (resonanceMoment a m k (u + logSite i) + resonanceMoment a m k (u - logSite i))

private def sampleMoment (a : ℕ → ℝ) (m k : ℕ) (u T : ℝ) : ℝ :=
  occurrenceAverage T (fun t => Real.cos (u*t) * centeredHead a m t ^ k)

private theorem sampleMoment_succ (a : ℕ → ℝ) (m k : ℕ) (u T : ℝ) :
    sampleMoment a m (k+1) u T = ∑ i ∈ Finset.range m, (a i / 2) *
      (sampleMoment a m k (u + logSite i) T + sampleMoment a m k (u - logSite i) T) := by
  have h (t : ℝ) :
      Real.cos (u*t) * centeredHead a m t ^ (k+1) =
        ∑ i ∈ Finset.range m, (a i / 2) *
          (Real.cos ((u + logSite i)*t) * centeredHead a m t ^ k +
           Real.cos ((u - logSite i)*t) * centeredHead a m t ^ k) := by
    rw [pow_succ, ← mul_assoc]
    conv_lhs => arg 2; unfold centeredHead
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  unfold sampleMoment occurrenceAverage
  simp_rw [h]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- All fixed-order centered head moments at the actual zero occurrences, with multiplicity.
The auxiliary frequency permits the same recursion for mixed Fourier probes. -/
theorem centeredHead_moment_tendsto (a : ℕ → ℝ) (m k : ℕ) (u : ℝ) :
    Tendsto (fun T => occurrenceAverage T
      (fun t => Real.cos (u*t) * centeredHead a m t ^ k)) atTop (𝓝 (resonanceMoment a m k u)) := by
  change Tendsto (sampleMoment a m k u) _ _
  induction k generalizing u with
  | zero =>
    change Tendsto (fun T => occurrenceAverage T
      (fun t => Real.cos (u*t) * centeredHead a m t ^ (0 : ℕ))) _ _
    simpa [occurrenceAverage, resonanceMoment, copyOrdinate] using
      actual_cosine_average_tendsto u
  | succ k ih =>
    simp only [funext (sampleMoment_succ a m k u), resonanceMoment]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      ((ih (u + logSite i)).add (ih (u - logSite i)))

/-- Actual nonconstant Fourier coefficients of a finite legal projection residual. -/
def residualMarkCoefficient (r i : ℕ) : ℝ := rowCoefficient (finiteSiteResidual r) (i+1)

theorem centeredHead_residual_eq (r m : ℕ) (t : ℝ) :
    centeredHead (residualMarkCoefficient r) m t =
      cosineSiteHead (finiteSiteResidual r) (m+1) t - ‖finiteSiteResidual r‖^2 := by
  rw [← show rowCoefficient (finiteSiteResidual r) 0 = ‖finiteSiteResidual r‖^2 from
    finiteResidual_first_coefficient r]
  unfold cosineSiteHead
  rw [Finset.sum_range_succ']
  change _ = (∑ i ∈ Finset.range m, rowCoefficient (finiteSiteResidual r) (i+1) *
    Real.cos (Real.log (((i+1+1 : ℕ) : ℝ)) * t)) +
    rowCoefficient (finiteSiteResidual r) 0 * Real.cos (Real.log ((0+1 : ℕ) : ℝ) * t) - _
  simp [centeredHead, residualMarkCoefficient, logSite, Nat.cast_add, add_assoc]

/-- The Wick normalization uses exactly the existing nonconstant inverse-Gram diagonal. -/
theorem residual_resonance_two (r m : ℕ) :
    resonanceMoment (residualMarkCoefficient r) m 2 0 = finiteGramDiagonal r m := by
  let a := residualMarkCoefficient r
  have hp (i : ℕ) : 0 < logSite i := by
    apply Real.log_pos
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hinj {i j : ℕ} (h : logSite i = logSite j) : i = j := by
    unfold logSite at h
    have h' := Real.log_injOn_pos (show (0 : ℝ) < (i : ℝ)+2 by positivity)
      (show (0 : ℝ) < (j : ℝ)+2 by positivity) h
    exact_mod_cast (add_right_cancel h' : (i : ℝ) = j)
  have htrace (i j : ℕ) : (if logSite i + logSite j = 0 then (1 : ℝ) else 0) +
      (if logSite i - logSite j = 0 then 1 else 0) = if j = i then 1 else 0 := by
    have hn := (add_pos (hp i) (hp j)).ne'
    have he : logSite i - logSite j = 0 ↔ j = i := by
      constructor
      · intro h
        exact (hinj (sub_eq_zero.mp h)).symm
      · rintro rfl
        exact sub_self _
    simp [hn, he]
  have hneg (i j : ℕ) : (if -logSite i + logSite j = 0 then (1 : ℝ) else 0) +
      (if -logSite i - logSite j = 0 then 1 else 0) = if j = i then 1 else 0 := by
    have hn : -logSite i - logSite j ≠ 0 := by linarith [hp i, hp j]
    have he : -logSite i + logSite j = 0 ↔ j = i := by
      constructor
      · intro h
        apply hinj
        linarith
      · rintro rfl
        ring
    simp [hn, he]
  change resonanceMoment a m 2 0 = _
  simp only [resonanceMoment, zero_add, zero_sub, htrace, hneg]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  unfold finiteGramDiagonal
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]
  change a i / 2 * (a i / 2 + a i / 2) = (a i)^2/2
  ring

/-- A pointwise support bound uniform in all legal ranks and physical heads. -/
theorem centeredHead_residual_sq_le (r m : ℕ) (t : ℝ) :
    centeredHead (residualMarkCoefficient r) m t ^ 2 ≤ 1/16 := by
  rw [centeredHead_residual_eq, ← show rowCoefficient (finiteSiteResidual r) 0 =
    ‖finiteSiteResidual r‖^2 from finiteResidual_first_coefficient r]
  have h := siteHead_sub_first_sq (finiteSiteResidual r) m t
  have h0 : rowCoefficient (finiteSiteResidual r) 0 = ‖finiteSiteResidual r‖^2 :=
    finiteResidual_first_coefficient r
  have he : 0 ≤ ‖finiteSiteResidual r‖^2 - 2 * rowCoefficient (finiteSiteResidual r) 0 ^ 2 := by
    have hcs := rowCoefficient_sq (finiteSiteResidual r) 0
    have hp : paretoWeight 0 = 1/2 := by norm_num [paretoWeight]
    rw [hp] at hcs
    have hle := (hilbert_coordinate_square_summable (finiteSiteResidual r)).le_tsum 0
      (fun i _ => sq_nonneg _)
    rw [← hilbert_norm_sq] at hle
    linarith
  have hle := mul_le_mul_of_nonneg_right
    (sub_le_self (1/2 : ℝ) (by positivity : 0 ≤ 1 / ((m : ℝ)+2))) he
  apply h.trans (hle.trans _)
  rw [h0]
  nlinarith only [sq_nonneg (‖finiteSiteResidual r‖^2 - 1/4)]

/-- Every even signed resonance sum obeys the same compact-support envelope. -/
theorem residual_resonance_even_le (r m k : ℕ) :
    resonanceMoment (residualMarkCoefficient r) m (2*k) 0 ≤ (1/16 : ℝ)^k := by
  let a := residualMarkCoefficient r
  have hlim := centeredHead_moment_tendsto a m (2*k) 0
  apply le_of_tendsto hlim
  filter_upwards [eventually_count_pos] with T hN
  simp only [zero_mul, Real.cos_zero, one_mul]
  unfold occurrenceAverage
  apply (div_le_iff₀ (show (0 : ℝ) < Ncount 0 T by exact_mod_cast hN)).mpr
  calc
    _ ≤ ∑ _i : Copies T, (1/16 : ℝ)^k := by
      apply Finset.sum_le_sum
      intro i _
      change centeredHead a m (copyOrdinate T i) ^ (2*k) ≤ (1/16 : ℝ)^k
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (centeredHead_residual_sq_le r m _) k
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, mul_comm]

/-- One amplified even moment at each of arbitrarily high ranks suffices for RH. -/
theorem rh_of_resonance_moment_lower {rank order : ℕ → ℕ} {gain : ℕ → ℝ}
    (hr : Tendsto rank atTop atTop) (hg : Tendsto gain atTop atTop)
    (hk : ∀ j, 0 < order j) (hp : ∀ j, 0 < gain j)
    (hm : ∀ j, (gain j * finiteGramDiagonal (rank j) (rank j)) ^ order j ≤
      resonanceMoment (residualMarkCoefficient (rank j)) (rank j) (2 * order j) 0) :
    RiemannHypothesis := by
  have hD (j : ℕ) : 0 ≤ finiteGramDiagonal (rank j) (rank j) := by
    unfold finiteGramDiagonal
    positivity
  have hbound (j : ℕ) : finiteGramDiagonal (rank j) (rank j) ≤ (1/16 : ℝ) / gain j := by
    apply (le_div_iff₀ (hp j)).mpr
    rw [mul_comm]
    by_contra! h
    exact (not_lt_of_ge ((hm j).trans (residual_resonance_even_le _ _ _)))
      (pow_lt_pow_left₀ h (by norm_num) (Nat.ne_of_gt (hk j)))
  have hzero : Tendsto (fun j => finiteGramDiagonal (rank j) (rank j)) atTop (𝓝 0) :=
    squeeze_zero hD hbound (tendsto_const_nhds.div_atTop hg)
  have hL := tendsto_nhds_unique (finiteGramDiagonal_tendsto hr hr) hzero
  have hc := firstSiteResidual_cubic_le
  rw [hL] at hc
  apply firstSiteResidual_zero_iff.mp
  apply norm_eq_zero.mp
  by_contra hn
  have hpos := lt_of_le_of_ne (norm_nonneg firstSiteResidual) (Ne.symm hn)
  have hcube : 0 < (‖firstSiteResidual‖^2)^3/32 := by positivity
  linarith

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_of_resonance_moment_lower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_resonance_moment_lower

end RiemannResearch.RH.Pareto.OrdinateCosine
