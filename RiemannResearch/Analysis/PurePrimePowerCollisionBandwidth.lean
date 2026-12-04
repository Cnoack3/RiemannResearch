import RiemannResearch.Analysis.PurePrimePowerCollision
import RiemannResearch.Analysis.ConsecutivePrimeKernelBandwidth
import RiemannResearch.Analysis.GroupedPrimePowerFMZ
import RiemannResearch.Analysis.ActualZeroCountAsymptotics

/-!
# Bandwidth and the grouped FMZ comparison for pure-prime collision scores

Ford and Zaharescu, *On the distribution of imaginary parts of zeros of the
Riemann zeta function*, J. reine angew. Math. 579 (2005), 145–158,
doi:10.1515/crll.2005.2005.579.145, and Ford, Meng and Zaharescu,
*Simultaneous distribution of fractional parts of Riemann zeta zeros*,
Bull. London Math. Soc. 49 (2017), 1–9, doi:10.1112/blms.12001, study
characters evaluated on individual ordinates. The repository's grouped FMZ
comparison restricts a two-slot polynomial to the diagonal before applying
such estimates. For the adjacent Fejér polynomial this restriction is exactly
one. The lag-one term retains the chronological information.

The first-lobe lower bound below averages the physical bandwidth over the primes
and is uniform in their number. The asymptotic deduction uses the leading
Riemann–von Mangoldt count. It requires no spacing or zero-density premise.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate

namespace RiemannResearch.Analysis.PurePrimePowerCollision

open ActualZeroOrdinate ConsecutiveTwoPrimeCollision PrimeOrbitCosine
open TwoPrimeCompactCollision PrimePhaseTorus ConsecutivePrimePowerParseval ActualInfinitePrimeTorus

/-- Arithmetic mean of the first `P` prime logarithms. -/
def meanPrimeLog (P : ℕ) : ℝ := (∑ p ∈ firstPrimes P, Real.log (p : ℝ)) / P

theorem averageScore_eq_prime_sum (T : ℝ) (P M : ℕ) :
    averageScore T P M =
      (∑ p ∈ firstPrimes P, ∑ j ∈ edges T, primeKernel p M (cutoffGap T j)) / P := by
  rw [averageScore, pairs, Finset.sum_product, Finset.sum_comm]

private theorem interior_span_le {T : ℝ} (hT : 0 ≤ T) :
    ∑ j ∈ edges T, cutoffGap T j ≤ T := by
  have h0 : 0 ≤ cutoffOrdinate T 0 := by
    by_cases hN : 0 < Ncount 0 T
    · exact (cutoffOrdinate_bounds hN).1.le
    · rw [cutoffOrdinate_of_count_le (le_of_not_gt hN)]
      exact hT
  calc
    _ ≤ ∑ j ∈ Finset.range (Ncount 0 T), cutoffGap T j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        (fun j _ _ => cutoffGap_nonneg T j)
    _ ≤ T := by rw [sum_cutoffGap]; linarith

/-- Each prime pays its own first-lobe cost. Averaging gives the mean prime logarithm. -/
theorem first_lobe_average_bound {D : ℝ} (hD : 0 < D) (hπ : D < 2 * Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 ≤ T → ∀ P M : ℕ, 0 < P → 0 < M →
      ((Ncount 0 T - 1 : ℕ) : ℝ) ≤
        averageScore T P M / δ + (M : ℝ) * meanPrimeLog P / D * T := by
  obtain ⟨δ,hδ,hfloor⟩ := primeKernel_first_lobe_floor hD hπ
  refine ⟨δ,hδ,?_⟩
  intro T hT P M hP hM
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  have single (p : ℕ) (hp : p ∈ firstPrimes P) :
      ((Ncount 0 T - 1 : ℕ) : ℝ) ≤
        (∑ j ∈ edges T, primeKernel p M (cutoffGap T j)) / δ +
          ((M : ℝ) * Real.log p / D) * T := by
    have hl : 0 ≤ Real.log p :=
      Real.log_nonneg (by exact_mod_cast ((firstPrimes_spec P).2 p hp).1.one_le)
    let v := (M : ℝ) * Real.log p / D
    have hv : 0 ≤ v := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hl) hD.le
    have hedge (d : ℝ) (hd : 0 ≤ d) : 1 ≤ primeKernel p M d / δ + v * d := by
      by_cases hsmall : (M : ℝ) * (Real.log p * d) ≤ D
      · have hK := hfloor p M hM d (mul_nonneg hl hd) hsmall
        have hq : 1 ≤ primeKernel p M d / δ := (le_div_iff₀ hδ).mpr (by simpa using hK)
        linarith [mul_nonneg hv hd]
      · have hlarge : 1 ≤ v * d := by
          dsimp [v]
          rw [div_mul_eq_mul_div, le_div_iff₀ hD]
          linarith [show D < (M : ℝ) * Real.log p * d by
            simpa [mul_assoc] using lt_of_not_ge hsmall]
        exact hlarge.trans (le_add_of_nonneg_left (div_nonneg (Complex.normSq_nonneg _) hδ.le))
    have hs := Finset.sum_le_sum (s := edges T) fun j _ =>
      hedge (cutoffGap T j) (cutoffGap_nonneg T j)
    simp only [Finset.sum_const, edges, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hs
    exact hs.trans (add_le_add_right (mul_le_mul_of_nonneg_left (interior_span_le hT) hv) _)
  have hs := Finset.sum_le_sum single
  simp only [Finset.sum_const, (firstPrimes_spec P).1, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  let S := ∑ p ∈ firstPrimes P, ∑ j ∈ edges T, primeKernel p M (cutoffGap T j)
  let L := ∑ p ∈ firstPrimes P, Real.log (p : ℝ)
  have hnum : (P : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ) ≤ S / δ + (M : ℝ) * L / D * T := hs
  calc
    ((Ncount 0 T - 1 : ℕ) : ℝ) = ((P : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ)) / P := by
      field_simp
    _ ≤ (S / δ + (M : ℝ) * L / D * T) / P := div_le_div_of_nonneg_right hnum hPr.le
    _ = _ := by
      rw [averageScore_eq_prime_sum, meanPrimeLog]
      dsimp [S,L]
      ring

/-- Every fixed fraction below the first zero fails uniformly, including for moving
prime sets. The lower bound has the order of the entire zero count. -/
theorem eventually_subcritical_average {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T : ℝ in atTop, ∀ P M : ℕ, 0 < P → 0 < M →
      (M : ℝ) * meanPrimeLog P ≤ θ * Real.log T → κ * T * Real.log T ≤ averageScore T P M := by
  obtain ⟨D, hDθ, hDπ⟩ := exists_between
    (mul_lt_of_lt_one_right (show 0 < 2 * Real.pi by positivity) hθ1)
  have hD : 0 < D := (mul_pos (by positivity) hθ).trans hDθ
  have hcoef : θ / D < 1 / (2 * Real.pi) := by
    apply (div_lt_div_iff₀ hD (by positivity)).mpr
    linarith
  obtain ⟨a, ha, ha'⟩ := exists_between hcoef
  obtain ⟨δ, hδ, hb⟩ := first_lobe_average_bound hD hDπ
  let e := (a - θ / D) / 2
  have he : 0 < e := by dsimp [e]; linarith
  refine ⟨δ * e, mul_pos hδ he, ?_⟩
  filter_upwards [eventually_count_ge_log_of_lt ha', eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (1 / e), Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hN hT ht hl
  intro P M hP hM hband
  have hlarge : 1 ≤ e * T * Real.log T :=
    ((show 1 ≤ e * T by simpa only [mul_comm] using (div_le_iff₀ he).mp ht)).trans
      (le_mul_of_one_le_right (mul_nonneg he.le hT) hl)
  have htr : (Ncount 0 T : ℝ) ≤ ((Ncount 0 T - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show Ncount 0 T ≤ (Ncount 0 T - 1) + 1 by omega)
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hband hD.le) hT
  rw [show θ * Real.log T / D * T = θ / D * T * Real.log T by ring] at hu
  rw [show a * T * Real.log T = 2 * (e * T * Real.log T) + θ / D * T * Real.log T by
    dsimp [e]; ring] at hN
  have hs := hb T hT P M hP hM
  have hx : e * T * Real.log T ≤ averageScore T P M / δ := by linarith only [hs,hN,htr,hlarge,hu]
  linarith [(le_div_iff₀ hδ).mp hx]

/-- Along any certifying family, every fixed fraction below one is eventually
exceeded by the ratio of mean bandwidth to logarithmic height. -/
theorem certifying_mean_width {ι : Type*} {l : Filter ι} {T : ι → ℝ} {P M : ι → ℕ}
    (hT : Tendsto T l atTop)
    (hcert : ∀ᶠ j in l, 0 < P j ∧ 0 < M j ∧ averageScore (T j) (P j) (M j) < 1)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ j in l, θ < (M j : ℝ) * meanPrimeLog (P j) / Real.log (T j) := by
  obtain ⟨κ, hκ, hg⟩ := eventually_subcritical_average hθ hθ1
  filter_upwards [hT.eventually hg,hcert,hT.eventually_gt_atTop 1,
    hT.eventually_ge_atTop (1/κ),(Real.tendsto_log_atTop.comp hT).eventually_ge_atTop 1]
    with j hj hc ht hk hl
  apply (lt_div_iff₀ (Real.log_pos ht)).mpr
  by_contra! h
  have hbig : 1 ≤ κ * T j * Real.log (T j) :=
    ((show 1 ≤ κ * T j by simpa only [mul_comm] using (div_le_iff₀ hκ).mp hk)).trans
      (le_mul_of_one_le_right (mul_nonneg hκ.le (by linarith)) hl)
  exact (not_lt_of_ge (hbig.trans (hj _ _ hc.1 hc.2.1 h))) hc.2.2

/-- The two slots carry equal nonnegative exponents. -/
def diagonalModes (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M).image (fun a => (a,a))

private theorem diagonalModes_image {M : ℕ} (hM : 0 < M) :
    (diagonalModes M).image exponentDifference = {0} := by
  ext k
  simp only [diagonalModes, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨ab,⟨a,ha,rfl⟩,rfl⟩
    simp [exponentDifference]
  · rintro rfl
    exact ⟨(0,0),⟨0,hM,rfl⟩,by simp [exponentDifference]⟩

/-- Restricting to equal ordinates removes all grouped off-diagonal frequencies.
Even a zero remainder for every FMZ coefficient leaves the lag comparison. -/
theorem diagonalModes_fmz (p : Nat.Primes) (T : ℝ) {M : ℕ} (hM : 0 < M)
    (c : ℕ × ℕ → ℂ) :
    groupedOffDiagonal p (diagonalModes M) c T = 0 ∧
      groupedBias p (diagonalModes M) c = 0 ∧ groupedWeight p (diagonalModes M) c = 0 := by
  simp [groupedOffDiagonal, groupedBias, groupedWeight, diagonalModes_image hM]

private theorem phase_value (p : Nat.Primes) (t : ℝ) :
    ((phasePoint t p : Circle) : ℂ) = unitPhase (p : ℕ) t := by
  have h := coordinatePower_phasePoint p 1 t
  change (((phasePoint t p) ^ (1 : ℤ) : Circle) : ℂ) = fourier 1 (primePhase (p : ℕ) t) at h
  simpa only [zpow_one, unitPhase] using h

private theorem diagonalPolynomial (p : Nat.Primes) (s t : ℝ) (M : ℕ) :
    pairPolynomial p (diagonalModes M) (fun _ => (M : ℂ)⁻¹) (phasePoint s, phasePoint t) =
      (∑ a ∈ Finset.range M, unitPhase (p : ℕ) (s-t) ^ a) / M := by
  change (∑ ab ∈ diagonalModes M, (M : ℂ)⁻¹ *
      ((((phasePoint s p) ^ ab.1 : Circle) : ℂ) * conj (((phasePoint t p)^ab.2 : Circle) : ℂ))) = _
  rw [diagonalModes, Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
  rw [div_eq_mul_inv, mul_comm _ ((M : ℂ)⁻¹), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Circle.coe_pow, phase_value, unitPhase_sub, mul_pow, map_pow, Complex.star_def]

/-- Exact lag-one specialization of the grouped FMZ framework to the kernel of this
certificate, with the original number of valid starts in the denominator. -/
theorem lagEnergy_eq_prime_score (p : Nat.Primes) (T : ℝ) (M : ℕ) :
    lagEnergy p (diagonalModes M) (fun _ => (M : ℂ)⁻¹) T 1 =
      (∑ j ∈ edges T, primeKernel (p : ℕ) M (cutoffGap T j)) / ((Ncount 0 T - 1 : ℕ) : ℝ) := by
  unfold lagEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [diagonalPolynomial, ← Complex.normSq_eq_norm_sq]
  change primeKernel (p : ℕ) M (cutoffOrdinate T j - cutoffOrdinate T (j + 1)) = _
  rw [show cutoffOrdinate T j - cutoffOrdinate T (j+1) = -cutoffGap T j by unfold cutoffGap; ring]
  simp only [primeKernel_cosine, mul_neg, Real.cos_neg]

/-- The diagonal FMZ comparison of this same polynomial is exactly one at positive width. -/
theorem diagonal_kernel_value (p : Nat.Primes) (t : ℝ) {M : ℕ} (hM : 0 < M) :
    pairPolynomial p (diagonalModes M) (fun _ => (M : ℂ)⁻¹) (phasePoint t,phasePoint t) = 1 := by
  have h : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [diagonalPolynomial, sub_self, unitPhase, fourier_primePhase]
  simp [h]

end RiemannResearch.Analysis.PurePrimePowerCollision
