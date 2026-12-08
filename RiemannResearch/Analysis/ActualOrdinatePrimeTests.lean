import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.OrdinateLagEquidistribution
import RiemannResearch.Analysis.PrimeOrbitPairLawDistinction
import RiemannResearch.Analysis.SparsePrimeCellSelection
import Mathlib.Analysis.Complex.Exponential

/-!
# Prime Fourier measurements of the absolute ordinate path

At each selected offset, a height-scale prime supplies a coarse frequency.
A separate pair of consecutive primes refines it by integer multiples of
their log ratio. A single pair works for every target vector in the chosen
finite projection. The error estimate uses the absolute ordinates, including
observations outside the sampling window. Anchoring is a subsequent map of
the joint law. The auxiliary primes and integer powers may grow with the required precision.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactCharacter CompactGaugeOrbitLaw
open PrimeOrbitPairLawDistinction
open PrimePhasePassage.SharedArray.SparseCells

/-- A Fourier test on absolute heights with arbitrary signed offsets and repetitions. -/
def cylinder {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) (x : Path) : ℂ :=
  OrdinateLagPhase.phase 1 (∑ i, ξ i * x (r i))

theorem continuous_cylinder {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    Continuous (cylinder r ξ) := by
  unfold cylinder OrdinateLagPhase.phase
  fun_prop

def fourier (μ : Measure Path) {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ x, cylinder r ξ x ∂μ

theorem fourier_law_eq_sum {b M : ℕ} (hM : 0 < M) {d : ℕ}
    (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    fourier (law b M : Measure Path) r ξ =
      (∑ j ∈ Finset.range M, cylinder r ξ (ordinates (b + j))) / (M : ℂ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  let g := fun j : Fin (n + 1) => ordinates (b + j.val)
  have hg : Measurable g := Measurable.of_discrete
  have he : (law b (n + 1) : Measure Path) =
      Measure.map g (PMF.uniformOfFintype (Fin (n + 1))).toMeasure := by
    change ((PMF.uniformOfFintype (Fin (n + 1))).map g).toMeasure = _
    exact (PMF.toMeasure_map g _ hg).symm
  rw [fourier, he, integral_map hg.aemeasurable (continuous_cylinder r ξ).aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.mul_sum, div_eq_inv_mul, g]
  rw [← Fin.sum_univ_eq_sum_range]

/-- Prime characters are evaluated separately on the absolute ordinate in each slot. -/
def primeFourier (μ : Measure Path) {d : ℕ} (r : Fin d → ℤ) (w : Fin d → PrimeWord) : ℂ :=
  ∫ x, ∏ i, character (w i) (phasePoint (x (r i))) ∂μ

theorem primeFourier_eq (μ : Measure Path) {d : ℕ} (r : Fin d → ℤ) (w : Fin d → PrimeWord) :
    primeFourier μ r w = fourier μ r (fun i => wordFrequency (w i)) := by
  unfold primeFourier fourier
  congr 1
  funext x
  simp_rw [character_phasePoint, ← OrdinateLagEquidistribution.lagPhase_eq_zeroOrdinatePhase]
  simp only [cylinder, OrdinateLagPhase.phase, one_mul, Complex.ofReal_sum, Finset.mul_sum,
    Complex.exp_sum]

/-- The anchoring map pulls a position test back to a balanced test on absolute ordinates. -/
theorem fourier_anchor (μ : Measure Path) (c : ℝ) {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) :
    fourier (μ.map (anchor c)) r ξ = fourier μ (Fin.cons 0 r)
      (Fin.cons (-(c * ∑ i, ξ i)) (fun i => c * ξ i)) := by
  rw [fourier, integral_map (continuous_anchor c).aemeasurable
      (continuous_cylinder r ξ).aestronglyMeasurable, fourier]
  congr 1
  funext x
  unfold cylinder anchor
  apply congrArg (OrdinateLagPhase.phase 1)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  calc
    _ = ∑ i, ((c * ξ i) * x (r i) - (c * ξ i) * x 0) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring

/-- Take the least prime at least exp(log T). Its logarithm tracks log T even additively. -/
def heightPrime (T : ℝ) : Nat.Primes :=
  ⟨nextPrimeAt (Real.log T), nextPrimeAt_prime _⟩

theorem heightPrime_log_error :
    Tendsto (fun T : ℝ => Real.log (heightPrime T : ℕ) - Real.log T) atTop (𝓝 0) :=
  nextPrimeAt_log_error.comp Real.tendsto_log_atTop

private theorem adjacent_logStep_tendsto :
    Tendsto (fun n => logPrimeStep (orderedPrime n) (orderedPrime (n + 1))) atTop (𝓝 0) := by
  have h : Tendsto primeLogStep atTop (𝓝 0) :=
    (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).comp consecutivePrimeLogSteps_tendsto
  apply h.congr
  intro n
  change Real.log ((orderedPrime (n + 1) : ℝ) / (orderedPrime n : ℝ)) =
    Real.log (orderedPrime (n + 1) : ℝ) - Real.log (orderedPrime n : ℝ)
  exact Real.log_div (by exact_mod_cast (orderedPrime (n + 1)).property.ne_zero)
    (by exact_mod_cast (orderedPrime n).property.ne_zero)

/-- A consecutive pair beyond any specified prime has arbitrarily small positive log step. -/
theorem exists_small_primeStep (P : Nat.Primes) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, (P : ℕ) < (orderedPrime n : ℕ) ∧
      logPrimeStep (orderedPrime n) (orderedPrime (n + 1)) < η := by
  have hsmall := adjacent_logStep_tendsto.eventually (gt_mem_nhds hη)
  obtain ⟨n, hn, hnP⟩ := (hsmall.and (eventually_ge_atTop ((P : ℕ) + 1))).exists
  exact ⟨n, lt_of_lt_of_le (by omega : (P : ℕ) < n) (orderedPrime_strictMono.id_le n), hn⟩

/-- Nearest carrier power, followed by the nearest correction on the prime-ratio mesh. -/
def calibratedWord (P p q : Nat.Primes) (u : ℝ) : PrimeWord :=
  let a := roundedOrder (Real.log (P : ℕ)) u
  [(P,a)] ++ ratioWord p q
    (roundedOrder (logPrimeStep p q) (u - (a : ℝ) * Real.log (P : ℕ)))

theorem calibratedWord_error (P p q : Nat.Primes) (hpq : (p : ℕ) < q) (u : ℝ) :
    |wordFrequency (calibratedWord P p q u) - u| ≤ logPrimeStep p q / 2 := by
  let a := roundedOrder (Real.log (P : ℕ)) u
  let v := u - (a : ℝ) * Real.log (P : ℕ)
  have h := roundedOrder_error (logPrimeStep_pos hpq) v
  change |wordFrequency ([(P,a)] ++ ratioWord p q (roundedOrder (logPrimeStep p q) v)) - u| ≤ _
  rw [wordFrequency_append, ratioWord_frequency]
  simp only [wordFrequency, add_zero]
  convert h using 2
  dsimp [v]
  ring

/-- The mean sum of absolute heights in the selected slots under the common rank sampler. -/
def heightMass (b M : ℕ) {d : ℕ} (r : Fin d → ℤ) : ℝ :=
  (∑ j ∈ Finset.range M, ∑ i, |ordinates (b + j) (r i)|) / (M : ℝ)

theorem calibratedFourier_error {b M : ℕ} (hM : 0 < M) {d : ℕ}
    (r : Fin d → ℤ) (ξ : Fin d → ℝ) (P p q : Nat.Primes) (hpq : (p : ℕ) < q) :
    ‖primeFourier (law b M : Measure Path) r (fun i => calibratedWord P p q (ξ i)) -
      fourier (law b M : Measure Path) r ξ‖ ≤ logPrimeStep p q / 2 * heightMass b M r := by
  let u (i : Fin d) := wordFrequency (calibratedWord P p q (ξ i))
  have hrow (x : Path) : ‖cylinder r u x - cylinder r ξ x‖ ≤
      (logPrimeStep p q / 2) * ∑ i, |x (r i)| := by
    calc
      _ ≤ |(∑ i, u i * x (r i)) - ∑ i, ξ i * x (r i)| := by
        simpa only [cylinder, abs_one, one_mul] using
          OrdinateLagPhase.phase_norm_sub_le 1 (∑ i, u i * x (r i)) (∑ i, ξ i * x (r i))
      _ = |∑ i, (u i - ξ i) * x (r i)| := by simp only [sub_mul, Finset.sum_sub_distrib]
      _ ≤ ∑ i, |(u i - ξ i) * x (r i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (calibratedWord_error P p q hpq (ξ i)) (abs_nonneg _)
  rw [primeFourier_eq, fourier_law_eq_sum hM, fourier_law_eq_sum hM, ← sub_div,
    ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  unfold heightMass
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hrow (ordinates (b + j)))

/-- One adjacent pair, above the carrier, works simultaneously for every frequency vector. -/
theorem exists_calibrated_ordinate_tests {b M : ℕ} (hM : 0 < M) {d : ℕ}
    (r : Fin d → ℤ) (P : Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (P : ℕ) < (orderedPrime n : ℕ) ∧ ∀ ξ : Fin d → ℝ,
      ‖primeFourier (law b M : Measure Path) r
          (fun i => calibratedWord P (orderedPrime n) (orderedPrime (n + 1)) (ξ i)) -
        fourier (law b M : Measure Path) r ξ‖ < ε := by
  let H := heightMass b M r
  have hH : 0 ≤ H := by dsimp [H, heightMass]; positivity
  have hpos : 0 < H + 1 := by linarith
  obtain ⟨n, hnP, hn⟩ := exists_small_primeStep P (div_pos hε hpos)
  refine ⟨n, hnP, ?_⟩
  intro ξ
  have hs := logPrimeStep_pos (orderedPrime_next n).1
  have hlt := (lt_div_iff₀ hpos).mp hn
  apply (calibratedFourier_error hM r ξ P _ _ (orderedPrime_next n).1).trans_lt
  change logPrimeStep (orderedPrime n) (orderedPrime (n + 1)) / 2 * H < ε
  nlinarith [mul_nonneg hs.le hH]

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.heightPrime_log_error'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heightPrime_log_error

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.calibratedFourier_error'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calibratedFourier_error

end RiemannResearch.Analysis.ActualOrdinatePath
