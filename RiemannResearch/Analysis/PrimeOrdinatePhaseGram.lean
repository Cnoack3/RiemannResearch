import RiemannResearch.Analysis.DyadicPrimeSineGap
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector

/-!
# The prime phase columns of actual zeta ordinates

At physical height t the entry in prime row p is exp(i t log p). The finite
weighted inner product of two such columns gives the centered prime-only
kernel after multiplication by exp(-π i g), with g the unfolded displacement.
The weights have finite diagonal mass, which tends to one. The calculation
applies to every real height and hence to the full multiplicity-labelled
dyadic zeta sample. A tie makes the Gram determinant zero while the signed
contour records the distinct occurrence labels.
-/

noncomputable section
open Filter Finset Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeOrdinatePhaseGram
open RiemannResearch.RH MontgomeryPrimeTrace MontgomeryPositiveGap ZeroOrdinate
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- The entry in row p of the column observed at physical height t. -/
def column (p : ℕ) (t : ℝ) : ℂ := phase t (Real.log p)

theorem column_eq_prime_power {p : ℕ} (hp : p.Prime) (t : ℝ) :
    column p t = (p : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.natCast_log]
  unfold column phase
  congr 1
  push_cast
  ring

/-- The second column times the conjugate first column is the phase of the gap. -/
theorem column_pair (p : ℕ) (a b : ℝ) :
    star (column p a) * column p b = column p (b-a) := by
  simpa only [column, mul_comm] using (phase_sub b a (Real.log p)).symm

/-- The raw weighted Gram entry, summed only over prime rows. -/
def gram (T a b : ℝ) : ℂ :=
  ∑ p ∈ (range (⌊T⌋₊ + 1)).filter Nat.Prime,
    ((Real.log p / (p : ℝ) / Real.log T : ℝ) : ℂ) * (star (column p a) * column p b)

def centeredGram (T a b : ℝ) : ℂ :=
  phase (-Real.pi) (unfoldingScale T * (b-a)) * gram T a b

private theorem row_centering {T : ℝ} (hT : 1 < T) (a b : ℝ) (p : ℕ) :
    centeredLogPhase T (unfoldingScale T*(b-a)) p =
      phase (-Real.pi) (unfoldingScale T*(b-a)) * column p (b-a) := by
  have harg : 2*Real.pi*(unfoldingScale T*(b-a))*(Real.log p / Real.log T - 1/2) =
      -Real.pi*(unfoldingScale T*(b-a)) + (b-a)*Real.log p := by
    unfold unfoldingScale
    field_simp [(Real.log_pos hT).ne', Real.pi_ne_zero] <;> ring
  simp only [centeredLogPhase, column, phase]
  rw [← Complex.exp_add, harg, Complex.ofReal_add, add_mul]

/-- Exact centering identity for physical columns at every real pair of heights. -/
theorem centeredGram_eq_primeOnly {T : ℝ} (hT : 1 < T) (a b : ℝ) :
    centeredGram T a b = primeOnlyKernel T (unfoldingScale T*(b-a)) := by
  classical
  unfold centeredGram gram primeOnlyKernel
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · rw [if_pos hp, primeSquareWeight, if_pos hp, column_pair, row_centering hT]
    ring
  · simp [hp, primeSquareWeight]

/-- Mertens's bounded discrepancy gives one CDF bound for every log-frequency
endpoint between zero and one, including both endpoints. -/
theorem prime_frequency_cdf_rate :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ}, 1 < T → ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |(∑ p ∈ (range (⌊T⌋₊ + 1)).filter
        (fun p : ℕ => Real.log p / Real.log T ≤ v), primeSquareWeight p) / Real.log T - v|
        ≤ B / Real.log T := by
  obtain ⟨B, hB, hdisc⟩ := exists_primeSquareDiscrepancy_bound
  refine ⟨B, hB, ?_⟩
  intro T hT v hv
  have h := hdisc (T^v) (Real.one_le_rpow hT.le hv.1)
  rw [primeSquareDiscrepancy, Real.log_rpow (zero_lt_one.trans hT)] at h
  rw [primeOnly_cdf_event hT hv, div_sub' (Real.log_pos hT).ne', abs_div,
    abs_of_pos (Real.log_pos hT)]
  simpa only [mul_comm v (Real.log T)] using
    div_le_div_of_nonneg_right h (Real.log_pos hT).le

/-- All physical pairs obey the same bound, including equal ordinates. -/
theorem centeredGram_sine_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 < T → ∀ a b : ℝ,
      ‖centeredGram T a b - (Real.sinc (Real.pi*(unfoldingScale T*(b-a))) : ℂ)‖ ≤
        C*(1+|unfoldingScale T*(b-a)|)/Real.log T := by
  obtain ⟨C, hC, h⟩ := exists_primeOnlyKernel_sine_bound
  refine ⟨C, hC, ?_⟩
  intro T hT a b
  rw [centeredGram_eq_primeOnly hT]
  exact h T hT _

/-- The empirical mean uses every consecutive pair entirely inside (T,2T],
including repeats, and divides by the number of valid starting labels. -/
theorem consecutive_column_mean_error_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ j ∈ range (DyadicPrimeSineGap.pairCount T),
        ‖centeredGram T (DyadicPrimeSineGap.ordinate T j) (DyadicPrimeSineGap.ordinate T (j+1)) -
          (Real.sinc (Real.pi*DyadicPrimeSineGap.gap T j) : ℂ)‖) /
        (DyadicPrimeSineGap.pairCount T : ℝ) ≤ C / Real.log T := by
  obtain ⟨C, hC, hs⟩ := DyadicPrimeSineGap.dyadic_primeOnly_mean_error_rate
  refine ⟨C, hC, ?_⟩
  filter_upwards [hs, eventually_gt_atTop (1 : ℝ)] with T hT hgt
  simpa only [centeredGram_eq_primeOnly hgt, DyadicPrimeSineGap.meanKernelError,
    DyadicPrimeSineGap.gapMean, DyadicPrimeSineGap.gap] using hT

private theorem gram_reverse (T a b : ℝ) : gram T b a = star (gram T a b) := by
  unfold gram
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [star_mul, star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Determinant of the raw two-column matrix in physical coordinates. -/
def pairDet (T a b : ℝ) : ℂ :=
  (Matrix.of (fun i j : Fin 2 => gram T (![a,b] i) (![a,b] j))).det

/-- The exact finite diagonal is the total prime weight K_T(0). The phase
used for centering has modulus one, so either Gram entry gives the same determinant. -/
theorem pairDet_eq_mass_sq_sub_norm {T : ℝ} (hT : 1 < T) (a b : ℝ) :
    pairDet T a b = (primeOnlyKernel T 0)^2 -
      ((‖primeOnlyKernel T (unfoldingScale T*(b-a))‖^2 : ℝ) : ℂ) := by
  have diag (x : ℝ) : gram T x x = primeOnlyKernel T 0 := by
    simpa [centeredGram, phase] using centeredGram_eq_primeOnly hT x x
  have hn : ‖primeOnlyKernel T (unfoldingScale T*(b-a))‖ = ‖gram T a b‖ := by
    rw [← centeredGram_eq_primeOnly hT, centeredGram, norm_mul, phase_norm, one_mul]
  rw [pairDet, Matrix.det_fin_two]
  change gram T a a * gram T b b - gram T a b * gram T b a = _
  rw [diag, diag, gram_reverse T a b, Complex.star_def, Complex.mul_conj, hn,
    Complex.sq_norm, pow_two]

/-- At an exact tie the determinant vanishes at every cutoff. -/
theorem pairDet_tie (T a : ℝ) : pairDet T a a = 0 := by
  rw [pairDet, Matrix.det_fin_two]
  change gram T a a * gram T a a - gram T a a * gram T a a = 0
  exact sub_self _

/-- A fixed unfolded displacement may be tested over any moving physical anchor. -/
theorem fixed_gap_pairDet_tendsto (a : ℝ → ℝ) (g : ℝ) :
    Tendsto (fun T : ℝ => pairDet T (a T) (a T + g / unfoldingScale T)) atTop
      (𝓝 (1 - (Real.sinc (Real.pi*g) : ℂ)^2)) := by
  have hm : Tendsto (fun T : ℝ => primeOnlyKernel T 0) atTop (𝓝 (1 : ℂ)) := by
    simpa using primeOnlyKernel_tendsto 0
  have hs := (Complex.continuous_ofReal.tendsto _).comp
    ((primeOnlyKernel_tendsto g).norm.pow 2)
  have hlim : Tendsto (fun T : ℝ => (primeOnlyKernel T 0)^2 -
      ((‖primeOnlyKernel T g‖^2 : ℝ) : ℂ)) atTop
      (𝓝 (1 - (Real.sinc (Real.pi*g) : ℂ)^2)) := by
    simpa [Function.comp_def, Complex.norm_real, Real.norm_eq_abs, sq_abs] using (hm.pow 2).sub hs
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hL : unfoldingScale T ≠ 0 :=
    (div_pos (Real.log_pos hT) (by positivity : 0 < 2*Real.pi)).ne'
  rw [pairDet_eq_mass_sq_sub_norm hT,
    show unfoldingScale T * (a T + g/unfoldingScale T - a T) = g by
      field_simp [hL]
      ring]

/-- Two unequal actual occurrence labels at the same height give a zero Gram
determinant and a signed contour jump of at least two at that very height. -/
theorem tied_labels_det_zero_and_jump {A U : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (T : ℝ) {i j : Copies U} (hne : i ≠ j) (ht : copyOrdinate U i = copyOrdinate U j) :
    pairDet T (copyOrdinate U i) (copyOrdinate U j) = 0 ∧
      2 ≤ PrimeMellinJumps.jumpMoment A (copyOrdinate U i) 0 0 := by
  classical
  constructor
  · rw [← ht]
    exact pairDet_tie _ _
  · rw [SignedOccurrenceSlidingDetector.zeroModeJump_eq_heightOrder hA hb
      (show copyOrdinate U i ≤ U from (mem_cutoff.mp i.1.2).2.2)]
    let fibre := (univ : Finset (Copies U)).filter (fun k => copyOrdinate U k = copyOrdinate U i)
    have hsub : ({i,j} : Finset (Copies U)) ⊆ fibre := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, ht.symm⟩
    have hcard : 2 ≤ fibre.card := by simpa [hne] using Finset.card_le_card hsub
    change (2 : ℝ) ≤ (fibre.card : ℝ)
    exact_mod_cast hcard

/-- info: 'RiemannResearch.Analysis.PrimeOrdinatePhaseGram.centeredGram_eq_primeOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centeredGram_eq_primeOnly
/-- info: 'RiemannResearch.Analysis.PrimeOrdinatePhaseGram.consecutive_column_mean_error_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_column_mean_error_rate
/-- info: 'RiemannResearch.Analysis.PrimeOrdinatePhaseGram.pairDet_eq_mass_sq_sub_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairDet_eq_mass_sq_sub_norm
/-- info: 'RiemannResearch.Analysis.PrimeOrdinatePhaseGram.fixed_gap_pairDet_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_gap_pairDet_tendsto
/-- info: 'RiemannResearch.Analysis.PrimeOrdinatePhaseGram.tied_labels_det_zero_and_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tied_labels_det_zero_and_jump
end RiemannResearch.Analysis.PrimeOrdinatePhaseGram
