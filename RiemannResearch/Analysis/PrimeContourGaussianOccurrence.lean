import RiemannResearch.Analysis.GaussianLandauGram
import RiemannResearch.Analysis.GaussianOccurrencePrecision
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.HurwitzEulerMaclaurin

/-!
# A prime-contour energy criterion for the absolute occurrence threshold

The right vertical side is the exact von Mangoldt series with its finite
phase kernel. The left side and both horizontal sides remain inside the
squared modulus. The raw contour does not use per-root horizontal moments.
At a regular upper endpoint the zero-frequency value gives the count, and
taking arbitrarily large Gaussian precisions also removes the unknown least
gap from the arithmetic statement. The cofinal upper estimate itself is open.

The Landau contour method follows Ford and Zaharescu, Lemma 1,
https://arxiv.org/abs/math/0405459. The signed rectangle and its absolutely
convergent right-side series are proved in the imported project modules.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open GaussianLandauGram ActualZeroCollisionCertificate OrdinateCollisionCertificate ZeroOrdinate

/-- Physical frequency is scale times a centered Gaussian of variance two. -/
def landauGaussianScale (a T : ℝ) : ℝ := Real.sqrt a * (Real.log T / (2*Real.pi))

private def scaledZero (a T : ℝ) (i : Copies T) : ℂ :=
  (landauGaussianScale a T : ℂ) * (i.1.1 - 1/2)

@[simp] private theorem scaledZero_re (a T : ℝ) (i : Copies T) :
    (scaledZero a T i).re = landauGaussianScale a T * (i.1.1.re-1/2) := by
  simp [scaledZero, Complex.mul_re, Complex.sub_re]

@[simp] private theorem scaledZero_im (a T : ℝ) (i : Copies T) :
    (scaledZero a T i).im = landauGaussianScale a T * copyOrdinate T i := by
  simp [scaledZero, copyOrdinate, Complex.mul_im, Complex.sub_im]

/-- Full raw Landau energy, in absolute ordered-pair units. -/
def rawLandauGaussianPower (a T : ℝ) : ℝ :=
  ∫ t : ℝ, ‖landauSum T (landauGaussianScale a T * t)‖^2 ∂gaussianReal 0 2

private theorem rawPower_as_copy_integral (a T : ℝ) :
    rawLandauGaussianPower a T =
      ∫ t : ℝ, ‖∑ i : Copies T, Complex.exp (scaledZero a T i * (t : ℂ))‖^2
        ∂gaussianReal 0 2 := by
  have h (t : ℝ) : landauSum T (landauGaussianScale a T*t) =
      ∑ i : Copies T, Complex.exp (scaledZero a T i * (t : ℂ)) := by
    rw [landauSum, sum_eq_copies]
    apply Finset.sum_congr rfl
    intro i _
    unfold scaledZero
    push_cast
    congr 1
    ring
  simp only [rawLandauGaussianPower, h]

private theorem scaled_gap_sq {a : ℝ} (ha : 0 ≤ a) (T : ℝ) (i j : Copies T) :
    ((scaledZero a T i).im - (scaledZero a T j).im)^2 = a * (gaussianSeparation T i j)^2 := by
  rw [scaledZero_im, scaledZero_im, ← mul_sub]
  unfold landauGaussianScale gaussianSeparation
  simp only [mul_pow, Real.sq_sqrt ha]
  ring

private theorem projectedGram_split {a T : ℝ} (ha : 0 ≤ a) (hN : 0 < Ncount 0 T) :
    (∑ i : Copies T, ∑ j : Copies T, Real.exp (-((scaledZero a T i).im-(scaledZero a T j).im)^2)) =
      (actualCollision T : ℝ) + unequalGaussianTotal a T := by
  classical
  rw [unequalGaussianTotal_eq_sum a T hN]
  unfold actualCollision occurrenceCollision
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [scaled_gap_sq ha]
  by_cases h : copyOrdinate T i = copyOrdinate T j
  · simp [unequalGaussianTerm, gaussianSeparation, h]
  · simp [unequalGaussianTerm, h, neg_mul]

private theorem precision_separates {a T : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (ha : distinctRootGaussianPrecision T ≤ a) (i j : Copies T)
    (h : (scaledZero a T i).im ≠ (scaledZero a T j).im) :
    Real.exp (-((scaledZero a T i).im - (scaledZero a T j).im)^2) ≤
        (8*(Fintype.card (Copies T) : ℝ)^2)⁻¹ := by
  have ha0 : 0 ≤ a := (zero_le_one.trans (le_max_left _ _)).trans ha
  have hc : copyOrdinate T i ≠ copyOrdinate T j := fun he => h (by simp [he])
  have hd := gaussianGapFloor_le_separation hT i j hc
  have hprec : Real.log (8*(Ncount 0 T : ℝ)^2) / (gaussianGapFloor T)^2 ≤ a :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have hlog := (div_le_iff₀ (sq_pos_of_pos (gaussianGapFloor_pos T))).mp hprec
  have hs : (gaussianGapFloor T)^2 ≤ (gaussianSeparation T i j)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (gaussianGapFloor_pos T).le hd 2
  rw [scaled_gap_sq ha0, card_copies]
  calc
    _ ≤ Real.exp (-Real.log (8*(Ncount 0 T : ℝ)^2)) := Real.exp_le_exp.mpr
      (neg_le_neg (hlog.trans (mul_le_mul_of_nonneg_left hs ha0)))
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]

/-- The raw prime-contour energy dominates the projected power at every
precision above calibration, with a positive horizontal surplus. -/
theorem actualCollision_add_unequal_add_gain_le_raw {a T : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (ha : distinctRootGaussianPrecision T ≤ a) :
    (actualCollision T : ℝ) + unequalGaussianTotal a T +
      (∑ i : Copies T, diagonalGain (landauGaussianScale a T * (i.1.1.re - 1/2)))/4 ≤
        rawLandauGaussianPower a T := by
  have ha0 : 0 ≤ a := (zero_le_one.trans (le_max_left _ _)).trans ha
  have h := projected_energy_add_gain_le_raw (scaledZero a T)
    (by simpa only [card_copies] using hN) (precision_separates hT hN ha)
  rw [projectedGram_split ha0 hN, ← rawPower_as_copy_integral] at h
  simpa only [scaledZero_re] using h

private theorem rawPower_eq_of_critical {a T : ℝ} (ha : 0 ≤ a) (hN : 0 < Ncount 0 T)
    (hc : ∀ ρ ∈ cutoff T, ρ.re = 1/2) :
    rawLandauGaussianPower a T = (actualCollision T : ℝ) + unequalGaussianTotal a T := by
  rw [rawPower_as_copy_integral, integral_landau_gram, ← projectedGram_split ha hN]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [entry, scaledZero_re, hc i.1.1 i.1.2, hc j.1.1 j.1.2]

/-- For a critical prefix the raw power recovers precisely the collision
count as precision grows, with exponential error in the least-gap squared. -/
theorem rawPower_critical_error_le {a T : ℝ} (ha : 0 ≤ a) (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hc : ∀ ρ ∈ cutoff T, ρ.re = 1/2) :
    0 ≤ rawLandauGaussianPower a T - (actualCollision T : ℝ) ∧
      rawLandauGaussianPower a T - (actualCollision T : ℝ) ≤
        (Ncount 0 T : ℝ)^2 * Real.exp (-a * (gaussianGapFloor T)^2) := by
  rw [rawPower_eq_of_critical ha hN hc, add_sub_cancel_left]
  exact ⟨unequalGaussianTotal_nonneg a T,
    unequalGaussianTotal_le_of_separation hN ha (gaussianGapFloor_pos T).le
      (gaussianGapFloor_le_separation hT)⟩

private theorem unequal_total_anti {a b T : ℝ} (hab : a ≤ b) (hN : 0 < Ncount 0 T) :
    unequalGaussianTotal b T ≤ unequalGaussianTotal a T := by
  rw [unequalGaussianTotal_eq_sum _ _ hN, unequalGaussianTotal_eq_sum _ _ hN]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  unfold unequalGaussianTerm
  split
  · exact le_rfl
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg _))

/-- No externally supplied model law, zero-density hypothesis or independent
bound on horizontal Taylor moments is needed for this equivalence. -/
theorem rawPower_lt_count_add_two_iff_calibrated {a T : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (ha : distinctRootGaussianPrecision T ≤ a) :
    rawLandauGaussianPower a T < (Ncount 0 T : ℝ)+2 ↔
      absoluteGaussianExcess (distinctRootGaussianPrecision T) T <
        2-1/(1152*(Ncount 0 T : ℝ)^2) := by
  rw [calibratedOccurrencePower_lt_two_sub_error_iff hT hN]
  constructor
  · intro h
    have hh := actualCollision_add_unequal_add_gain_le_raw hT hN ha
    have hg := Finset.sum_nonneg (s := (Finset.univ : Finset (Copies T))) fun i _ =>
      diagonalGain_nonneg (landauGaussianScale a T * (i.1.1.re - 1/2))
    have hr : (actualCollision T : ℝ) < (Ncount 0 T : ℝ)+2 := by
      linarith only [h, hh, hg, unequalGaussianTotal_nonneg a T]
    exact_mod_cast hr
  · intro h
    have hn := actualCollision_eq_count_add_excess T
    obtain ⟨k,hk⟩ := actualCollision_sub_count_even T
    have he : actualCollision T = Ncount 0 T := by omega
    have hc := (actualCollision_eq_count_iff T).mp he
    have ha0 : 0 ≤ a := (zero_le_one.trans (le_max_left _ _)).trans ha
    rw [rawPower_eq_of_critical ha0 hN (fun p hp => (hc p hp).1), he]
    linarith only [(unequal_total_anti ha hN).trans (distinctRootGaussianPrecision_bounds hT hN).2]

/-- A fixed off-line root forces the raw contour power to diverge with
precision. A multiple root on the critical line has zero horizontal gain. -/
theorem rawPower_atTop_of_offline {T : ℝ} (hT : 1 < T) {ρ : ℂ}
    (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1/2) :
    Tendsto (fun a : ℝ => rawLandauGaussianPower a T) atTop atTop := by
  classical
  let i : Copies T := ⟨⟨ρ,hρ⟩, ⟨0,multiplicity_pos hρ⟩⟩
  have hN : 0 < Ncount 0 T := by
    rw [← card_copies]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  let slope := ((Real.log T / (2*Real.pi)) * (ρ.re-1/2))^2
  have hpos : 0 < slope := sq_pos_of_ne_zero (mul_ne_zero
    (div_pos (Real.log_pos hT) (by positivity)).ne' (sub_ne_zero.mpr hoff))
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (max (distinctRootGaussianPrecision T) (b/slope))] with a ha
  have hprec := (le_max_left _ _).trans ha
  have ha0 : 0 ≤ a := (zero_le_one.trans (le_max_left _ _)).trans hprec
  have hb := (div_le_iff₀ hpos).mp ((le_max_right _ _).trans ha)
  let D (j : Copies T) := diagonalGain (landauGaussianScale a T * (j.1.1.re-1/2))
  have hsingle : D i ≤ ∑ j, D j :=
    Finset.single_le_sum (fun j _ => show 0 ≤ D j from
      diagonalGain_nonneg (landauGaussianScale a T * (j.1.1.re - 1 / 2))) (Finset.mem_univ i)
  have hsq : (landauGaussianScale a T * (ρ.re-1/2))^2 = a*slope := by
    dsimp [landauGaussianScale,slope]
    simp only [mul_pow,Real.sq_sqrt ha0]
    ring
  have hd : 4*(a*slope) ≤ D i := by
    change _ ≤ Real.exp (4*(landauGaussianScale a T * (ρ.re-1/2))^2) - 1
    rw [hsq]
    linarith only [Real.add_one_le_exp (4*(a*slope))]
  have hh := actualCollision_add_unequal_add_gain_le_raw hT hN hprec
  change (actualCollision T : ℝ) + unequalGaussianTotal a T + (∑ j, D j)/4 ≤ _ at hh
  linarith only [hb,hd,hsingle,hh,unequalGaussianTotal_nonneg a T,
    Nat.cast_nonneg (α := ℝ) (actualCollision T)]

/-- Bounded power at arbitrarily large precisions detects critical-line
location throughout this finite prefix, including any multiple critical roots. -/
theorem frequently_bounded_rawPower_iff_critical {T : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T) :
    (∃ B : ℝ, ∃ᶠ a : ℝ in atTop, rawLandauGaussianPower a T ≤ B) ↔
      ∀ ρ ∈ cutoff T, ρ.re = 1/2 := by
  constructor
  · rintro ⟨B,hB⟩ ρ hρ
    by_contra hoff
    have hlarge := (rawPower_atTop_of_offline hT hρ hoff).eventually (eventually_gt_atTop B)
    obtain ⟨a, hle, hgt⟩ := (hB.and_eventually hlarge).exists
    exact (not_lt_of_ge hle) hgt
  · intro hc
    refine ⟨(actualCollision T : ℝ) + 1,
      ((eventually_ge_atTop (distinctRootGaussianPrecision T)).mono ?_).frequently⟩
    intro a ha
    have ha0 : 0 ≤ a := (zero_le_one.trans (le_max_left _ _)).trans ha
    rw [rawPower_eq_of_critical ha0 hN hc]
    linarith only [(unequal_total_anti ha hN).trans (distinctRootGaussianPrecision_bounds hT hN).2]

/-- Signed prime series on the right side of the rectangle, upward left
side subtracted, and bottom minus top horizontal correction. -/
def primeRectangleAmplitude (A T u : ℝ) : ℂ :=
  -((Real.exp (3*u/2)/(2*Real.pi) : ℝ) : ℂ) *
    (∑' n : ℕ, (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel A T (u - Real.log n))
    - leftLandauLine A T u + horizontalLandauCorrection A T u

/-- The exact prime expression recovers the whole prefix when the rectangle
starts below the first zero. -/
theorem primeRectangleAmplitude_eq_raw {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hT : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    primeRectangleAmplitude A T u = landauSum T u := by
  have hlow : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A := by
    intro ρ hz hi
    have hm : ρ ∈ cutoff A := mem_cutoff.mpr ⟨hz, hi ▸ hA, hi.le⟩
    simpa [hbase] using hm
  have h := landauSum_sub_eq_four_sides A T u hA hAT hlow hT
  rw [rightLandauLine_eq_kernel_tsum] at h
  simpa [primeRectangleAmplitude, landauSum, sum, hbase] using h.symm

theorem primeRectangle_zero_re_eq_count {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    (primeRectangleAmplitude A T 0).re = (Ncount 0 T : ℝ) := by
  rw [primeRectangleAmplitude_eq_raw hA hAT hbase hgood]
  simp [landauSum]

/-- Euler--Maclaurin at shift one rules out positive ordinates up to one.
This discharges the height restriction in the calibrated test for every nonempty prefix. -/
theorem one_lt_im_of_positive_zero {s : ℂ} (hz : IsNontrivialZero s) (ht : 0 < s.im) :
    1 < s.im := by
  by_contra! ht1
  have hσ := hz.2.1
  have hσ1 := hz.2.2
  have hs : s - 1 ≠ 0 := sub_ne_zero.mpr (fun he => by simp [he] at ht)
  have hsp : s + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  let R := HurwitzEulerMaclaurin.remainderIntegral 1 s
  have hEM := HurwitzEulerMaclaurin.hurwitzZeta_eq_eulerMaclaurinValue
    (q := 1) (by norm_num) le_rfl (show -1 < s.re by linarith) ht.ne'
  rw [show ((1:ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1,
    HurwitzZeta.hurwitzZeta_zero, hz.1] at hEM
  have hzero : (1/2 + 1/(s-1)) - (s*(s+1)/2)*R = 0 := by
    simpa [HurwitzEulerMaclaurin.eulerMaclaurinValue, R] using hEM.symm
  have he : (s+1)/(2*(s-1)) = (s*(s+1)/2)*R := calc
    _ = 1/2 + 1/(s-1) := by field_simp [hs]; ring
    _ = _ := sub_eq_zero.mp hzero
  have hh := (div_eq_iff (mul_ne_zero (by norm_num) hs)).mp he
  have hprod : (s+1)*(1-s*(s-1)*R) = 0 := by linear_combination hh
  have hR : ‖R‖ < 1/4 := by
    have h := HurwitzEulerMaclaurin.norm_remainderIntegral_le (q := 1) (s := s)
      (by norm_num) (by linarith)
    simp only [Real.one_rpow] at h
    apply h.trans_lt
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
    linarith
  have hq (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := calc
    ‖z‖ = ‖(z.re : ℂ) + (z.im:ℂ)*Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ _ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        using norm_add_le (z.re:ℂ) ((z.im:ℂ)*Complex.I)
  have hs2 : ‖s‖ ≤ 2 := (hq s).trans (by rw [abs_of_pos hσ, abs_of_pos ht]; linarith)
  have hs12 : ‖s-1‖ ≤ 2 := (hq (s-1)).trans (by
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [abs_of_neg (sub_neg.mpr hσ1), abs_of_pos ht]
    linarith)
  have hone := congrArg norm (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hsp))
  simp only [norm_one, norm_mul] at hone
  have hprodle : ‖s‖*‖s-1‖ ≤ 4 := by
    calc
      _ ≤ (2:ℝ)*2 := mul_le_mul hs2 hs12 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  linarith only [hone, mul_le_mul_of_nonneg_right hprodle (norm_nonneg R), hR]

theorem one_lt_height_of_count_pos {T : ℝ} (hN : 0 < Ncount 0 T) : 1 < T := by
  rw [← card_copies] at hN
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hN
  obtain ⟨hz,ht,hi⟩ := mem_cutoff.mp i.1.2
  exact (one_lt_im_of_positive_zero hz ht).trans_le hi

/-- The exact prime test is available without an ordinate-dependent input
scale. At a fixed regular height it may be tested along arbitrarily large
precisions. Its right side uses the same contour evaluated at frequency zero. -/
theorem frequently_primeRectangle_lt_iff_calibrated {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T)
    (hT : 1 < T) (hN : 0 < Ncount 0 T) :
    (∃ᶠ a : ℝ in atTop,
      (∫ t : ℝ, ‖primeRectangleAmplitude A T (landauGaussianScale a T*t)‖^2
        ∂gaussianReal 0 2) < (primeRectangleAmplitude A T 0).re + 2) ↔
      absoluteGaussianExcess (distinctRootGaussianPrecision T) T <
        2-1/(1152*(Ncount 0 T : ℝ)^2) := by
  simp only [primeRectangleAmplitude_eq_raw hA hAT hbase hgood]
  have hz : (landauSum T 0).re = (Ncount 0 T : ℝ) := by simp [landauSum]
  rw [hz]
  change (∃ᶠ a : ℝ in atTop, rawLandauGaussianPower a T < _) ↔ _
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := frequently_atTop.mp h (distinctRootGaussianPrecision T)
    exact (rawPower_lt_count_add_two_iff_calibrated hT hN ha).mp he
  · intro h
    exact ((eventually_ge_atTop (distinctRootGaussianPrecision T)).mono fun a ha =>
      (rawPower_lt_count_add_two_iff_calibrated hT hN ha).mpr h).frequently

/-- A square-integrable envelope for the full finite zero sum in every frequency Gaussian. -/
theorem norm_landauSum_sq_le_exp_add_exp (T u : ℝ) :
    ‖landauSum T u‖^2 ≤ (Ncount 0 T : ℝ)^2 * (Real.exp u + Real.exp (-u)) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_landauSum_le_count T u) 2
  have he : Real.exp (|u| / 2)^2 = Real.exp |u| := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow, he] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge hu)]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- In a singleton-height prefix, the raw energy equals the projected energy
and its excess above the copy count is at most one eighth. -/
theorem rawPower_singleton_prefix {a T : ℝ} (hN : 0 < Ncount 0 T)
    (ha : distinctRootGaussianPrecision T ≤ a) (hs : actualCollision T = Ncount 0 T) :
    rawLandauGaussianPower a T = (Ncount 0 T : ℝ) + unequalGaussianTotal a T ∧
    rawLandauGaussianPower a T ≤ (Ncount 0 T : ℝ) + 1/8 := by
  have hT := one_lt_height_of_count_pos hN
  have ha0 : 0 ≤ a := (zero_le_one.trans (le_max_left _ _)).trans ha
  have hc := (actualCollision_eq_count_iff T).mp hs
  rw [rawPower_eq_of_critical ha0 hN (fun ρ hρ => (hc ρ hρ).1), hs]
  exact ⟨rfl, add_le_add le_rfl ((unequal_total_anti ha hN).trans
    (distinctRootGaussianPrecision_bounds hT hN).2)⟩

/-- A prefix of critical-line roots converges to the sum of the squared height
multiplicities. Analytic repeats contribute to this finite limit. -/
theorem rawPower_tendsto_collision_of_critical {T : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hc : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) :
    Tendsto (fun a : ℝ => rawLandauGaussianPower a T) atTop (𝓝 (actualCollision T : ℝ)) := by
  have hd : 0 < gaussianGapFloor T ^ 2 := sq_pos_of_pos (gaussianGapFloor_pos T)
  have hdec : Tendsto (fun a : ℝ => Real.exp (-a * gaussianGapFloor T ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hd))
  have hlim : Tendsto (fun a : ℝ => rawLandauGaussianPower a T - (actualCollision T : ℝ))
      atTop (𝓝 0) := by
    apply squeeze_zero'
      ((eventually_ge_atTop (0:ℝ)).mono fun a ha => (rawPower_critical_error_le ha hT hN hc).1)
      ((eventually_ge_atTop (0:ℝ)).mono fun a ha => (rawPower_critical_error_le ha hT hN hc).2)
    simpa only [mul_zero] using hdec.const_mul ((Ncount 0 T : ℝ)^2)
  simpa only [sub_add_cancel, zero_add] using hlim.add_const (actualCollision T : ℝ)

/-- One exceptional positive zero obstructs the strict test at every subsequent
regular upper endpoint containing it. The precision remains quantified at fixed height. -/
theorem primeRectangle_fails_above_exception {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hbase : cutoff A = ∅) (hgood : ∀ z, IsNontrivialZero z → z.im ≠ T)
    {ρ : ℂ} (hρ : IsNontrivialZero ρ) (hpos : 0 < ρ.im) (hle : ρ.im ≤ T)
    (hbad : ¬ (ρ.re = 1/2 ∧ zeroMult ρ = 1)) :
    ∀ᶠ a : ℝ in atTop, (primeRectangleAmplitude A T 0).re + 2 ≤
      ∫ t : ℝ, ‖primeRectangleAmplitude A T (landauGaussianScale a T * t)‖^2
        ∂gaussianReal 0 2 := by
  have hin : ρ ∈ cutoff T := mem_cutoff.mpr ⟨hρ,hpos,hle⟩
  have hN : 0 < Ncount 0 T := by
    rw [← card_copies]
    exact Fintype.card_pos_iff.mpr ⟨⟨⟨ρ,hin⟩,⟨0,multiplicity_pos hin⟩⟩⟩
  have hT := one_lt_height_of_count_pos hN
  suffices hh : ¬ ∃ᶠ a : ℝ in atTop,
      (∫ t : ℝ, ‖primeRectangleAmplitude A T (landauGaussianScale a T * t)‖^2
        ∂gaussianReal 0 2) < (primeRectangleAmplitude A T 0).re + 2 by
    exact (not_frequently.mp hh).mono fun _ h => le_of_not_gt h
  intro hh
  have hcal := (frequently_primeRectangle_lt_iff_calibrated hA hAT hbase hgood hT hN).mp hh
  have hlt := (calibratedOccurrencePower_lt_two_sub_error_iff hT hN).mp hcal
  obtain ⟨k,hk⟩ := actualCollision_sub_count_even T
  have hcount := actualCollision_eq_count_add_excess T
  have heq : actualCollision T = Ncount 0 T := by omega
  exact hbad ((actualCollision_eq_count_iff T).mp heq ρ hin)

/-- There is a positive lower contour endpoint below every positive zeta ordinate. -/
theorem exists_empty_lower_landau_cutoff : ∃ A : ℝ, 0 < A ∧ A < 1 ∧ cutoff A = ∅ := by
  classical
  let heights := insert (1 : ℝ) ((cutoff 1).image Complex.im)
  have hn : heights.Nonempty := Finset.insert_nonempty _ _
  let m := heights.min' hn
  have hm : 0 < m := by
    have h : m ∈ heights := Finset.min'_mem heights hn
    rcases Finset.mem_insert.mp h with h | h
    · linarith
    · obtain ⟨ρ,hρ,hr⟩ := Finset.mem_image.mp h
      exact hr ▸ (mem_cutoff.mp hρ).2.1
  have hm1 : m ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨m/2, by linarith, by linarith, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro ρ hρ
  obtain ⟨hz,hpos,hheight⟩ := mem_cutoff.mp hρ
  have hin : ρ ∈ cutoff 1 := mem_cutoff.mpr ⟨hz,hpos,by linarith⟩
  have hmin : m ≤ ρ.im := Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem Complex.im hin))
  linarith

private theorem frequently_regular_upper_landau_cutoff :
    ∃ᶠ T : ℝ in atTop, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T := by
  obtain ⟨_,_,R,hR⟩ := WeilEF.good_heights_full_landau_strip
  rw [frequently_atTop]
  intro H
  obtain ⟨j,hj⟩ := exists_nat_gt H
  refine ⟨R j, by linarith [(hR j).1], ?_⟩
  intro ρ hz hi
  exact ((hR j).2.2 ρ (Or.inl hi) (by linarith [hz.2.1]) (by linarith [hz.2.2])).1 hz.1

/-- All scale choices on the arithmetic side are independent of the least
gap. The remaining input is strict absolute control of the signed prime
series and contour boundaries together. -/
theorem cofinal_primeRectangle_gaussian_iff_global {A : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) :
    (∃ᶠ T : ℝ in atTop, (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧ ∃ᶠ a : ℝ in atTop,
      (∫ t : ℝ, ‖primeRectangleAmplitude A T (landauGaussianScale a T*t)‖^2
        ∂gaussianReal 0 2) < (primeRectangleAmplitude A T 0).re + 2) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  have hev := (eventually_ge_atTop A).and ((eventually_gt_atTop (1 : ℝ)).and eventually_count_pos)
  constructor
  · intro h
    apply cofinal_calibratedOccurrencePower_lt_two_sub_error_iff.mp
    exact (h.and_eventually hev).mono fun T ⟨⟨hg,hw⟩, hAT,hT,hN⟩ =>
      (frequently_primeRectangle_lt_iff_calibrated hA hAT hbase hg hT hN).mp hw
  · intro h
    have hall := MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mpr h
    refine (frequently_regular_upper_landau_cutoff.and_eventually hev).mono ?_
    rintro T ⟨hg,hAT,hT,hN⟩
    refine ⟨hg,(frequently_primeRectangle_lt_iff_calibrated hA hAT hbase hg hT hN).mpr ?_⟩
    apply (calibratedOccurrencePower_lt_two_sub_error_iff hT hN).mpr
    rw [(actualCollision_eq_count_iff T).mpr (hall T)]
    omega

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.cofinal_primeRectangle_gaussian_iff_global' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_primeRectangle_gaussian_iff_global

end RiemannResearch.Analysis.ActualZeroOrdinate
