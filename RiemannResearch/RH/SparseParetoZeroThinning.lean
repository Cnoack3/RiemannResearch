import RiemannResearch.RH.SparseParetoZeroVacancy
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Pi

/-! # An independently thinned hole at actual zero occurrences

A deterministic prefix covers all active labels for a uniform physical center.
Give each active label an independent uniform mark, with retention probability
equal to the thinning parameter times the local sparse intensity. The
normalized hole discrepancy tends to zero when the thinning parameter times
the covering rank tends to zero. This uses no hypothesis on pair statistics.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology unitInterval ENNReal

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
open RiemannResearch.Analysis.AriasRodgersHeight
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.Analysis.ThreePrimeFirstGap

def coveringRank (R : ℕ) (T : ℝ) : ℕ := Ncount 0 (2*T + R / unfoldingScale T)

def labelWeight (B : Set ℝ) (T t : ℝ) (j : ℕ) : ℝ :=
  diagonalTest B (scaledPosition T t (Int.ofNat j))

def labelWeightSum (B : Set ℝ) (R : ℕ) (T t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (coveringRank R T), labelWeight B T t j

def conditionalHole (B : Set ℝ) (R : ℕ) (s T t : ℝ) : ℝ :=
  ∏ j ∈ Finset.range (coveringRank R T), (1 - s * labelWeight B T t j)

def thinnedHole (B : Set ℝ) (R : ℕ) (s T : ℝ) : ℝ :=
  ∫ t, conditionalHole B R s T t ∂heightMeasure T

/-- The product is an actual conditional probability. The coordinates of the
uniform product measure are the independent random marks of the zero labels. -/
theorem conditionalHole_eq_probability {B : Set ℝ} {R : ℕ} {s T t : ℝ}
    (h : ∀ j, s * labelWeight B T t j ∈ Icc (0 : ℝ) 1) :
    conditionalHole B R s T t =
      (volume : Measure ((↑(Finset.range (coveringRank R T))) → I)).real
        (univ.pi (fun j => Ioi (⟨s * labelWeight B T t j.val, h j.val⟩ : I))) := by
  rw [measureReal_def, volume_pi_pi]
  simp only [unitInterval.volume_Ioi, ENNReal.toReal_prod, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (h _).2), conditionalHole]
  exact (Finset.prod_coe_sort (Finset.range (coveringRank R T))
    (fun j => 1 - s * labelWeight B T t j)).symm

private theorem product_error {α : Type*} (A : Finset α) (p : α → ℝ)
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) :
    let P := ∏ j ∈ A, (1 - p j)
    let S := ∑ j ∈ A, p j
    0 ≤ P ∧ P ≤ 1 ∧ 0 ≤ P - 1 + S ∧ P - 1 + S ≤ S^2 := by
  classical
  dsimp only
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    let P := ∏ j ∈ A, (1 - p j)
    let S := ∑ j ∈ A, p j
    change 0 ≤ P ∧ P ≤ 1 ∧ 0 ≤ P - 1 + S ∧ P - 1 + S ≤ S^2 at ih
    change 0 ≤ (1 - p a)*P ∧ (1 - p a)*P ≤ 1 ∧
      0 ≤ (1 - p a)*P - 1 + (p a + S) ∧
      (1 - p a)*P - 1 + (p a + S) ≤ (p a + S)^2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => (hp i).1
    refine ⟨mul_nonneg (sub_nonneg.mpr (hp a).2) ih.1, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (sub_le_self _ (hp a).1) ih.1).trans
        (by simpa using ih.2.1)
    · nlinarith only [ih.2.2.1, mul_nonneg (hp a).1 (sub_nonneg.mpr ih.2.1)]
    · nlinarith only [ih.2.2.2, mul_nonneg (hp a).1 ih.2.2.1,
        mul_nonneg (hp a).1 hS, sq_nonneg (p a)]

theorem diagonalTest_bound {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, diagonalTest B x ∈ Icc (0 : ℝ) C := by
  obtain ⟨b, h⟩ :=
    ((isCompact_Icc : IsCompact (box R)).image intensity_continuous).isBounded.exists_norm_le
  refine ⟨max b 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro x
  change B.indicator intensity x ∈ _
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    constructor
    · rw [intensity, sparseKernel_diagonal]
      positivity
    · exact (le_abs_self _).trans ((show |intensity x| ≤ b by
        simpa only [Real.norm_eq_abs] using h _ ⟨x, hb hx, rfl⟩).trans (le_max_left _ _))
  · rw [indicator_of_notMem hx]
    exact ⟨le_rfl, zero_le_one.trans (le_max_right _ _)⟩

private theorem labelWeight_measurable {B : Set ℝ} (hm : MeasurableSet B) (T : ℝ) (j : ℕ) :
    Measurable (fun t => labelWeight B T t j) :=
  (intensity_continuous.measurable.indicator hm).comp
    (measurable_const.mul (measurable_const.sub measurable_id))

/-- For every physical sampling height, all signed terms outside this
prefix vanish. Repeated positive ordinates retain separate occurrence labels. -/
theorem first_factorial_eq_labelWeightSum {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R)
    {T t : ℝ} (hT : 1 < T) (hfar : (R : ℝ) / unfoldingScale T < T)
    (ht : t ∈ Icc T (2 * T)) :
    physicalTest (k := 0) (fun v => diagonalTest B (v 0)) T t = labelWeightSum B R T t := by
  classical
  let L := unfoldingScale T
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  let n := coveringRank R T
  let A := (Finset.range n).image Int.ofNat
  rw [first_factorial_rank_sum, tsum_eq_sum (s := A)]
  · change (∑ z ∈ (Finset.range n).image Int.ofNat, diagonalTest B (scaledPosition T t z)) = _
    rw [Finset.sum_image Int.ofNat_injective.injOn]
    rfl
  · intro z hz
    by_contra hn
    have hx : scaledPosition T t z ∈ B := by
      by_contra h
      exact hn (Set.indicator_of_notMem h _)
    obtain ⟨hlo,hhi⟩ := hb hx
    change -(R : ℝ) ≤ L * (signedOrdinate z - t) at hlo
    change L * (signedOrdinate z - t) ≤ R at hhi
    have hd : -(R : ℝ)/L ≤ signedOrdinate z - t := (div_le_iff₀ hL).mpr (by linarith)
    have hu : signedOrdinate z - t ≤ (R : ℝ)/L := (le_div_iff₀ hL).mpr (by linarith)
    change (R : ℝ)/L < T at hfar
    rw [neg_div] at hd
    cases z with
    | ofNat j =>
      change ordinate j - t ≤ (R : ℝ)/L at hu
      have hj : ordinate j ≤ 2*T + R/L := by linarith [ht.2]
      exact hz (Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr ((ordinate_le_iff_count j _).mp hj), rfl⟩)
    | negSucc j =>
      obtain ⟨U, hU, he⟩ := exists_cutoff_ordinate j
      have hp : 0 < ordinate j := by rw [he]; exact (cutoffOrdinate_bounds hU).1
      change -((R : ℝ)/L) ≤ -ordinate j - t at hd
      linarith [ht.1]

private theorem zeroMean_eq {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R)
    {T : ℝ} (hT : 1 < T) (hfar : (R : ℝ) / unfoldingScale T < T) :
    zeroMean B T = ∫ t, labelWeightSum B R T t ∂heightMeasure T := by
  unfold zeroMean
  have hpos : 0 < T := zero_lt_one.trans hT
  rw [expected_eq_intervalMean hpos, expected_eq_intervalMean hpos]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith : T ≤ 2*T)]
  exact fun t ht => first_factorial_eq_labelWeightSum hb hT hfar ht

/-- The averaged error admits any almost-sure upper bound for the weighted
count over sampled centers. -/
theorem thinnedHole_remainder_of_height_bound {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R)
    (hm : MeasurableSet B) {s T C : ℝ} (hT : 1 < T)
    (hfar : (R : ℝ) / unfoldingScale T < T)
    (hC : ∀ x, diagonalTest B x ∈ Icc (0 : ℝ) C)
    (hs : 0 < s) (hsc : s * C ≤ 1) {K : ℝ}
    (hK : ∀ᵐ t ∂heightMeasure T, labelWeightSum B R T t ≤ K) :
    0 ≤ zeroMean B T - (1 - thinnedHole B R s T)/s ∧
      zeroMean B T - (1 - thinnedHole B R s T)/s ≤
        s * K * zeroMean B T := by
  have hprob := heightMeasure_probability (zero_lt_one.trans hT)
  let P := conditionalHole B R s T
  let S := labelWeightSum B R T
  let M := (coveringRank R T : ℝ)*C
  have hS (t : ℝ) : 0 ≤ S t ∧ S t ≤ M := by
    refine ⟨Finset.sum_nonneg (fun j _ => (hC _).1), ?_⟩
    exact (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range (coveringRank R T)) =>
      (hC (scaledPosition T t (Int.ofNat j))).2)).trans (by simp [M])
  have hp (t : ℝ) : ∀ j, s*labelWeight B T t j ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨mul_nonneg hs.le (hC _).1, (mul_le_mul_of_nonneg_left (hC _).2 hs.le).trans hsc⟩
  have bounds (t : ℝ) : 0 ≤ P t ∧ P t ≤ 1 ∧ 0 ≤ P t-1+s*S t ∧
      P t-1+s*S t ≤ (s*S t)^2 := by
    have h := product_error (Finset.range (coveringRank R T)) _ (hp t)
    simp only [← Finset.mul_sum] at h
    exact h
  have hSi : Integrable S (heightMeasure T) := by
    apply (integrable_const M).mono'
    · exact (Finset.measurable_sum _ (fun j _ =>
        labelWeight_measurable hm T j)).aestronglyMeasurable
    · exact ae_of_all _ fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (hS t).1] using (hS t).2
  have hPi : Integrable P (heightMeasure T) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (Finset.measurable_prod _ (fun j _ => measurable_const.sub
        (measurable_const.mul (labelWeight_measurable hm T j)))).aestronglyMeasurable
    · exact ae_of_all _ fun t => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (bounds t).1] using (bounds t).2.1
  have hE := (hPi.sub (integrable_const (1 : ℝ))).add (hSi.const_mul s)
  have hlo : 0 ≤ ∫ t, P t - 1 + s*S t ∂heightMeasure T :=
    integral_nonneg (fun t => (bounds t).2.2.1)
  have hbnd : ∀ᵐ t ∂heightMeasure T, P t-1+s*S t ≤ s^2*K*S t := by
    filter_upwards [hK] with t ht
    change S t ≤ K at ht
    apply (bounds t).2.2.2.trans
    nlinarith only [mul_nonneg (sq_nonneg s) (mul_nonneg (sub_nonneg.mpr ht) (hS t).1)]
  have hhi := integral_mono_ae hE (hSi.const_mul (s^2*K)) hbnd
  change (∫ t, P t-1+s*S t ∂heightMeasure T) ≤ ∫ t, (s^2*K)*S t ∂heightMeasure T at hhi
  have hsub : (∫ t, P t-1 ∂heightMeasure T) = (∫ t, P t ∂heightMeasure T) - 1 := by
    calc
      _ = (∫ t, P t ∂heightMeasure T) - ∫ _t : ℝ, (1:ℝ) ∂heightMeasure T :=
        integral_sub hPi (integrable_const _)
      _ = _ := by simp
  have hsum : (∫ t, P t-1+s*S t ∂heightMeasure T) =
      (∫ t, P t ∂heightMeasure T) - 1 + s*(∫ t, S t ∂heightMeasure T) := by
    calc
      _ = (∫ t, P t-1 ∂heightMeasure T) + ∫ t, s*S t ∂heightMeasure T :=
        integral_add (hPi.sub (integrable_const _)) (hSi.const_mul s)
      _ = _ := by rw [hsub, integral_const_mul]
  rw [hsum] at hlo hhi
  rw [integral_const_mul] at hhi
  rw [zeroMean_eq hb hT hfar]
  change 0 ≤ (∫ t, S t ∂heightMeasure T) - (1 - ∫ t, P t ∂heightMeasure T)/s ∧
    (∫ t, S t ∂heightMeasure T) - (1 - ∫ t, P t ∂heightMeasure T)/s ≤
      s*K*(∫ t, S t ∂heightMeasure T)
  constructor <;> field_simp <;> nlinarith only [hlo,hhi]

/-- Two finite error bounds using the full covering prefix. -/
theorem thinnedHole_remainder {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R)
    (hm : MeasurableSet B) {s T C : ℝ} (hT : 1 < T)
    (hfar : (R : ℝ) / unfoldingScale T < T)
    (hC : ∀ x, diagonalTest B x ∈ Icc (0 : ℝ) C)
    (hs : 0 < s) (hsc : s * C ≤ 1) :
    0 ≤ zeroMean B T - (1 - thinnedHole B R s T)/s ∧
      zeroMean B T - (1 - thinnedHole B R s T)/s ≤
        s * ((coveringRank R T : ℝ)*C) * zeroMean B T := by
  apply thinnedHole_remainder_of_height_bound hb hm hT hfar hC hs hsc
  exact ae_of_all _ fun t =>
    (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range (coveringRank R T)) =>
      (hC (scaledPosition T t (Int.ofNat j))).2)).trans (by simp)

/-- The thinned true-label hole agrees with the full sparse hole through
first order along every schedule satisfying the explicit covering-rank bound. -/
theorem thinnedHole_fredholm {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hm : MeasurableSet B)
    {s : ℝ → ℝ} (hpos : ∀ᶠ T in atTop, 0 < s T)
    (hs : Tendsto s atTop (𝓝 0))
    (hn : Tendsto (fun T => s T * (coveringRank R T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T => (thinnedHole B R (s T) T - (localFredholm B (-(s T : ℂ))).re)/s T)
      atTop (𝓝 0) := by
  obtain ⟨C, hCpos, hC⟩ := diagonalTest_bound hb
  have hscale : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hu : Tendsto (fun T => s T*C) atTop (𝓝 0) := by simpa only [zero_mul] using hs.mul_const C
  have hupp : Tendsto (fun T => s T * ((coveringRank R T : ℝ)*C) * zeroMean B T)
      atTop (𝓝 0) := by
    simpa only [← mul_assoc, zero_mul] using (hn.mul_const C).mul (zeroMean_tendsto_mass hb hm)
  have hbounds : ∀ᶠ T in atTop, 0 ≤ zeroMean B T - (1-thinnedHole B R (s T) T)/s T ∧
      zeroMean B T - (1-thinnedHole B R (s T) T)/s T ≤
        s T * ((coveringRank R T : ℝ)*C) * zeroMean B T := by
    filter_upwards [eventually_gt_atTop (1:ℝ), hscale.eventually_gt_atTop (R : ℝ),
      hpos, hu.eventually_lt_const zero_lt_one] with T hT hR hp hsmall
    have hL : 0 < unfoldingScale T := (Nat.cast_nonneg R).trans_lt hR
    exact thinnedHole_remainder hb hm hT (((div_lt_one hL).mpr hR).trans hT)
      hC hp hsmall.le
  have hdiff := tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ)))
    hupp (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have hpos' : ∀ᶠ T in atTop, s T ∈ Ioc (0 : ℝ) 1 :=
    hpos.and ((hs.eventually_lt_const zero_lt_one).mono fun _ h => h.le)
  have href := microscopic_zero_fredholm_response hb hm hs hpos'
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by
    simpa only [sub_self] using hdiff.sub href).congr
  intro T
  ring

/-- An unconditional schedule in the native logarithmic unfolding. -/
def sparseThinningSchedule (R : ℕ) (T : ℝ) : ℝ :=
  T⁻¹ / (1 + (coveringRank R T : ℝ))

theorem scheduled_thinnedHole_fredholm {B : Set ℝ} {R : ℕ}
    (hb : B ⊆ box R) (hm : MeasurableSet B) :
    Tendsto (fun T => (thinnedHole B R (sparseThinningSchedule R T) T -
      (localFredholm B (-(sparseThinningSchedule R T : ℂ))).re) / sparseThinningSchedule R T)
      atTop (𝓝 0) := by
  apply thinnedHole_fredholm hb hm
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_pos (inv_pos.mpr hT) (by positivity)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      exact div_nonneg (inv_nonneg.mpr hT.le) (by positivity)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      apply (div_le_iff₀ (show 0 < 1+(coveringRank R T:ℝ) by positivity)).mpr
      nlinarith only [mul_nonneg (inv_nonneg.mpr hT.le)
        (Nat.cast_nonneg (α := ℝ) (coveringRank R T))]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      exact mul_nonneg (div_nonneg (inv_nonneg.mpr hT.le) (by positivity)) (by positivity)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      rw [sparseThinningSchedule, div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < 1+(coveringRank R T:ℝ) by positivity)).mpr
      nlinarith only [inv_nonneg.mpr hT.le]

end RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
