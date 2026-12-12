import RiemannResearch.Analysis.PrimePassageCDFBand
import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer
import RiemannResearch.Analysis.PrimePhasePassageSchedules
import RiemannResearch.Analysis.JointStopLossRamps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A uniform soft-edge rate for the one-ordinate prime passage statistic

See `PrimePhaseTracyWidomProof.tex` in the Proof and Commit Review supplement,
“Quantitative proof via independent rows” and “A uniform estimate on the entire
real line”. A polynomial Fourier cutoff suffices for the final rate via
shrinking ramps. This argument needs no small - interval estimate for the
independent cosine passage law. The scalar KMT, finite Brownian identity and
quantitative Hermite / Airy inputs remain explicit in the final theorem.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology NNReal

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open Cells SparseCells ActualZeroOrdinate JointStopLossRamps GUEHermite.SoftEdge

/-- The final error scale, for positive rank. -/
def cubicRate (n : ℕ) := (n : ℝ) ^ (-1 / 3 : ℝ) * Real.log (2 * (n : ℝ))

theorem cubicRate_tendsto : Tendsto cubicRate atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop
    (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have g := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (g.mul_const (Real.log 2)).add h
  simp only [Function.comp_def, Real.rpow_one, zero_mul, zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [cubicRate, Real.log_mul (by norm_num) hp.ne', show (-1 / 3 : ℝ) = -(1 / 3) by ring,
    Real.rpow_neg hp.le]
  ring

/-- The mode count is already negligible with the original cutoff n^4. -/
theorem cubic_mode_le_inv :
    ∀ᶠ T : ℝ in atTop, modeError (rows T) (mesh T) T ≤ 1 / (rows T : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop
    (1 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp cubic_schedule_limits.rows_atTop)
  simp only [Function.comp_def, Real.rpow_one] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 37),
    cubic_schedule_limits.rows_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hs hn hx ht
  let n := rows T
  let X := Real.log (Real.log T)
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hp := zero_lt_one.trans_le h1
  have hsmall : 37 * Real.log n ≤ n := by
    have := (div_le_iff₀ hp).mp hs
    linarith
  have hx' : (n : ℝ) ^ 5 ≤ X := by
    have hv : (n : ℝ) ≤ X ^ (1 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx _)
    apply (pow_le_pow_left₀ (Nat.cast_nonneg n) hv 5).trans
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ X from hx)]
    norm_num
  have hb := modeExponent_power_bound (β:=3) (by norm_num) hn
  rw [powerMesh_three, show (1 + 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hb
  have hlog := Real.log_natCast_nonneg n
  have hl := le_mul_of_one_le_left hlog (show (1 : ℝ) ≤ (n : ℝ) ^ 4 from one_le_pow₀ h1)
  have h4 := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (n : ℝ) ^ 4)
  rw [modeError_eq_exp ht, show 1 / (rows T : ℝ) = Real.exp (-Real.log n) by
    rw [Real.exp_neg, Real.exp_log hp, one_div]]
  apply Real.exp_le_exp.mpr
  change modeExponent n (n ^ 3) - X ≤ -Real.log n
  change modeExponent n (n ^ 3) ≤ 36 * ((n : ℝ) ^ 4 * Real.log n) at hb
  linarith only [hb, h4, hl, hx']

private theorem cubic_bounds :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ brownianError n (n ^ 3) ∧ brownianError n (n ^ 3) ≤ 5 * cubicRate n ∧
      (n : ℝ) * fejerError n (n ^ 3) ≤ 72 * cubicRate n ∧
      1 / (n : ℝ) ≤ cubicRate n ∧ 1 / (n : ℝ) ^ 3 ≤ cubicRate n ∧
      (n : ℝ) ^ (-2 / 3 : ℝ) ≤ cubicRate n := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
      with n hn hlog
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := zero_lt_one.trans_le h1
  have hl : Real.log n ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log hp (by linarith)
  have hr : (n : ℝ) ^ (-1 / 3 : ℝ) ≤ cubicRate n :=
    le_mul_of_one_le_right (by positivity) ((show 1 ≤ Real.log n from hlog).trans hl)
  have hr' := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n : ℝ) ^ (-1 / 3 : ℝ))
  have hb := brownianError_power_bound (β:=3) (by norm_num) hn
  have hf := fejerError_power_bound (β:=3) (by norm_num) hn
  rw [powerMesh_three, show (7 / 6 - 3 / 2 : ℝ) = -1 / 3 by norm_num] at hb
  rw [powerMesh_three, show (3 / 2 - 17 / 6 : ℝ) = -4 / 3 by norm_num] at hf
  have hi : 1 / (n : ℝ) ≤ cubicRate n := by
    rw [one_div, ← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-1 : ℝ) ≤ -1 / 3)).trans hr
  refine ⟨?_, ?_, ?_, hi, ?_, ?_⟩
  · unfold brownianError
    have h := Real.log_nonneg (show 1 ≤ 2 + ((n ^ 3 : ℕ) : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) (n ^ 3)])
    positivity
  · rw [show (2 + 3 : ℝ) = 5 by norm_num] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hr' (by norm_num))
  · refine (mul_le_mul_of_nonneg_left hf hp.le).trans ?_
    have he : (n : ℝ) * (n : ℝ) ^ (-4 / 3 : ℝ) = (n : ℝ) ^ (-1 / 3 : ℝ) := by
      rw [show (-1 / 3 : ℝ) = 1 + (-4 / 3) by norm_num, Real.rpow_add hp, Real.rpow_one]
    unfold cubicRate
    linarith only [congrArg (fun x : ℝ => x * Real.log n) he, hr']
  · have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      nlinarith only [h1, mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith)
        (show 0 ≤ (n : ℝ) * ((n : ℝ) + 1) by positivity)]
    exact (one_div_le_one_div_of_le hp hn3).trans hi
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-2 / 3 : ℝ) ≤ -1 / 3)).trans hr

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- Actual occurrences versus the independent reward grid. No coupling,
soft edge or independence assumption on the zero phases is used. -/
theorem occurrence_grid_cdf_band (hK : (0, 0) ∈ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      CDFBand (occurrenceCDF T)
        (fieldCDF K ⟨(0, 0), hK⟩ (gridLaw K (rows T) (mesh T) rewardLaw))
        (1 / (rows T : ℝ)) (12 * Real.sqrt 2 * (rows T : ℝ) * fejerError (rows T) (mesh T)
          + C * modeError (rows T) (mesh T) T) := by
  obtain ⟨C, hC, h⟩ := actual_orbit_haar_uniform K .decreasing
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_count_pos, cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0]
    with T hu hN hn
  let k : K := ⟨(0, 0), hK⟩
  let P := sampleLaw T (observation K .orbit .decreasing T)
  let Q := cubicHaarField K .decreasing T
  let d := 1 / (rows T : ℝ)
  have hp : 0 < (rows T : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := by unfold d; positivity
  have he (a : ℝ) :
      |(∫ g : C(K, ℝ), ramp a d (g k) ∂P) - ∫ g : C(K, ℝ), ramp a d (g k) ∂Q| ≤
        12 * Real.sqrt 2 * (rows T : ℝ) * fejerError (rows T) (mesh T)
          + C * modeError (rows T) (mesh T) T := by
    have hl : LipschitzWith (⟨(rows T : ℝ), hp.le⟩ : ℝ≥0)
        (fun g : C(K, ℝ) => ramp a d (g k)) := by
      apply LipschitzWith.of_dist_le_mul
      intro g g'
      have hgg := (ramp_lip a hd).dist_le_mul (g k) (g' k)
      change dist _ _ ≤ 1 / d * dist (g k) (g' k) at hgg
      rw [show 1 / d = (rows T : ℝ) by simp [d]] at hgg
      exact hgg.trans (mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f := g) (g := g') k) hp.le)
    have hb (g : C(K, ℝ)) : |ramp a d (g k)| ≤ 1 := by
      rw [abs_of_nonneg (ramp_nonneg _ _ hd)]
      exact ramp_le_one _ _ hd
    have hh := hu (fun g : C(K, ℝ) => ramp a d (g k)) hl 1 zero_le_one hb
    rw [one_mul] at hh
    exact hh
  intro x
  rw [occurrenceCDF_eq_fieldCDF K hK hN, rewardGridLaw_eq_haar K _ _ .decreasing]
  change fieldCDF K k Q (x - d) - _ ≤ fieldCDF K k P x ∧
    fieldCDF K k P x ≤ fieldCDF K k Q (x + d) + _
  have lh := (ramp_sandwich K k P (x - d) hd).2
  rw [sub_add_cancel] at lh
  constructor
  · linarith only [lh, (ramp_sandwich K k Q (x - d) hd).1, (abs_le.mp (he (x - d))).1]
  · linarith only [(ramp_sandwich K k P x hd).1, (ramp_sandwich K k Q x hd).2,
      (abs_le.mp (he x)).2]

/-- A quantitative comparison with the canonical finite Brownian passage.
Only scalar KMT is required for this step. -/
theorem occurrence_wiener_cdf_band (hK : (0, 0) ∈ K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      ∃ d e : ℝ, 0 ≤ d ∧ d ≤ A * cubicRate (rows T) ∧ e ≤ B * cubicRate (rows T) ∧
      CDFBand (occurrenceCDF T)
        (fieldCDF K ⟨(0, 0), hK⟩ (productPassageLaw K physicalWienerLaw (rows T))) d e := by
  obtain ⟨C, hC, hgrid⟩ := occurrence_grid_cdf_band K hK
  obtain ⟨A, B, hA, hB, hW⟩ := haar_wiener_cubic_band K μ hKMT
  refine ⟨1 + 5 * A, 12 * Real.sqrt 2 * 72 + C + B, by positivity, by positivity, ?_⟩
  filter_upwards [hgrid, cubic_schedule_limits.rows_atTop.eventually hW,
    cubic_schedule_limits.rows_atTop.eventually cubic_bounds, cubic_mode_le_inv]
    with T hg hw hs hm
  obtain ⟨hb0, hb, hf, hi, hi3, _⟩ := hs
  let n := rows T
  have h := hg.trans (hw ⟨(0, 0), hK⟩)
  refine ⟨1 / (n : ℝ) + A * brownianError n (n ^ 3),
    (12 * Real.sqrt 2 * (n : ℝ) * fejerError n (n ^ 3) + C * modeError n (mesh T) T) +
      B / (n : ℝ) ^ 3,
    add_nonneg (by positivity) (mul_nonneg hA hb0), ?_, ?_, h⟩
  · linarith only [hi, mul_le_mul_of_nonneg_left hb hA]
  · have hx := mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ 12 * Real.sqrt 2)
    have hy := mul_le_mul_of_nonneg_left (hm.trans hi) hC.le
    have hz := mul_le_mul_of_nonneg_left hi3 hB
    rw [mul_one_div] at hz
    change 12 * Real.sqrt 2 * (n : ℝ) * fejerError n (n ^ 3) +
      C * modeError n (mesh T) T + B / (n : ℝ) ^ 3 ≤ _
    linarith only [hx, hy, hz]

/-- The order of quantifiers in the finite Baryshnikov identity matters
for moving thresholds. Here the Brownian rows are the actual Wiener product. -/
def WienerOriginGUE (hK : (0, 0) ∈ K) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
    fieldCDF K ⟨(0, 0), hK⟩ (productPassageLaw K physicalWienerLaw n) s =
      (ensemble n : Measure (Fin n → ℝ)).real {x | ∀ i, x i ≤ threshold n s}

/-- Quantitative analytic hypotheses. The determinant comparison need
only hold to the right of a moving cutoff, e.g. −M log n. The left tail
bound is imposed only on the Airy function at that cutoff. -/
structure MovingHermiteEdge (F : ℝ → ℝ) : Prop where
  series : ∀ s, HasSum (airyTerm s) (F s)
  nonneg : ∀ s, 0 ≤ F s
  mono : Monotone F
  modulus : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |F x - F y| ≤ L * |x - y|
  comparison : ∃ (c : ℕ → ℝ) (H : ℝ), 0 ≤ H ∧ ∀ᶠ n : ℕ in atTop,
    F (c n) ≤ 1 / (n : ℝ) ∧ ∀ s, c n ≤ s →
      |gapCDF n (threshold n s) - F s| ≤ H * (n : ℝ) ^ (-2 / 3 : ℝ)

/-- Extend the Hermite estimate to the whole real axis, using the finite
ensemble identity and the lower tail at just one point per rank. -/
theorem MovingHermiteEdge.full_line {F : ℝ → ℝ} (edge : MovingHermiteEdge F) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |gapCDF n (threshold n s) - F s| ≤ H * (n : ℝ) ^ (-2 / 3 : ℝ) := by
  obtain ⟨c, H, hH, h⟩ := edge.comparison
  refine ⟨1 + H, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn1 s
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp : 0 ≤ (n : ℝ) ^ (-2 / 3 : ℝ) := by positivity
  have h0 : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-2 / 3 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rcases le_total (c n) s with hs|hs
  · linarith only [hn.2 s hs, hp]
  have hle : threshold n s ≤ threshold n (c n) := by
    unfold threshold
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hs (by positivity))
  have hg : gapCDF n (threshold n s) ≤ gapCDF n (threshold n (c n)) := by
    rw [← all_le_probability, ← all_le_probability]
    exact measureReal_mono (fun x hx i => (hx i).trans hle)
  have hpos : 0 ≤ gapCDF n (threshold n s) := by
    rw [← all_le_probability]
    exact measureReal_nonneg
  have hu := (abs_le.mp (hn.2 (c n) le_rfl)).2
  rw [abs_le]
  constructor <;> linarith only [h0, hg, hpos, hu, hn.1,
    edge.nonneg s, edge.mono hs, mul_nonneg hH hp]

/-- Conditional uniform rate at the actual zeta occurrences. The scalar
KMT input controls independent rewards only. No sampling comparison or
coupling of the zeta phases is among the hypotheses. -/
theorem occurrenceCDF_uniform_rate (hK : (0, 0) ∈ K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw) (hGUE : WienerOriginGUE K hK)
    {F : ℝ → ℝ} (edge : MovingHermiteEdge F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : ℝ,
      |occurrenceCDF T s - airyFredholm s| ≤ C * cubicRate (rows T) := by
  obtain ⟨A, B, hA, hB, h⟩ := occurrence_wiener_cdf_band K hK μ hKMT
  obtain ⟨L, hL, hl⟩ := edge.modulus
  obtain ⟨H, hH, hh⟩ := edge.full_line
  refine ⟨B + H + L * A, by positivity, ?_⟩
  filter_upwards [h, cubic_schedule_limits.rows_atTop.eventually hGUE,
    cubic_schedule_limits.rows_atTop.eventually hh,
    cubic_schedule_limits.rows_atTop.eventually cubic_bounds] with T hw hg he hb s
  obtain ⟨d, e, hd, hd', he', hband⟩ := hw
  rw [airyFredholm, (edge.series s).tsum_eq]
  have hfin (x : ℝ) :
      |fieldCDF K ⟨(0, 0), hK⟩ (productPassageLaw K physicalWienerLaw (rows T)) x - F x| ≤
        H * (rows T : ℝ) ^ (-2 / 3 : ℝ) := by
    rw [hg x, all_le_probability]
    exact he x
  apply (hband.error hd hfin hl s).trans
  linarith only [he', mul_le_mul_of_nonneg_left hd' hL,
    mul_le_mul_of_nonneg_left hb.2.2.2.2.2 hH]

/-- The supremum over all thresholds is a genuine real-valued error. -/
def kolmogorovError (T : ℝ) : ℝ := ⨆ s : ℝ, |occurrenceCDF T s - airyFredholm s|

theorem occurrenceCDF_kolmogorov (hK : (0, 0) ∈ K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw) (hGUE : WienerOriginGUE K hK)
    {F : ℝ → ℝ} (edge : MovingHermiteEdge F) :
    (kolmogorovError =O[atTop] (fun T => cubicRate (rows T))) ∧
      Tendsto kolmogorovError atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := occurrenceCDF_uniform_rate K hK μ hKMT hGUE edge
  have hn (T : ℝ) : 0 ≤ kolmogorovError T := Real.iSup_nonneg fun _ => abs_nonneg _
  have he : ∀ᶠ T : ℝ in atTop, kolmogorovError T ≤ C * cubicRate (rows T) := by
    filter_upwards [h] with T hT
    exact ciSup_le hT
  constructor
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [he] with T hT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hn T)]
    exact hT.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  · have hlim := (cubicRate_tendsto.comp cubic_schedule_limits.rows_atTop).const_mul C
    rw [mul_zero] at hlim
    exact squeeze_zero' (Eventually.of_forall hn) he hlim

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
