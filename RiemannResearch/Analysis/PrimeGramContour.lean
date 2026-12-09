import RiemannResearch.Analysis.PrimeGramSignedComparison

/-!
# Exact signed-contour comparison on moving scales
The determinant normalized by the actual diagonal mass has the same cubic
coefficient as the raw determinant. This removes the finite mass correction at
the required relative scale. The positive part suffices for the upper law.
-/
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace MontgomeryPositiveGap DyadicAnchoredSinePairs

theorem diagSq_tendsto_one : Tendsto diagSq atTop (𝓝 1) := by
  change Tendsto (fun T : ℝ ↦ ‖primeOnlyKernel T 0‖^2) atTop (𝓝 1)
  simpa using ((primeOnlyKernel_tendsto 0).norm.pow 2)

def signedContourResidual (T q : ℝ) : ℝ :=
  centeredForwardIncrement T q + primeOnlyHole T q - clippedWidthLoss T q

theorem normalized_integrated_curvature {q : ℝ → ℝ} (hl : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T ↦ (q T - primeOnlyHole T (q T))/(q T)^3) atTop (𝓝 (Real.pi^2/9)) := by
  have hh := (shrinking_integral_curvature hl hp).div diagSq_tendsto_one one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [diagSq_tendsto_one.eventually_const_lt zero_lt_one,hp] with T hT hq
  change (rawIntegral T (q T)/(q T)^3)/diagSq T = _
  rw [rawIntegral_eq hT.ne']
  field_simp [hT.ne', hq.ne'] <;> ring

private theorem count_split {q : ℝ → ℝ} (hp : ∀ᶠ T in atTop, 0 < q T) :
    ∀ᶠ T in atTop, forwardMean T (q T)/(q T)^3 =
      signedContourResidual T (q T)/(q T)^3 + (q T-primeOnlyHole T (q T))/(q T)^3 := by
  filter_upwards [hp,eventually_gt_atTop (1:ℝ),block_mass_pos] with T hq hT hm
  rw [forwardMean_centered_identity hT hq.le hm]
  unfold signedContourResidual
  ring

theorem sharp_pair_law_iff_contour {q : ℝ → ℝ} (hl : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3) atTop (𝓝 (Real.pi^2/9)) ↔
    Tendsto (fun T ↦ signedContourResidual T (q T)/(q T)^3) atTop (𝓝 0) := by
  have hm := normalized_integrated_curvature hl hp
  constructor
  · intro hc
    have hr := hc.sub hm
    rw [sub_self] at hr
    apply hr.congr'
    filter_upwards [count_split hp] with T hT
    change forwardMean T (q T)/(q T)^3 - (q T-primeOnlyHole T (q T))/(q T)^3 = _
    rw [hT]; ring
  · intro hs
    have hr := hs.add hm
    rw [zero_add] at hr
    exact hr.congr' ((count_split hp).mono fun T he ↦ he.symm)

theorem sharp_upper_iff_contour {q : ℝ → ℝ} (hl : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, forwardMean T (q T)/(q T)^3 ≤ Real.pi^2/9+ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, signedContourResidual T (q T)/(q T)^3 ≤ ε) := by
  have hm := normalized_integrated_curvature hl hp
  constructor
  · intro hc ε he
    filter_upwards [hc (ε/2) (by positivity),count_split hp,
      hm.eventually_const_lt (show Real.pi^2/9-ε/2 < Real.pi^2/9 by linarith)] with T h hx hy
    linarith
  · intro hs ε he
    filter_upwards [hs (ε/2) (by positivity),count_split hp,
      hm.eventually_lt_const (show Real.pi^2/9 < Real.pi^2/9+ε/2 by linarith)] with T h hx hy
    linarith

theorem cubic_upper_iff_contour {q : ℝ → ℝ} (hl : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T) :
    (∃ C : ℝ, ∀ᶠ T in atTop, forwardMean T (q T)/(q T)^3 ≤ C) ↔
    (∃ C : ℝ, ∀ᶠ T in atTop, signedContourResidual T (q T)/(q T)^3 ≤ C) := by
  have hm := normalized_integrated_curvature hl hp
  constructor
  · rintro ⟨C,hc⟩
    refine ⟨C-Real.pi^2/9+1,?_⟩
    filter_upwards [hc,count_split hp,hm.eventually_const_lt
      (show Real.pi^2/9-1 < Real.pi^2/9 by linarith)] with T h hx hy
    linarith
  · rintro ⟨C,hs⟩
    refine ⟨C+Real.pi^2/9+1,?_⟩
    filter_upwards [hs,count_split hp,hm.eventually_lt_const
      (show Real.pi^2/9 < Real.pi^2/9+1 by linarith)] with T h hx hy
    linarith


/-- On widths with T q² tending to infinity, the clipped endpoint is negligible
at the exact cubic scale of the detector. -/
theorem clipped_loss_div_cube {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T)
    (hg : Tendsto (fun T ↦ T*(q T)^2) atTop atTop) :
    Tendsto (fun T ↦ clippedWidthLoss T (q T)/(q T)^3) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := clippedWidthLoss_rate
  apply squeeze_zero' _ _ (hg.const_div_atTop C)
  · filter_upwards [hp,hq.eventually_lt_const zero_lt_one,scale_grow.eventually_ge_atTop 1,h] with T hq₀ hq₁ hscale hb
    exact div_nonneg (hb _ hq₀.le (hq₁.le.trans hscale)).1 (pow_nonneg hq₀.le _)
  · filter_upwards [hp,hq.eventually_lt_const zero_lt_one,scale_grow.eventually_ge_atTop 1,h,eventually_gt_atTop (0:ℝ)] with T hq₀ hq₁ hscale hb hT
    have hle := div_le_div_of_nonneg_right (hb _ hq₀.le (hq₁.le.trans hscale)).2 (pow_nonneg hq₀.le 3)
    exact hle.trans_eq (by field_simp [hT.ne', hq₀.ne'] <;> ring)

/-- After estimating the dyadic endpoint, the arithmetic obligation contains
only the centered forward contour and the prime hole at the same width. -/
theorem sharp_pair_law_iff_unclipped {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T)
    (hg : Tendsto (fun T ↦ T*(q T)^2) atTop atTop) :
    Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3) atTop (𝓝 (Real.pi^2/9)) ↔
    Tendsto (fun T ↦ (centeredForwardIncrement T (q T)+primeOnlyHole T (q T))/(q T)^3)
      atTop (𝓝 0) := by
  rw [sharp_pair_law_iff_contour hq hp]
  have he := clipped_loss_div_cube hq hp hg
  constructor
  · intro H
    simpa only [Pi.add_apply,signedContourResidual,sub_div,sub_add_cancel,zero_add] using H.add he
  · intro H
    simpa only [Pi.sub_apply,signedContourResidual,sub_div,sub_self] using H.sub he

/-- A positive lower bound on the expected counting scale automatically
places the window above the endpoint-clipping scale. -/
theorem endpoint_scale_of_count_floor {q : ℝ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ᶠ T in atTop, 0 < q T)
    (hf : ∀ᶠ T in atTop, δ ≤ mass (block T)*(q T)^3) :
    Tendsto (fun T ↦ T*(q T)^2) atTop atTop := by
  have hl : Tendsto (fun T : ℝ ↦ (Real.log T)^2/T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  apply tendsto_atTop.2
  intro b
  let B := max 1 b
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsmall := hl.eventually_lt_const (show 0 < δ^2/B^3 by positivity)
  filter_upwards [hf,hp,anchor_intensity_one.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    eventually_gt_atTop (1:ℝ),hsmall] with T hδ hq hmass hT hs
  have ht : 0 < T := by linarith
  have hL := scale_pos hT
  have hlog := Real.log_pos hT
  have hlt := (div_lt_iff₀ (mul_pos ht hL)).mp hmass
  have hc : 2*unfoldingScale T ≤ Real.log T := by
    unfold unfoldingScale
    field_simp [Real.pi_ne_zero]
    nlinarith only [Real.pi_gt_three,mul_nonneg hlog.le (sub_nonneg.mpr (le_of_lt Real.pi_gt_three))]
  have hm : mass (block T) ≤ T*Real.log T := hlt.le.trans (by nlinarith only [mul_le_mul_of_nonneg_left hc ht.le])
  have hv := hδ.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg hq.le 3))
  have hsq := pow_le_pow_left₀ hd.le hv 2
  by_contra! hbad
  have hb : T*(q T)^2 ≤ B := hbad.le.trans (le_max_right _ _)
  have hcube := pow_le_pow_left₀ (mul_nonneg ht.le (sq_nonneg _)) hb 3
  have hprod := mul_le_mul_of_nonneg_right hcube (sq_nonneg (Real.log T))
  have hm' := mul_le_mul_of_nonneg_left hsq ht.le
  have htiny := (div_lt_div_iff₀ ht (pow_pos hB 3)).mp hs
  nlinarith only [hprod,hm',htiny]

theorem sharp_pair_law_iff_unclipped_of_count_floor {q : ℝ → ℝ} {δ : ℝ}
    (hd : 0 < δ) (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T)
    (hf : ∀ᶠ T in atTop, δ ≤ mass (block T)*(q T)^3) :
    Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3) atTop (𝓝 (Real.pi^2/9)) ↔
    Tendsto (fun T ↦ (centeredForwardIncrement T (q T)+primeOnlyHole T (q T))/(q T)^3)
      atTop (𝓝 0) :=
  sharp_pair_law_iff_unclipped hq hp (endpoint_scale_of_count_floor hd hp hf)

def strictOccurrencePairs (T q : ℝ) : ℕ :=
  ∑ a ∈ block T, ∑ b ∈ block T,
    if 0 < unfoldingScale T*(b.im-a.im) ∧ unfoldingScale T*(b.im-a.im) ≤ q then
      Zeta23.zeroMult a * Zeta23.zeroMult b else 0

theorem forwardMean_eq_nat_count (T q : ℝ) :
    forwardMean T q = (strictOccurrencePairs T q:ℝ)/mass (block T) := by
  classical
  simp only [forwardMean,anchoredTest,pairSum,strictOccurrencePairs,Nat.cast_sum]
  simp [ite_mul,mul_ite]

/-- Below the scale of one counted pair, any cubic upper bound forces the
strict count to vanish eventually. -/
theorem eventually_empty_of_subatomic_cubic_bound {q : ℝ → ℝ}
    (hp : ∀ᶠ T in atTop, 0 < q T)
    (hs : Tendsto (fun T ↦ mass (block T)*(q T)^3) atTop (𝓝 0))
    (hb : ∃ C : ℝ, ∀ᶠ T in atTop, forwardMean T (q T)/(q T)^3 ≤ C) :
    ∀ᶠ T in atTop, strictOccurrencePairs T (q T) = 0 := by
  obtain ⟨C,hC⟩ := hb
  have hl : Tendsto (fun T ↦ C*(mass (block T)*(q T)^3)) atTop (𝓝 0) := by simpa using hs.const_mul C
  filter_upwards [hp,hC,block_mass_pos,hl.eventually_lt_const zero_lt_one] with T hq hc hm hlt
  rw [forwardMean_eq_nat_count,div_div] at hc
  have h := (div_le_iff₀ (mul_pos hm (pow_pos hq 3))).mp hc
  have hk : (strictOccurrencePairs T (q T):ℝ) < 1 := h.trans_lt hlt
  exact Nat.lt_one_iff.mp (by exact_mod_cast hk)

theorem no_sharp_law_below_one_pair {q : ℝ → ℝ}
    (hp : ∀ᶠ T in atTop, 0 < q T)
    (hs : Tendsto (fun T ↦ mass (block T)*(q T)^3) atTop (𝓝 0)) :
    ¬ Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3) atTop (𝓝 (Real.pi^2/9)) := by
  intro hl
  have e := eventually_empty_of_subatomic_cubic_bound hp hs
    ⟨Real.pi^2/9+1,(hl.eventually_lt_const (show Real.pi^2/9 < Real.pi^2/9+1 by linarith)).mono (fun _ hx ↦ hx.le)⟩
  have z : Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [e] with T hT
    simp [forwardMean_eq_nat_count,hT]
  have hbad := tendsto_nhds_unique z hl
  linarith [show 0 < Real.pi^2/9 by positivity]

/-- A converging family of natural counts eventually takes one value. -/
private theorem stable_count_of_real_limit {A : ℝ → ℕ} {L : ℝ}
    (h : Tendsto (fun T ↦ (A T : ℝ)) atTop (𝓝 L)) :
    ∃ k : ℕ, L = k ∧ ∀ᶠ T in atTop, A T = k := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp <|
    (h.eventually_const_lt (show L - 1/3 < L by linarith)).and
      (h.eventually_lt_const (show L < L + 1/3 by linarith))
  have hv := ha a le_rfl
  have he : ∀ᶠ T in atTop, A T = A a := by
    filter_upwards [eventually_ge_atTop a] with T hT
    have ht := ha T hT
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hh : (A T : ℝ) + 1 ≤ A a := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have hh : (A a : ℝ) + 1 ≤ A T := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  have hc : Tendsto (fun T ↦ (A T : ℝ)) atTop (𝓝 (A a : ℝ)) :=
    tendsto_const_nhds.congr' (he.mono fun _ ht ↦ by simp [ht])
  exact ⟨A a, tendsto_nhds_unique h hc, he⟩

/-- At finite critical count scale an empirical law forces an integer limit
and eventual constancy of the exact dyadic occurrence-pair count. -/
theorem finite_scale_count_quantization {q : ℝ → ℝ} {s c : ℝ}
    (hp : ∀ᶠ T in atTop, 0 < q T)
    (hs : Tendsto (fun T ↦ mass (block T) * (q T)^3) atTop (𝓝 s))
    (hc : Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3) atTop (𝓝 c)) :
    ∃ k : ℕ, c*s = k ∧ ∀ᶠ T in atTop, strictOccurrencePairs T (q T) = k := by
  apply stable_count_of_real_limit
  apply (hc.mul hs).congr'
  filter_upwards [hp,block_mass_pos] with T hq hm
  simp only [forwardMean_eq_nat_count]
  field_simp [hq.ne', hm.ne']

theorem finite_positive_scale_pair_law_iff {q : ℝ → ℝ} {s c : ℝ}
    (hp : ∀ᶠ T in atTop, 0 < q T) (hpos : 0 < s)
    (hs : Tendsto (fun T ↦ mass (block T)*(q T)^3) atTop (𝓝 s)) :
    Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3) atTop (𝓝 c) ↔
      ∃ k : ℕ, c*s = k ∧ ∀ᶠ T in atTop, strictOccurrencePairs T (q T) = k := by
  refine ⟨finite_scale_count_quantization hp hs, ?_⟩
  rintro ⟨k,he,hk⟩
  have hd : (k : ℝ)/s = c := (div_eq_iff hpos.ne').mpr he.symm
  rw [← hd]
  apply ((tendsto_const_nhds (x := (k:ℝ))).div hs hpos.ne').congr'
  filter_upwards [hk] with T hT
  simp [forwardMean_eq_nat_count, hT, div_div]

/-- The dyadic mass diverges unconditionally by the measured anchor intensity. -/
private theorem dyadic_anchor_mass_grows : Tendsto (fun T ↦ mass (block T)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [anchor_intensity_one.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num),
    scale_grow.eventually_ge_atTop 2,eventually_gt_atTop (0:ℝ),eventually_ge_atTop b] with T hi hscale hT hb
  have hs : 0 < unfoldingScale T := by linarith
  have h := (lt_div_iff₀ (mul_pos hT hs)).mp hi
  nlinarith only [h, hb, mul_le_mul_of_nonneg_left hscale hT.le]

/-- Deterministic positive critical scale, defined solely by the sample mass. -/
def halfPairWidth (T : ℝ) : ℝ := (9/(2*Real.pi^2*mass (block T)))^(1/(3:ℝ))

theorem halfPairWidth_cube {T : ℝ} (hm : 0 < mass (block T)) :
    (halfPairWidth T)^3 = 9/(2*Real.pi^2*mass (block T)) := by
  unfold halfPairWidth
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem halfPairWidth_shrinks : Tendsto halfPairWidth atTop (𝓝 0) := by
  have H := (dyadic_anchor_mass_grows.const_div_atTop (9/(2*Real.pi^2)))
  have H' : Tendsto (fun T ↦ 9/(2*Real.pi^2*mass (block T))) atTop (𝓝 0) := by
    simpa only [div_div] using H
  have hcont : Continuous (fun x : ℝ ↦ x^(1/(3:ℝ))) := by fun_prop (disch := norm_num)
  have hs := hcont.continuousAt.tendsto.comp H'
  change Tendsto (fun T : ℝ ↦ (9/(2*Real.pi^2*mass (block T)))^(1/(3:ℝ))) atTop (𝓝 0)
  simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1/(3:ℝ)) ≠ 0)] using hs

theorem halfPairWidth_discrepancy :
    ∀ᶠ T in atTop, 0 < halfPairWidth T ∧
      Real.pi^2/9 ≤ |forwardMean T (halfPairWidth T)/(halfPairWidth T)^3-Real.pi^2/9| := by
  filter_upwards [block_mass_pos] with T hm
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  let a := strictOccurrencePairs T (halfPairWidth T)
  have he : forwardMean T (halfPairWidth T)/(halfPairWidth T)^3 = (2*Real.pi^2/9)*a := by
    rw [forwardMean_eq_nat_count, halfPairWidth_cube hm]
    dsimp only [a]
    field_simp [hm.ne', Real.pi_ne_zero] <;> ring
  rw [he]
  by_cases ha : a = 0
  · simpa [ha] using (le_abs_self (Real.pi^2/9))
  · have h : (1:ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Real.pi^2/9 by positivity)
    exact (by linarith : Real.pi^2/9 ≤ (2*Real.pi^2/9)*a-Real.pi^2/9).trans (le_abs_self _)

end RiemannResearch.Analysis.PrimeGramCurvature
