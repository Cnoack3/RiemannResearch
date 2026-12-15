import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicAnchoredPairTransfer
import RiemannResearch.Analysis.DyadicPrimeGapContourTail
import Mathlib.Topology.Instances.Rat

/-! # Fixed-width variance criteria for the actual zeta ordinates

Pointwise variance limits at positive rational widths suffice. For simplicity
and critical - line density alone, a one - sided estimate at a single width that
may depend on T suffices. The arithmetic input is left open. For the analytic
context of the cumulative PCC and density conclusions, see Goldston, Lee,
Schettler and Suriajaya, https://doi.org / 10.1112 / mtk.70127.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate DyadicPrimeGapZeroMode MontgomeryPositiveGap
open ActualZeroCollisionCertificate


/-- A monotone family converging at positive rational arguments to a continuous
limit can be evaluated at any moving argument tending to a positive point. -/
private theorem from_rat {F : ℝ → ℝ → ℝ} {G x : ℝ → ℝ} {r : ℝ}
    (hm : ∀ T, Monotone (F T)) (hc : ContinuousAt G r) (hr : 0 < r)
    (hf : ∀ q : ℚ, 0 < q → Tendsto (fun T => F T q) atTop (𝓝 (G q)))
    (hx : Tendsto x atTop (𝓝 r)) :
    Tendsto (fun T => F T (x T)) atTop (𝓝 (G r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hε)
  obtain ⟨a,ha,har⟩ := exists_rat_btwn (show max 0 (r - δ) < r by
    exact max_lt hr (by linarith))
  obtain ⟨b,hrb,hb⟩ := exists_rat_btwn (show r < r + δ by linarith)
  have ha0 : (0 : ℝ) < a := (le_max_left _ _).trans_lt ha
  have hb0 : (0 : ℝ) < b := hr.trans hrb
  have hd₁ : dist (a : ℝ) r < δ := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr har.le)]
    linarith [le_max_right 0 (r - δ)]
  have hd₂ : dist (b : ℝ) r < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hrb.le)]
    linarith
  have v₁ := hcont hd₁
  have v₂ := hcont hd₂
  filter_upwards [Metric.tendsto_nhds.mp (hf a (by exact_mod_cast ha0)) _ (half_pos hε),
    Metric.tendsto_nhds.mp (hf b (by exact_mod_cast hb0)) _ (half_pos hε),
    hx.eventually_const_lt har, hx.eventually_lt_const hrb] with T haT hbT low high
  rw [Real.dist_eq,abs_lt] at v₁ v₂ haT hbT ⊢
  constructor <;> linarith [(hm T) low.le,(hm T) high.le, v₁.1,v₂.2,haT.1,hbT.2]

/-- Number variance at fixed positive rational widths is the only arithmetic
input to the full pair criterion. There is no prescribed convergence rate. -/
def RationalVarianceLaw : Prop :=
  ∀ q : ℚ, 0 < q → Tendsto (fun T => variance T ((q : ℝ) / scale T))
    atTop (𝓝 (sineVariance q))

/-- One can supply the same arithmetic input on the signed cutoff-two contour.
At finite height the omitted right-edge tail appears with a minus sign. -/
theorem rationalVarianceLaw_iff_signed_contour :
    RationalVarianceLaw ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T => ∫ v : ℝ, (Ioc 0 (q : ℝ)).indicator
        (fun z => truncatedIntervalMean 2 T (-((q : ℝ) - z)) ((q : ℝ) - z) -
          cutoffTwoTail T (-((q : ℝ) - z)) ((q : ℝ) - z)) v)
        atTop (𝓝 (sineTriangle q)) := by
  have he (q : ℚ) : ∀ᶠ T : ℝ in atTop, triangle T q =
      ∫ v : ℝ, (Ioc 0 (q : ℝ)).indicator
        (fun z => truncatedIntervalMean 2 T (-((q : ℝ) - z)) ((q : ℝ) - z) -
          cutoffTwoTail T (-((q : ℝ) - z)) ((q : ℝ) - z)) v := by
    filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T ht hn
    exact triangle_eq_integrated_contour ht q hn
  constructor
  · intro h q hq
    exact ((fixedWidth_variance_iff (by exact_mod_cast hq.le : (0 : ℝ) ≤ q)).mp
      (h q hq)).congr' (he q)
  · intro h q hq
    exact (fixedWidth_variance_iff (by exact_mod_cast hq.le : (0 : ℝ) ≤ q)).mpr
      ((h q hq).congr' ((he q).mono fun _ H => H.symm))

theorem triangle_limit_of_variance (hv : RationalVarianceLaw) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => triangle T r) atTop (𝓝 (sineTriangle r)) :=
  from_rat triangle_mono continuous_sineTriangle.continuousAt hr
    (fun q hq => (fixedWidth_variance_iff (by exact_mod_cast hq.le : (0 : ℝ) ≤ q)).mp (hv q hq))
    tendsto_const_nhds

private theorem box_limit_pos (hv : RationalVarianceLaw) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => actualIntervalMean T (-r) r) atTop (𝓝 (2 * sineGapMass r)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let h := min (r / 2) (η / 4)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hl : 0 < r - h := by linarith [min_le_left (r / 2) (η / 4)]
  let ε := η * h / 8
  have he : 0 < ε := by dsimp [ε]; positivity
  have near {a : ℝ} (ha : 0 < a) : ∀ᶠ T : ℝ in atTop, |triangle T a - sineTriangle a| < ε := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (triangle_limit_of_variance hv ha) _ he
  filter_upwards [near hl,near hr,near (add_pos hr hh)] with T h₁ h₂ h₃
  rw [Real.dist_eq]
  apply (closedCount_error hh h₁.le h₂.le h₃.le).trans_lt
  have e : 2 * ε / h=η / 4 := by dsimp [ε]; field_simp [hh.ne']; ring
  rw [e]
  linarith [min_le_right (r / 2) (η / 4)]

private theorem add_origin
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun T => actualIntervalMean T (-r) r)
      atTop (𝓝 (2 * sineGapMass r))) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => actualIntervalMean T (-r) r) atTop (𝓝 (2 * sineGapMass r)) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp only [neg_zero, sineGapMass,intervalIntegral.integral_same,mul_zero]
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let d := η / 4
    have hd : 0 < d := by dsimp [d]; positivity
    have hm := (sineGapMass_increment_bounds hd.le).2
    simp only [sineGapMass,intervalIntegral.integral_same,sub_zero] at hm
    have hM : 2 * sineGapMass d < η := by
      change sineGapMass d ≤ d at hm
      dsimp [d] at *
      linarith
    filter_upwards [(h d hd).eventually_lt_const hM] with T ht
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by simpa only [neg_zero] using closedCount_nonneg T 0)]
    exact lt_of_le_of_lt (by simpa only [neg_zero] using closedCount_mono T hd.le) ht
  · exact h r hp

theorem closedCount_limit_of_variance (hv : RationalVarianceLaw) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => actualIntervalMean T (-r) r) atTop (𝓝 (2 * sineGapMass r)) :=
  add_origin (fun _ hp => box_limit_pos hv hp) hr

/-- The unrounded signed cutoff-two rectangle has the same fixed box limits.
At zero its right-edge error is exactly zero at each sufficiently high block. -/
theorem cutoffTwo_limits_of_variance (hv : RationalVarianceLaw) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => truncatedIntervalMean 2 T (-r) r) atTop (𝓝 (2 * sineGapMass r)) := by
  have he := fixed_cutoff_zeroMode_error (X:=2) (by norm_num) (fun _ => 2) (fun _ => 3)
    (show - r ≤ r by linarith)
  simp only [phaseMoment_zero,Complex.ofReal_re] at he
  simpa only [sub_add_cancel,zero_add] using he.add (closedCount_limit_of_variance hv hr)

/-- Sum over the actual dyadic occurrence ranks, retaining all copies of each root. -/
theorem ranks_sum {T : ℝ} (ht : 0 ≤ T) (f : ℝ → ℝ) :
    (∑ i ∈ ranks T, f (cutoffOrdinate (2 * T) i)) =
      ∑ z ∈ DyadicAnchoredSinePairs.block T, (zeroMult z : ℝ) * f z.im := by
  classical
  have hr : ranks T = (Finset.range (Ncount 0 (2 * T))).filter
      (fun i => T < cutoffOrdinate (2 * T) i) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,mem_ranks_iff ht]
  have hb : DyadicAnchoredSinePairs.block T = (cutoff (2 * T)).filter (fun z => T < z.im) := by
    ext z
    simp only [DyadicAnchoredSinePairs.block,Finset.mem_sdiff,Finset.mem_filter,mem_cutoff]
    constructor
    · rintro ⟨hz,hn⟩
      exact ⟨hz,lt_of_not_ge (fun h => hn ⟨hz.1,hz.2.1,h⟩)⟩
    · rintro ⟨hz,hl⟩
      exact ⟨hz,fun h => hl.not_ge h.2.2⟩
  rw [hr, hb, Finset.sum_filter, Finset.sum_filter]
  have h := cutoffOrdinate_sum (2 * T) (fun y => if T < y then f y else 0)
  have k := realSum_eq_copies (2 * T) (fun z => if T < z.im then f z.im else 0)
  rw [h]
  change (∑ c : Copies (2 * T), if T < (c.1.1).im then f (c.1.1).im else 0) = _
  rw [← k]
  simp only [realSum,mul_ite,mul_zero]

/-- Exact matching of the two unfoldings, including the self-label subtraction. -/
theorem boxMean_eq_rescaled {T q : ℝ} (ht : 2 * Real.pi < T) (hq : 0 ≤ q) :
    DyadicAnchoredSinePairs.boxMean T q = actualIntervalMean T (-(q * (scale T / unfoldingScale T))) (q * (scale T / unfoldingScale T)) := by
  classical
  have ht0 : 1 < T := by linarith [Real.pi_gt_three]
  have hL := DyadicAnchoredSinePairs.scale_pos ht0
  have hs := scale_pos ht
  let r := q * (scale T / unfoldingScale T)
  let y := cutoffOrdinate (2 * T)
  let f := fun x z : ℝ => DyadicAnchoredSinePairs.box q (unfoldingScale T * (z - x))
  have point (i j : ℕ) : f (y i) (y j) = weight T (-r) r i j := by
    have iff : unfoldingScale T * |y j - y i| ≤ q ↔ scale T * |y j - y i| ≤ r := by
      dsimp [r]
      rw [← mul_div_assoc,le_div_iff₀ hL]
      constructor
      · intro H
        nlinarith only [mul_le_mul_of_nonneg_left H hs.le]
      · intro H
        apply (mul_le_mul_iff_of_pos_left hs).mp
        nlinarith only [H]
    simp only [f,DyadicAnchoredSinePairs.box,weight,← abs_le,abs_mul,abs_of_pos hL,abs_of_pos hs,y] at *
    simp only [iff]
  have full : (∑ i ∈ ranks T, ∑ j ∈ ranks T, f (y i) (y j)) =
      DyadicAnchoredSinePairs.pairSum (DyadicAnchoredSinePairs.block T) (DyadicAnchoredSinePairs.block T) (fun d => DyadicAnchoredSinePairs.box q (unfoldingScale T * d)) := by
    have each (x : ℝ) := ranks_sum (T:=T) (by linarith) (f x)
    change (∑ i ∈ ranks T, ∑ j ∈ ranks T, f (y i) (cutoffOrdinate (2 * T) j)) = _
    simp_rw [each]
    rw [show (∑ i ∈ ranks T, ∑ z ∈ DyadicAnchoredSinePairs.block T, (zeroMult z : ℝ) * f (y i) z.im) =
      (∑ z ∈ DyadicAnchoredSinePairs.block T, (zeroMult z : ℝ) * ∑ w ∈ DyadicAnchoredSinePairs.block T, (zeroMult w : ℝ) * f z.im w.im) from
        ranks_sum (T:=T) (by linarith) (fun x => ∑ z ∈ DyadicAnchoredSinePairs.block T, (zeroMult z : ℝ) * f x z.im)]
    simp only [DyadicAnchoredSinePairs.pairSum,f,Finset.mul_sum,mul_assoc]
  have elem (i : ℕ) (hi : i ∈ ranks T) :
      (∑ j ∈ ranks T, f (y i) (y j)) =
        (∑ j ∈ (ranks T).erase i, weight T (-r) r i j) + 1 := by
    rw [← Finset.sum_erase_add _ _ hi]
    simp only [point]
    have hr : 0 ≤ r := mul_nonneg hq (div_nonneg hs.le hL.le)
    simp [weight,hr,neg_nonpos.mpr hr]
  have all := Finset.sum_congr rfl elem
  rw [full,Finset.sum_add_distrib] at all
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at all
  unfold DyadicAnchoredSinePairs.boxMean DyadicAnchoredSinePairs.anchoredTest actualIntervalMean
  rw [all, ← blockCard_eq (by linarith : 0 ≤ T)]
  simp [DyadicAnchoredSinePairs.box,hq,r]

/-- Transfer all closed-box limits to the unfolding used by anchored tests. -/
theorem anchored_limits
    (hb : ∀ r : ℝ, 0 ≤ r → Tendsto (fun T => actualIntervalMean T (-r) r)
      atTop (𝓝 (2 * sineGapMass r))) (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun T => DyadicAnchoredSinePairs.boxMean T q) atTop (𝓝 (2 * sineGapMass q)) := by
  have hc : Continuous sineGapMass := intervalIntegral.continuous_primitive
    (fun a b => (show Continuous (fun u : ℝ => 1 - Real.sinc (Real.pi * u) ^ 2) by
      fun_prop).intervalIntegrable a b) 0
  have eq := fun (T : ℝ) (ht : 2 * Real.pi < T) => boxMean_eq_rescaled ht hq
  rcases hq.eq_or_lt with hz | hp
  · subst q
    apply (hb 0 le_rfl).congr'
    filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T ht
    simpa using (eq T ht).symm
  · have move : Tendsto (fun T => q * (scale T / unfoldingScale T)) atTop (𝓝 q) := by
      simpa only [mul_one] using scale_ratio_one.const_mul q
    have h := from_rat (F:=fun T x => actualIntervalMean T (-x) x)
      (fun T _ _ hab => closedCount_mono T hab) (continuous_const.mul hc).continuousAt hp
      (fun a ha => hb a (by exact_mod_cast ha.le : (0 : ℝ) ≤ a)) move
    exact h.congr' ((eventually_gt_atTop (2 * Real.pi)).mono (fun T ht => (eq T ht).symm))

/-- The exact criterion for loss of the equal-height atom permits a height-dependent
positive width with no lower cutoff. No sine comparison at positive radii is needed. -/
theorem ties_vanish_iff_variance_upper :
    Tendsto DyadicAnchoredSinePairs.tieMean atTop (𝓝 0) ↔
      ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∃ h : ℝ, 0 < h ∧ varianceTriangle T h < η * h := by
  have eq {T : ℝ} (ht : 2 * Real.pi < T) : DyadicAnchoredSinePairs.tieMean T = actualIntervalMean T 0 0 := by
    simpa using (boxMean_eq_rescaled ht (le_refl 0))
  constructor
  · intro h η hη
    filter_upwards [h.eventually_lt_const hη,eventually_gt_atTop (2 * Real.pi)] with T hb ht
    rw [eq ht] at hb
    obtain ⟨w,hw,he⟩ := equalHeight_lt_iff.mp hb
    exact ⟨w,hw,(varianceTriangle_eq ht hw.le).trans_lt he⟩
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [h η hη,eventually_gt_atTop (2 * Real.pi)] with T hb ht
    obtain ⟨w,hw,he⟩ := hb
    rw [varianceTriangle_eq ht hw.le] at he
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (DyadicAnchoredSinePairs.tieMean_nonneg T),eq ht]
    exact equalHeight_lt_iff.mpr ⟨w,hw,he⟩

theorem density_one_of_variance_upper
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∃ w : ℝ, 0 < w ∧ varianceTriangle T w < η * w) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T):ℝ) - simpleCriticalCount T)/
      (Ncount T (2 * T):ℝ)) atTop (𝓝 1) :=
  DyadicAnchoredSinePairs.simpleCritical_of_dyadic_ties (ties_vanish_iff_variance_upper.mpr h)

/-- A fixed-width one-sided upper bound also suffices for density alone.
There is just one width per tolerance and it is chosen before sending T to infinity.
The actual variance is centered at its own observed mean. -/
theorem density_one_of_sparse_variance_upper
    (h : ∀ c : ℝ, 0 < c → ∃ w : ℝ, 0 < w ∧ ∀ᶠ T : ℝ in atTop,
      variance T (w / scale T) ≤ w - w ^ 2 + c * w) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) := by
  apply density_one_of_variance_upper
  intro η hη
  obtain ⟨w, hw, hub⟩ := h (η / 2) (half_pos hη)
  let B := w - w ^ 2 + η / 2 * w
  have hm := fixedWidth_mean hw.le
  have he := fixedWidth_endpoint hw.le
  have hi := contour_scale_intensity.inv₀ one_ne_zero
  have hb : Tendsto (fun _ : ℝ => B) atTop (𝓝 B) := tendsto_const_nhds
  have hl := hi.mul (((hb.add (hm.pow 2)).sub hm).sub he)
  have hlim : (1 : ℝ)⁻¹ * (B + w ^ 2 - w - 0) < η * w := by
    dsimp [B]
    rw [inv_one]
    nlinarith [mul_pos hη hw]
  filter_upwards [hub, hl.eventually_lt_const hlim, eventually_gt_atTop (2 * Real.pi)]
    with T hu htop ht
  refine ⟨w, hw, lt_of_le_of_lt ?_ htop⟩
  change varianceTriangle T w ≤ (((ranks T).card : ℝ) / (T * scale T))⁻¹ *
    (B + (mean T (w / scale T)) ^ 2 - mean T (w / scale T) - endpointTerm T (w / scale T))
  rw [inv_div]
  unfold varianceTriangle
  dsimp only
  have ht0 : 0 ≤ T := by linarith [Real.pi_gt_three]
  have hfac : 0 ≤ T * scale T / ((ranks T).card : ℝ) :=
    div_nonneg (mul_nonneg ht0 (scale_pos ht).le) (Nat.cast_nonneg _)
  calc
    _ = (T * scale T / ((ranks T).card : ℝ)) *
        (variance T (w / scale T) + (mean T (w / scale T)) ^ 2 - mean T (w / scale T) -
          endpointTerm T (w / scale T)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith only [hu]) hfac

private theorem pair_and_density_of_boxes
    (hb : ∀ r : ℝ, 0 ≤ r → Tendsto (fun T => actualIntervalMean T (-r) r)
      atTop (𝓝 (2 * sineGapMass r))) :
    PositiveGapPCC ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T):ℝ) - simpleCriticalCount T)/
      (Ncount T (2 * T):ℝ)) atTop (𝓝 1) := by
  refine ⟨DyadicAnchoredSinePairs.positiveGapPCC_of_box_limits (anchored_limits hb),
    DyadicAnchoredSinePairs.simpleCritical_of_dyadic_ties ?_⟩
  simpa [sineGapMass] using anchored_limits hb 0 le_rfl

/-- The cumulative strict positive PCC and density one in both counting
conventions follow from microscopic number variance alone. -/
theorem pcc_and_density_one_of_rational_variance (hv : RationalVarianceLaw) :
    PositiveGapPCC ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T):ℝ) - simpleCriticalCount T)/
      (Ncount T (2 * T):ℝ)) atTop (𝓝 1) :=
  pair_and_density_of_boxes (fun _ hr => closedCount_limit_of_variance hv hr)

/-- Local signed errors of the corrected variance suffice. For
each positive rational center and tolerance, one fixed step is tested on
both sides. Offsets common to the three widths cancel exactly. -/
theorem pcc_and_density_one_of_variance_increments
    (H : ∀ q : ℚ, 0 < q → ∀ δ : ℝ, 0 < δ → ∃ h : ℝ, 0 < h ∧ h < (q : ℝ) ∧ h < δ ∧
      ∀ᶠ T : ℝ in atTop, let E := fun u => varianceTriangle T u - sineTriangle u
        E ((q : ℝ) - h) - E q ≤ δ * h ∧ E ((q : ℝ) + h) - E q ≤ δ * h) :
    PositiveGapPCC ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T):ℝ) - simpleCriticalCount T)/
      (Ncount T (2 * T):ℝ)) atTop (𝓝 1) := by
  apply pair_and_density_of_boxes
  intro r hr
  apply add_origin _ hr
  intro x hx
  have hc : Continuous sineGapMass := intervalIntegral.continuous_primitive
    (fun a b => (show Continuous (fun u : ℝ => 1 - Real.sinc (Real.pi * u) ^ 2) by
      fun_prop).intervalIntegrable a b) 0
  apply from_rat (F := fun T u => actualIntervalMean T (-u) u)
    (fun T _ _ hab => closedCount_mono T hab)
    (G := fun u => 2 * sineGapMass u) (continuous_const.mul hc).continuousAt hx _ tendsto_const_nhds
  intro q hq
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := η / 3
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨h, hh, hq', hδ, hb⟩ := H q hq δ hd
  filter_upwards [hb, eventually_gt_atTop (2 * Real.pi)] with T he ht
  dsimp only at he
  rw [varianceTriangle_eq ht (sub_nonneg.mpr hq'.le),
    varianceTriangle_eq ht (show 0 ≤ (q : ℝ) by exact_mod_cast hq.le),
    varianceTriangle_eq ht (show 0 ≤ (q : ℝ) + h by linarith)] at he
  rw [Real.dist_eq]
  apply (closedCount_error_of_increments (T := T) (r := q) (e := δ * h) hh
    (by linarith only [he.1]) (by linarith only [he.2])).trans_lt
  rw [mul_div_cancel_right₀ _ hh.ne']
  dsimp [δ] at *
  linarith


/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.equalHeight_optimized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equalHeight_optimized

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.fixedWidth_variance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWidth_variance_iff

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.density_one_of_sparse_variance_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_one_of_sparse_variance_upper

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.pcc_and_density_one_of_rational_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_and_density_one_of_rational_variance

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.pcc_and_density_one_of_variance_increments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_and_density_one_of_variance_increments

end RiemannResearch.Analysis.DyadicGapVarianceDuality
