/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RadialStripExponent
import RiemannResearch.Analysis.ActualHorizontalHalfTurnMatching
import RiemannResearch.Analysis.ActualBGSTBDyadicEndpoint
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.ActualZeroLoglogTilt
import Mathlib.Analysis.PSeries

/-!
# Radial projection of the quadratic horizontal statistic

We retain the original positive-height cutoff and all analytic multiplicities. The
sharp fourth-moment bound is deduced from a uniform positive Selberg slope
(Selberg's density theorem, as stated in Simonič, arXiv:1910.08274). The
unconditional Ingham fourth-moment bound also suffices for reciprocal-height
summability and hence for radial transfer at square-root-log frequency.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualRadialShortening
open ActualZeroOrdinate ZeroOrdinate

/-- Rationalized radius increment at a prescribed displacement. -/
def radialThreshold (γ a : ℝ) := a ^ 2 / (Real.sqrt (γ ^ 2 + a ^ 2) + γ)

theorem radialThreshold_eq {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    radialThreshold γ a = Real.sqrt (γ ^ 2 + a ^ 2) - γ := by
  unfold radialThreshold
  apply (div_eq_iff (by positivity)).mpr
  nlinarith [Real.sq_sqrt (show 0 ≤ γ ^ 2 + a ^ 2 by positivity)]

/-- Multiplicity-weighted inclusive count of radial threshold crossings. -/
def radialThresholdCount (T a : ℝ) : ℝ :=
  realSum T fun z => if radialThreshold z.im a ≤ shortening z then 1 else 0

theorem radialThresholdCount_eq {a : ℝ} (ha : 0 < a) (T : ℝ) :
    radialThresholdCount T a = 2 * rightInclusiveCount T (1 / 2 + a) := by
  rw [← radial_inclusive_count T ha]
  unfold radialThresholdCount realSum
  apply Finset.sum_congr rfl
  intro z hz
  dsimp only
  rw [radialThreshold_eq (mem_cutoff.mp hz).2.1]

theorem radialThresholdCount_zero (T : ℝ) :
    radialThresholdCount T 0 + rightBoundaryCount T (1 / 2) =
      2 * rightInclusiveCount T (1 / 2) := by
  let f := fun z : ℂ => if 1 / 2 ≤ z.re then (1 : ℝ) else 0
  rw [radialThresholdCount, rightBoundaryCount, ← realSum_add]
  have he : realSum T (fun z => (if radialThreshold z.im 0 ≤ shortening z then 1 else 0) +
      (if z.re = 1 / 2 then 1 else 0)) = realSum T (fun z => f z + f (reflect z)) := by
    unfold realSum
    apply Finset.sum_congr rfl
    intro z hz
    have hγ := (mem_cutoff.mp hz).2.1
    have h := (shortening_threshold_iff z (a := 0) le_rfl).mpr (abs_nonneg _)
    dsimp only
    rw [radialThreshold_eq hγ, if_pos h]
    dsimp only [f]
    rw [reflect_re]
    rcases lt_trichotomy z.re (1 / 2) with hlt | heq | hgt
    · rw [if_neg hlt.ne, if_neg (not_le.mpr hlt), if_pos (by linarith)]
      ring
    · rw [heq]
      norm_num
    · rw [if_neg hgt.ne', if_pos hgt.le, if_neg (by linarith)]
  rw [he, realSum_add, realSum_reflect]
  change realSum T f + realSum T f = 2 * realSum T f
  ring

theorem radius_eq_complex_norm (z : ℂ) : radius z = ‖z - (1 / 2 : ℂ)‖ := by
  rw [radius, Complex.norm_def, Complex.normSq_apply]
  congr 1
  norm_num [Complex.sub_re, Complex.sub_im]
  ring

theorem radialThresholdCount_at_zero (T : ℝ) :
    radialThresholdCount T 0 = (Ncount 0 T : ℝ) := by
  rw [← realSum_one]
  unfold radialThresholdCount realSum
  apply Finset.sum_congr rfl
  intro z hz
  have h := (shortening_threshold_iff z (a := 0) le_rfl).mpr (abs_nonneg _)
  dsimp only
  rw [radialThreshold_eq (mem_cutoff.mp hz).2.1, if_pos h]


theorem radial_endpoint_count_iff :
    Tendsto (fun T : ℝ => radialThresholdCount T (bgstbHalfWidth T) / T) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => bgstbEndpointCount T / T) atTop (𝓝 0) := by
  have he : ∀ᶠ T : ℝ in atTop,
      radialThresholdCount T (bgstbHalfWidth T) / T = 2 * (bgstbEndpointCount T / T) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have hL := Real.log_pos ht
    rw [radialThresholdCount_eq (a := bgstbHalfWidth T) (by unfold bgstbHalfWidth; positivity)]
    change 2 * rightInclusiveCount T (1 / 2 + bgstbHalfWidth T) / T = _
    ring
  constructor
  · intro h
    have h' := (h.congr' he).div_const 2
    simpa using h'
  · intro h
    apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa using h.const_mul 2).congr'
    exact he.mono fun _ hx => hx.symm

/-- Near the top means that the ordinate divided by T tends to one. -/
theorem radial_endpoint_threshold_asymptotic {g : ℝ → ℝ}
    (hg : Tendsto (fun T => g T / T) atTop (𝓝 1)) :
    Tendsto (fun T => (8 * T * (Real.log T) ^ 2) *
      radialThreshold (g T) (bgstbHalfWidth T)) atTop (𝓝 1) := by
  have hw : Tendsto bgstbHalfWidth atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have hwT : Tendsto (fun T : ℝ => bgstbHalfWidth T / T) atTop (𝓝 0) :=
    hw.div_atTop tendsto_id
  have hs := ((hg.pow 2).add (hwT.pow 2)).sqrt
  have hd : Tendsto (fun T : ℝ => Real.sqrt ((g T / T)^2 + (bgstbHalfWidth T / T)^2) +
      g T / T) atTop (𝓝 2) := by
    convert hs.add hg using 1
    norm_num
  have hc : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hquot := hc.div hd (by norm_num)
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hquot
  apply hquot.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  change 2 / (Real.sqrt ((g T / T)^2 + (bgstbHalfWidth T / T)^2) + g T / T) = _
  rw [show (g T / T)^2 + (bgstbHalfWidth T / T)^2 =
    ((g T)^2 + (bgstbHalfWidth T)^2) / T^2 by ring, Real.sqrt_div (by positivity),
    Real.sqrt_sq ht.le, ← add_div, div_div_eq_mul_div]
  unfold radialThreshold bgstbHalfWidth
  field_simp
  ring

theorem radial_phase_le_quadratic_decrement {z : ℂ} (hz : 0 < z.im) (u : ℝ) :
    ‖phase u (radius z) - phase u z.im‖ ≤ |u| * (z.re - 1 / 2) ^ 2 / (2 * z.im) := by
  have hs := shortening_eq_and_le hz
  have hn : 0 ≤ shortening z := by
    rw [hs.1]
    exact div_nonneg (sq_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hz.le)
  rw [radial_phase_defect]
  calc
    _ ≤ |u| * shortening z := by
      simpa [phase, mul_comm _ Complex.I, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
        using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * shortening z))
    _ ≤ _ := by
      simpa only [sq_abs, mul_div_assoc] using mul_le_mul_of_nonneg_left hs.2 (abs_nonneg u)

/-- The unnormalized fourth moment, with analytic multiplicity. -/
def fourthMass (T : ℝ) := realSum T fun z => (z.re - 1 / 2) ^ 4

theorem fourthMass_bound_of_selberg {a : ℝ} (ha : 0 < a) (h : UniformSelbergDensity a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, fourthMass T ≤ C * T / (Real.log T) ^ 3 := by
  obtain ⟨K, H, hK, hH, hden⟩ := h
  refine ⟨48 * K / a^4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H] with T hT
  have ht := hH.trans_le hT
  have hl := Real.log_pos ht
  have hm := displacementSum_le_of_selberg 3 ht hK ha (hden T hT)
  have he (x : ℝ) : |x| ^ 4 = x ^ 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
  norm_num [copyDisplacement, he, Nat.factorial] at hm
  unfold fourthMass
  rw [realSum_eq_copies]
  apply (le_div_iff₀ (pow_pos hl 3)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos ha 4)).mpr
  apply (mul_le_mul_iff_left₀ hl).mp
  nlinarith only [hm]

private theorem fourthMass_bound_log_sq :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, fourthMass T ≤ K * T / (Real.log T) ^ 2 := by
  obtain ⟨K, hK, h4⟩ := exists_ingham_tilted_fourth_moment_bound 0 (by norm_num)
  refine ⟨K, hK, ?_⟩
  have hlog : Tendsto (fun T : ℝ => (Real.log (Real.log T))^4 / Real.log T) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hL
    simp [Function.comp_def, Real.exp_neg, Real.exp_log hL, div_eq_mul_inv]
  filter_upwards [h4, hlog.eventually_le_const zero_lt_one, eventually_gt_atTop (1 : ℝ)]
    with T h4 hg ht
  have hl := Real.log_pos ht
  have hT := zero_lt_one.trans ht
  have hm := h4 0 le_rfl (by simp)
  simp only [zero_mul, Real.exp_zero, mul_one] at hm
  rw [fourthMass, realSum_eq_copies]
  apply (le_div_iff₀ (pow_pos hl 2)).mpr
  have hg' := (div_le_iff₀ hl).mp hg
  have hm' := (div_le_div_iff₀ hT (pow_pos hl 3)).mp hm
  apply (mul_le_mul_iff_left₀ hl).mp
  nlinarith only [hm', mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' hK.le) hT.le]

/-- Nonnegative partial sums of the reciprocal-height fourth moment. -/
def fourthReciprocalMass (T : ℝ) := realSum T fun z => (z.re - 1 / 2)^4 / z.im

private theorem cutoff_mono {A B : ℝ} (h : A ≤ B) : cutoff A ⊆ cutoff B := by
  intro z hz
  obtain ⟨hzero, hg, hi⟩ := mem_cutoff.mp hz
  exact mem_cutoff.mpr ⟨hzero, hg, hi.trans h⟩

private theorem fourthReciprocal_mono : Monotone fourthReciprocalMass := by
  intro A B hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (cutoff_mono hab)
  intro z hz _
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (mem_cutoff.mp hz).2.1.le)

/-- The exact increment over (A,B] is the sum over the cutoff difference. -/
theorem fourthReciprocal_increment {A B : ℝ} (hab : A ≤ B) :
    fourthReciprocalMass B - fourthReciprocalMass A =
      ∑ z ∈ cutoff B \ cutoff A, (zeroMult z : ℝ) * ((z.re - 1 / 2)^4 / z.im) := by
  classical
  exact sub_eq_iff_eq_add.mpr (Finset.sum_sdiff (cutoff_mono hab)).symm

private theorem fourthReciprocal_step {A B : ℝ} (hA : 0 < A) (hab : A ≤ B) :
    fourthReciprocalMass B - fourthReciprocalMass A ≤ fourthMass B / A := by
  classical
  rw [fourthReciprocal_increment hab]
  unfold fourthMass realSum
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ z ∈ cutoff B \ cutoff A, (zeroMult z : ℝ) * (z.re - 1 / 2)^4 / A := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hB, hn⟩ := Finset.mem_sdiff.mp hz
      have hi : A < z.im := lt_of_not_ge fun hi =>
        hn (mem_cutoff.mpr ⟨(mem_cutoff.mp hB).1, (mem_cutoff.mp hB).2.1, hi⟩)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hA hi.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)

/-- Work in exponential height shells. Their successive contributions are
eventually bounded by a constant times the summable sequence (n+1)⁻². -/
theorem fourthReciprocalMass_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ T, fourthReciprocalMass T ≤ M := by
  classical
  obtain ⟨K, hK, hm⟩ := fourthMass_bound_log_sq
  let E (n : ℕ) := Real.exp (n : ℝ)
  let inc (n : ℕ) := fourthReciprocalMass (E (n+1)) - fourthReciprocalMass (E n)
  have hs (n : ℕ) : E n ≤ E (n+1) := Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ n)
  have hinc (n : ℕ) : 0 ≤ inc n := sub_nonneg.mpr (fourthReciprocal_mono (hs n))
  have htop : Tendsto (fun n : ℕ => E (n+1)) atTop atTop := by
    simpa [E, Nat.cast_add, Function.comp_def] using Real.tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let G (n : ℕ) := (K * Real.exp 1) * (1 / ((n : ℝ) + 1)^2)
  have hG : Summable G := by
    have hp := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    simpa [G, Nat.cast_add, Nat.cast_one] using hp.mul_left (K * Real.exp 1)
  have hbound : ∀ᶠ n : ℕ in atTop, inc n ≤ G n := by
    filter_upwards [htop.eventually hm] with n hn
    have he : E (n+1) = E n * Real.exp 1 := by simp [E, Real.exp_add]
    have hlog : Real.log (E (n+1)) = (n : ℝ) + 1 := by simp [E]
    have hEn : 0 < E n := Real.exp_pos _
    apply ((fourthReciprocal_step hEn (hs n)).trans (div_le_div_of_nonneg_right hn hEn.le)).trans_eq
    rw [hlog, he]
    dsimp [G]
    field_simp
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hbound
  have hi : Summable inc := (summable_nat_add_iff J).mp (Summable.of_nonneg_of_le
    (fun n => hinc (n+J)) (fun n => hJ _ (Nat.le_add_left J n)) ((summable_nat_add_iff J).mpr hG))
  let M := fourthReciprocalMass (E 0) + ∑' n, inc n
  refine ⟨max 0 M, le_max_left _ _, fun T => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge T
  have ht : T ≤ E n := hn.trans (by dsimp [E]; linarith [Real.add_one_le_exp (n : ℝ)])
  have he : ∀ k : ℕ, fourthReciprocalMass (E k) =
      fourthReciprocalMass (E 0) + ∑ j ∈ Finset.range k, inc j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      dsimp only [inc]
      ring
  apply (fourthReciprocal_mono ht).trans
  rw [he]
  apply le_trans _ (le_max_right 0 M)
  exact add_le_add le_rfl (hi.sum_le_tsum _ (fun j _ => hinc j))

/-- Absolute summability over all positive-height zeros, with each analytic
multiplicity in the coefficient. -/
theorem summable_quartic_div_ordinate :
    Summable (fun z : {ρ : ℂ // ρ ∈ cutoff ρ.im} =>
      (zeroMult z.1 : ℝ) * ((z.1.re - 1 / 2)^4 / z.1.im)) := by
  classical
  obtain ⟨M, _, hm⟩ := fourthReciprocalMass_bounded
  apply summable_of_sum_le (c := M) (fun z => mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (by positivity) (mem_cutoff.mp z.2).2.1.le))
  intro s
  let T := ∑ z ∈ s, |z.1.im|
  let emb := Function.Embedding.subtype (fun z : ℂ => z ∈ cutoff z.im)
  let w := fun z : ℂ => (zeroMult z : ℝ) * ((z.re - 1 / 2)^4 / z.im)
  have hs : s.map emb ⊆ cutoff T := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hzero, hpos, _⟩ := mem_cutoff.mp x.2
    exact mem_cutoff.mpr ⟨hzero, hpos, (le_abs_self _).trans
      (Finset.single_le_sum (fun z _ => abs_nonneg z.1.im) hx)⟩
  change (∑ x ∈ s, w (emb x)) ≤ M
  rw [← Finset.sum_map]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun z hz _ => mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (by positivity) (mem_cutoff.mp hz).2.1.le))).trans (hm T)

/-- The quadratic Fourier statistic with radius in the phase and with the
original ordinate cutoff, normalization and marks. -/
def radialQuadratic (T u : ℝ) : ℂ :=
  ∑ i : Copies T, (quadraticCopyMark T i : ℂ) * phase u (radius i.1.1)

theorem radialQuadratic_difference (T u : ℝ) :
    radialQuadratic T u - ((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T u 1 =
      ∑ i : Copies T, (quadraticCopyMark T i : ℂ) *
        (phase u (radius i.1.1) - phase u (copyOrdinate T i)) := by
  rw [radialQuadratic, normalized_quadratic_moment_eq_copies, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => (mul_sub _ _ _).symm)

theorem radialQuadratic_error_le {T : ℝ} (ht : 1 < T) (u : ℝ) :
    ‖radialQuadratic T u - ((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T u 1‖ ≤
      (Real.log T / T * |u| / 2) * fourthReciprocalMass T := by
  have hL := Real.log_pos ht
  have hT := zero_lt_one.trans ht
  rw [radialQuadratic_difference, fourthReciprocalMass, realSum_eq_copies, Finset.mul_sum]
  apply (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hi := (mem_cutoff.mp i.1.2).2.1
  have hm := quadraticCopyMark_nonneg ht.le i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  apply (mul_le_mul_of_nonneg_left (radial_phase_le_quadratic_decrement hi u) hm).trans_eq
  dsimp [quadraticCopyMark]
  ring

theorem radialQuadratic_error_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 < T → ∀ u : ℝ,
      ‖radialQuadratic T u - ((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T u 1‖ ≤
        C * (Real.log T * |u| / T) := by
  obtain ⟨M, hM, hm⟩ := fourthReciprocalMass_bounded
  refine ⟨M / 2, by positivity, ?_⟩
  intro T ht u
  have hT := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  exact ((radialQuadratic_error_le ht u).trans
    (mul_le_mul_of_nonneg_left (hm T) (by positivity))).trans_eq (by ring)

/-- At square-root-log frequency the radial and ordinate quadratic statistics
have the same limit. The transfer still concerns the original Landau and ordinate sums. -/
theorem sqrtLog_horizontal_transfer_iff_radial {c : ℝ} {u : ℝ → ℝ} (hc : c ≠ 0) (z : ℂ)
    (hu : Tendsto (fun T => u T / Real.sqrt (Real.log T)) atTop (𝓝 c)) :
    Tendsto (fun T => (landauSum T (u T) - ordinateSum T (u T)) / (T : ℂ))
        atTop (𝓝 (((c ^ 2 / 2 : ℝ) : ℂ) * z)) ↔
      Tendsto (fun T => radialQuadratic T (u T)) atTop (𝓝 z) := by
  rw [sqrtLog_horizontal_transfer_iff hc z hu]
  obtain ⟨C, hC, hbound⟩ := radialQuadratic_error_uniform
  have hlog : Tendsto (fun T : ℝ => (Real.log T)^2 / T) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    simp [Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]
  have hdiff : Tendsto (fun T => radialQuadratic T (u T) -
      ((Real.log T / T : ℝ) : ℂ) * evenHorizontalMoment T (u T) 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun T : ℝ =>
        (C * (|c| + 1)) * ((Real.log T)^2 / T)) atTop (𝓝 0) from by
      simpa using hlog.const_mul (C * (|c| + 1)))
    filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hu.abs.eventually_le_const (show |c| < |c|+1 by linarith)] with T ht hL hf
    have hT := zero_lt_one.trans ht
    have hl := Real.log_pos ht
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] at hf
    have hs : Real.sqrt (Real.log T) ≤ Real.log T := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hl.le, by nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hL)]⟩
    have hfreq := ((div_le_iff₀ (Real.sqrt_pos.mpr hl)).mp hf).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
    apply (hbound T ht (u T)).trans
    calc
      _ ≤ C * (Real.log T * ((|c| + 1) * Real.log T) / T) := by gcongr
      _ = _ := by ring
  constructor
  · intro h
    simpa using hdiff.add h
  · intro h
    simpa using h.sub hdiff

end RiemannResearch.Analysis.ActualRadialShortening
