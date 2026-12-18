/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ArithmeticKPZ
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform flat comparison for arithmetic growth

Source: The Critical Line, KPZ (§flat), Deficit (§bound), GRH (§family).
The arithmetic specialization takes RH explicitly. The prime specialization
also takes the bounded integrated explicit formula used in ArithmeticKPZ.
All stochastic kernel statements are pathwise. A kernel may already be
evaluated at any observation point. No uniform shape estimate in that point
is required for the finite-time differences.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.ArithmeticKPZ
open IntegratedThetaHeatTrace PrimePhasePassage.SharedArray IntegratedThetaPrimePassage

def MassBand (Z : ℝ → ℝ) (C : ℝ) : Prop := ∀ x, 1 ≤ Z x ∧ Z x ≤ C

variable {Z : ℝ → ℝ} {C t : ℝ} {K : ℝ → ℝ → ℝ}

theorem MassBand.pos (h : MassBand Z C) (x : ℝ) : 0 < Z x :=
  zero_lt_one.trans_le (h x).1

theorem MassBand.envelope (h : MassBand Z C) : Envelope Z 0 := by
  refine ⟨C, (h.pos 0).trans_le (h 0).2, fun x => ?_⟩
  simpa using h x

theorem MassBand.airy_flat (h : MassBand Z C) (hb : BddAbove (range (K t))) :
    airy Z K t - (⨆ x, K t x) ∈ Icc 0 (Real.log C) := by
  have hu (x : ℝ) : Real.log (Z x) + K t x ≤ Real.log C + (⨆ y, K t y) :=
    add_le_add (Real.log_le_log (h.pos x) (h x).2) (le_ciSup hb x)
  have hb' : BddAbove (range fun x => Real.log (Z x) + K t x) := by
    refine ⟨Real.log C + (⨆ y, K t y), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hu x
  refine ⟨sub_nonneg.mpr (ciSup_le fun x => ?_), sub_le_iff_le_add.mpr (ciSup_le hu)⟩
  exact (le_add_of_nonneg_left (Real.log_nonneg (h x).1)).trans (le_ciSup hb' x)

/-- The same sharp logarithmic loss for the heat integral. -/
theorem MassBand.kpz_flat (h : MassBand Z C) (hm : Measurable Z)
    (hi : Integrable (fun x => Real.exp (K t x))) :
    kpz Z K t - Real.log (∫ x, Real.exp (K t x)) ∈ Icc 0 (Real.log C) := by
  have hC := (h.pos 0).trans_le (h 0).2
  have hp : 0 < ∫ x, Real.exp (K t x) := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (K t x)).le) hi).2
    have hs : Function.support (fun x => Real.exp (K t x)) = univ :=
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [hs]
    simp
  have hu (x : ℝ) : Z x * Real.exp (K t x) ≤ C * Real.exp (K t x) :=
    mul_le_mul_of_nonneg_right (h x).2 (Real.exp_pos _).le
  have hz : Integrable (fun x => Z x * Real.exp (K t x)) := by
    apply (hi.const_mul C).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with x
    change ‖Z x * Real.exp (K t x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (h.pos x) (Real.exp_pos _))]
    exact hu x
  have hl : (∫ x, Real.exp (K t x)) ≤ ∫ x, Z x * Real.exp (K t x) :=
    integral_mono hi hz fun x => le_mul_of_one_le_left (Real.exp_pos _).le (h x).1
  have hh := integral_mono hz (hi.const_mul C) hu
  rw [integral_const_mul] at hh
  refine ⟨sub_nonneg.mpr (Real.log_le_log hp hl), sub_le_iff_le_add.mpr ?_⟩
  rw [← Real.log_mul hC.ne' hp.ne']
  exact Real.log_le_log (hp.trans_le hl) hh

/-- A moving tilt, observation point or family cutoff is allowed. The
normalization can be *any* divergent positive scale. -/
theorem flat_scaled {F G W : ℝ → ℝ} {B : ℝ}
    (h : ∀ᶠ s in atTop, F s - G s ∈ Icc 0 B) (hw : Tendsto W atTop atTop) :
    Tendsto (fun s => (F s - G s) / W s) atTop (𝓝 0) :=
  tendsto_bdd_div_atTop_nhds_zero (h.mono fun _ hs => hs.1) (h.mono fun _ hs => hs.2) hw

/-- Exact finite-time bounds, with no unspecified Gaussian constant. -/
theorem MassBand.parabolic (h : MassBand Z C) (hm : Measurable Z) (ht : 0 < t) :
    airy Z (fun s x => -(x^2/s)) t ∈ Icc 0 (Real.log C) ∧
    kpz Z (fun s x => -(x^2/s)) t - Real.log (Real.pi*t)/2 ∈ Icc 0 (Real.log C) := by
  let P : ℝ → ℝ → ℝ := fun s x => -(x^2/s)
  have hn (x : ℝ) : P t x ≤ 0 := by
    unfold P
    exact neg_nonpos.mpr (by positivity)
  have hb : BddAbove (range (P t)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hn x
  have hs : (⨆ x, P t x) = 0 := by
    refine le_antisymm (ciSup_le hn) ?_
    simpa [P] using le_ciSup hb 0
  have he : (fun x => Real.exp (P t x)) = (fun x : ℝ => Real.exp (-t⁻¹ * x^2)) := by
    funext x
    simp only [P, div_eq_mul_inv, neg_mul, mul_comm (t⁻¹)]
  have hi : Integrable (fun x => Real.exp (P t x)) := by
    rw [he]
    exact integrable_exp_neg_mul_sq (inv_pos.mpr ht)
  have hv : Real.log (∫ x, Real.exp (P t x)) = Real.log (Real.pi*t)/2 := by
    rw [he, integral_gaussian, div_inv_eq_mul, Real.log_sqrt (by positivity)]
  have ha := h.airy_flat (K := P) (t := t) hb
  have hk := h.kpz_flat (K := P) (t := t) hm hi
  rw [hs, sub_zero] at ha
  rw [hv] at hk
  exact ⟨ha, hk⟩

/-- Keep the sum of actual coefficient norms instead of bounding it by
twice the sum of real parts. -/
def spectralCost := ∑' ρ : ActualZero, ‖coefficient ρ‖

theorem spectralCost_summable : Summable (fun ρ : ActualZero => ‖coefficient ρ‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) coefficient_norm_le
    (coeffRe_summable.mul_left 2)

theorem spectrum_trace_RH (hr : RiemannHypothesis) {u : ℝ} (hu : 0 ≤ u) :
    ‖spectrum u‖ ≤ spectralCost ∧ |trace 0 u| ≤ spectralCost := by
  have hd := maximalDisplacement_eq_zero_iff_RH.mpr hr
  have hb (ρ : ActualZero) : ‖mode ρ u‖ ≤ ‖coefficient ρ‖ := by
    simp only [mode, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, center_re]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg ((actual_displacement_le ρ).trans hd.le) hu))
  refine ⟨tsum_of_norm_bounded spectralCost_summable.hasSum hb, ?_⟩
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded spectralCost_summable.hasSum
  intro ρ
  rw [Real.norm_eq_abs, ← mode_re]
  exact (Complex.abs_re_le_norm _).trans (hb ρ)

theorem tilt_band {F : ℝ → ℝ} {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, 0 ≤ u → F u ∈ Icc 0 B) : MassBand (tilt F c) (1+B) := by
  intro x
  obtain ⟨hl, hu⟩ := h |x| (abs_nonneg x)
  have he : Real.exp (-(c*|x|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (abs_nonneg x)))
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hl),
    add_le_add le_rfl ((mul_le_of_le_one_left hl he).trans hu)⟩

theorem zero_band_RH (hr : RiemannHypothesis) {c : ℝ} (hc : 0 ≤ c) :
    MassBand (zeroMass c) (1 + spectralCost) :=
  tilt_band hc fun _ hu => ⟨norm_nonneg _, (spectrum_trace_RH hr hu).1⟩

theorem prime_band_RH (hr : RiemannHypothesis) (hf : IntegratedPsiFormula) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ c : ℝ, 0 ≤ c → MassBand (primeMass c) (1 + (spectralCost + E)) := by
  obtain ⟨E, hE, he⟩ := prime_comparison hf
  refine ⟨E, hE, fun _ hc => tilt_band hc fun u hu => ⟨abs_nonneg _, ?_⟩⟩
  exact (he u hu).2.trans (add_le_add (spectrum_trace_RH hr hu).2 le_rfl)

theorem prime_parabolic_RH (hr : RiemannHypothesis) (hf : IntegratedPsiFormula) :
    ∃ C : ℝ, ∀ c t : ℝ, 0 ≤ c → 0 < t →
      airy (primeMass c) (fun s x => -(x^2/s)) t ∈ Icc 0 (Real.log C) ∧
      kpz (primeMass c) (fun s x => -(x^2/s)) t - Real.log (Real.pi*t)/2
        ∈ Icc 0 (Real.log C) := by
  obtain ⟨E, _, he⟩ := prime_band_RH hr hf
  exact ⟨1 + (spectralCost + E), fun c _ hc ht => (he c hc).parabolic (prime_measurable c) ht⟩

/-- A normalized family term is in [0,1]. Replacing any subset of terms
by zero permits arbitrary truncations, including spatially varying ones. -/
def familyMass (g : ℕ → ℝ → ℝ) (x : ℝ) :=
  1 + ∑' j : ℕ, (1/2 : ℝ) ^ j * (1/2) * g j x

theorem family_band {g : ℕ → ℝ → ℝ} (hg : ∀ j x, g j x ∈ Icc (0 : ℝ) 1) :
    MassBand (familyMass g) 2 := by
  let w (j : ℕ) := (1/2 : ℝ) ^ j * (1/2)
  have hw : HasSum w 1 := by
    have h := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).mul_right (1/2 : ℝ)
    norm_num at h
    exact h
  intro x
  have hn (j : ℕ) : 0 ≤ w j * g j x := mul_nonneg (by unfold w; positivity) (hg j x).1
  have hu (j : ℕ) : w j * g j x ≤ w j :=
    mul_le_of_le_one_right (by unfold w; positivity) (hg j x).2
  have hs := Summable.of_nonneg_of_le hn hu hw.summable
  have hh := hs.tsum_le_tsum hu hw.summable
  rw [hw.tsum_eq] at hh
  change 1 ≤ 1 + (∑' j, w j * g j x) ∧ 1 + (∑' j, w j * g j x) ≤ 2
  exact ⟨le_add_of_nonneg_right (tsum_nonneg hn), by linarith⟩

theorem flat_speed_transfer {F G : ℝ → ℝ} {B : ℝ}
    (h : ∀ᶠ s in atTop, F s - G s ∈ Icc 0 B) (hg : Speed G 0) : Speed F 0 := by
  have hd := flat_scaled h (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop)
  unfold Speed at hg ⊢
  simpa only [id_eq, sub_div, sub_add_cancel, zero_add] using hd.add hg

/-- The profile can be chosen again at each time, with no joint
measurability required. Both speeds are in the matched clock. -/
theorem varying_speeds {V : ℝ → ℝ → ℝ} (hv : ∀ s, MassBand (V s) C)
    (hm : ∀ s, Measurable (V s)) (hK : Shape K) (hk : ∀ s, Measurable (K s)) :
    Speed (fun s => airy (V s) K s) 0 ∧ Speed (fun s => kpz (V s) K s) 0 := by
  have he : Envelope (fun _ => 1) 0 := MassBand.envelope (C := 1) (fun _ => ⟨le_rfl, le_rfl⟩)
  have hp : Peaks (fun _ => 1) 0 := fun _ hp hlt => (not_lt_of_ge hp.le hlt).elim
  have ha := airy_speed le_rfl he hp hK
  have hh := kpz_speed le_rfl he hp hK measurable_const hk
  norm_num at ha hh
  constructor
  · refine flat_speed_transfer (G := airy (fun _ => 1) K) (B := Real.log C) ?_ ha
    filter_upwards [airy_bounded he hK] with s hb
    simp only [Real.log_one, zero_add] at hb
    simpa only [airy, Real.log_one, zero_add] using (hv s).airy_flat (K := K) (t := s) hb
  · refine flat_speed_transfer (G := kpz (fun _ => 1) K) (B := Real.log C) ?_ hh
    obtain ⟨_, _, hi⟩ := integral_bound he hK measurable_const hk
      (show (0 : ℝ)^2 / 4 < 1 by norm_num)
    filter_upwards [hi] with s hs
    have hsi := hs.1
    simp only [one_mul] at hsi
    simpa only [kpz, one_mul] using (hv s).kpz_flat (K := K) (t := s) (hm s) hsi

theorem family_speeds {g : ℝ → ℕ → ℝ → ℝ} (hg : ∀ s j x, g s j x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ s j, Measurable (g s j)) (hK : Shape K) (hk : ∀ s, Measurable (K s)) :
    Speed (fun s => airy (familyMass (g s)) K s) 0 ∧
    Speed (fun s => kpz (familyMass (g s)) K s) 0 := by
  refine varying_speeds (V := fun s => familyMass (g s)) (fun s => family_band (hg s)) ?_ hK hk
  intro s
  unfold familyMass
  exact measurable_const.add (Measurable.tsum fun j => measurable_const.mul (hm s j))

theorem linear_deficit {F : ℝ → ℝ} (h : Speed F 0) :
    Tendsto (fun s => (s/16 - F s) / s) atTop (𝓝 (1/16)) := by
  unfold Speed at h
  have hd := (show Tendsto (fun _ : ℝ => (1/16 : ℝ)) atTop (𝓝 (1/16)) from tendsto_const_nhds).sub h
  rw [sub_zero] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp

theorem prime_deficits_RH (hr : RiemannHypothesis) (hf : IntegratedPsiFormula)
    {c : ℝ → ℝ} (hc : ∀ s, 0 ≤ c s) (hK : Shape K) (hk : ∀ s, Measurable (K s)) :
    Tendsto (fun s => (s/16 - airy (primeMass (c s)) K s) / s) atTop (𝓝 (1/16)) ∧
    Tendsto (fun s => (s/16 - kpz (primeMass (c s)) K s) / s) atTop (𝓝 (1/16)) := by
  obtain ⟨_, _, he⟩ := prime_band_RH hr hf
  obtain ⟨ha, hh⟩ := varying_speeds (V := fun s => primeMass (c s))
    (fun s => he _ (hc s)) (fun s => prime_measurable _) hK hk
  exact ⟨linear_deficit ha, linear_deficit hh⟩

/-- On the physical heat clock, remove the deterministic drift. -/
theorem varying_physical_speed {V : ℝ → ℝ → ℝ} (hv : ∀ s, MassBand (V s) C)
    (hm : ∀ s, Measurable (V s)) (hK : Shape (centered K)) (hk : ∀ s, Measurable (K s)) :
    Speed (fun s => kpz (V s) K s + s/24) 0 ∧ Speed (fun s => kpz (V s) K s) (-1/24) := by
  have hmk : ∀ t, Measurable (centered K t) := fun t => (hk (t/2)).add measurable_const
  have hz := (varying_speeds (V := fun t => V (t/2)) (fun t => hv _)
    (fun t => hm _) hK hmk).2
  have ht : Tendsto (fun s : ℝ => 2*s) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  unfold Speed at hz
  have hl := (hz.comp ht).const_mul (2 : ℝ)
  rw [mul_zero] at hl
  have he : Envelope (fun _ => 1) 0 := MassBand.envelope (C := 1) (fun _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨_, _, hi⟩ := integral_bound he hK measurable_const hmk
    (show (0 : ℝ)^2 / 4 < 1 by norm_num)
  have hc : Speed (fun s => kpz (V s) K s + s/24) 0 := by
    refine hl.congr' ?_
    filter_upwards [ht.eventually hi, eventually_gt_atTop (0 : ℝ)] with s hi hs
    have hsi := hi.1
    simp only [one_mul] at hsi
    let f (x : ℝ) := V s x * Real.exp (centered K (2*s) x)
    have hfi : Integrable f := by
      apply (hsi.const_mul C).mono' ((hm s).mul (hmk (2*s)).exp).aestronglyMeasurable
      filter_upwards with x
      change ‖V s x * Real.exp (centered K (2*s) x)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos ((hv s).pos x) (Real.exp_pos _))]
      exact mul_le_mul_of_nonneg_right (hv s x).2 (Real.exp_pos _).le
    have hpos : 0 < ∫ x, f x := by
      have hnn : 0 ≤ f := fun x => (mul_pos ((hv s).pos x) (Real.exp_pos _)).le
      apply (integral_pos_iff_support_of_nonneg hnn hfi).2
      have heq : Function.support f = univ :=
        Set.eq_univ_of_forall fun x => (mul_pos ((hv s).pos x) (Real.exp_pos _)).ne'
      rw [heq]
      simp
    have heq : (∫ x, f x) = (∫ x, V s x * Real.exp (K s x))*Real.exp (s/24) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      unfold f centered
      rw [show 2*s/2 = s by ring, show 2*s/48 = s/24 by ring, Real.exp_add, mul_assoc]
    have hne : (∫ x, V s x * Real.exp (K s x)) ≠ 0 := by
      intro hzero
      rw [heq, hzero, zero_mul] at hpos
      exact lt_irrefl _ hpos
    change 2 * (kpz (V (2*s/2)) (centered K) (2*s) / (2*s)) = (kpz (V s) K s + s/24)/s
    rw [show 2*s/2 = s by ring]
    change 2 * (Real.log (∫ x, f x) / (2*s)) = _
    rw [heq, Real.log_mul hne (Real.exp_pos _).ne', Real.log_exp]
    unfold kpz
    field_simp
  refine ⟨hc, ?_⟩
  unfold Speed at hc ⊢
  have hh := hc.sub (show Tendsto (fun _ : ℝ => (1/24 : ℝ)) atTop (𝓝 (1/24))
    from tendsto_const_nhds)
  rw [zero_sub, ← neg_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp
  ring

/-- The least cost includes the constant contribution as a candidate. -/
def zeroCost (t : ℝ) (ρ : ActualZero) :=
  t * (1/16 - (max (displacement ρ) 0)^2/4)

theorem deficit_costs_RH (hr : RiemannHypothesis) (t : ℝ) :
    (Real.exp (-(t/16)) + ∑' ρ : ActualZero,
      ‖coefficient ρ‖ * Real.exp (-zeroCost t ρ)) =
        Real.exp (-(t/16)) * (1 + spectralCost) ∧
    sInf (insert (t/16) (range fun ρ : ActualZero =>
      zeroCost t ρ + Real.log (1 + (ρ : ℂ).im^2))) = t/16 := by
  have hd := maximalDisplacement_eq_zero_iff_RH.mpr hr
  have hq (ρ : ActualZero) : zeroCost t ρ = t/16 := by
    rw [zeroCost, max_eq_right ((actual_displacement_le ρ).trans hd.le)]
    ring
  constructor
  · simp only [hq]
    rw [(spectralCost_summable.hasSum.mul_right (Real.exp (-(t/16)))).tsum_eq]
    unfold spectralCost
    ring
  · apply IsLeast.csInf_eq
    refine ⟨mem_insert _ _, ?_⟩
    rintro _ (rfl | ⟨ρ, rfl⟩)
    · exact le_rfl
    dsimp only
    rw [hq]
    exact le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))

/-- Both physical speeds under varying tilt, for the actual profiles. -/
theorem physical_speeds_RH (hr : RiemannHypothesis)
    {c : ℝ → ℝ} (hc : ∀ s, 0 ≤ c s)
    (hK : Shape (centered K)) (hk : ∀ s, Measurable (K s)) :
    (Speed (fun s => kpz (zeroMass (c s)) K s + s/24) 0 ∧
      Speed (fun s => kpz (zeroMass (c s)) K s) (-1/24)) ∧
    (IntegratedPsiFormula →
      Speed (fun s => kpz (primeMass (c s)) K s + s/24) 0 ∧
      Speed (fun s => kpz (primeMass (c s)) K s) (-1/24)) := by
  refine ⟨varying_physical_speed (V := fun s => zeroMass (c s))
    (fun s => zero_band_RH hr (hc s)) (fun s => measurable_zeroMass _) hK hk, ?_⟩
  intro hf
  obtain ⟨_, _, he⟩ := prime_band_RH hr hf
  exact varying_physical_speed (V := fun s => primeMass (c s))
    (fun s => he _ (hc s)) (fun s => prime_measurable _) hK hk

end RiemannResearch.Analysis.ArithmeticKPZ
