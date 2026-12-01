/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Radial shortening measured at two frequencies

Projecting a zero onto the critical line changes its distance from the point
one half. We retain every actual occurrence in a positive phase-difference
cost weighted by the reflected exponential pair. Two frequencies one unit
apart detect each off-line occurrence uniformly in the observation frequency.
The resulting cofinal small-cost condition at unbounded slopes is equivalent
to RH. The estimates of this cost on finite slope bands are a separate
analytic problem.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.ActualRadialShortening
open ActualZeroOrdinate ZeroOrdinate MontgomeryFormFactor

/-- Euclidean radius about the point one half, in real coordinates. -/
def radius (ρ : ℂ) : ℝ := Real.sqrt (ρ.im ^ 2 + (ρ.re - 1 / 2) ^ 2)

/-- Change in radius upon projection to the critical line at positive height. -/
def shortening (ρ : ℂ) : ℝ := radius ρ - ρ.im

theorem radius_sq (ρ : ℂ) : radius ρ ^ 2 = ρ.im ^ 2 + (ρ.re - 1 / 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem shortening_mul (ρ : ℂ) :
    shortening ρ * (radius ρ + ρ.im) = (ρ.re - 1 / 2) ^ 2 := by
  unfold shortening
  nlinarith [radius_sq ρ]

theorem shortening_threshold_iff (ρ : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (ρ.im ^ 2 + a ^ 2) - ρ.im ≤ shortening ρ ↔ a ≤ |ρ.re - 1 / 2| := by
  rw [shortening,sub_le_sub_iff_right,radius,Real.sqrt_le_sqrt_iff (by positivity)]
  constructor
  · intro h
    by_contra! hlt
    nlinarith [sq_abs (ρ.re - 1 / 2),abs_nonneg (ρ.re - 1 / 2),
      mul_pos (sub_pos.mpr hlt) (show 0 < a + |ρ.re - 1 / 2| by linarith [abs_nonneg (ρ.re - 1 / 2)])]
  · intro h
    nlinarith [sq_abs (ρ.re - 1 / 2), mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ |ρ.re - 1 / 2| + a by positivity)]

theorem radial_inclusive_count (T : ℝ) {a : ℝ} (ha : 0 < a) :
    realSum T (fun ρ => if Real.sqrt (ρ.im ^ 2 + a ^ 2) - ρ.im ≤ shortening ρ
      then 1 else 0) = 2 * rightInclusiveCount T (1 / 2 + a) := by
  let f := fun ρ : ℂ => if 1 / 2 + a ≤ ρ.re then (1 : ℝ) else 0
  have heq (ρ : ℂ) : (if Real.sqrt (ρ.im ^ 2 + a ^ 2)-ρ.im ≤ shortening ρ then (1:ℝ) else 0)
      = f ρ + f (reflect ρ) := by
    simp only [shortening_threshold_iff ρ ha.le]
    dsimp only [f]
    rw [reflect_re]
    by_cases h : 1 / 2 + a ≤ ρ.re
    · rw [if_pos h, if_neg (show ¬1 / 2 + a ≤ 1 - ρ.re by linarith)]
      rw [if_pos (by linarith [le_abs_self (ρ.re - 1 / 2)] : a ≤ |ρ.re - 1 / 2|)]
      norm_num
    · rw [if_neg h]
      by_cases h' : 1 / 2 + a ≤ 1 - ρ.re
      · rw [if_pos h', if_pos (by linarith [neg_le_abs (ρ.re - 1 / 2)] : a ≤ |ρ.re - 1 / 2|)]
        norm_num
      · rw [if_neg h', if_neg (not_le.mpr (abs_lt.mpr ⟨by linarith,by linarith⟩))]
        norm_num
  simp_rw [heq]
  rw [realSum_add,realSum_reflect]
  change realSum T f + realSum T f = 2 * realSum T f
  ring

theorem shortening_pos_lt_half {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H)
    (hoff : ρ.re ≠ 1 / 2) : 0 < shortening ρ ∧ shortening ρ < 1 / 2 := by
  have hg := (mem_cutoff.mp hρ).2.1
  have hr : 0 ≤ radius ρ := Real.sqrt_nonneg _
  have hd := displacement_lt_half hρ
  have hdn := abs_nonneg (ρ.re - 1 / 2)
  have hds := sq_pos_of_ne_zero (sub_ne_zero.mpr hoff)
  have hs := radius_sq ρ
  have hu : radius ρ ≤ ρ.im + |ρ.re - 1 / 2| := by
    by_contra! h
    nlinarith [sq_abs (ρ.re - 1 / 2), mul_pos (sub_pos.mpr h)
      (show 0 < radius ρ + (ρ.im + |ρ.re - 1 / 2|) by linarith),
      mul_nonneg hg.le hdn]
  have hl : 0 < shortening ρ := by
    have he := shortening_mul ρ
    exact (pos_of_mul_pos_left (he.symm ▸ hds) (by linarith : 0 ≤ radius ρ + ρ.im))
  exact ⟨hl,by unfold shortening; linarith⟩

/-- Exact phase factor lost by radial projection. -/
theorem radial_phase_defect (u : ℝ) (ρ : ℂ) :
    ‖phase u (radius ρ) - phase u ρ.im‖ = ‖phase u (shortening ρ) - 1‖ := by
  have he : phase u (radius ρ) = phase u ρ.im * phase u (shortening ρ) := by
    unfold phase shortening
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,← mul_sub_one, norm_mul,phase_norm,one_mul]

/-- Two adjacent angular frequencies always see at least half the unit-frequency defect. -/
theorem two_frequency_phase_lower (u h : ℝ) :
    ‖phase 1 h - 1‖ / 2 ≤ max ‖phase u h - 1‖ ‖phase (u - 1) h - 1‖ := by
  have he : phase u h = phase (u - 1) h * phase 1 h := by
    simpa only [sub_add_cancel] using phase_add (u - 1) 1 h
  have hd : ‖phase u h - phase (u - 1) h‖ = ‖phase 1 h - 1‖ := by
    rw [he, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  have ht := norm_sub_le (phase u h - 1) (phase (u - 1) h - 1)
  rw [sub_sub_sub_cancel_right,hd] at ht
  linarith [le_max_left ‖phase u h - 1‖ ‖phase (u - 1) h - 1‖,
    le_max_right ‖phase u h - 1‖ ‖phase (u - 1) h - 1‖]

theorem unit_phase_defect_pos {h : ℝ} (hl : 0 < h) (hu : h < 1 / 2) :
    0 < ‖phase 1 h - 1‖ := by
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  intro he
  have hi := congrArg Complex.im he
  apply (Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_gt_three])).ne'
  simpa [phase, Complex.exp_im] using hi

/-- Unnormalized positive radial cost, with the original analytic multiplicities. -/
def radialCost (T u : ℝ) : ℝ := realSum T (fun ρ =>
  Real.cosh (u * |ρ.re - 1 / 2|) * ‖phase u (radius ρ) - phase u ρ.im‖)

private theorem summand_le_cost {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T) (u : ℝ) :
    Real.cosh (u * |ρ.re - 1 / 2|) * ‖phase u (shortening ρ) - 1‖ ≤ radialCost T u := by
  let f := fun z : ℂ => Real.cosh (u * |z.re-1 / 2|) * ‖phase u (radius z) - phase u z.im‖
  have hf (z : ℂ) : 0 ≤ f z := mul_nonneg (Real.cosh_pos _).le (norm_nonneg _)
  rw [← radial_phase_defect]
  change f ρ ≤ ∑ z ∈ cutoff T, (zeroMult z : ℝ) * f z
  calc
    f ρ ≤ (zeroMult ρ : ℝ) * f ρ := le_mul_of_one_le_left (hf _)
      (by exact_mod_cast multiplicity_pos hρ)
    _ ≤ ∑ z ∈ cutoff T, (zeroMult z : ℝ) * f z := by
      have hx : ∀ z ∈ cutoff T, 0 ≤ (zeroMult z : ℝ) * f z :=
        fun z _ => mul_nonneg (Nat.cast_nonneg _) (hf z)
      exact Finset.single_le_sum hx hρ

theorem two_frequency_cost_lower {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T) (u : ℝ) :
    Real.exp ((u - 1)*|ρ.re - 1 / 2|) / 4 * ‖phase 1 (shortening ρ) - 1‖ ≤
      max (radialCost T u) (radialCost T (u - 1)) := by
  let d := |ρ.re - 1 / 2|
  let h := shortening ρ
  let a := ‖phase u h - 1‖
  let b := ‖phase (u - 1) h - 1‖
  let E := Real.exp ((u - 1) * d) / 2
  have hd : 0 ≤ d := abs_nonneg _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcos (v : ℝ) (hv : u - 1 ≤ v) : E ≤ Real.cosh (v * d) := by
    rw [Real.cosh_eq]
    dsimp only [E]
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv hd),Real.exp_pos (-(v * d))]
  have ha : E * a ≤ radialCost T u :=
    (mul_le_mul_of_nonneg_right (hcos u (by linarith)) (norm_nonneg _)).trans
      (summand_le_cost hρ u)
  have hb : E * b ≤ radialCost T (u - 1) :=
    (mul_le_mul_of_nonneg_right (hcos _ le_rfl) (norm_nonneg _)).trans
      (summand_le_cost hρ _)
  have hm : E * max a b ≤ max (radialCost T u) (radialCost T (u - 1)) := by
    rcases le_total a b with hab|hab
    · rw [max_eq_right hab]; exact hb.trans (le_max_right _ _)
    · rw [max_eq_left hab]; exact ha.trans (le_max_left _ _)
  have hphase : ‖phase 1 h - 1‖ / 2 ≤ max a b := two_frequency_phase_lower u h
  have hz := (mul_le_mul_of_nonneg_left hphase hE).trans hm
  dsimp only [E, h, d] at hz
  linarith only [hz]

/-- The two positive radial costs at any fixed height expose exactly whether
that cutoff contains an off-line occurrence. -/
theorem two_frequency_cost_zero_iff (T u : ℝ) :
    max (radialCost T u) (radialCost T (u - 1)) = 0 ↔ ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  constructor
  · intro hz ρ hρ
    by_contra hoff
    have hh := shortening_pos_lt_half hρ hoff
    have hp := unit_phase_defect_pos hh.1 hh.2
    have hpos : 0 < Real.exp ((u - 1)*|ρ.re - 1 / 2|) / 4 * ‖phase 1 (shortening ρ) - 1‖ :=
      mul_pos (div_pos (Real.exp_pos _) (by norm_num)) hp
    have hle := two_frequency_cost_lower hρ u
    rw [hz] at hle
    exact (not_lt_of_ge hle) hpos
  · intro hall
    have hzero (v : ℝ) : radialCost T v = 0 := by
      unfold radialCost realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      have hr : radius ρ = ρ.im := by
        rw [radius, hall ρ hρ]
        simp [Real.sqrt_sq ((mem_cutoff.mp hρ).2.1.le)]
      simp [hr]
    rw [hzero,hzero,max_self]

/-- A fixed off-line occurrence persists at every higher cutoff at slopes with θd ≥ 1. -/
theorem persistent_radial_cost {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H) (hoff : ρ.re ≠ 1 / 2)
    {θ : ℝ} (hθ : 1 ≤ θ * |ρ.re - 1 / 2|) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 1 ≤ T → ρ.im ≤ T →
      c * T ≤ max (radialCost T (θ * Real.log T)) (radialCost T (θ * Real.log T - 1)) := by
  let d := |ρ.re - 1 / 2|
  let C := ‖phase 1 (shortening ρ) - 1‖
  have hs := shortening_pos_lt_half hρ hoff
  have hC : 0 < C := unit_phase_defect_pos hs.1 hs.2
  refine ⟨Real.exp (-d) / 4 * C,by positivity,?_⟩
  intro T hT hi
  have ht : ρ ∈ cutoff T := mem_cutoff.mpr ⟨(mem_cutoff.mp hρ).1,(mem_cutoff.mp hρ).2.1,hi⟩
  have hex : T * Real.exp (-d) ≤ Real.exp ((θ * Real.log T - 1) * d) := by
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hT)] at ⊢
    conv_lhs => rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [Real.log_exp]
    have hslope : 1 ≤ θ*d := hθ
    nlinarith [mul_nonneg (sub_nonneg.mpr hslope) (Real.log_nonneg hT)]
  have hz := (mul_le_mul_of_nonneg_right hex hC.le)
  have hb := two_frequency_cost_lower ht (θ*Real.log T)
  change Real.exp ((θ * Real.log T - 1) * d) / 4 * C ≤ _ at hb
  linarith only [hb,hz]

/-- RH is equivalent to arbitrarily small two-frequency costs at cofinal heights
for an unbounded set of positive slopes. -/
theorem riemannHypothesis_iff_unbounded_radial_cost :
    RiemannHypothesis ↔ ∀ A : ℝ, ∃ θ : ℝ, A ≤ θ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ 1 ≤ T ∧
        max (radialCost T (θ * Real.log T)) (radialCost T (θ * Real.log T - 1)) < ε * T := by
  have hcrit := cofinal_fejer_critical_line_iff_RH.symm.trans cofinal_fejer_critical_line_iff
  constructor
  · intro h A
    refine ⟨A,le_rfl,?_⟩
    intro ε he H
    let T := max 1 H
    have hT : 1 ≤ T := le_max_left _ _
    refine ⟨T, le_max_right _ _, hT, ?_⟩
    rw [(two_frequency_cost_zero_iff T (A * Real.log T)).mpr ((hcrit.mp h) T)]
    exact mul_pos he (zero_lt_one.trans_le hT)
  · intro h
    apply hcrit.mpr
    intro H ρ hρ
    by_contra hoff
    have hd := abs_pos.mpr (sub_ne_zero.mpr hoff)
    obtain ⟨θ,hθ,hh⟩ := h (1 / |ρ.re - 1 / 2|)
    obtain ⟨c,hc,hpersist⟩ := persistent_radial_cost hρ hoff ((div_le_iff₀ hd).mp hθ)
    obtain ⟨T,hi,hT,ht⟩ := hh c hc ρ.im
    exact (not_lt_of_ge (hpersist T hT hi)) ht

/-- Exact unit-frequency chord length for a positive off-line occurrence. -/
theorem unit_phase_defect_eq_sin {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H)
    (hoff : ρ.re ≠ 1 / 2) :
    ‖phase 1 (shortening ρ) - 1‖ = 2 * Real.sin (shortening ρ / 2) := by
  obtain ⟨hl, hu⟩ := shortening_pos_lt_half hρ hoff
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < shortening ρ / 2 by linarith)
    (show shortening ρ / 2 < Real.pi by linarith [Real.pi_gt_three])
  simp [phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, abs_of_pos hs]

/-- The two normalized observations retain the contribution of each fixed off-line
zero at every slope, including slopes below its detection threshold. -/
theorem normalized_two_frequency_lower {T : ℝ} (hT : 0 < T) {ρ : ℂ}
    (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1 / 2) (θ : ℝ) :
    Real.exp (-|ρ.re - 1 / 2|) * Real.sin (shortening ρ / 2) / 2 *
        T ^ (θ * |ρ.re - 1 / 2| - 1) ≤
      max (radialCost T (θ * Real.log T)) (radialCost T (θ * Real.log T - 1)) / T := by
  apply (le_div_iff₀ hT).2
  have h := two_frequency_cost_lower hρ (θ * Real.log T)
  rw [unit_phase_defect_eq_sin hρ hoff] at h
  calc
    _ = Real.exp ((θ * Real.log T - 1) * |ρ.re - 1 / 2|) / 4 *
        (2 * Real.sin (shortening ρ / 2)) := by
      rw [Real.rpow_sub hT, Real.rpow_one, Real.rpow_def_of_pos hT]
      rw [show (θ * Real.log T - 1) * |ρ.re - 1 / 2| =
          -|ρ.re - 1 / 2| + Real.log T * (θ * |ρ.re - 1 / 2|) by ring, Real.exp_add]
      field_simp
      <;> ring
    _ ≤ _ := h

/-- Positive upper bound retaining the exponential mark and the inverse ordinate. -/
theorem radialCost_le_weighted_inverse_height (T u : ℝ) :
    radialCost T u ≤ realSum T (fun ρ =>
      Real.cosh (u * |ρ.re - 1 / 2|) * (|u| * (ρ.re - 1 / 2) ^ 2 / (2 * ρ.im))) := by
  apply realSum_mono
  intro ρ hρ
  apply mul_le_mul_of_nonneg_left _ (Real.cosh_pos _).le
  have hg := (mem_cutoff.mp hρ).2.1
  have hr : ρ.im ≤ radius ρ := by
    rw [radius, Real.le_sqrt hg.le (by positivity)]
    nlinarith [sq_nonneg (ρ.re - 1 / 2)]
  have hh : 0 ≤ shortening ρ := sub_nonneg.mpr hr
  have hd : shortening ρ * (2 * ρ.im) ≤ (ρ.re - 1 / 2) ^ 2 := by
    rw [← shortening_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hh
  rw [radial_phase_defect]
  calc
    _ ≤ |u| * shortening ρ := by
      simpa [phase, mul_comm _ Complex.I, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
        using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * shortening ρ))
    _ ≤ _ := (le_div_iff₀ (by positivity)).2 (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg _))


/-- Supremum of the normalized positive cost over the closed frequency band. -/
def radialBandCost (T U : ℝ) : ℝ :=
  sSup {c : ℝ | ∃ u : ℝ, |u| ≤ U ∧ c = radialCost T u / T}

theorem radialBandCost_le {T U B : ℝ} (hU : 0 ≤ U)
    (h : ∀ u : ℝ, |u| ≤ U → radialCost T u / T ≤ B) : radialBandCost T U ≤ B := by
  let S := {c : ℝ | ∃ u : ℝ, |u| ≤ U ∧ c = radialCost T u / T}
  have hne : S.Nonempty := ⟨radialCost T 0 / T, 0, by simpa using hU, rfl⟩
  exact csSup_le hne (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

theorem radialCost_nonneg (T u : ℝ) : 0 ≤ radialCost T u := by
  unfold radialCost realSum
  exact Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _))

theorem radialCost_eq_zero_of_rh (h : RiemannHypothesis) (T u : ℝ) :
    radialCost T u = 0 := by
  have hall := (cofinal_fejer_critical_line_iff_RH.symm.trans
    cofinal_fejer_critical_line_iff).mp h
  have hz := (two_frequency_cost_zero_iff T u).mpr (hall T)
  exact le_antisymm ((le_max_left _ _).trans hz.le) (radialCost_nonneg T u)

/-- In the last period below U there is an exact antipodal phase. -/
theorem exists_odd_pi_frequency {b : ℝ} (hb : 0 < b) (U : ℝ) :
    ∃ (v : ℝ) (k : ℤ), U - 2 * Real.pi / b < v ∧ v ≤ U ∧
      v * b = (2 * (k : ℝ) + 1) * Real.pi ∧ phase v b = -1 := by
  let x := (U * b - Real.pi) / (2 * Real.pi)
  let k : ℤ := ⌊x⌋
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlo : (k : ℝ) * (2 * Real.pi) ≤ U * b - Real.pi :=
    (le_div_iff₀ hpi).mp (Int.floor_le x)
  have hhi : U * b - Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one x)
  let v := ((2 * (k : ℝ) + 1) * Real.pi) / b
  have he : v * b = (2 * (k : ℝ) + 1) * Real.pi := div_mul_cancel₀ _ hb.ne'
  refine ⟨v, k, ?_, (div_le_iff₀ hb).mpr (by linarith), he, ?_⟩
  · apply (lt_div_iff₀ hb).mpr
    rw [sub_mul, div_mul_cancel₀ _ hb.ne']
    linarith
  · unfold phase
    rw [he]
    calc
      _ = Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (Real.pi : ℂ) * Complex.I) := by
        congr 1
        push_cast
        ring
      _ = -1 := by
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- Exact antipodal detection of an individual zero in the last period. -/
theorem exists_frequency_radial_lower {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T)
    (hoff : ρ.re ≠ 1 / 2) {U : ℝ} (hU : 2 * Real.pi / shortening ρ ≤ U) :
    ∃ v : ℝ, |v| ≤ U ∧
      Real.exp ((U - 2 * Real.pi / shortening ρ) * |ρ.re - 1 / 2|) ≤ radialCost T v := by
  obtain ⟨v, k, hlo, hhi, _, hp⟩ := exists_odd_pi_frequency (shortening_pos_lt_half hz hoff).1 U
  refine ⟨v, by rwa [abs_of_nonneg (by linarith : 0 ≤ v)], ?_⟩
  have hc := summand_le_cost hz v
  rw [hp, show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num, norm_neg] at hc
  norm_num at hc
  rw [Real.cosh_eq] at hc
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlo.le (abs_nonneg _))).trans
    (by linarith [Real.exp_pos (-(v * |ρ.re - 1 / 2|))])

end RiemannResearch.Analysis.ActualRadialShortening
