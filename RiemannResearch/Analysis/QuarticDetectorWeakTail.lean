/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# The logarithmic cost of a quartic detector under weak square tails

Layer cake with the variable ‖F‖² leaves the kernel 2/(1+t²).
The elementary half-line integral gives the constant π. The detector application
uses the gap and smoothed Perron shift in `INGHAM_DYADIC_ONE_LOG_20261125.md`.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace RiemannResearch.Analysis

/-- A weak square-tail coefficient controls the full logarithmic fourth-power cost.
There is no finiteness assumption on the underlying measure. -/
theorem lintegral_quartic_log_of_weak_square_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F : α → ℂ} (hF : AEMeasurable F μ) {A : ℝ} (hA : 0 ≤ A)
    (htail : ∀ z : ℝ, 0 < z → μ {w | z < ‖F w‖} ≤ ENNReal.ofReal (A / z ^ 2)) :
    ∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖F w‖ ^ 4)) ∂μ ≤ ENNReal.ofReal (Real.pi * A) := by
  let g : ℝ → ℝ := fun t => 2 * (t / (1 + t ^ 2))
  have hcont : Continuous g := by
    dsimp [g]
    exact continuous_const.mul (continuous_id.div (by fun_prop) (fun t => by positivity))
  have hprim (z : ℝ) : (∫ t in 0..z, g t) = Real.log (1 + z ^ 2) := by
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ 2)) (g x) x := by
      convert (((hasDerivAt_pow 2 x).const_add (1 : ℝ)).log (by dsimp; positivity)) using 1 <;>
        dsimp [g] <;> ring
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hcont.intervalIntegrable 0 z))
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    dsimp [g]
    positivity
  have hweak (t : ℝ) (ht : 0 < t) :
      μ {w | t < ‖F w‖ ^ 2} ≤ ENNReal.ofReal (A / t) := by
    have hsub : {w | t < ‖F w‖ ^ 2} ⊆ {w | Real.sqrt t < ‖F w‖} := by
      intro w hw
      change t < ‖F w‖ ^ 2 at hw
      change Real.sqrt t < ‖F w‖
      by_contra! h
      exact (not_le_of_gt hw) ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt ht.le))
    simpa only [Real.sq_sqrt ht.le] using
      (measure_mono hsub).trans (htail (Real.sqrt t) (Real.sqrt_pos.2 ht))
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul (f := fun w => ‖F w‖ ^ 2)
    (g := g) μ (.of_forall fun _ => sq_nonneg _) (by fun_prop)
    (fun t _ => hcont.intervalIntegrable 0 t) hnn
  have hkernel : IntegrableOn (fun t : ℝ => (2 * A) * (1 + t ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul (2 * A)).integrableOn
  have hkernel_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => (2 * A) * (1 + t ^ 2)⁻¹) :=
    .of_forall fun t => by dsimp; positivity
  calc
    _ = ∫⁻ w, ENNReal.ofReal (∫ t in 0..‖F w‖ ^ 2, g t) ∂μ := by
      apply lintegral_congr
      intro w
      rw [hprim, ← pow_mul]
    _ = _ := hlayer
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 * A) * (1 + t ^ 2)⁻¹) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      calc
        _ ≤ ENNReal.ofReal (A / t) * ENNReal.ofReal (g t) :=
          mul_le_mul (hweak t ht') le_rfl zero_le zero_le
        _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg hA ht'.le)]
          congr 1
          dsimp [g]
          field_simp [ht'.ne']
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (2 * A) * (1 + t ^ 2)⁻¹) :=
      (ofReal_integral_eq_lintegral_ofReal hkernel hkernel_nn).symm
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
      congr 1
      ring

/-- Real integral version for the quartic detector majorant. -/
theorem integral_quartic_log_of_weak_square_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F : α → ℂ} (hF : AEMeasurable F μ) {A : ℝ} (hA : 0 ≤ A)
    (htail : ∀ z : ℝ, 0 < z → μ {w | z < ‖F w‖} ≤ ENNReal.ofReal (A / z ^ 2)) :
    ∫ w, Real.log (1 + ‖F w‖ ^ 4) ∂μ ≤ Real.pi * A := by
  have h := lintegral_quartic_log_of_weak_square_tail μ hF hA htail
  have hm : AEMeasurable (fun w => Real.log (1 + ‖F w‖ ^ 4)) μ := by fun_prop
  have hnn : 0 ≤ᵐ[μ] (fun w => Real.log (1 + ‖F w‖ ^ 4)) :=
    .of_forall fun w => Real.log_nonneg (by nlinarith [sq_nonneg (‖F w‖ ^ 2)])
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hA)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- An integrable large-amplitude remainder can be paid for linearly.
The weak-square part is kept at its original amplitude. -/
theorem quartic_log_add_le (z w : ℂ) :
    Real.log (1 + ‖z + w‖ ^ 4) ≤ Real.log (1 + ‖z‖ ^ 4) + 4 * ‖w‖ := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t ^ 4)
  let D : ℝ → ℝ := fun t => 4 * t ^ 3 / (1 + t ^ 4)
  have hder (t : ℝ) : HasDerivAt f (D t) t := by
    convert (((hasDerivAt_pow 4 t).const_add (1 : ℝ)).log (by dsimp; positivity)) using 1 <;>
      dsimp [f, D]
  have hb (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖D t‖ ≤ 4 := by
    have ht0 : 0 ≤ t := ht
    have h3 : t ^ 3 ≤ 1 + t ^ 4 := by
      by_cases h : t ≤ 1
      · have hh := pow_le_pow_left₀ ht0 h 3
        norm_num at hh
        linarith [show 0 ≤ t ^ 4 by positivity]
      · have hh : 0 ≤ t ^ 3 * (t - 1) := mul_nonneg (by positivity) (by linarith)
        nlinarith only [hh]
    dsimp [D]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := D) (fun t (_ : t ∈ Ici (0 : ℝ)) => (hder t).hasDerivWithinAt)
    hb (convex_Ici (0 : ℝ)) (show ‖z‖ ∈ Ici (0 : ℝ) from norm_nonneg _)
    (show ‖z + w‖ ∈ Ici (0 : ℝ) from norm_nonneg _)
  have hd : ‖‖z + w‖ - ‖z‖‖ ≤ ‖w‖ := by
    rw [Real.norm_eq_abs]
    simpa using abs_norm_sub_norm_le (z + w) z
  have hleft : f ‖z + w‖ - f ‖z‖ ≤ ‖f ‖z + w‖ - f ‖z‖‖ := le_abs_self _
  change f ‖z + w‖ ≤ f ‖z‖ + 4 * ‖w‖
  linarith

private theorem capped_excess_integral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {K Z A : ℝ} (hK : 0 < K) (hKZ : K ≤ Z) (hA : 0 ≤ A)
    (hweak : ∀ z ∈ Icc K Z, μ.real {x | z < f x} ≤ A / z ^ 2) :
    (∫ x, max (min (f x) Z - K) 0 ∂μ) ≤ A / K := by
  let e : α → ℝ := fun x => max (min (f x) Z - K) 0
  have he0 (x) : 0 ≤ e x := le_max_right _ _
  have hei : Integrable e μ := by
    apply (integrable_const (Z - K)).mono' (by dsimp [e]; fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (he0 x)]
    exact max_le (sub_le_sub_right (min_le_right _ _) _) (sub_nonneg.mpr hKZ)
  let k : ℝ → ℝ := fun t => A / (t + K) ^ 2
  have hki : IntegrableOn k (Ioi 0) := by
    have h := (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := 0) (m := K)
      (by norm_num) (by linarith)).const_mul A
    change IntegrableOn (fun t : ℝ => A * (t + K) ^ (-2 : ℝ)) (Ioi 0) at h
    apply h.congr_fun _ measurableSet_Ioi
    intro t ht
    change A * (t + K) ^ (-2 : ℝ) = A / (t + K) ^ 2
    rw [Real.rpow_neg (by linarith only [mem_Ioi.mp ht, hK] : 0 ≤ t + K), Real.rpow_two, div_eq_mul_inv]
  have hlim : Tendsto (fun t : ℝ => -A / (t + K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ K tendsto_id)
  have hder (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivAt (fun x : ℝ => -A / (x + K)) (k t) t := by
    have hn : t + K ≠ 0 := (add_pos_of_nonneg_of_pos ht hK).ne'
    simpa [k, id, Pi.div_def] using
      (hasDerivAt_const t (-A)).div ((hasDerivAt_id t).add_const K) hn
  have hk := integral_Ioi_of_hasDerivAt_of_tendsto' hder hki hlim
  change (∫ x, e x ∂μ) ≤ _
  rw [hei.integral_eq_integral_meas_lt (.of_forall he0)]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), k t := by
      apply integral_mono_of_nonneg (.of_forall fun _ => ENNReal.toReal_nonneg) hki
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      by_cases hz : t + K ≤ Z
      · apply le_trans (measureReal_mono (s₂ := {x | t + K < f x}) ?_)
          (hweak (t + K) ⟨by linarith, hz⟩)
        intro x hx
        change t < max (min (f x) Z - K) 0 at hx
        have hh : t < min (f x) Z - K := (lt_max_iff.mp hx).resolve_right (not_lt.mpr ht0.le)
        change t + K < f x
        linarith only [hh, min_le_left (f x) Z]
      · have hempty : {x | t < e x} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          change t < max (min (f x) Z - K) 0 at hx
          rcases lt_max_iff.mp hx with hh | hh
          · linarith only [hh, min_le_right (f x) Z, lt_of_not_ge hz]
          · linarith only [ht0, hh]
        change (μ {x | t < e x}).toReal ≤ k t
        rw [hempty, measure_empty, ENNReal.toReal_zero]
        exact div_nonneg hA (sq_nonneg _)
    _ = A / K := by simpa only [zero_add, neg_div, zero_sub, neg_neg] using hk

/-- With finite weak-square data on [K,Z], the large first moment is bounded
by a clipped layer-cake integral and a majorant above any further level Y. -/
theorem firstMoment_tail_of_capped_weak_square {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f m : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hm : Integrable m μ) (hm0 : ∀ x, 0 ≤ m x)
    {K Z Y A : ℝ} (hK : 0 < K) (hKZ : K ≤ Z) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    (hlarge : ∀ x, Y < f x → f x ≤ m x)
    (hweak : ∀ z ∈ Icc K Z, μ.real {x | z < f x} ≤ A / z ^ 2) :
    (∫ x in {x | K < f x}, f x ∂μ) ≤ 2 * A / K + A / Z ^ 2 * Y + ∫ x, m x ∂μ := by
  let E (z : ℝ) := {x | z < f x}
  have hE (z : ℝ) : MeasurableSet (E z) := measurableSet_lt measurable_const hf
  let e (x : α) := max (min (f x) Z - K) 0
  have he0 (x) : 0 ≤ e x := le_max_right _ _
  have hei : Integrable e μ := by
    apply (integrable_const (Z - K)).mono' (by dsimp [e]; fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (he0 x)]
    exact max_le (sub_le_sub_right (min_le_right _ _) _) (sub_nonneg.mpr hKZ)
  have he := capped_excess_integral_le μ hf hK hKZ hA hweak
  let lo := (E K).indicator (fun _ : α => K)
  let hi := (E Z).indicator (fun _ : α => Y)
  have hlo : Integrable lo μ := (integrable_const K).indicator (hE K)
  have hhi : Integrable hi μ := (integrable_const Y).indicator (hE Z)
  have hpoint (x : α) : (E K).indicator f x ≤ lo x + e x + hi x + m x := by
    by_cases hk : x ∈ E K
    · rw [Set.indicator_of_mem hk]
      have hl : lo x = K := Set.indicator_of_mem hk _
      rw [hl]
      by_cases hz : x ∈ E Z
      · have hh : hi x = Y := Set.indicator_of_mem hz _
        rw [hh]
        rcases le_or_gt (f x) Y with hx | hx
        · linarith only [he0 x, hK, hm0 x, hx]
        · linarith only [he0 x, hK, hlarge x hx, hY]
      · have hh : hi x = 0 := Set.indicator_of_notMem hz _
        have hx : f x ≤ Z := not_lt.mp hz
        have hxK : K ≤ f x := le_of_lt hk
        have heq : e x = f x - K := by simp [e, min_eq_left hx, max_eq_left (sub_nonneg.mpr hxK)]
        rw [hh, heq]
        linarith only [hm0 x]
    · rw [Set.indicator_of_notMem hk]
      have hz : x ∉ E Z := fun h => hk (hKZ.trans_lt h)
      simp only [lo, hi, Set.indicator_of_notMem hk, Set.indicator_of_notMem hz, zero_add, add_zero]
      exact add_nonneg (he0 _) (hm0 x)
  change (∫ x in E K, f x ∂μ) ≤ _
  rw [← integral_indicator (hE K)]
  have hsum : Integrable (fun x => lo x + e x) μ := hlo.add hei
  have hsum' : Integrable (fun x => lo x + e x + hi x) μ := hsum.add hhi
  have hp := integral_mono_of_nonneg (μ := μ)
    (.of_forall fun x => Set.indicator_nonneg (fun y _ => hf0 y) x)
    (hsum'.add hm) (.of_forall hpoint)
  change _ ≤ ∫ x, (lo x + e x + hi x + m x) ∂μ at hp
  rw [integral_add hsum' hm, integral_add hsum hhi, integral_add hlo hei] at hp
  have hlow : (∫ x, lo x ∂μ) ≤ A / K := calc
    _ = μ.real (E K) * K := by simp [lo, hE]
    _ ≤ (A / K ^ 2) * K := mul_le_mul_of_nonneg_right (hweak K ⟨le_rfl, hKZ⟩) hK.le
    _ = A / K := by field_simp
  have hhigh : (∫ x, hi x ∂μ) ≤ A / Z ^ 2 * Y := calc
    _ = μ.real (E Z) * Y := by simp [hi, hE]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hweak Z ⟨hKZ, le_rfl⟩) hY
  change (∫ x, e x ∂μ) ≤ A / K at he
  calc
    _ ≤ A / K + A / K + A / Z ^ 2 * Y + ∫ x, m x ∂μ :=
      hp.trans (add_le_add (add_le_add (add_le_add hlow he) hhigh) le_rfl)
    _ = _ := by ring

/-- With a four-thirds moment, thresholds through K squared suffice for the
large first moment. No distribution hypothesis is used beyond K squared. -/
theorem firstMoment_tail_of_finite_weak_square {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) {K A B : ℝ} (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hmint : Integrable (fun x => f x ^ (4 / 3 : ℝ)) μ)
    (hm : (∫ x, f x ^ (4 / 3 : ℝ) ∂μ) ≤ B)
    (hweak : ∀ z ∈ Icc K (K ^ 2), μ.real {x | z < f x} ≤ A / z ^ 2) :
    (∫ x in {x | K < f x}, f x ∂μ) ≤ (3 * A + B) / K := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hKK : K ≤ K ^ 2 := by nlinarith [mul_nonneg hKp.le (sub_nonneg.mpr hK)]
  let m := fun x => f x ^ (4 / 3 : ℝ) / K
  have hmi : Integrable m μ := hmint.div_const K
  have hm0 (x : α) : 0 ≤ m x := div_nonneg (Real.rpow_nonneg (h0 x) _) hKp.le
  have hlarge (x : α) (hx : K ^ 3 < f x) : f x ≤ m x := by
    have hc : K ≤ f x ^ (1 / 3 : ℝ) := calc
      K = (K ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast_mul hKp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx.le (by norm_num)
    apply (le_div_iff₀ hKp).mpr
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num,
      Real.rpow_add_one' (h0 x) (by norm_num)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hc (h0 x)
  have h := firstMoment_tail_of_capped_weak_square μ hf h0 hmi hm0 hKp hKK
    (Y := K ^ 3) (by positivity) hA hlarge hweak
  have hc : A / (K ^ 2) ^ 2 * K ^ 3 = A / K := by field_simp
  have hmoment : (∫ x, m x ∂μ) ≤ B / K := by
    rw [show (∫ x, m x ∂μ) = (∫ x, f x ^ (4 / 3 : ℝ) ∂μ) / K from integral_div _ _]
    exact div_le_div_of_nonneg_right hm hKp.le
  rw [hc] at h
  calc
    _ ≤ 2 * A / K + A / K + B / K := h.trans (add_le_add le_rfl hmoment)
    _ = _ := by ring

/-- Testing consecutive powers of two through Z bounds every threshold in [1,Z],
with a factor of four and including Z when it falls between mesh points. -/
theorem finite_weak_square_of_dyadic_levels {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) {Z A : ℝ} (hA : 0 ≤ A)
    (hmesh : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Z →
      μ.real {x | (2 : ℝ) ^ n < f x} ≤ A / ((2 : ℝ) ^ n) ^ 2) :
    ∀ z ∈ Icc 1 Z, μ.real {x | z < f x} ≤ (4 * A) / z ^ 2 := by
  intro z hz
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hz.1 (by norm_num : (1 : ℝ) < 2)
  let d : ℝ := 2 ^ n
  have hd : 0 < d := by dsimp [d]; positivity
  have htop : z ≤ d * 2 := by simpa only [d, pow_succ] using hhi.le
  have hsub : {x | z < f x} ⊆ {x | d < f x} := fun x hx => hlo.trans_lt hx
  apply (measureReal_mono hsub).trans ((hmesh n (hlo.trans hz.2)).trans ?_)
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos (zero_lt_one.trans_le hz.1))).2
  have hp := pow_le_pow_left₀ (zero_le_one.trans hz.1) htop 2
  nlinarith only [mul_le_mul_of_nonneg_left hp hA]

/-- Physical quartic cost of the part of F below V, rescaled by V. The interval
mass supplies the untested levels below one. -/
theorem quartic_log_truncated_of_finite_weak_square {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {F : α → ℂ} (hF : Measurable F)
    {V A : ℝ} (hV : 1 ≤ V) (hA : 0 ≤ A) (hvol : μ.real univ ≤ A)
    (hweak : ∀ z ∈ Icc 1 V, μ.real {x | z < ‖F x‖} ≤ A / z ^ 2) :
    (∫ x in {x | ‖F x‖ ≤ V}, Real.log (1 + (‖F x‖ / V) ^ 4) ∂μ) ≤
      Real.pi * (A / V ^ 2) := by
  let E := {x | ‖F x‖ ≤ V}
  have hE : MeasurableSet E := measurableSet_le hF.norm measurable_const
  have hp : 0 < V := zero_lt_one.trans_le hV
  let H : α → ℂ := E.indicator (fun x => F x / (V : ℂ))
  have hn (x : α) (hx : x ∈ E) : ‖H x‖ = ‖F x‖ / V := by
    rw [show H x = F x / (V : ℂ) from Set.indicator_of_mem hx _, norm_div]
    simp [abs_of_pos hp]
  have hH : Measurable H := (hF.div_const _).indicator hE
  have ht (z : ℝ) (hz : 0 < z) :
      μ.real {x | z < ‖H x‖} ≤ (A / V ^ 2) / z ^ 2 := by
    have hmul : 0 < z * V := mul_pos hz hp
    have hden : (A / V ^ 2) / z ^ 2 = A / (z * V) ^ 2 := by
      field_simp [hp.ne', hz.ne']
    rw [hden]
    have hsub : {x | z < ‖H x‖} ⊆ {x | z * V < ‖F x‖} ∩ E := by
      intro x hx
      change z < ‖H x‖ at hx
      by_cases h : x ∈ E
      · exact ⟨(lt_div_iff₀ hp).mp ((hn x h) ▸ hx), h⟩
      · have he : H x = 0 := Set.indicator_of_notMem h _
        exact False.elim (hz.not_gt (by simpa only [he, norm_zero] using hx))
    by_cases hsmall : z * V < 1
    · apply (measureReal_mono (Set.subset_univ _)).trans (hvol.trans ?_)
      apply (le_div_iff₀ (sq_pos_of_pos hmul)).2
      have hs := pow_le_pow_left₀ hmul.le hsmall.le 2
      simpa using mul_le_mul_of_nonneg_left hs hA
    · by_cases hzV : z * V ≤ V
      · exact (measureReal_mono (hsub.trans inter_subset_left)).trans
          (hweak _ ⟨le_of_not_gt hsmall, hzV⟩)
      · have he : {x | z < ‖H x‖} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hx₁, hx₂⟩ := hsub hx
          exact hzV (le_trans (le_of_lt hx₁) hx₂)
        rw [he, measureReal_empty]
        exact div_nonneg hA (sq_nonneg _)
  have hlog := integral_quartic_log_of_weak_square_tail μ hH.aemeasurable
    (div_nonneg hA (sq_nonneg V)) (fun z hz => by
      calc
        _ = ENNReal.ofReal (μ.real {x | z < ‖H x‖}) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (ht z hz))
  rw [← integral_indicator hE]
  apply le_trans (le_of_eq _) hlog
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, hn x hx]
  · rw [Set.indicator_of_notMem hx, show H x = 0 from Set.indicator_of_notMem hx _]
    simp

end RiemannResearch.Analysis
