import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Dyadic averaging of a moving Euler endpoint

The signed frequency offset produces the fixed phase shift in sin(Yxs−e).
Two integrations by parts cancel the outside Y². The remaining derivatives
vanish uniformly as h=1/Y tends to zero, including uniformly for x≥1/2.
The weight needs two continuous derivatives and vanishing endpoint values.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace RiemannResearch.Analysis.DyadicEulerEndpoint

private abbrev P := (ℝ × ℝ) × ℝ

private def amplitude (w : ℝ → ℝ) (d e : ℝ) (p : P) : ℝ :=
  w p.2 * p.2 ^ 3 / (p.2 - e * p.1.2 * p.1.1) * (Real.exp (d * p.1.1 / p.2) - 1)

private def partialS (F : P → ℝ) (p : P) : ℝ := (fderiv ℝ F p) ((0, 0), 1)

private theorem smooth_partial {n m : ℕ∞ω} {F : P → ℝ} {p : P}
    (hf : ContDiffAt ℝ n F p) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (partialS F) p :=
  (hf.fderiv_right hm).clm_apply contDiffAt_const

private theorem slice_deriv {F : P → ℝ} {q : ℝ × ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ F (q, s)) :
    HasDerivAt (fun t => F (q, t)) (partialS F (q, s)) s := by
  have hl : HasDerivAt (fun t : ℝ => (q, t)) ((0 : ℝ × ℝ), 1) s :=
    (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
  exact hf.hasFDerivAt.comp_hasDerivAt s hl

private def box : Set P := (Icc (0 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) 2) ×ˢ Icc (1 : ℝ) 2

private theorem box_compact : IsCompact box :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

private theorem denom_pos {h a s e : ℝ} (he : |e| ≤ 1)
    (hp : ((h, a), s) ∈ box) : 0 < s - e * a * h := by
  obtain ⟨⟨hh, ha⟩, hs⟩ := hp
  have hbound : |e * a * h| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hh.1, abs_of_nonneg ha.1]
    calc
      _ ≤ 1 * 2 * (1 / 4 : ℝ) := mul_le_mul (mul_le_mul he ha.2 ha.1 (by norm_num))
        hh.2 hh.1 (by norm_num)
      _ = _ := by norm_num
  linarith [le_abs_self (e * a * h), hs.1]

private theorem amplitude_smooth {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (d e : ℝ)
    {p : P} (hs : p.2 ≠ 0) (hd : p.2 - e * p.1.2 * p.1.1 ≠ 0) :
    ContDiffAt ℝ 2 (amplitude w d e) p := by
  unfold amplitude
  fun_prop (disch := assumption)

private theorem partial_zero {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (d e a : ℝ) {s : ℝ} (hs : 0 < s) :
    partialS (amplitude w d e) ((0, a), s) = 0 := by
  have hf := amplitude_smooth hw d e (p := ((0, a), s)) hs.ne' (by simpa using hs.ne')
  have hd := slice_deriv (hf.differentiableAt (by norm_num))
  have hz : HasDerivAt (fun t : ℝ => amplitude w d e ((0, a), t)) 0 s := by
    simpa [amplitude] using (hasDerivAt_const s (0 : ℝ))
  exact hd.unique hz

private theorem second_zero {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (d e a : ℝ) {s : ℝ} (hs : 0 < s) :
    partialS (partialS (amplitude w d e)) ((0, a), s) = 0 := by
  have hf := amplitude_smooth hw d e (p := ((0, a), s)) hs.ne' (by simpa using hs.ne')
  have h1 : ContDiffAt ℝ 1 (partialS (amplitude w d e)) ((0, a), s) :=
    smooth_partial hf (by norm_num)
  have heq : (fun t : ℝ => partialS (amplitude w d e) ((0, a), t)) =ᶠ[𝓝 s] fun _ => 0 :=
    (lt_mem_nhds hs).mono fun t ht => partial_zero hw d e a ht
  exact (slice_deriv (h1.differentiableAt (by norm_num))).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq)

private theorem uniform_flat {F : P → ℝ} (hf : ContinuousOn F box)
    (hz : ∀ a ∈ Icc (0 : ℝ) 2, ∀ s ∈ Icc (1 : ℝ) 2, F ((0, a), s) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ a ∈ Icc (0 : ℝ) 2, ∀ s ∈ Icc (1 : ℝ) 2,
      |F ((Y⁻¹, a), s)| ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (box_compact.uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds hδ)] with Y hY hsmall a ha s hs
  have hp : 0 < Y := by linarith
  have in1 : ((Y⁻¹, a), s) ∈ box := ⟨⟨⟨(inv_pos.mpr hp).le, by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hY⟩, ha⟩, hs⟩
  have in0 : ((0, a), s) ∈ box := ⟨⟨⟨le_rfl, by norm_num⟩, ha⟩, hs⟩
  have dist0 : dist ((Y⁻¹, a), s) ((0, a), s) < δ := by
    simp [Prod.dist_eq, Real.dist_eq, abs_of_pos hp, hsmall, hδ]
  have hh := hd _ in1 _ in0 dist0
  simpa [Real.dist_eq, hz a ha s hs] using hh.le

private theorem twice_parts {f f' f'' : ℝ → ℝ} {k v : ℝ}
    (h1 : ∀ s ∈ (uIcc (1 : ℝ) 2), HasDerivAt f (f' s) s)
    (h2 : ∀ s ∈ (uIcc (1 : ℝ) 2), HasDerivAt f' (f'' s) s)
    (hi1 : IntervalIntegrable f' volume 1 2) (hi2 : IntervalIntegrable f'' volume 1 2)
    (hl : f 1 = 0) (hr : f 2 = 0) :
    k ^ 2 * (∫ s in (1 : ℝ)..2, f s * Real.sin (k * s + v)) =
      f' 2 * Real.sin (k * 2 + v) - f' 1 * Real.sin (k * 1 + v) -
        ∫ s in (1 : ℝ)..2, f'' s * Real.sin (k * s + v) := by
  have hd (s : ℝ) : HasDerivAt (fun t => k * t + v) k s := by
    simpa using ((hasDerivAt_id s).const_mul k).add_const v
  have hc (s : ℝ) : HasDerivAt (fun t => Real.cos (k * t + v))
      ((-k) * Real.sin (k * s + v)) s := by
    simpa [Function.comp_def, mul_comm, neg_mul, mul_neg] using
      (Real.hasDerivAt_cos (k * s + v)).comp s (hd s)
  have hs (s : ℝ) : HasDerivAt (fun t => Real.sin (k * t + v))
      (k * Real.cos (k * s + v)) s := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (k * s + v)).comp s (hd s)
  have a := intervalIntegral.integral_mul_deriv_eq_deriv_mul h1 (fun x _ => hc x)
    hi1 (Continuous.intervalIntegrable (by fun_prop) _ _)
  have b := intervalIntegral.integral_mul_deriv_eq_deriv_mul h2 (fun x _ => hs x)
    hi2 (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [hl, hr, zero_mul, sub_self, zero_sub] at a
  simp_rw [show ∀ t, f t * (-k * Real.sin (k * t + v)) =
    (-k) * (f t * Real.sin (k * t + v)) from fun t => by ring] at a
  simp_rw [show ∀ t, f' t * (k * Real.cos (k * t + v)) =
    k * (f' t * Real.cos (k * t + v)) from fun t => by ring] at b
  rw [intervalIntegral.integral_const_mul] at a b
  linear_combination b - k * a

/-- Scaled moving-endpoint mode at frequency x, with its exact finite denominator. -/
def movingMode (w : ℝ → ℝ) (d e Y x : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..2, w s * (Y * s) ^ 2 * (Real.exp (d / (Y * s)) - 1) *
    (Real.sin (x * (Y * s) - e) / (x - e / (Y * s)))

/-- Both endpoint derivatives are retained after the two integrations by parts. -/
private theorem movingMode_parts {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (d e : ℝ) (he : |e| ≤ 1)
    {Y x : ℝ} (hY : 4 ≤ Y) (hx : 1 / 2 ≤ x) :
    movingMode w d e Y x =
      (partialS (amplitude w d e) ((Y⁻¹, x⁻¹), 2) * Real.sin ((Y * x) * 2 - e) -
       partialS (amplitude w d e) ((Y⁻¹, x⁻¹), 1) * Real.sin ((Y * x) * 1 - e) -
       ∫ s in (1 : ℝ)..2, partialS (partialS (amplitude w d e)) ((Y⁻¹, x⁻¹), s) *
         Real.sin ((Y * x) * s - e)) / x ^ 3 := by
  have hYp : 0 < Y := by linarith
  have hxp : 0 < x := by linarith
  have ha : x⁻¹ ∈ Icc (0 : ℝ) 2 := ⟨(inv_pos.mpr hxp).le, by
    rw [inv_eq_one_div, div_le_iff₀ hxp]; linarith⟩
  have hbox (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : ((Y⁻¹, x⁻¹), s) ∈ box :=
    ⟨⟨⟨(inv_pos.mpr hYp).le, by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hY⟩, ha⟩,
     by simpa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs⟩
  let q := (Y⁻¹, x⁻¹)
  let F := amplitude w d e
  have hf (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : ContDiffAt ℝ 2 F (q, s) :=
    amplitude_smooth hw d e (by have := (hbox s hs).2.1; simp; linarith)
      (denom_pos he (hbox s hs)).ne'
  have h1 (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : ContDiffAt ℝ 1 (partialS F) (q, s) :=
    smooth_partial (hf s hs) (by norm_num)
  have h2 (s : ℝ) (hs : s ∈ (uIcc (1 : ℝ) 2)) : ContinuousAt (partialS (partialS F)) (q, s) :=
    (smooth_partial (m := 0) (h1 s hs) (by norm_num)).continuousAt
  have hs1 : ContinuousOn (fun s => partialS F (q, s)) (uIcc (1 : ℝ) 2) :=
    fun s hs => ((h1 s hs).continuousAt.comp (by fun_prop)).continuousWithinAt
  have hs2 : ContinuousOn (fun s => partialS (partialS F) (q, s)) (uIcc (1 : ℝ) 2) :=
    fun s hs => ((h2 s hs).comp (by fun_prop)).continuousWithinAt
  have h := twice_parts (k := Y * x) (v := -e)
    (fun s hs => slice_deriv ((hf s hs).differentiableAt (by norm_num)))
    (fun s hs => slice_deriv ((h1 s hs).differentiableAt (by norm_num)))
    hs1.intervalIntegrable hs2.intervalIntegrable (by simp [F, amplitude, hl])
    (by simp [F, amplitude, hr])
  have heq : movingMode w d e Y x = (Y ^ 2 / x) *
      (∫ s in (1 : ℝ)..2, F (q, s) * Real.sin ((Y * x) * s - e)) := by
    unfold movingMode
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 : s ≠ 0 := by have := (hbox s hs).2.1; linarith
    have hd := (denom_pos he (hbox s hs)).ne'
    have hxD : x - e / (Y * s) ≠ 0 := by
      rw [show x - e / (Y * s) = x / s * (s - e * x⁻¹ * Y⁻¹) by field_simp]
      exact mul_ne_zero (div_ne_zero hxp.ne' hs0) hd
    dsimp [F, q, amplitude]
    rw [show d * Y⁻¹ / s = d / (Y * s) by ring,
      show x * (Y * s) - e = (Y * x) * s - e by ring]
    field_simp [hYp.ne', hxp.ne', hs0, hxD, hd]
  rw [heq]
  rw [eq_div_iff (pow_ne_zero 3 hxp.ne')]
  calc
    (Y ^ 2 / x) * (∫ s in (1 : ℝ)..2, F (q, s) * Real.sin ((Y * x) * s - e)) * x ^ 3 =
        (Y * x) ^ 2 * (∫ s in (1 : ℝ)..2, F (q, s) * Real.sin ((Y * x) * s - e)) := by
          field_simp
    _ = _ := by simpa [F, q, sub_eq_add_neg] using h

/-- The dyadic moving endpoint vanishes uniformly at every Euler frequency x≥1/2. -/
theorem movingMode_uniform {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (d e : ℝ) (he : |e| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ x : ℝ, 1 / 2 ≤ x → |movingMode w d e Y x| ≤ ε := by
  let F := amplitude w d e
  have h1 (p : P) (hp : p ∈ box) : ContDiffAt ℝ 1 (partialS F) p :=
    smooth_partial (amplitude_smooth hw d e (by have := hp.2.1; linarith)
      (denom_pos he hp).ne') (by norm_num)
  have h1c : ContinuousOn (partialS F) box := fun p hp =>
    (h1 p hp).continuousAt.continuousWithinAt
  have h2c : ContinuousOn (partialS (partialS F)) box := fun p hp =>
    (smooth_partial (m := 0) (h1 p hp) (by norm_num)).continuousAt.continuousWithinAt
  let η := ε / 24
  have hη : 0 < η := by dsimp [η]; positivity
  have h1z := uniform_flat h1c (fun a _ s hs => partial_zero hw d e a (by linarith [hs.1])) hη
  have h2z := uniform_flat h2c (fun a _ s hs => second_zero hw d e a (by linarith [hs.1])) hη
  filter_upwards [eventually_ge_atTop (4 : ℝ), h1z, h2z] with Y hY h1b h2b x hx
  have hxp : 0 < x := by linarith
  have ha : x⁻¹ ∈ Icc (0 : ℝ) 2 := ⟨(inv_pos.mpr hxp).le, by
    rw [inv_eq_one_div, div_le_iff₀ hxp]; linarith⟩
  have hprod (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) :
      |partialS (partialS F) ((Y⁻¹, x⁻¹), s) * Real.sin ((Y * x) * s - e)| ≤ η := by
    rw [abs_mul]; exact (mul_le_mul (h2b _ ha _ hs) (Real.abs_sin_le_one _) (abs_nonneg _) hη.le).trans_eq (mul_one _)
  have h_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2)
    (C := η) (f := fun s => partialS (partialS F) ((Y⁻¹, x⁻¹), s) * Real.sin ((Y * x) * s - e))
    (fun s hs => by
      have hh : s ∈ Ioc (1 : ℝ) 2 := by simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
      simpa [Real.norm_eq_abs] using hprod s ⟨hh.1.le, hh.2⟩)
  have hedge (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) :
      |partialS F ((Y⁻¹, x⁻¹), s) * Real.sin ((Y * x) * s - e)| ≤ η := by
    rw [abs_mul]; exact (mul_le_mul (h1b _ ha _ hs) (Real.abs_sin_le_one _) (abs_nonneg _) hη.le).trans_eq (mul_one _)
  rw [movingMode_parts hw hl hr d e he hY hx, abs_div, abs_of_pos (pow_pos hxp _), div_le_iff₀ (pow_pos hxp _)]
  have hab (v z : ℝ) : |v - z| ≤ |v| + |z| := by simpa [sub_eq_add_neg] using abs_add_le v (-z)
  have hh1 := hedge 1 (by constructor <;> norm_num)
  have hh2 := hedge 2 (by constructor <;> norm_num)
  have hi : |∫ s in (1 : ℝ)..2, partialS (partialS F) ((Y⁻¹, x⁻¹), s) * Real.sin ((Y * x) * s - e)| ≤ η := by
    simpa only [Real.norm_eq_abs, show |(2 : ℝ) - 1| = 1 by norm_num, mul_one] using h_int
  have hx3 : (1 / 2 : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
  let b := fun s : ℝ => partialS F ((Y⁻¹, x⁻¹), s) * Real.sin ((Y * x) * s - e)
  let r := ∫ s in (1 : ℝ)..2, partialS (partialS F) ((Y⁻¹, x⁻¹), s) * Real.sin ((Y * x) * s - e)
  change |b 2 - b 1 - r| ≤ ε * x ^ 3
  change |b 1| ≤ η at hh1
  change |b 2| ≤ η at hh2
  change |r| ≤ η at hi
  calc
    _ ≤ |b 2| + |b 1| + |r| := (hab (b 2 - b 1) r).trans (add_le_add (hab (b 2) (b 1)) le_rfl)
    _ ≤ η + η + η := add_le_add (add_le_add hh2 hh1) hi
    _ ≤ ε * x ^ 3 := by dsimp [η]; nlinarith only [mul_le_mul_of_nonneg_left hx3 hε.le]

#print axioms movingMode_uniform
end RiemannResearch.Analysis.DyadicEulerEndpoint
