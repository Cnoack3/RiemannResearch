import RiemannResearch.Analysis.ActualMellinPeak
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroTailReflection

/-!
# Sharp dilution threshold for one reflected Mellin pair

Let B ≥ 1 be the mass at horizontal mark zero (including the normalization
atom), and add one occurrence at each of the two marks b and -b.  The
normalized log moment differs from the positive part of b - log(B+2)/H
by at most log(2)/H.  Thus on a growing family the loss in the peak estimate
can be attained by a single reflected pair.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MellinDilutionThreshold

open Zeta23 ActualZeroOrdinate ZeroOrdinate ActualMellinPeak ActualZeroCoshMass

/-- Exact marked mass underlying the normalized peak statistic. -/
theorem tiltedTotal_eq_population_add_coshMass (T H : ℝ) :
    tiltedTotal T H = population T + coshMass T H := by
  let f := fun z : ℂ => Real.exp (H*(z.re-1/2))
  let g := fun z : ℂ => Real.exp (-(H*(z.re-1/2)))
  have hfun : (fun z => f (reflect z)) = g := by
    funext z
    dsimp [f,g]
    rw [reflect_re]
    congr 1
    ring
  have hg := realSum_reflect T f
  rw [hfun] at hg
  have he (z : ℂ) : 1 + coshDefect H z = (f z + g z) * (2:ℝ)⁻¹ := by
    simp only [coshDefect, Real.cosh_eq, f, g]
    ring
  have hr := congrArg (realSum T) (funext he)
  rw [realSum_add, realSum_mul_const, realSum_add, hg, realSum_one] at hr
  change 1 + realSum T f = 1 + (Ncount 0 T : ℝ) + realSum T (coshDefect H)
  linarith

theorem logMoment_nonneg {T H : ℝ} (hH : 0 < H) : 0 ≤ logMoment T H := by
  have hp : 0 < population T := by unfold population; positivity
  apply div_nonneg _ hH.le
  apply Real.log_nonneg
  rw [le_div_iff₀ hp,tiltedTotal_eq_population_add_coshMass,one_mul]
  exact le_add_of_nonneg_right (coshMass_nonneg T H)

def pairMoment (B H b : ℝ) : ℝ :=
  Real.log ((B + Real.exp (H*b) + Real.exp (-(H*b))) / (B+2)) / H

/-- The normalized log moment has a sharp transition when dilution consumes
the marked displacement. The finite-width error is uniform in B and b. -/
theorem pairMoment_bounds {B H b : ℝ} (hB : 1 ≤ B) (hH : 0 < H) (hb : 0 ≤ b) :
    max 0 (b - Real.log (B+2)/H) ≤ pairMoment B H b ∧
    pairMoment B H b ≤ max 0 (b - Real.log (B+2)/H) + Real.log 2 / H := by
  let x := H*b
  let m := B+2
  let v := max 0 (b - Real.log m/H)
  let z := (B + Real.exp x + Real.exp (-x))/m
  have hm : 0 < m := by dsimp [m]; linarith
  have hx : 0 ≤ x := mul_nonneg hH.le hb
  have hn : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpair : 2 ≤ Real.exp x + Real.exp (-x) := by
    have h := Real.one_le_cosh x
    rw [Real.cosh_eq] at h
    linarith
  have hz : 1 ≤ z := by
    apply (le_div_iff₀ hm).mpr
    dsimp [m]
    linarith
  have h1 : 0 ≤ Real.log z / H := div_nonneg (Real.log_nonneg hz) hH.le
  have hzpos := lt_of_lt_of_le zero_lt_one hz
  have hxle : Real.exp x ≤ z * m := by
    dsimp [z]
    rw [div_mul_cancel₀ _ hm.ne']
    linarith [Real.exp_pos (-x)]
  have hlog := Real.log_le_log (Real.exp_pos x) hxle
  rw [Real.log_exp,Real.log_mul hzpos.ne' hm.ne'] at hlog
  have h2 : b - Real.log m/H ≤ Real.log z/H := by
    rw [sub_le_iff_le_add, ← add_div]
    exact (le_div_iff₀ hH).mpr (by dsimp [x] at hlog; linarith)
  have hvm : x - Real.log m ≤ H*v := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 0 (b - Real.log m/H)) hH.le
    dsimp [v,x]
    have hcancel : H * (Real.log m/H) = Real.log m := by field_simp [hH.ne']
    rwa [mul_sub,hcancel] at h
  have hsmall : 1 ≤ Real.exp (H*v) := Real.one_le_exp (mul_nonneg hH.le (le_max_left _ _))
  have hex : Real.exp x / m ≤ Real.exp (H*v) := by
    have h := Real.exp_le_exp.mpr hvm
    rwa [Real.exp_sub,Real.exp_log hm] at h
  have hzu : z ≤ 2 * Real.exp (H*v) := by
    have he := (div_le_iff₀ hm).mp hex
    have hone := mul_le_mul_of_nonneg_right hsmall hm.le
    apply (div_le_iff₀ hm).mpr
    dsimp [m] at hone ⊢
    dsimp [m] at he
    linarith
  have hup := Real.log_le_log hzpos hzu
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hup
  change v ≤ Real.log z/H ∧ Real.log z/H ≤ v + Real.log 2/H
  refine ⟨max_le h1 h2,(div_le_iff₀ hH).mpr ?_⟩
  rw [add_mul,div_mul_cancel₀ _ hH.ne']
  linarith

/-- With one fixed reflected pair and growing frequency, a background whose
logarithmic size costs c units of mark leaves exactly max(0,b-c). -/
theorem tendsto_pairMoment {B H : ℕ → ℝ} {b c : ℝ} (hb : 0 ≤ b)
    (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hH : Tendsto H atTop atTop)
    (hc : Tendsto (fun n => Real.log (B n + 2)/H n) atTop (𝓝 c)) :
    Tendsto (fun n => pairMoment (B n) (H n) b) atTop (𝓝 (max 0 (b-c))) := by
  have hv : Tendsto (fun n => max 0 (b - Real.log (B n+2)/H n)) atTop
      (𝓝 (max 0 (b-c))) := tendsto_const_nhds.max (tendsto_const_nhds.sub hc)
  have herr : Tendsto (fun n => Real.log 2/H n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hH
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hv (by simpa using hv.add herr)
  · filter_upwards [hB,hH.eventually_gt_atTop 0] with n hBn hHn
    exact (pairMoment_bounds hBn hHn hb).1
  · filter_upwards [hB,hH.eventually_gt_atTop 0] with n hBn hHn
    exact (pairMoment_bounds hBn hHn hb).2

/-- info: 'RiemannResearch.Analysis.MellinDilutionThreshold.tendsto_pairMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_pairMoment

end RiemannResearch.Analysis.MellinDilutionThreshold
