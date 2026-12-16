import RiemannResearch.Analysis.MontgomeryAdjacentReverse
import RiemannResearch.Analysis.MontgomeryReverseStopLoss
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.SineWindowLogarithm
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Recovering the adjacent residual from a smoother one-sided test

Source: the signed-window question in the research workspace and
MontgomeryAdjacentReverse. P is integration in width starting at zero.
For F = P³(windowError), the new test is (D-8)(D-12)F, Df(r)=f(2r).
The extra factor cancels the leading inverse-square Fourier term.
The comparison itself is open. All iterations are finite before taking
the height limit. No uniform in height pair correlation is assumed.
-/
noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate

namespace AdjacentSmooth

def P (f : ℝ → ℝ) (r : ℝ) := ∫ s in (0:ℝ)..r, f s

def P3 (f : ℝ → ℝ) := P (P (P f))

theorem contP {f : ℝ → ℝ} (hf : Continuous f) : Continuous (P f) :=
  intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0

theorem contP3 {f : ℝ → ℝ} (hf : Continuous f) : Continuous (P3 f) :=
  contP (contP (contP hf))

theorem P_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    P (fun s => f s - g s) = fun r => P f r - P g r := by
  funext r
  exact intervalIntegral.integral_sub (hf.intervalIntegrable 0 r) (hg.intervalIntegrable 0 r)

theorem P3_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    P3 (fun s => f s - g s) = fun r => P3 f r - P3 g r := by
  unfold P3
  rw [P_sub hf hg, P_sub (contP hf) (contP hg), P_sub (contP (contP hf)) (contP (contP hg))]

private theorem P_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ s ∈ Icc 0 r, f s ≤ g s) :
    P f r ≤ P g r :=
  intervalIntegral.integral_mono_on hr (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem P3_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ s ∈ Icc 0 r, f s ≤ g s) :
    P3 f r ≤ P3 g r := by
  refine P_le (contP (contP hf)) (contP (contP hg)) hr fun s hs =>
    P_le (contP hf) (contP hg) hs.1 fun t ht =>
    P_le hf hg ht.1 fun u hu => h u ⟨hu.1, hu.2.trans (ht.2.trans hs.2)⟩

theorem P3_const (c r : ℝ) : P3 (fun _ => c) r = r^3*c/6 := by
  have e : P (fun _ => c) = fun s => s*c := by funext s; simp [P]
  have d : P (fun s => s*c) = fun s => s^2/2*c := by
    funext s
    rw [P,intervalIntegral.integral_mul_const,integral_id]
    ring
  rw [P3,e,d,P,intervalIntegral.integral_mul_const,intervalIntegral.integral_div,integral_pow]
  norm_num
  ring

theorem P3_sq (r : ℝ) : P3 (fun u => u^2) r = r^5/60 := by
  have e (n : ℕ) : P (fun x => x^n) = fun s => s^(n+1)/((n:ℝ)+1) := by
    funext s
    simp [P,integral_pow]
  have d : P (P (fun x => x^2)) = fun s => s^4/12 := by
    rw [e]
    funext s
    rw [P,intervalIntegral.integral_div,integral_pow]
    norm_num
    ring
  rw [P3,d,P,intervalIntegral.integral_div,integral_pow]
  norm_num
  ring

theorem contE (T : ℝ) : Continuous (unfoldedWindowEnergy T) := by
  unfold unfoldedWindowEnergy ActualZeroWindowVariance.actualPhysicalTriangleEnergy
  fun_prop

def F (T r : ℝ) := P3 (windowError T) r

theorem F_eq (T r : ℝ) :
    F T r = P3 (unfoldedWindowEnergy T) r - P3 sineWindowEnergy r :=
  congrFun (P3_sub (contE T) continuous_sineWindowEnergy) r

def test (T r : ℝ) := F T (4*r) - 20*F T (2*r) + 96*F T r

def jump (T r : ℝ) := F T (2*r) - 12*F T r

theorem test_eq (T r : ℝ) : test T r = jump T (2*r) - 8*jump T r := by
  unfold test jump
  rw [show 2*(2*r) = 4*r by ring]
  ring

theorem F_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      ∀ᶠ T : ℝ in atTop, |F T r| ≤ C*(r^4+r^5) := by
  obtain ⟨C,hc,h⟩ := energy_envelope
  refine ⟨C+1, by positivity, fun r hr => ?_⟩
  filter_upwards [h r hr.le,eventually_gt_atTop (1:ℝ)] with T hu ht
  let b := (C+1)*(r+r^2)
  have he : Continuous (windowError T) := (contE T).sub continuous_sineWindowEnergy
  have hb (s : ℝ) (hs : s ∈ Icc 0 r) : -b ≤ windowError T s ∧ windowError T s ≤ b := by
    have hm := unfoldedWindowEnergy_mono T ht
    have hn := hm hs.1
    rw [energy_zero_full] at hn
    have hs' := model_bounds hs.1
    unfold windowError b
    constructor <;> nlinarith only [hu,hm hs.2,hn,hs'.1,hs'.2,sq_nonneg s,
      hs.2,pow_le_pow_left₀ hs.1 hs.2 2,hr,sq_nonneg r,mul_nonneg hc
        (show 0 ≤ r+r^2 by positivity)]
  have hl := P3_le (f:=fun _ => -b) continuous_const he hr.le fun s hs => (hb s hs).1
  have hh := P3_le (g:=fun _ => b) he continuous_const hr.le fun s hs => (hb s hs).2
  rw [P3_const] at hl hh
  have hn : 0 ≤ (C+1)*(r^4+r^5) := by positivity
  unfold F
  unfold b at hl hh
  exact abs_le.mpr ⟨by linarith only [hl,hn], by linarith only [hh,hn]⟩

/-- The lower bound retains only logarithmic model growth after division
by the volume of the integration simplex. -/
theorem F_floor :
    ∃ W : ℝ → ℝ, ∀ r : ℝ, 0 < r →
      W (2*r) ≤ 10*W r ∧ ∀ᶠ T : ℝ in atTop, -F T r ≤ W r := by
  obtain ⟨B,hB,h⟩ := sineWindowEnergy_log_bounded
  let L := fun r : ℝ => B+2+(4+Real.log (2+r))/Real.pi^2
  refine ⟨fun r => r^3*L r/6, fun r hr => ?_⟩
  have hp := Real.pi_pos
  have hl := Real.log_nonneg (show 1 ≤ 2+r by linarith)
  constructor
  · have hd := Real.log_le_log (by positivity : 0 < 2+2*r)
      (show 2+2*r ≤ 2*(2+r) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hd
    have hu : (4 + Real.log (2+2*r)) / Real.pi^2 ≤
        5/4 * ((4 + Real.log (2+r)) / Real.pi^2) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hd,hl,Real.log_two_lt_d9]) (by positivity)
    have hL : L (2*r) ≤ 5/4*L r := by unfold L; linarith only [hu,hB]
    linarith only [mul_le_mul_of_nonneg_left hL (pow_nonneg hr.le 3)]
  have hm : Tendsto (fun T => copyIntensity T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  have hd : Tendsto unfoldedLength atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)] with T hT ht hl'
    exact hT.trans ((le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
      (mul_le_mul_of_nonneg_left hl' ht))
  have hc : Tendsto (fun T => copyIntensity T^2 - copyIntensity T^2*r/unfoldedLength T)
      atTop (𝓝 1) := by
    simpa only [one_pow, sub_zero] using (hm.pow 2).sub (((hm.pow 2).mul_const r).div_atTop hd)
  filter_upwards [eventually_gt_atTop (1:ℝ),hc.eventually_const_le
    (sub_lt_self 1 (by positivity : 0 < 1/r^2))] with T ht hc'
  have hlower (s : ℝ) (hs : s ∈ Icc 0 r) : s^2-1 ≤ unfoldedWindowEnergy T s := by
    rcases hs.1.eq_or_lt with he|hs0
    · rw [← he,energy_zero_full]; norm_num
    have h1 : 1-1/r^2 ≤ windowRatio T s := by
      refine hc'.trans (le_trans (sub_le_sub_left ?_ _) (windowRatio_floor_linear ht hs0))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)) (unfoldedLength_pos ht).le
    rw [windowRatio,le_div_iff₀ (by positivity)] at h1
    have h2 : 1/r^2*s^2 ≤ 1 := by
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ hs.1 hs.2 2
    linarith only [h1,h2]
  have hx (s : ℝ) (hs : s ∈ Icc 0 r) : -L r ≤ windowError T s := by
    unfold L windowError
    have hu := hlower s hs
    by_cases h1 : 1 ≤ s
    · have hl' := Real.log_le_log (by linarith : 0 < 2+s) (by linarith [hs.2] : 2+s ≤ 2+r)
      have he := div_le_div_of_nonneg_right (show Real.log (2+s) ≤ 4 + Real.log (2+r) by
        linarith only [hl']) (sq_nonneg Real.pi)
      linarith only [hu,he,(abs_le.mp (h s h1)).2]
    · have hn : 0 ≤ (4+Real.log (2+r))/Real.pi^2 := by positivity
      linarith only [hu,h1,hB,hn,(model_bounds hs.1).2]
  have hz := P3_le (f:=fun _ => -L r) continuous_const
    (show Continuous (windowError T) from (contE T).sub continuous_sineWindowEnergy) hr.le hx
  rw [P3_const] at hz
  unfold F
  linarith only [hz]

private theorem inward {Y : ℝ → ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hb : a < 16)
    {C : ℝ} (hc : 0 ≤ C)
    (hY : ∀ r : ℝ, 0 < r → ∀ᶠ T : ℝ in atTop, Y T r ≤ C*(r^4+r^5))
    (h : Vanishing (fun T r => Y T (2*r) - a*Y T r)) : Vanishing Y := by
  apply vanish_of_iterates (show (0:ℝ) ≤ a/16 by positivity) (by linarith)
    (fun r => C*(r^4+r^5))
  intro n
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [hY _ hr] with T hu
    simpa only [pow_zero,one_mul] using hu.trans (le_add_of_nonneg_right he.le)
  | succ n ih =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hi := ih (q/2) (by positivity) (ε/(2*a)) (by positivity)
    have hs := h (q/2) (by positivity) _ (half_pos he)
    push_cast at hi hs
    filter_upwards [hi,hs] with T hu hv
    rw [show 2 * ((q:ℝ)/2) = q by ring] at hv
    rw [pow_succ]
    have heq : a*(ε/(2*a)) = ε/2 := by field_simp
    have hn : 0 ≤ (a/16)^n * a*C*(q:ℝ)^5 := by positivity
    linarith only [mul_le_mul_of_nonneg_left hu ha.le,hv,heq,hn]

theorem jump_upper (h : Vanishing test) : Vanishing jump := by
  obtain ⟨C,hc,hC⟩ := F_bounds
  apply inward (a:=8) (by norm_num) (by norm_num) (show 0 ≤ 44*C by positivity) _ _
  · intro r hr
    filter_upwards [hC r hr,hC (2*r) (by positivity)] with T hu hv
    unfold jump
    linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2,show 0 ≤ C*r^4 by positivity]
  · intro q hq ε he
    simpa only [test_eq] using h q hq ε he

theorem F_upper (h : Vanishing test) : Vanishing F := by
  obtain ⟨C,hc,hC⟩ := F_bounds
  refine inward (a:=12) (by norm_num) (by norm_num) hc ?_ (jump_upper h)
  intro r hr
  filter_upwards [hC r hr] with T hu
  exact (abs_le.mp hu).2

theorem F_lower (h : Vanishing test) : Vanishing (fun T r => -F T r) := by
  obtain ⟨W,hW⟩ := F_floor
  apply vanish_of_iterates (show (0:ℝ) ≤ 5/6 by norm_num) (by norm_num) W
  intro n
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [(hW _ hr).2] with T ht
    simpa only [pow_zero,one_mul] using ht.trans (le_add_of_nonneg_right he.le)
  | succ n ih =>
    intro q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hi := ih (2*q) (by positivity) ε he
    push_cast at hi
    filter_upwards [hi,jump_upper h q hq ε he] with T hu hv
    unfold jump at hv
    rw [pow_succ]
    linarith only [hu,hv,he,mul_le_mul_of_nonneg_left (hW _ hr).1
      (show 0 ≤ ((5:ℝ)/6)^n by positivity)]

theorem F_limit (h : Vanishing test) (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T => F T q) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [F_upper h q hq _ (half_pos he),F_lower h q hq _ (half_pos he)] with T hu hl
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

private def increasingProfile (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧ MonotoneOn f (Ici 0)

private theorem increasingProfile.integrate {f : ℝ → ℝ} (h : increasingProfile f) :
    increasingProfile (P f) := by
  refine ⟨contP h.1, fun x hx => intervalIntegral.integral_nonneg hx
    (fun t ht => h.2.1 t ht.1), ?_⟩
  intro x hx y _ hxy
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (h.1.intervalIntegrable 0 x)
    (h.1.intervalIntegrable x y)
  have hn : 0 ≤ ∫ t in x..y, f t :=
    intervalIntegral.integral_nonneg hxy (fun t ht => h.2.1 t (le_trans hx ht.1))
  unfold P
  linarith only [hi,hn]

private def AtRat (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∀ q : ℚ, 0 < q → Tendsto (fun T => f T q) atTop (𝓝 (g q))

private theorem P_diff {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    P f b - P f a = ∫ t in a..b, f t := by
  rw [sub_eq_iff_eq_add', P, P]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)).symm

/-- Monotone secants, as in MontgomeryWindowVarianceCriterion, applied
at successive levels of integration. -/
private theorem recover {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ T, 1 < T → increasingProfile (f T)) (hg : Continuous g)
    (h : AtRat (fun T => P (f T)) (P g)) : AtRat f g := by
  have hi (a b : ℚ) (ha : 0 < a) (hab : a < b) :
      Tendsto (fun T : ℝ => ∫ r in (a : ℝ)..(b : ℝ), f T r)
        atTop (𝓝 (∫ r in (a : ℝ)..(b : ℝ), g r)) := by
    have ht := (h b (ha.trans hab)).sub (h a ha)
    rw [P_diff hg] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    exact P_diff (hf T hT).1 _ _
  intro R hR
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨c, hlc, hcr⟩ := exists_between hl
    obtain ⟨d, hd, hn⟩ := Metric.eventually_nhds_iff.mp
      (hg.continuousAt.eventually (lt_mem_nhds hcr))
    obtain ⟨q, hlow, hqr⟩ := exists_rat_btwn
      (show max 0 ((R : ℝ) - d) < (R : ℝ) from max_lt hr (by linarith))
    have hq : 0 < q := by
      exact_mod_cast (lt_of_le_of_lt (le_max_left 0 ((R : ℝ) - d)) hlow)
    have hqR : q < R := by exact_mod_cast hqr
    have hbound : ((R : ℝ) - (q : ℝ)) * c ≤ ∫ r in (q : ℝ)..(R : ℝ), g r := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) hqr.le
        (f := fun _ : ℝ => c) intervalIntegrable_const (hg.intervalIntegrable _ _)
        (fun x hx => (hn (show dist x (R : ℝ) < d by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
          linarith [le_max_right 0 ((R : ℝ) - d), hx.1])).le)
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hle
    have hstrict := (mul_lt_mul_of_pos_left hlc (sub_pos.mpr hqr)).trans_le hbound
    filter_upwards [(hi q R hq hqR).eventually (lt_mem_nhds hstrict),
      eventually_gt_atTop (1 : ℝ)] with T ht hT
    have hupper := intervalIntegral.integral_mono_on (μ := volume) hqr.le
      ((hf T hT).1.intervalIntegrable _ _)
      (g := fun _ : ℝ => f T R) intervalIntegrable_const
      (fun x hx => (hf T hT).2.2
        (le_trans (show (0:ℝ) ≤ q by exact_mod_cast hq.le) hx.1) hr.le hx.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hupper
    by_contra! hle
    exact (not_lt_of_ge (hupper.trans (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hqr.le)))) ht
  · intro u hu
    obtain ⟨c, hrc, hcu⟩ := exists_between hu
    obtain ⟨d, hd, hn⟩ := Metric.eventually_nhds_iff.mp
      (hg.continuousAt.eventually (gt_mem_nhds hrc))
    obtain ⟨q, hrq, hhigh⟩ := exists_rat_btwn (show (R : ℝ) < (R : ℝ) + d by linarith)
    have hRq : R < q := by exact_mod_cast hrq
    have hbound : (∫ r in (R : ℝ)..(q : ℝ), g r) ≤ ((q : ℝ) - (R : ℝ)) * c := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) hrq.le (hg.intervalIntegrable _ _)
        (g := fun _ : ℝ => c) intervalIntegrable_const
        (fun x hx => (hn (show dist x (R : ℝ) < d by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          linarith [hx.2])).le)
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hle
    have hstrict := hbound.trans_lt (mul_lt_mul_of_pos_left hcu (sub_pos.mpr hrq))
    filter_upwards [(hi R q hR hRq).eventually (gt_mem_nhds hstrict),
      eventually_gt_atTop (1 : ℝ)] with T ht hT
    have hlower := intervalIntegral.integral_mono_on (μ := volume) hrq.le
      (f := fun _ : ℝ => f T R) intervalIntegrable_const
      ((hf T hT).1.intervalIntegrable _ _) (fun x hx => (hf T hT).2.2 hr.le (hr.le.trans hx.1) hx.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlower
    by_contra! hle
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hrq.le)).trans hlower)) ht


theorem sine_of_test (h : Vanishing test) : SineWindowMoment := by
  have hp (T : ℝ) (ht : 1 < T) : increasingProfile (unfoldedWindowEnergy T) := by
    have hm := unfoldedWindowEnergy_mono T ht
    refine ⟨contE T,fun r hr => ?_, hm.monotoneOn _⟩
    simpa only [energy_zero_full] using hm hr
  apply sineWindowMoment_of_rational
  refine recover hp continuous_sineWindowEnergy ?_
  refine recover (fun T ht => (hp T ht).integrate) (contP continuous_sineWindowEnergy) ?_
  refine recover (fun T ht => (hp T ht).integrate.integrate)
    (contP (contP continuous_sineWindowEnergy)) ?_
  intro q hq
  have hl := (F_limit h q hq).add_const (P3 sineWindowEnergy q)
  rw [zero_add] at hl
  apply hl.congr'
  exact Eventually.of_forall fun T => by
    change F T q + P3 sineWindowEnergy q = P3 (unfoldedWindowEnergy T) q
    rw [F_eq,sub_add_cancel]

theorem adjacent_limit (h : Vanishing test) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => adjacentResidual T r) atTop (𝓝 0) := by
  have ha (u : ℝ) (hu : 0 < u) : Tendsto (fun T => windowError T u) atTop (𝓝 0) := by
    simpa only [windowError, sub_self] using (sine_of_test h u hu).sub_const (sineWindowEnergy u)
  simpa only [adjacentResidual,mul_zero,sub_zero] using
    ((ha (2*r) (by positivity)).const_mul 2).sub ((ha r hr).const_mul 3)

private theorem primitive_limit {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ T, 1 < T → increasingProfile (f T))
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun T => f T r) atTop (𝓝 (g r)))
    (r : ℝ) (hr : 0 < r) : Tendsto (fun T => P (f T) r) atTop (𝓝 (P g r)) := by
  simp only [P, intervalIntegral.integral_of_le hr.le]
  have hm : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) r), x ∈ Ioc 0 r :=
    ae_restrict_mem measurableSet_Ioc
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => g r+1)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact (hf T ht).1.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (1:ℝ),
      (h r hr).eventually_le_const (lt_add_of_pos_right _ one_pos)] with T ht hu
    filter_upwards [hm] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg ((hf T ht).2.1 x hx.1.le)]
    exact ((hf T ht).2.2 hx.1.le hr.le hx.2).trans hu
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp intervalIntegrable_const
  · exact hm.mono fun x hx => h x hx.1

theorem test_iff_adjacent : Vanishing test ↔ Vanishing adjacentResidual := by
  constructor
  · intro h q hq ε he
    exact (adjacent_limit h (by exact_mod_cast hq : (0:ℝ) < q)).eventually_le_const he
  intro h
  have hp (T : ℝ) (ht : 1 < T) : increasingProfile (unfoldedWindowEnergy T) := by
    have hm := unfoldedWindowEnergy_mono T ht
    refine ⟨contE T,fun r hr => ?_, hm.monotoneOn _⟩
    simpa only [energy_zero_full] using hm hr
  have hw : SineWindowMoment := by
    apply sineWindowMoment_of_rational
    intro q hq
    have he := ((reverseStop_iff_adjacent.mpr h).limit q hq).add_const (sineWindowEnergy q)
    simpa only [windowError,sub_add_cancel,zero_add] using he
  have h1 := primitive_limit hp hw
  have h2 := primitive_limit (fun T ht => (hp T ht).integrate) h1
  have h3 := primitive_limit (fun T ht => (hp T ht).integrate.integrate) h2
  have hl (r : ℝ) (hr : 0 < r) : Tendsto (fun T => F T r) atTop (𝓝 0) := by
    simp_rw [F_eq]
    simpa only [P3,sub_self] using (h3 r hr).sub_const (P3 sineWindowEnergy r)
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have ht := ((hl (4*q) (by positivity)).sub
    ((hl (2*q) (by positivity)).const_mul 20)).add ((hl q hr).const_mul 96)
  simp only [mul_zero,sub_zero,add_zero] at ht
  exact ht.eventually_le_const he

private theorem P_double (f : ℝ → ℝ) :
    P (fun s => f (2*s)) = fun r => P f (2*r)/2 := by
  funext r
  rw [P,intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    mul_zero,smul_eq_mul,P]
  ring

/-- Exact origin of the coefficients. The signed test is a dyadic
difference of the triple width primitive of the requested residual. -/
theorem jump_exact (T r : ℝ) :
    jump T r = 4*P3 (adjacentResidual T) r := by
  have hc : Continuous (windowError T) := (contE T).sub continuous_sineWindowEnergy
  have he : P3 (fun s => windowError T (2*s)) r = F T (2*r)/8 := by
    have hd : P (P (fun s => windowError T (2*s))) =
        fun u => P (P (windowError T)) (2*u)/4 := by
      rw [P_double]
      funext u
      rw [P,intervalIntegral.integral_div,← P, P_double]
      ring
    rw [P3,hd,P,intervalIntegral.integral_div,← P,P_double,F,P3]
    ring
  have h1 : Continuous (fun s => 2*windowError T (2*s)) :=
    continuous_const.mul (hc.comp (continuous_const.mul continuous_id))
  have h2 : Continuous (fun s => 3*windowError T s) := continuous_const.mul hc
  have hm (a : ℝ) (f : ℝ → ℝ) : P3 (fun s => a*f s) r = a * P3 f r := by
    simp only [P3,P,intervalIntegral.integral_const_mul]
  rw [show adjacentResidual T = fun s => 2*windowError T (2*s)-3*windowError T s from rfl,
    P3_sub h1 h2]
  change jump T r = 4 * (P3 (fun s => 2*windowError T (2*s)) r -
    P3 (fun s => 3*windowError T s) r)
  rw [hm 2 (fun s => windowError T (2*s)),hm 3 (windowError T),he]
  unfold jump F
  ring

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.jump_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jump_exact

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.F_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_limit

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.test_iff_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms test_iff_adjacent

end AdjacentSmooth
end RiemannResearch.Analysis.MontgomeryPrimeTrace
