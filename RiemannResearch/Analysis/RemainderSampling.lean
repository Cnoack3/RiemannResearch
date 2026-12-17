import RiemannResearch.Analysis.HurwitzEulerMaclaurin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic
/-!
# Scaled remainder samples
Source: supplied *Random prime powers and zeta ordinates*, §4.
The error is the absolutely convergent Euler--Maclaurin remainder with
the periodic Bernoulli factor, kept separately from the leading two terms.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.RemainderSampling
open HurwitzEulerMaclaurin

def raw (m : ℕ) (s : ℂ) : ℂ :=
  (m:ℂ)^s * ∑' n : ℕ, ((Int.fract ((n:ℝ)/m) : ℝ) : ℂ) * (n:ℂ)^(-(1+s))

def remTerm (m k : ℕ) (s : ℂ) : ℂ :=
  ((m:ℂ)^s * ((1+s)*(1+s+1)/2)) *
    remainderIntegral ((m:ℝ)*((k:ℝ)+1)) (1+s)

def error (m : ℕ) (s : ℂ) := ∑' k : ℕ, remTerm m k s

def expansion (s : ℂ) : Prop :=
  ∀ᶠ m : ℕ in atTop, raw m s =
    ((m:ℂ)^(s-1)-1/s) * riemannZeta s - riemannZeta (1+s)/(2*m) + error m s

theorem rem_bound {s : ℂ} (hs : 0 < s.re) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ‖remTerm m k s‖ ≤
      (‖(1+s)*(1+s+1)/2‖ / (m:ℝ)^2) * ((k:ℝ)+1)^(-2-s.re) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := norm_remainderIntegral_le (q := (m:ℝ)*((k:ℝ)+1)) (by positivity)
    (s := 1+s) (by simp; linarith)
  have h1 : 1 ≤ 4*((1+s).re+1) := by simp; linarith
  have hl := h.trans (div_le_self (by positivity) h1)
  unfold remTerm
  rw [norm_mul, norm_mul, show (m:ℂ) = ((m:ℝ):ℂ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos hm']
  apply (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (m:ℝ)^s.re * ‖(1+s)*(1+s+1)/2‖)).trans_eq
  rw [show -(1+s).re - 1 = -2 - s.re by simp; ring, Real.mul_rpow hm'.le (by positivity)]
  have ht : (m:ℝ)^s.re * (m:ℝ)^(-2-s.re) = ((m:ℝ)^2)⁻¹ := by
    rw [← Real.rpow_add hm', show s.re+(-2-s.re) = -(2:ℝ) by ring,
      Real.rpow_neg hm'.le, Real.rpow_two]
  rw [div_eq_mul_inv _ ((m:ℝ)^2), ← ht]
  ring

theorem summable_remainder {s : ℂ} (hs : 0 < s.re) {m : ℕ} (hm : 0 < m) :
    Summable (fun k => remTerm m k s) := by
  have h : Summable (fun k : ℕ => ((k:ℝ)+1)^(-2-s.re)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
        (show -2-s.re < -1 by linarith))
  exact Summable.of_norm_bounded (h.mul_left _) (rem_bound hs hm)

theorem scaled_error {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun m : ℕ => (m:ℂ) * error m s) atTop (𝓝 0) := by
  let C := ‖(1+s)*(1+s+1)/2‖
  let w (k : ℕ) := ((k:ℝ)+1)^(-2-s.re)
  have hw : Summable w := by
    simpa only [w, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
        (show -2-s.re < -1 by linarith))
  have ht : Tendsto (fun m : ℕ => (C * ∑' k, w k) / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h : ‖error m s‖ ≤ C / (m:ℝ)^2 * ∑' k, w k :=
    tsum_of_norm_bounded (hw.hasSum.mul_left _) (rem_bound hs hm)
  rw [norm_mul, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left h hm'.le).trans_eq (by field_simp)

theorem decay {s : ℂ} (hs : s.re < 1) :
    Tendsto (fun m : ℕ => (m:ℂ)^(s-1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_rpow_neg_atTop (show 0 < 1-s.re by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simp only [Function.comp_apply, show (m:ℂ) = ((m:ℝ):ℂ) from (Complex.ofReal_natCast _).symm,
    Complex.norm_cpow_eq_rpow_re_of_pos hm', Complex.sub_re, Complex.one_re, neg_sub]

theorem unscale {f : ℕ → ℂ} {c : ℂ}
    (h : Tendsto (fun m : ℕ => (m:ℂ) * f m) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (h.norm.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ (by positivity)]

theorem raw_limit {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) (he : expansion s) :
    Tendsto (fun m => raw m s) atTop (𝓝 (-riemannZeta s / s)) := by
  have hq : Tendsto (fun m : ℕ => riemannZeta (1+s) / (2*m)) atTop (𝓝 (0:ℂ)) := by
    apply unscale (c := riemannZeta (1+s)/2)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm0]
  have h := ((((decay ht).sub_const (1/s)).mul_const (riemannZeta s)).sub hq).add
    (unscale (scaled_error hs))
  rw [show (0-1/s) * riemannZeta s - 0 + 0 = -riemannZeta s / s by ring] at h
  exact h.congr' (he.mono (fun _ e => e.symm))

theorem scaled_iff {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) (he : expansion s) :
    riemannZeta s = 0 ↔
      Tendsto (fun m : ℕ => (m:ℂ)*raw m s) atTop (𝓝 (-riemannZeta (1+s)/2)) := by
  constructor
  · intro hz
    have h := (scaled_error hs).const_add (-riemannZeta (1+s)/2)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [he, eventually_gt_atTop 0] with m hm hm'
    rw [hm, hz, mul_zero]
    have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm'.ne'
    field_simp [hm0]
    ring
  · intro h
    have h0 := tendsto_nhds_unique (raw_limit hs ht he) (unscale h)
    have hn : s ≠ 0 := by intro h'; simp [h'] at hs
    simpa [hn] using (div_eq_zero_iff.mp h0)

/-- The normalizing Mellin sample is kept in the ratio. -/
theorem normalized_iff {s a : ℂ} (hs : 0 < s.re) (ht : s.re < 1) (he : expansion s)
    (ha : 0 < a.re) (hb : a.re < 1) (hea : expansion a) (hne : riemannZeta a ≠ 0) :
    riemannZeta s = 0 ↔
      Tendsto (fun m : ℕ => (m:ℂ) * (raw m s / raw m a)) atTop
        (𝓝 (a * riemannZeta (1+s) / (2 * riemannZeta a))) := by
  have hn : a ≠ 0 := by intro h'; simp [h'] at ha
  have hl := raw_limit ha hb hea
  have hd : -riemannZeta a / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hne) hn
  rw [scaled_iff hs ht he]
  constructor
  · intro h
    have hh := h.div hl hd
    rw [show -riemannZeta (1+s)/2 / (-riemannZeta a/a) =
      a * riemannZeta (1+s) / (2 * riemannZeta a) by field_simp] at hh
    simpa only [Pi.div_def, mul_div_assoc] using hh
  · intro h
    have hh := h.mul hl
    rw [show a * riemannZeta (1+s) / (2 * riemannZeta a) * (-riemannZeta a/a) =
      -riemannZeta (1+s)/2 by field_simp] at hh
    apply hh.congr'
    filter_upwards [hl.eventually (isOpen_ne.mem_nhds hd)] with m hm
    rw [mul_assoc, div_mul_cancel₀ _ hm]

end RiemannResearch.Analysis.RemainderSampling
