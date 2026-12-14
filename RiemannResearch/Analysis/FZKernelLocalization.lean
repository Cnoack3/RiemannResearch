import RiemannResearch.Analysis.FZTiltedKernel
import RiemannResearch.Analysis.FZCircleWindows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Localization of the tilted kernel

All estimates use finite geometric sums. The last two short factors are
integrated by Parseval to avoid any loss in the logarithmic bandwidth.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem angle_lower {d : ℝ} (hd : |d| ≤ 1 / 2) :
    2 * |d| ≤ |Real.sin (π * d)| := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg d))
    (by nlinarith [Real.pi_pos] : π * |d| ≤ π/2)
  rw [show 2 / π * (π * |d|) = 2 * |d| by field_simp] at h
  rcases le_total 0 d with hp | hn
  · rw [abs_of_nonneg hp] at h ⊢
    exact h.trans (le_abs_self _)
  · rw [abs_of_nonpos hn] at h ⊢
    rw [mul_neg π d,Real.sin_neg] at h
    exact h.trans (neg_le_abs _)

theorem wave_angle (x t : ℝ) :
    wave 1 (x-t) = Complex.exp ((↑(π * offset x t) : ℂ)*Complex.I) ^ 2 := by
  have he : wave 1 (x-t) = wave 1 (offset x t) := by
    rw [← wave_fract 1 (x-t),← wave_fract 1 (offset x t)]
    rw [show offset x t = x-t - ↑⌊x-t+1/2⌋ by unfold offset Int.fract; ring,
      Int.fract_sub_intCast]
  rw [he,wave,fourier_coe_apply,sq,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tilted_gap (x v t : ℝ) :
    2 * |offset x t| ≤ ‖mode x v t 1 - 1‖ := by
  let u := π * offset x t
  let p := Complex.exp ((u : ℂ)*Complex.I)
  have h0 : |offset x t| ≤ 1/2 := by
    unfold offset
    exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (x-t+1/2)],
      by linarith [Int.fract_lt_one (x-t+1/2)]⟩
  have h1 : ‖p‖ = 1 := by simp [p,Complex.norm_exp]
  have hu : p * Complex.exp (-((u : ℂ)*Complex.I)) = 1 := by
    unfold p
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have he : mode x v t 1 - 1 =
      p * ((Real.exp v : ℂ)*p - Complex.exp (-((u : ℂ)*Complex.I))) := by
    rw [mode,wave_angle,Int.cast_one,mul_one,← Complex.ofReal_exp,mul_sub,hu]
    change _ * p^2 - 1 = _
    ring
  rw [he,norm_mul,h1,one_mul]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [Complex.sub_im,Complex.neg_im,p,Complex.exp_im,
    Complex.neg_re,Complex.mul_re,Complex.mul_im,Complex.I_im,Complex.I_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,
    mul_one,Real.sin_neg,neg_zero,Real.exp_zero,one_mul]
  rw [show Real.exp v * Real.sin u - -Real.sin u =
      (Real.exp v + 1) * Real.sin u by ring,abs_mul,abs_of_pos (by positivity : 0 < Real.exp v + 1)]
  exact (angle_lower h0).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.exp_pos v]))

theorem mode_nat_pow (x v t : ℝ) (n : ℕ) :
    mode x v t (n : ℤ) = mode x v t 1 ^ n := by
  induction n with
  | zero => simp [mode_zero]
  | succ n ih => rw [Nat.cast_succ,← mode_add,ih,pow_succ]

theorem packet_simple (n : ℕ) (x v t : ℝ) :
    ‖packet n x v t‖ ≤ n * Real.exp (n * |v|) := by
  refine (_root_.norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j (hj : j ∈ Finset.range n) =>
    show ‖mode x v t j‖ ≤ Real.exp (n * |v|) by
      rw [mode_norm,Real.exp_le_exp,Int.cast_natCast,mul_comm v]
      have hj' : (j:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact (mul_le_mul_of_nonneg_left (le_abs_self v) (by positivity : 0 ≤ (j:ℝ))).trans
        (mul_le_mul_of_nonneg_right hj' (abs_nonneg _)))).trans_eq (by simp)

theorem packet_edge (n : ℕ) (x v t : ℝ) :
    ‖packet n x v t‖ * |offset x t| ≤ Real.exp (n * |v|) := by
  have he : packet n x v t * (mode x v t 1 - 1) = mode x v t (n : ℤ) - 1 := by
    simp only [packet,mode_nat_pow,geom_sum_mul]
  have h := mul_le_mul_of_nonneg_left (tilted_gap x v t) (norm_nonneg (packet n x v t))
  rw [← norm_mul,he] at h
  have hh := h.trans (norm_sub_le _ _)
  rw [mode_norm,Int.cast_natCast,norm_one] at hh
  have hv : Real.exp (v*n) ≤ Real.exp (n*|v|) :=
    Real.exp_le_exp.mpr (by rw [mul_comm v]; gcongr; exact le_abs_self _)
  linarith [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (n:ℝ)*|v|)]

theorem packet_localized (n : ℕ) (x v t : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ‖packet n x v t‖ * (1 + L*|offset x t|) ≤
      (n + L) * Real.exp (n*|v|) := by
  linarith only [packet_simple n x v t,
    mul_le_mul_of_nonneg_left (packet_edge n x v t) hL]


theorem packet_flip (n : ℕ) (x v t : ℝ) :
    ‖packet n (-x) (-v) (-t)‖ = ‖packet n x (-v) t‖ := by
  have he : packet n (-x) (-v) (-t) = conj (packet n x (-v) t) := by
    simp only [packet,map_sum,mode_rev x v t,mode_conj,neg_neg]
  rw [he,RCLike.norm_conj]

theorem kernel_pointwise {n : ℕ} (hn : 0 < n) {L H : ℝ}
    (hL : 0 ≤ L) (hH : L ≤ H*n) (x v t : ℝ) :
    ‖kernel n x v t‖ * (1 + L * |offset x t|)^2 ≤
      ((1+H)*(3+H) * Real.exp (4*n*|v|) / n) * ‖packet n x v t‖^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hHp : 0 ≤ H := nonneg_of_mul_nonneg_left (hL.trans hH) hn'
  let W := 1 + L * |offset x t|
  have hw : 0 ≤ W := by unfold W; positivity
  have h1 := packet_localized n x v t hL
  have h2 := packet_localized (3*n) x (-v) t hL
  rw [abs_neg] at h2
  push_cast at h2
  have hb := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [kernel,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,packet_flip]
  have hq : ((n:ℝ)+L) * Real.exp (n*|v|) * ((3*(n:ℝ)+L)*Real.exp (3*n*|v|)) ≤
      ((n:ℝ)+H*n) * Real.exp (n*|v|) * ((3*(n:ℝ)+H*n)*Real.exp (3*n*|v|)) := by
    gcongr
  have h := mul_le_mul_of_nonneg_right (hb.trans hq)
    (by positivity : 0 ≤ ‖packet n x v t‖^2 / (n:ℝ)^3)
  calc
    _ = (‖packet n x v t‖ * W *
          (‖packet (3*n) x (-v) t‖ * W)) * (‖packet n x v t‖^2 / (n:ℝ)^3) := by unfold W; ring
    _ ≤ _ := h
    _ = _ := by
      rw [mul_mul_mul_comm ((n:ℝ)+H*n),← Real.exp_add,
        show (n:ℝ)*|v| + 3*n*|v| = 4*n*|v| by ring]
      field_simp

theorem packet_energy_le (n : ℕ) (x v : ℝ) :
    (∫ t, ‖packet n x v t‖^2 ∂unitMeasure) ≤ n * Real.exp (2*n*|v|) := by
  rw [packet_parseval]
  refine le_trans (b:=∑ _ ∈ Finset.range n, Real.exp (2*n*|v|)) ?_ (by simp)
  refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self v) (by positivity : 0 ≤ (j:ℝ)),
    mul_le_mul_of_nonneg_right hj' (abs_nonneg v)]

end RiemannResearch.Analysis.FZInterval
