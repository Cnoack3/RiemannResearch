import RiemannResearch.Analysis.FZWeakLimits
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Fourier coefficients of the resonant logarithm

Ford–Zaharescu, https://arxiv.org/abs/math/0405459, Conjecture A and
Corollary 6 give the proposed primitive. The logarithm below is on the
right half-plane. We compute all its nonconstant coefficients explicitly.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

open scoped ComplexConjugate

def disc (r : ℝ) (q : ℤ) (x : ℝ) : ℂ := 1 - (r : ℂ) * wave q x

def harmonicLog (r : ℝ) (q : ℤ) (x : ℝ) := Complex.log (disc r q x)

def bias (K r : ℝ) (q : ℕ) (x : ℝ) := K * (harmonicLog r q x).im

theorem wave_norm (q : ℤ) (x : ℝ) : ‖wave q x‖ = 1 := Circle.norm_coe _

theorem disc_right {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (q : ℤ) (x : ℝ) :
    0 < (disc r q x).re := by
  have h := Complex.re_le_norm ((r : ℂ) * wave q x)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,wave_norm,mul_one] at h
  rw [disc,Complex.sub_re,Complex.one_re]
  linarith

theorem log_conj {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (q : ℤ) (x : ℝ) :
    harmonicLog r (-q) x = conj (harmonicLog r q x) := by
  have he : disc r (-q) x = conj (disc r q x) := by
    simp [disc,wave]
  rw [harmonicLog,he,Complex.log_conj]
  · rfl
  · exact fun h => (disc_right hr hl q x).not_ge (Complex.arg_eq_pi_iff.mp h).1.le

theorem bias_zero {r : ℝ} (_hr : 0 ≤ r) (hl : r < 1) (K : ℝ) (q : ℕ) :
    bias K r q 0 = 0 := by
  have hz : disc r q 0 = ((1-r : ℝ) : ℂ) := by simp [disc,wave]
  rw [bias,harmonicLog,hz,Complex.log_im,Complex.arg_ofReal_of_nonneg
    (sub_nonneg.mpr hl.le),mul_zero]

theorem bias_odd {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (K : ℝ) (q : ℕ) (x : ℝ) :
    bias K r q (1-x) = -bias K r q x := by
  have he : wave q (1-x) = wave (-(q : ℤ)) x := by
    rw [wave,AddCircle.coe_sub,AddCircle.coe_period,zero_sub,wave]
    simp [fourier_apply]
  have hh : harmonicLog r q (1-x) = harmonicLog r (-(q : ℤ)) x := by
    simp only [harmonicLog,disc,he]
  rw [bias,hh,log_conj hr hl,Complex.conj_im,bias,mul_neg]

theorem smooth_bias {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (K : ℝ) (q : ℕ) :
    ContDiff ℝ 1 (bias K r q) := by
  have hw : ContDiff ℝ 1 (wave q) := by
    unfold wave
    simp only [fourier_coe_apply]
    have hc : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
    simp only [Complex.ofReal_one,div_one]
    exact (contDiff_const.mul hc).cexp
  have hm (x : ℝ) : disc r q x ∈ Complex.slitPlane := Or.inl (disc_right hr hl q x)
  have hd : ContDiff ℝ 1 (disc r q) := contDiff_const.sub (contDiff_const.mul hw)
  have hh : ContDiff ℝ 1 (harmonicLog r q) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact ((Complex.contDiffAt_log (n:=1) (hm x)).restrict_scalars ℝ).comp x hd.contDiffAt
  exact contDiff_const.mul (Complex.imCLM.contDiff.comp hh)

theorem wave_power (q : ℤ) (k : ℕ) (x : ℝ) :
    wave q x ^ k = wave ((k : ℤ)*q) x := by
  induction k with
  | zero => simp [wave_zero]
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
    exact fourier_add.symm


def term (r : ℝ) (q n : ℤ) (j : ℕ) (x : ℝ) : ℂ :=
  (-((r : ℂ)^j)/(j : ℂ)) * (wave ((j : ℤ)*q) x * wave n x)

theorem series_log {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (q n : ℤ) (x : ℝ) :
    HasSum (fun j => term r q n j x) (harmonicLog r q x * wave n x) := by
  have hz : ‖-((r : ℂ) * wave q x)‖ < 1 := by
    rwa [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr,wave_norm,mul_one]
  have h := (Complex.hasSum_taylorSeries_log hz).mul_right (wave n x)
  rw [← sub_eq_add_neg] at h
  refine h.congr_fun fun k => ?_
  unfold term
  rw [← wave_power,neg_pow ((r : ℂ) * wave q x),mul_pow,pow_succ (-1 : ℂ) k]
  have he : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination ((r : ℂ)^k * wave q x ^ k / (k : ℂ) * wave n x) * he

theorem integral_log {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (q n : ℤ) :
    (∫ x, harmonicLog r q x * wave n x ∂unitMeasure) =
      ∑' j : ℕ, if -((j : ℤ)*q) = n then -((r : ℂ)^j)/(j : ℂ) else 0 := by
  have hi (j : ℕ) : Integrable (term r q n j) unitMeasure :=
    on_unit (continuous_const.mul ((wave_cont _).mul (wave_cont _)))
  have hs : Summable (fun j : ℕ => ∫ x, ‖term r q n j x‖ ∂unitMeasure) := by
    refine (summable_geometric_of_lt_one hr hl).of_nonneg_of_le
      (fun j => integral_nonneg (fun x => norm_nonneg _)) fun j => ?_
    calc
      _ ≤ ∫ _ : ℝ, r^j ∂unitMeasure := by
        refine integral_mono (hi j).norm (integrable_const _) fun x => ?_
        simp only [term,norm_mul,norm_div,norm_neg,norm_pow,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg hr,wave_norm,mul_one,Complex.norm_natCast]
        rcases Nat.eq_zero_or_pos j with rfl|h
        · simp
        exact div_le_self (by positivity) (by exact_mod_cast h)
      _ = _ := by simp [unitMeasure,Real.volume_real_Ioc]
  have ht := (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq
  simp_rw [(series_log hr hl q n _).tsum_eq] at ht
  rw [← ht]
  refine tsum_congr fun j => ?_
  unfold term
  rw [integral_const_mul,wave_moment]
  split <;> simp

theorem log_int {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (q n : ℤ) :
    Integrable (fun x => harmonicLog r q x * wave n x) unitMeasure := by
  have hw : Continuous (disc r q) := continuous_const.sub (continuous_const.mul (wave_cont q))
  exact on_unit ((hw.clog (fun x => Or.inl (disc_right hr hl q x))).mul (wave_cont n))

theorem pair_bias {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (K : ℝ) (q : ℕ) (n : ℤ) :
    pair (bias K r q) (wave n) =
    (K : ℂ) / (2*Complex.I) * ((∫ x, harmonicLog r q x * wave n x ∂unitMeasure) -
      ∫ x, harmonicLog r (-(q : ℤ)) x * wave n x ∂unitMeasure) := by
  rw [← integral_sub (log_int hr hl _ _) (log_int hr hl _ _),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [log_conj hr hl,bias,Complex.ofReal_mul]
  have hi (z : ℂ) : z - conj z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [← sub_mul,hi]
  field_simp

theorem pos_log_zero {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) {q : ℕ} (hq : 0 < q)
    {n : ℤ} (hn : 0 < n) : (∫ x, harmonicLog r q x * wave n x ∂unitMeasure) = 0 := by
  rw [integral_log hr hl]
  rw [tsum_eq_single 0]
  · simp
  intro j _
  refine if_neg ?_
  have : 0 ≤ (j : ℤ)*q := by positivity
  omega

theorem bias_mode_mul {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (K : ℝ)
    {q j : ℕ} (hq : 0 < q) (hj : 0 < j) :
    rate ((j : ℤ)*q) * pair (bias K r q) (wave ((j : ℤ)*q)) =
      ((Real.pi * q * K * r^j : ℝ) : ℂ) := by
  rw [pair_bias hr hl,pos_log_zero hr hl hq (by positivity),integral_log hr hl,
    tsum_eq_single j]
  · rw [mul_neg,neg_neg,if_pos rfl,rate]
    push_cast
    have hI := Complex.I_ne_zero
    have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    field_simp
    ring
  · intro i hne
    simp only [mul_neg,neg_neg]
    rw [if_neg]
    intro he
    have e := mul_right_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne') he
    exact hne (by exact_mod_cast e)

theorem bias_mode_miss {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (K : ℝ)
    {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (hm : ¬q ∣ n) :
    pair (bias K r q) (wave (n : ℤ)) = 0 := by
  rw [pair_bias hr hl,pos_log_zero hr hl hq (by positivity),integral_log hr hl,
    tsum_eq_single 0]
  · simp
  intro j _
  refine if_neg fun he => hm ⟨j,?_⟩
  rw [mul_neg,neg_neg,mul_comm] at he
  exact_mod_cast he.symm


theorem circle_square {r : ℝ} (hr : 0 ≤ r) (q : ℤ) (x : ℝ) :
    r^2 * ‖disc r q x‖^2 - (disc r q x).im^2 =
      (r^2 - ((r : ℂ) * wave q x).re)^2 := by
  have h := Complex.sq_norm ((r : ℂ) * wave q x)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,wave_norm,
    mul_one,Complex.normSq_apply] at h
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [disc,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linear_combination (r^2 - 1) * h.symm

theorem bias_bound {r K : ℝ} (hr : 0 ≤ r) (hl : r < 1) (hK : 0 ≤ K)
    (q : ℕ) (x : ℝ) : |bias K r q x| ≤ K * Real.arcsin r := by
  have h := disc_right hr hl q x
  have ht : 0 < ‖disc r q x‖ := h.trans_le (Complex.re_le_norm _)
  have hc : |(disc r q x).im / ‖disc r q x‖| ≤ r := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    linarith [circle_square hr q x,sq_nonneg (r^2 - ((r : ℂ)*wave q x).re)]
  rw [bias,abs_mul,abs_of_nonneg hK,harmonicLog,Complex.log_im,Complex.arg,if_pos h.le]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,Real.arcsin_le_arcsin
    (abs_le.mp hc).2⟩) hK
  rw [← Real.arcsin_neg]
  exact Real.arcsin_le_arcsin (abs_le.mp hc).1


theorem bias_attained {r K : ℝ} (hr : 0 ≤ r) (hl : r < 1) (hK : 0 ≤ K)
    {q : ℕ} (hq : 0 < q) :
    ∃ y ∈ Icc (0 : ℝ) 1, |bias K r q y| = K * Real.arcsin r := by
  let y := Real.arccos r / (2 * Real.pi * (q : ℝ))
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd : 0 < 2 * Real.pi * (q : ℝ) := by positivity
  refine ⟨y,⟨div_nonneg (Real.arccos_nonneg _) hd.le, (div_le_iff₀ hd).mpr ?_⟩,?_⟩
  · nlinarith [Real.arccos_le_pi r,Real.pi_pos]
  have hw : (wave q y).re = r := by
    rw [wave,fourier_coe_apply]
    have he : 2 * (Real.pi : ℂ) * Complex.I * (↑(q : ℤ) : ℂ) * ↑y / (↑(1 : ℝ) : ℂ) =
        ↑(Real.arccos r) * Complex.I := by
      have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      unfold y
      push_cast
      field_simp
    rw [he,Complex.exp_ofReal_mul_I_re,Real.cos_arccos (by linarith) hl.le]
  have hrw : ((r : ℂ)*wave q y).re = r^2 := by simp [hw,sq]
  have h := disc_right hr hl q y
  have ht : 0 < ‖disc r q y‖ := h.trans_le (Complex.re_le_norm _)
  have hc : |(disc r q y).im / ‖disc r q y‖| = r := by
    rw [abs_div,abs_of_pos ht,div_eq_iff ht.ne']
    apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg hr ht.le)).mp
    rw [sq_abs,mul_pow]
    have h0 := circle_square hr q y
    rw [hrw,sub_self] at h0
    linarith
  rw [bias,abs_mul,abs_of_nonneg hK,harmonicLog,Complex.log_im,Complex.arg,if_pos h.le]
  congr 1
  generalize (disc r q y).im / ‖disc r q y‖ = v at *
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h] at hc
    rw [hc,abs_of_nonneg (Real.arcsin_nonneg.mpr hr)]
  · rw [abs_of_nonpos h] at hc
    rw [show v = -r by linarith,Real.arcsin_neg,abs_neg,
      abs_of_nonneg (Real.arcsin_nonneg.mpr hr)]

end RiemannResearch.Analysis.FZInterval
