import RiemannResearch.Analysis.MellinSampleNormalization
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.SuperexponentialTranslation
import RiemannResearch.Analysis.SmoothSuperexponentialDecay
import RiemannResearch.RH.WeilNoncompactExplicitFormula
import RiemannResearch.RH.WeilExplicitFormula.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A translated modulated Gaussian in the actual Weil formula

Source: *Mellin sampling at zeta ordinates*, page 5, proof of (B).
Use a single complex packet. Its real part on the critical line takes
both terms of the paper into account via the reflected ordinates.
-/

noncomputable section
open Filter MeasureTheory Zeta23 Complex ArithmeticFunction
open RiemannResearch.RH.SignedWeilCorrelation
namespace RiemannResearch.Analysis.MellinSampleGaussian

def atom (R t : ℝ) : ℂ :=
  cexp ((-(R:ℂ)/2) * (t:ℂ)^2 + (-I*(R:ℂ)) * (t:ℂ))

def packet (R x t : ℝ) : ℂ := atom R (t-x)

theorem atom_norm (R t : ℝ) :
    ‖atom R t‖ = Real.exp (-(R/2)*t^2) := by
  rw [atom, Complex.norm_exp]
  congr 1
  simp [pow_two]
  ring

theorem atom_decay {R : ℝ} (hR : 0 < R) : SuperexponentialDecay (atom R) := by
  intro a ha
  refine ⟨Real.exp (a^2/(2*R)), Real.exp_pos _, fun t => ?_⟩
  rw [atom_norm, ← Real.exp_add, Real.exp_le_exp]
  have h := sq_nonneg (R * |t| - a)
  rw [sub_sq, mul_pow, sq_abs] at h
  field_simp
  nlinarith

private inductive PacketTerm (R : ℝ) : (ℝ → ℂ) → Prop
  | base : PacketTerm R (atom R)
  | add {f g} : PacketTerm R f → PacketTerm R g → PacketTerm R (fun t => f t + g t)
  | scale (z : ℂ) {f} : PacketTerm R f → PacketTerm R (fun t => z * f t)
  | time {f} : PacketTerm R f → PacketTerm R (fun t => (t:ℂ) * f t)

private theorem PacketTerm.decay {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ} (hf : PacketTerm R f) :
    SuperexponentialDecay f := by
  induction hf with
  | base => exact atom_decay hR
  | @add f g _ _ hf hg =>
    intro a ha
    obtain ⟨C,hC,hf⟩ := hf a ha
    obtain ⟨D,hD,hg⟩ := hg a ha
    refine ⟨C+D, by positivity, fun t => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add (hf t) (hg t)
  | @scale z f _ hf =>
    intro a ha
    obtain ⟨C,hC,hf⟩ := hf a ha
    refine ⟨(‖z‖+1)*C, by positivity, fun t => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (by linarith) (hf t) (norm_nonneg _) (by positivity)
  | @time f _ hf =>
    intro a ha
    obtain ⟨C,hC,hf⟩ := hf (a+1) (by linarith)
    refine ⟨C,hC,fun t => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    apply (mul_le_mul ht (hf t) (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [mul_left_comm, ← Real.exp_add, show |t| + -(a+1) * |t| = -a * |t| by ring]

private theorem PacketTerm.diff {R : ℝ} {f : ℝ → ℂ} (hf : PacketTerm R f) :
    Differentiable ℝ f := by
  induction hf with
  | base => unfold atom; fun_prop
  | add _ _ hf hg => exact hf.add hg
  | scale z _ hf => exact differentiable_const z |>.mul hf
  | time _ hf => exact Complex.differentiable_ofReal.mul hf

private theorem PacketTerm.derived {R : ℝ} {f : ℝ → ℂ} (hf : PacketTerm R f) :
    PacketTerm R (deriv f) := by
  induction hf with
  | base =>
    have he : deriv (atom R) = fun t : ℝ =>
        (-(R:ℂ)) * ((t:ℂ) * atom R t) + (-I * (R:ℂ)) * atom R t := by
      funext t
      have ht := Complex.hasDerivAt_ofReal t
      have h := (((ht.pow 2).const_mul (-(R:ℂ)/2)).add
        (ht.const_mul (-I*(R:ℂ)))).cexp
      simp only [Pi.add_apply, Pi.pow_apply] at h
      unfold atom
      rw [h.deriv]
      ring
    rw [he]
    exact .add (.scale _ (.time .base)) (.scale _ .base)
  | @add f g hf hg df dg =>
    have he : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t :=
      funext fun t => (hf.diff t).hasDerivAt.add (hg.diff t).hasDerivAt |>.deriv
    rw [he]
    exact .add df dg
  | @scale z f hf df =>
    have he : deriv (fun t => z * f t) = fun t => z * deriv f t :=
      funext fun t => (hf.diff t).hasDerivAt.const_mul z |>.deriv
    rw [he]
    exact .scale z df
  | @time f hf df =>
    have he : deriv (fun t : ℝ => (t:ℂ) * f t) = fun t => f t + (t:ℂ) * deriv f t :=
      funext fun t => by
        simpa only [one_mul, Pi.mul_apply] using!
          ((Complex.hasDerivAt_ofReal t).mul (hf.diff t).hasDerivAt).deriv
    rw [he]
    exact .add hf (.time df)

theorem atom_smooth {R : ℝ} (hR : 0 < R) : SmoothSuperexponentialDecay (atom R) := by
  have ho : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  refine ⟨((contDiff_const.mul (ho.pow 2)).add (contDiff_const.mul ho)).cexp,
    fun j => ?_⟩
  apply PacketTerm.decay hR
  induction j with
  | zero => rw [iteratedDeriv_zero]; exact .base
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.derived

theorem packet_smooth {R : ℝ} (hR : 0 < R) (x : ℝ) :
    SmoothSuperexponentialDecay (packet R x) := (atom_smooth hR).translate x

/-- The literal explicit formula on one complex packet. -/
theorem packet_weil {R : ℝ} (hR : 0 < R) (x : ℝ) :
    (∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℂ) *
      paperFT (packet R x) (gammaOf ρ)) = EF.literatureRHS (packet R x) :=
  actual_noncompact_literal_Weil_explicit_formula (packet_smooth hR x)


def prefactor (R : ℝ) := Real.sqrt (Real.pi / (R/2))

theorem prefactor_pos {R : ℝ} (hR : 0 < R) : 0 < prefactor R := by
  unfold prefactor
  positivity

/-- Fourier transform in the angular convention, valid also at the two poles. -/
theorem packet_transform {R : ℝ} (hR : 0 < R) (x : ℝ) (z : ℂ) :
    paperFT (packet R x) z =
      (prefactor R : ℂ) * cexp (I*z*x - (z-R)^2 / (2*R)) := by
  let b := -(R:ℂ)/2
  let c := (R:ℂ)*x - I*R + I*z
  let d := -(R:ℂ)/2 * (x:ℂ)^2 + I*R*x
  have hb : b.re < 0 := by dsimp [b]; simp; linarith
  have h (t : ℝ) : packet R x t * cexp (I*z*t) =
      cexp (b*(t:ℂ)^2 + c*t + d) := by
    rw [packet, atom, ← Complex.exp_add, ofReal_sub]
    congr 1
    unfold b c d
    ring
  unfold paperFT
  simp_rw [h]
  rw [integral_cexp_quadratic hb]
  have h₁ : (Real.pi / -b : ℂ) ^ (1 / 2 : ℂ) = (prefactor R : ℂ) := by
    unfold prefactor b
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rw [neg_div, neg_neg]
  have h₂ : d - c ^ 2 / (4 * b) = I * z * x - (z-R)^2 / (2*R) := by
    have h0 : (R:ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
    unfold b c d
    field_simp
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [h₁,h₂]


theorem packet_transform_real {R : ℝ} (hR : 0 < R) (x t : ℝ) :
    (paperFT (packet R x) (t : ℂ)).re =
      prefactor R * (weight R t * Real.cos (t*x)) := by
  rw [packet_transform hR, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_re]
  have h : I * (t:ℂ) * (x:ℂ) - ((t:ℂ)-R)^2 / (2*R) =
      ((-((t-R)^2)/(2*R):ℝ):ℂ) + ((t*x:ℝ):ℂ)*I := by push_cast; ring
  rw [h]
  simp only [weight, add_re, add_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_re, mul_im, I_re, I_im, mul_zero, mul_one, add_zero, sub_zero, zero_add]

theorem prime_packet_le {R : ℝ} (hR : 0 < R) (y : Reading) (n : ℕ) :
    ‖((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (packet R (phase y) (Real.log n) + packet R (phase y) (-Real.log n))‖ ≤
      2 * primeTerm R y n := by
  have hy := phase_lower y
  have hlog : 0 ≤ Real.log n := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hp : 0 ≤ vonMangoldt n / Real.sqrt n :=
    div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, primeTerm,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hp
  rw [packet, packet, atom_norm, atom_norm, two_mul]
  refine add_le_add le_rfl (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  nlinarith [mul_nonneg hlog (show 0 ≤ phase y by linarith)]

theorem prime_series_le {R : ℝ} (hR : 1 ≤ R) (y : Reading) :
    ‖∑' n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (packet R (phase y) (Real.log n) + packet R (phase y) (-Real.log n))‖ ≤
      2 * ∑' n, primeTerm R y n := by
  have hR' : 0 < R := by linarith
  have hs := summable_paired_primePowerTerm (packet_smooth hR' (phase y)).decay
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (prime_packet_le hR' y) ((series_bound hR y.property).1.mul_left 2))


def poleConstant := Real.exp (1 + Real.log (shift+1))

theorem packet_pole {R : ℝ} (hR : 1 ≤ R) (y : Reading) (s : ℝ) (hs : s ^ 2 = 1) :
    ‖paperFT (packet R (phase y)) (I * s / 2)‖ ≤
      prefactor R * (poleConstant * Real.exp (-R/2)) := by
  have hp : 0 < R := by linarith
  rw [packet_transform hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (prefactor_pos hp), Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (prefactor_pos hp).le
  rw [poleConstant, ← Real.exp_add, Real.exp_le_exp]
  have hx : phase y ≤ Real.log (shift + 1) :=
    Real.log_le_log (by linarith [shift_bounds.1, y.property.1]) (by linarith [y.property.2])
  have hh : -1 ≤ s := by nlinarith
  have hxx := phase_lower y
  have hε : 1 / (8*R) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : I * (I * (s:ℂ) / 2) * phase y -
      (I * (s:ℂ) / 2 - R)^2 / (2 * R) =
      ((-s * phase y / 2 + 1 / (8*R) - R/2 : ℝ) : ℂ) + I * ((s/2 : ℝ):ℂ) := by
    have h0 : (R:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    have hs' : (s:ℂ)^2 = 1 := by exact_mod_cast hs
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq, hs']
    ring
  rw [he]
  simp only [Complex.add_re, ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1+s) (show 0 ≤ phase y by linarith)]

theorem packet_pole_pair {R : ℝ} (hR : 1 ≤ R) (y : Reading) :
    ‖paperFT (packet R (phase y)) (I/2) + paperFT (packet R (phase y)) (-I/2)‖ ≤
      2 * (prefactor R * (poleConstant * Real.exp (-R/2))) := by
  refine (norm_add_le _ _).trans ?_
  rw [two_mul]
  apply add_le_add
  · simpa using packet_pole hR y 1 (by norm_num)
  · simpa using packet_pole hR y (-1) (by norm_num)

end RiemannResearch.Analysis.MellinSampleGaussian
