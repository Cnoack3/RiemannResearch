import RiemannResearch.Analysis.TwoPrimeMellinLaw
import RiemannResearch.Analysis.MellinSampleFormula
import RiemannResearch.Analysis.MellinSampleArch
import RiemannResearch.Analysis.MellinSampleWeil
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSampleNormalization
import RiemannResearch.Analysis.MellinSampleFolding
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.RH.WeilExplicitFormula.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import RiemannResearch.Analysis.MellinSampleEnvelope

/-!
# Signed Gaussian cancellation for the fixed-width Poisson phase

Adapt the Gaussian contour and explicit formula estimates of
`MellinSampleArch`, `MellinSampleFormula`, `MellinSampleWeil`,
`MellinSampleNormalization`, `MellinSampleEnvelope` and `MellinSampleGaussian`
to the low frequency band between log(3/2) and log(51/32) from
*Fixed-width Poisson tests at the zeta zeros*, pp. 1–3, equation (1).
The smaller lower frequency requires a different contour exponent.
-/

noncomputable section
open Filter MeasureTheory Zeta23 ArithmeticFunction
open RiemannResearch.RH.SignedWeilCorrelation
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.TwoPrime
open ThreePrimeFirstGap AriasRodgersHeight
open MellinSampleGaussian (Reading shift shift_bounds envelopeConstant inverseSquareMass
  packet packet_smooth packet_weil packet_transform packet_transform_real atom_norm
  poleConstant prefactor prefactor_pos prefactor_sqrt weight mass average actual_mass_lower
  folded_zeros middle integrand integrand_diff arch arch_box arch_real tailCost integral_split)

def phase (y : ℝ) : ℝ := Real.log (3 / 2 * (1 + y / 16))

def sample (t y : ℝ) : ℝ := Real.cos (t * phase y)

theorem phase_lower (y : Reading) : 1/3 ≤ phase y := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/2)⁻¹)
  rw [Real.log_inv] at h
  have h' : 3/2 ≤ 3/2 * (1 + (y:ℝ) / 16) := by linarith [y.property.1]
  exact (show 1/3 ≤ Real.log (3/2) by linarith).trans
    (Real.log_le_log (by norm_num) h')

theorem phase_upper (y : Reading) : phase y ≤ Real.log (shift + 1) :=
  by
    unfold phase
    exact Real.log_le_log (by linarith [y.property.1]) (by linarith [shift_bounds.1,y.property.2])

def gap : ℝ := 1/6

theorem gap_pos : 0 < gap := by norm_num [gap]

theorem mangoldt_gap {n : ℕ} (hn : vonMangoldt n ≠ 0) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : gap ≤ |Real.log n - phase y| := by
  have hn' : (2:ℝ) ≤ n := by
    exact_mod_cast (show 2 ≤ n from (vonMangoldt_ne_zero_iff.mp hn).one_lt)
  have hu : phase y ≤ Real.log (51/32) :=
    by unfold phase; exact Real.log_le_log (by linarith [hy.1]) (by linarith [hy.2])
  have hd := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (51/32)/2)
  rw [Real.log_div (by norm_num) (by norm_num)] at hd
  unfold gap
  apply le_trans _ (le_abs_self (Real.log n - phase y))
  linarith [Real.log_le_log (by norm_num) hn']

def primeTerm (R y : ℝ) (n : ℕ) : ℝ :=
  vonMangoldt n / Real.sqrt n *
    Real.exp (-(R / 2) * (Real.log n - phase y)^2)

def primeBound (R : ℝ) : ℝ :=
  Real.exp (-(gap^2 / 4) * R) * envelopeConstant

theorem term_pos (R y : ℝ) (n : ℕ) : 0 ≤ primeTerm R y n :=
  mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)) (Real.exp_pos _).le

theorem primeBound_pos (R : ℝ) : 0 < primeBound R :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Splitting the Gaussian exponent and completing a square gives an
explicit summable majorant uniform over the whole reading interval. -/
theorem prime_majorant {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) : primeTerm R y n ≤ primeBound R * (1 / (n : ℝ)^2) := by
  by_cases hn : vonMangoldt n = 0
  · rw [primeTerm,hn,zero_div,zero_mul]
    exact mul_nonneg (primeBound_pos R).le (by positivity)
  have hn' := (vonMangoldt_ne_zero_iff.mp hn).one_lt
  have h1 : 1 < (n : ℝ) := by exact_mod_cast hn'
  have hp : 0 < (n : ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt n := by
    have := Real.sq_sqrt hp.le
    nlinarith [Real.sqrt_nonneg n]
  have hv : vonMangoldt n / Real.sqrt n ≤ (n : ℝ) :=
    (div_le_self vonMangoldt_nonneg hs).trans
      (vonMangoldt_le_log.trans (by linarith [Real.log_le_sub_one_of_pos hp]))
  have hlog : phase y ≤ Real.log (shift + 1) :=
    phase_upper ⟨y,hy⟩
  have hsq := pow_le_pow_left₀ gap_pos.le (mangoldt_gap hn hy) 2
  rw [sq_abs] at hsq
  have he : -(R / 2) * (Real.log n - phase y)^2 ≤
      -(gap^2 / 4) * R + (9 + 3 * Real.log (shift + 1)) - 3 * Real.log n := by
    linarith only [mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (Real.log n - phase y)),
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ R by linarith),
      sq_nonneg (Real.log n - phase y - 6), hlog]
  refine (mul_le_mul hv (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hp.le).trans ?_
  have hp3 : Real.exp (3 * Real.log n) = (n : ℝ)^3 := by
    rw [show (3 : ℝ) * Real.log n = Real.log n + Real.log n + Real.log n by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hp]
    ring
  rw [Real.exp_sub, Real.exp_add, hp3]
  unfold primeBound envelopeConstant
  exact le_of_eq (by field_simp)

theorem series_bound {R y : ℝ} (hR : 1 ≤ R) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Summable (primeTerm R y) ∧
      (∑' n, primeTerm R y n) ≤ primeBound R * inverseSquareMass := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (primeBound R)
  have hs := Summable.of_nonneg_of_le (term_pos R y) (prime_majorant hR hy) h
  refine ⟨hs, ?_⟩
  unfold inverseSquareMass
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum (prime_majorant hR hy) h

open Complex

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

theorem packet_pole {R : ℝ} (hR : 1 ≤ R) (y : Reading) (s : ℝ) (hs : s ^ 2 = 1) :
    ‖paperFT (packet R (phase y)) (I * s / 2)‖ ≤
      prefactor R * (poleConstant * Real.exp (-R/2)) := by
  have hp : 0 < R := by linarith
  rw [packet_transform hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (prefactor_pos hp), Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (prefactor_pos hp).le
  rw [poleConstant, ← Real.exp_add, Real.exp_le_exp]
  have hx : phase y ≤ Real.log (shift + 1) :=
    phase_upper y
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

def pairedSeries (R : ℝ) (y : Reading) :=
    (∑' j, weight R (ordinate j) * sample (ordinate j) y) +
    (∑' j, weight R (-ordinate j) * sample (ordinate j) y)

theorem pos_packet_summable {R : ℝ} (hR : 0 < R) (y : Reading) :
    Summable (fun j => weight R (ordinate j) * sample (ordinate j) y) := by
  apply (MellinSamplePositive.weight_sum R hR).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < weight R (ordinate j) from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

theorem neg_packet_summable {R : ℝ} (hR : 0 < R) (y : Reading) :
    Summable (fun j => weight R (-ordinate j) * sample (ordinate j) y) := by
  apply (MellinSamplePositive.weight_sum R hR).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < weight R (-ordinate j) from Real.exp_pos _)]
  apply (mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.abs_cos_le_one (ordinate j * phase y))).trans
  change weight R _ ≤ weight R _
  rw [weight, weight, Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 2 * R)
  nlinarith [mul_pos hR (MellinSamplePositive.label_positive j)]

theorem paired_formula (rh : RiemannHypothesis) {R : ℝ} (hR : 0 < R) (y : Reading) :
    prefactor R * pairedSeries R y = (EF.literatureRHS (packet R (phase y))).re := by
  have hc : Tendsto (fun T : ℝ => Ncount 0 T) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (ordinate n)] with T h
    exact ((ordinate_le_iff_count n T).mp h).le
  have hs := ((pos_packet_summable hR y).hasSum.tendsto_sum_nat.add
    (neg_packet_summable hR y).hasSum.tendsto_sum_nat).comp hc
  have hz := folded_zeros rh _ (packet_smooth hR (phase y))
  rw [packet_weil hR] at hz
  have ht := Complex.continuous_re.continuousAt.tendsto.comp hz
  apply tendsto_nhds_unique (hs.const_mul (prefactor R))
  refine ht.congr fun T => ?_
  simp only [Function.comp_apply, Complex.re_sum, Complex.add_re]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.ofReal_neg, packet_transform_real hR, packet_transform_real hR,
    neg_mul, Real.cos_neg, mul_add]
  rfl

def gammaPacket (R : ℝ) (y : Reading) : ℝ :=
  ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, paperFT (packet R (phase y)) t *
    (EF.gammaBracket t : ℂ)).re

def polePacket (R : ℝ) (y : Reading) :=
  (paperFT (packet R (phase y)) (I/2) + paperFT (packet R (phase y)) (-I/2)).re

def primePacket (R : ℝ) (y : Reading) :=
  (∑' n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (packet R (phase y) (Real.log n) + packet R (phase y) (-Real.log n))).re

theorem paired_formula_exact (rh : RiemannHypothesis) {R : ℝ} (hR : 0 < R) (y : Reading) :
    prefactor R * pairedSeries R y = polePacket R y - primePacket R y + gammaPacket R y := by
  rw [paired_formula rh hR, EF.literatureRHS, Complex.add_re, Complex.sub_re]
  rfl

theorem archimedean_remainder (rh : RiemannHypothesis) {R : ℝ} (hR : 1 ≤ R) (y : Reading) :
    |prefactor R * pairedSeries R y - gammaPacket R y| ≤
      2 * (prefactor R * (poleConstant * Real.exp (-R / 2))) +
      2 * ∑' n, primeTerm R y n := by
  rw [paired_formula_exact rh (show 0 < R by linarith), add_sub_cancel_right]
  apply (abs_sub _ _).trans
  exact add_le_add ((Complex.abs_re_le_norm _).trans (packet_pole_pair hR y))
    ((Complex.abs_re_le_norm _).trans (prime_series_le hR y))

theorem integrand_norm {R x : ℝ} (hR : 4 ≤ R) (hx : 1 / 3 ≤ x)
    (z : ℂ) (hi : 0 ≤ z.im) (hj : z.im ≤ R / 2)
    (he : z.re = R / 2 ∨ z.re = 3 * R / 2 ∨ z.im = R / 2) :
    ‖integrand R x z‖ ≤ Real.exp (-R/24) * ‖arch z‖ := by
  have hpos : 0 < R := by linarith
  unfold integrand
  rw [norm_mul,Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  rw [show (2:ℂ)*R = ((2*R:ℝ):ℂ) by push_cast; rfl]
  rw [Complex.sub_re,Complex.div_ofReal_re,pow_two]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    ofReal_re, ofReal_im, I_re, I_im]
  have h1 := mul_le_mul_of_nonneg_right hx hi
  have h2 : z.im ^ 2 ≤ R * z.im / 2 := by nlinarith
  field_simp
  rcases he with h|h|h
  · rw [h]; nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  · rw [h]; nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  · rw [h]; nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg R),
      sq_nonneg (z.re - R)]

theorem middle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 4 ≤ R → ∀ x : ℝ, 1 / 3 ≤ x →
      ‖middle R x‖ ≤ C * R^2 * Real.exp (-R/24) := by
  obtain ⟨C,hC,h⟩ := arch_box
  refine ⟨2*C, by positivity, ?_⟩
  intro R hR x hx
  have hp : 0 < R := by linarith
  let f := integrand R x
  have hu : Set.uIcc (R/2) (3*R/2) = Set.Icc (R/2) (3*R/2) :=
    Set.uIcc_of_le (by linarith)
  have hv : Set.uIcc (0:ℝ) (R/2) = Set.Icc (0:ℝ) (R/2) :=
    Set.uIcc_of_le (by linarith)
  have hd := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((R/2:ℝ):ℂ) (((3*R/2:ℝ):ℂ) + ((R/2:ℝ):ℂ)*I) (by
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, hu]
      intro z hz
      exact (integrand_diff (by linarith [show R/2 ≤ z.re from hz.1.1]) R x).differentiableWithinAt)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im, Complex.mul_im,
    Complex.I_im, mul_one, zero_add, Complex.ofReal_zero] at hd
  let M := Real.exp (-R/24) * (C*R)
  have he (u v : ℝ) (hu : R/2 ≤ u) (hw : u ≤ 3*R/2) (hv : 0 ≤ v) (hj : v ≤ R/2)
      (hb : u = R/2 ∨ u = 3*R/2 ∨ v = R/2) :
      ‖f ((u:ℂ) + v*I)‖ ≤ M := by
    apply (integrand_norm hR hx _ (by simpa using hv) (by simpa using hj) (by simpa using hb)).trans
    exact mul_le_mul_of_nonneg_left (h R hR _ (by simpa using hu) (by simpa using hw)
      (by simpa using hv) (by simpa using hj))
      (Real.exp_pos _).le
  have ht : ‖∫ t in R/2..3*R/2, f ((t:ℂ) + ((R/2:ℝ):ℂ)*I)‖ ≤ M*R := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := R/2) (b := 3*R/2)
      (f := fun t : ℝ => f ((t:ℂ) + ((R/2:ℝ):ℂ)*I)) (C := M) (by
        intro t h
        rw [Set.uIoc_of_le (by linarith : R/2 ≤ 3*R/2)] at h
        exact he _ _ h.1.le h.2 (by positivity) le_rfl (Or.inr (Or.inr rfl)))
    rwa [show 3*R/2 - R/2 = R by ring, abs_of_pos hp] at hb
  have hs (u : ℝ) (hh : u = R/2 ∨ u = 3*R/2) :
      ‖I • ∫ v in (0:ℝ)..R/2, f ((u:ℂ) + v*I)‖ ≤ M*(R/2) := by
    rw [norm_smul, norm_I, one_mul]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := R/2) (f := fun v : ℝ => f ((u:ℂ) + v*I)) (C := M) (by
        intro v h
        rw [Set.uIoc_of_le (by positivity : 0 ≤ R/2)] at h
        rcases hh with rfl|rfl
        · exact he _ _ le_rfl (by linarith) h.1.le h.2 (Or.inl rfl)
        · exact he _ _ (by linarith) le_rfl h.1.le h.2 (Or.inr (Or.inl rfl)))
    rwa [sub_zero, abs_of_pos (by positivity : 0 < R/2)] at hb
  rw [sub_eq_zero, ← eq_sub_iff_add_eq, sub_eq_iff_eq_add] at hd
  change ‖∫ t in R/2..3*R/2, f (t:ℂ)‖ ≤ _
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  have hx' := (norm_sub_le _ _).trans
    (add_le_add (hs (R/2) (.inl rfl)) (hs (3*R/2) (.inr rfl)))
  exact (add_le_add hx' ht).trans_eq (by unfold M; ring)

theorem integral_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 4 ≤ R → ∀ x : ℝ, 1 / 3 ≤ x →
      ‖∫ t : ℝ, integrand R x t‖ ≤ K * Real.exp (-R/48) := by
  obtain ⟨C,hC,h⟩ := middle_bound
  let M := ∫ t, tailCost t
  have hm : 0 ≤ M := integral_nonneg (fun t => by unfold tailCost; positivity)
  refine ⟨(10*M+C)*9216, by positivity, ?_⟩
  intro R hR x hx
  have hp : 0 < R := by linarith
  by_cases hf : Integrable (fun t : ℝ => integrand R x t)
  case neg =>
    rw [integral_undef hf, norm_zero]
    positivity
  have hs := integral_split (by linarith : 1 ≤ R) x hf
  have hd : R^2 * Real.exp (-R/24) ≤ 9216 * Real.exp (-R/48) := by
    have he : R^2 ≤ 9216 * Real.exp (R/48) := by
      rw [show R/48 = R/96 + R/96 by ring, Real.exp_add]
      nlinarith [Real.add_one_le_exp (R/96)]
    apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    rw [mul_assoc, ← Real.exp_add, show R/48 + -R/24 = -R/48 by ring]
  have hu := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith : -R/16 ≤ -R/24)) (by positivity)) hm)
  have ht := norm_sub_norm_le (∫ t : ℝ, integrand R x t) (middle R x)
  change _ ≤ 10 * R^2 * Real.exp (-R/24) * M at hu
  linarith only [ht, h R hR x hx, hu, mul_le_mul_of_nonneg_left hd (show 0 ≤ 10*M+C by positivity)]

theorem gamma_decay :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 4 ≤ R → ∀ y : Reading,
      |gammaPacket R y| ≤ K * (prefactor R * Real.exp (-R/48)) := by
  obtain ⟨K,hK,h⟩ := integral_bound
  refine ⟨K,hK,?_⟩
  intro R hR y
  have hp : 0 < R := by linarith
  have hf := prefactor_pos hp
  have hz (t : ℝ) : paperFT (packet R (phase y)) t * (EF.gammaBracket t : ℂ) =
      (prefactor R : ℂ) * integrand R (phase y) t := by
    rw [packet_transform hp, integrand, arch_real, mul_assoc]
  have hu : ‖(1/(2*Real.pi):ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  unfold gammaPacket
  simp_rw [hz]
  rw [integral_const_mul]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf]
  apply (mul_le_of_le_one_left (by positivity) hu).trans
  exact (mul_le_mul_of_nonneg_left (h R hR _ (phase_lower y)) hf.le).trans_eq (by ring)

theorem paired_decay (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 4 ≤ R → ∀ y : Reading,
      |pairedSeries R y| ≤ K * Real.exp (-R/48) +
        2 * Real.sqrt R * ∑' n, primeTerm R y n := by
  obtain ⟨K,hK,hg⟩ := gamma_decay
  have hp : 0 < poleConstant := Real.exp_pos _
  refine ⟨2 * poleConstant + K, by positivity, ?_⟩
  intro R hR y
  have hr : 0 < R := by linarith
  have hf := prefactor_pos hr
  have hu := abs_sub_le (prefactor R * pairedSeries R y) (gammaPacket R y) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_pos hf] at hu
  have hpr : 0 ≤ ∑' n, primeTerm R y n := tsum_nonneg (term_pos R y)
  have he := Real.exp_le_exp.mpr (by linarith : -R/2 ≤ -R/48)
  apply le_of_mul_le_mul_left _ hf
  linarith only [hu, archimedean_remainder rh (by linarith : 1 ≤ R) y, hg R hR y,
    mul_le_mul_of_nonneg_right (prefactor_sqrt hr) hpr,
    mul_le_mul_of_nonneg_left he (show 0 ≤ prefactor R * poleConstant by positivity)]

theorem reflected_tail (hpos : ∀ j, 0 < ordinate j)
    (hexp : Summable fun j => Real.exp (-ordinate j / 4)) {R : ℝ} (hR : 0 < R) (y : Reading) :
    |∑' j, weight R (-ordinate j) * sample (ordinate j) y| ≤
      Real.exp (-(1/2)*R) * ∑' j, Real.exp (-ordinate j / 4) := by
  have h (j : ℕ) : ‖weight R (-ordinate j) * sample (ordinate j) y‖ ≤
      Real.exp (-(1/2)*R) * Real.exp (-ordinate j / 4) := by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < weight R (-ordinate j) from Real.exp_pos _)]
    apply (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.abs_cos_le_one (ordinate j * phase y))).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    field_simp
    nlinarith [mul_pos hR (hpos j)]
  have hs := hexp.mul_left (Real.exp (-(1/2)*R))
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (hs.of_norm_bounded h).norm).trans
    ((hs.of_norm_bounded h).norm.tsum_le_tsum h hs)

variable {ι : Type*}

def kernel (γ : ι → ℝ) (R y : ℝ) : ℝ :=
  average γ R (fun t => sample t y)

def readingMean (μ : Measure Reading) (t : ℝ) : ℝ :=
  ∫ y : Reading, sample t y ∂μ

theorem reading_integral [Countable ι] {γ : ι → ℝ} {R : ℝ}
    (hs : Summable fun i => weight R (γ i))
    (μ : Measure Reading) [IsProbabilityMeasure μ] :
    HasSum (fun i => weight R (γ i) * readingMean μ (γ i))
      (∫ y : Reading, ∑' i, weight R (γ i) * sample (γ i) y ∂μ) := by
  let F : ι → Reading → ℝ := fun i y => weight R (γ i) * sample (γ i) y
  have hb (i : ι) (y : Reading) : ‖F i y‖ ≤ weight R (γ i) := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < weight R (γ i) from Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hc (i : ι) : Continuous (F i) := by
    change Continuous (fun y : unitInterval => weight R (γ i) * vProbe (γ i) y)
    exact continuous_const.mul (vProbe (γ i)).continuous
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun y => ∑' i, F i y) (fun i _ => weight R (γ i))
    (fun i => (hc i).aestronglyMeasurable)
    (fun i => ae_of_all _ (hb i)) (ae_of_all _ (fun _ => hs))
    (integrable_const _) (ae_of_all _ (fun y => (hs.of_norm_bounded (fun i => hb i y)).hasSum))
  unfold F at h
  simp only [integral_const_mul] at h
  exact h

theorem average_as_integral [Countable ι] {γ : ι → ℝ} {R : ℝ}
    (hs : Summable fun i => weight R (γ i))
    (μ : Measure Reading) [IsProbabilityMeasure μ] :
    average γ R (readingMean μ) = ∫ y : Reading, kernel γ R y ∂μ := by
  unfold kernel MellinSampleGaussian.average
  rw [integral_const_mul, (reading_integral hs μ).tsum_eq]

theorem signed_bound [Countable ι] {γ : ι → ℝ} {R C : ℝ}
    (hs : Summable fun i => weight R (γ i))
    (hk : ∀ y : Reading, |kernel γ R y| ≤ C)
    (μ ν : Measure Reading) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    |average γ R (fun t => readingMean μ t - readingMean ν t)| ≤ 2 * C := by
  have h (m : Measure Reading) [IsProbabilityMeasure m] : |average γ R (readingMean m)| ≤ C := by
    rw [average_as_integral hs]
    have hb := norm_integral_le_of_norm_le_const (μ := m)
      (f := fun y : Reading => kernel γ R y) (C := C)
      (ae_of_all _ (fun y => by rw [Real.norm_eq_abs]; exact hk y))
    simpa [Real.norm_eq_abs] using hb
  have he : average γ R (fun t => readingMean μ t - readingMean ν t) =
      average γ R (readingMean μ) - average γ R (readingMean ν) := by
    unfold MellinSampleGaussian.average
    simp only [mul_sub]
    rw [Summable.tsum_sub (reading_integral hs μ).summable (reading_integral hs ν).summable,
      mul_sub]
  rw [he, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h μ) (h ν))

def GaussianComparison (γ : ι → ℝ) : Prop :=
  ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
    ∀ᶠ R : ℝ in atTop, (Summable fun i => weight R (γ i)) ∧ Real.sqrt R ≤ mass γ R ∧
      ∀ y : Reading, |∑' i, weight R (γ i) * sample (γ i) y| ≤
        K * Real.exp (-c * R) + K * Real.sqrt R * ∑' n, primeTerm R y n

/-- Reduction of the Gaussian explicit-formula bound to a uniform estimate
on every reading, without any hypothesis on the distribution of readings. -/
theorem kernel_decay {γ : ι → ℝ} (h : GaussianComparison γ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
      ∀ᶠ R : ℝ in atTop, (Summable fun i => weight R (γ i)) ∧
        ∀ y : Reading, |kernel γ R y| ≤ K * Real.exp (-c * R) := by
  obtain ⟨K,c,hK,hc,hcomp⟩ := h
  let d := min c (gap^2 / 4)
  have hd : 0 < d := lt_min hc (by have := gap_pos; positivity)
  have he : 0 ≤ envelopeConstant := (Real.exp_pos _).le
  have hi : 0 ≤ inverseSquareMass := tsum_nonneg (fun _ => by positivity)
  refine ⟨K + K * envelopeConstant * inverseSquareMass,d,by positivity,hd,?_⟩
  filter_upwards [hcomp,eventually_ge_atTop (1 : ℝ)] with R hR hR'
  obtain ⟨hs,hm,hp⟩ := hR
  refine ⟨hs,fun y => ?_⟩
  have hr : 0 ≤ R := by linarith
  have h1 : 1 ≤ Real.sqrt R := by nlinarith [Real.sq_sqrt hr,Real.sqrt_nonneg R]
  have hz : 0 < mass γ R := by linarith
  have hm' : 1 ≤ mass γ R := h1.trans hm
  have hb (a : ℝ) (ha : d ≤ a) :
      Real.exp (-a * R) ≤ Real.exp (-d * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) hr)
  have ht := (series_bound hR' y.property).2.trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb _ (min_le_right _ _)) he) hi
  have hh : 0 ≤ ∑' n, primeTerm R y n := tsum_nonneg (term_pos R y)
  unfold kernel MellinSampleGaussian.average
  rw [abs_mul, abs_of_pos (inv_pos.mpr hz), inv_mul_le_iff₀ hz]
  refine (hp y).trans ?_
  calc
    _ ≤ K * mass γ R * Real.exp (-d * R) +
        K * mass γ R * (Real.exp (-d * R) * envelopeConstant * inverseSquareMass) := by
      apply add_le_add
      · exact mul_le_mul (le_mul_of_one_le_right hK hm') (hb _ (min_le_left _ _))
          (Real.exp_pos _).le (mul_nonneg hK hz.le)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hm hK) ht hh (mul_nonneg hK hz.le)
    _ = _ := by ring

/-- Theorem B, uniform even over the two probability laws. In particular
the estimate is independent of the height parameter in an actual law. -/
theorem signed_average_decay [Countable ι] {γ : ι → ℝ} (h : GaussianComparison γ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
      ∀ᶠ R : ℝ in atTop, ∀ (μ ν : Measure Reading),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        |average γ R (fun t => readingMean μ t - readingMean ν t)| ≤
          K * Real.exp (-c * R) := by
  obtain ⟨K,c,hK,hc,hf⟩ := kernel_decay h
  refine ⟨2 * K,c,by positivity,hc,?_⟩
  filter_upwards [hf] with R hR μ ν hμ hν
  rw [mul_assoc]
  exact signed_bound hR.1 hR.2 μ ν

theorem comparison (rh : RiemannHypothesis) : GaussianComparison ordinate := by
  obtain ⟨K,hK,h⟩ := paired_decay rh
  let L := ∑' j, Real.exp (-ordinate j / 4)
  have hL : 0 ≤ L := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨K+L+2, 1/48, by positivity, by norm_num, ?_⟩
  filter_upwards [actual_mass_lower, eventually_ge_atTop (4:ℝ)] with R hm hR
  have hp : 0 < R := by linarith
  refine ⟨MellinSamplePositive.weight_sum R hp,hm,fun y => ?_⟩
  have ht := reflected_tail MellinSamplePositive.label_positive
    MellinSamplePositive.exp_label_sum hp y
  have hr := h R hR y
  have hh := abs_sub (pairedSeries R y)
    (∑' j, weight R (-ordinate j) * sample (ordinate j) y)
  unfold pairedSeries at hh
  rw [add_sub_cancel_right] at hh
  have he : Real.exp (-(1/2)*R) ≤ Real.exp (-(1/48)*R) :=
    Real.exp_le_exp.mpr (by linarith)
  change _ ≤ Real.exp (-(1/2)*R) * L at ht
  rw [show -R/48 = -(1/48)*R by ring] at hr
  have ht' := ht.trans (mul_le_mul_of_nonneg_right he hL)
  have hpr : 0 ≤ ∑' n, primeTerm R y n := tsum_nonneg (term_pos R y)
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 2 ≤ K+L+2 by linarith) (Real.sqrt_nonneg R)) hpr
  apply (hh.trans (add_le_add hr ht')).trans
  linarith only [hw, Real.exp_pos (-(1/48)*R)]

open MellinSampling PoissonWindow

/-- The signed Gaussian estimate for the two-prime phase, at every actual height. -/
theorem vSigned (rh : RiemannHypothesis) (s : Finset Center) :
    MellinSamplePositive.SignedEstimate ordinate
      (fun T j => vGap (actualLaw s T) (target s) (ordinate j)) := by
  obtain ⟨K, c, hK, hc, h⟩ := signed_average_decay (comparison rh)
  refine ⟨K+1, c, by linarith, hc, ?_⟩
  filter_upwards [h] with R hR T
  have ht := hR (actualLaw s T : Measure unitInterval) (target s : Measure unitInterval)
    (by infer_instance) (by infer_instance)
  unfold MellinSamplePositive.avg
  rw [div_eq_inv_mul]
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) (Real.exp_pos _).le)

end RiemannResearch.Analysis.UnitProbe.TwoPrime
