import RiemannResearch.Analysis.MellinSampleDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Oscillation of the translated Mellin phase

Source: *Mellin sampling at zeta ordinates*, pp. 3–4 (A).
A rational regularization of the reciprocal derivative avoids subdivision
into intervals of monotonicity. Its error off the exceptional set is
exponentially small in the logarithm of the frequency.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleOscillation
open MellinSampleDecay

/-- Smooth at zero when q is positive. -/
def reg (q x : ℝ) := x / (q ^ 2 + x ^ 2)

def error (q x : ℝ) := q ^ 2 / (q ^ 2 + x ^ 2)

def slope (q x : ℝ) := (q ^ 2 - x ^ 2) / (q ^ 2 + x ^ 2) ^ 2

variable {q u ε M : ℝ} {φ p d : ℝ → ℝ}

theorem reg_deriv (hq : 0 < q) (x : ℝ) :
    HasDerivAt (reg q) (slope q x) x := by
  have h : HasDerivAt (fun y : ℝ => q ^ 2 + y*y) (x+x) x := by
    simpa using (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_add (q ^ 2))
  have hd := (hasDerivAt_id' x).div h (by nlinarith [sq_pos_of_pos hq])
  rw [show slope q x = (1 * (q ^ 2 + x*x) - x*(x+x))/(q ^ 2+x*x) ^ 2 by unfold slope; ring]
  unfold reg
  simp only [sq]
  simp only [sq] at hd
  exact hd

theorem reg_bound (hq : 0 < q) (x : ℝ) : |reg q x| ≤ 1/q := by
  rw [reg, abs_div, abs_of_pos (show 0 < q ^ 2 + x ^ 2 by positivity),
    div_le_div_iff₀ (by positivity) hq]
  nlinarith [sq_nonneg (|x| - q), sq_abs x]

theorem slope_bound (hq : 0 < q) (x : ℝ) : |slope q x| ≤ 1/q ^ 2 := by
  rw [slope, abs_div, abs_of_pos (show 0 < (q ^ 2 + x ^ 2) ^ 2 by positivity)]
  have h : |q ^ 2 - x ^ 2| ≤ q ^ 2 + x ^ 2 := abs_le.mpr (by constructor <;> nlinarith)
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (q ^ 2 + x ^ 2) ^ 2)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq (q ^ 2 + x ^ 2)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg x)) (by positivity)

/-- A primitive for the principal term, including the regularization. -/
def packet (u q : ℝ) (φ p : ℝ → ℝ) (x : ℝ) :=
  sin (u * φ x) * reg q (p x)

def packetSlope (u q : ℝ) (φ p d : ℝ → ℝ) (x : ℝ) :=
  cos (u * φ x) * (u * p x) * reg q (p x) +
    sin (u * φ x) * (slope q (p x) * d x)

theorem packet_deriv (hq : 0 < q) (hφ : ∀ x, HasDerivAt φ (p x) x)
    (hp : ∀ x, HasDerivAt p (d x) x) (x : ℝ) :
    HasDerivAt (packet u q φ p) (packetSlope u q φ p d x) x :=
  (((hφ x).const_mul u).sin).mul ((reg_deriv hq (p x)).comp x (hp x))

theorem packet_error (hu : 0 < u) (hq : 0 < q) (x : ℝ) (hd : |d x| ≤ M) :
    |u * cos (u * φ x) - packetSlope u q φ p d x| ≤
      u * error q (p x) + M / q ^ 2 := by
  have he : p x * reg q (p x) + error q (p x) = 1 := by
    unfold reg error
    field_simp
    ring
  rw [show u * cos (u * φ x) - packetSlope u q φ p d x =
      u * cos (u * φ x) * error q (p x) -
      sin (u * φ x) * (slope q (p x) * d x) by
    unfold packetSlope
    linear_combination -(u * cos (u * φ x)) * he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_nonneg (show 0 ≤ error q (p x) by
    unfold error; positivity), abs_mul, abs_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hu.le (abs_cos_le_one _)) (by unfold error; positivity)
  · apply (mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)).trans
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul (slope_bound hq _) hd (abs_nonneg _) (by positivity)

/-- Smooth reciprocal integration by parts. The exceptional set E is allowed
to depend on the frequency. -/
theorem regularized_bound (hu : 0 < u) (hq : 0 < q) (he : 0 ≤ ε)
    (hφ : ∀ x, HasDerivAt φ (p x) x)
    (hp : ∀ x, HasDerivAt p (d x) x) (hcd : Continuous d)
    (hd : ∀ x ∈ Ioc (0 : ℝ) 1, |d x| ≤ M)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E ⊆ Ioc 0 1)
    (hsmall : volume.real E ≤ ε)
    (hlarge : ∀ x ∈ Ioc (0 : ℝ) 1, x ∉ E → q ^ 2 ≤ ε * (p x) ^ 2) :
    |∫ x in Ioc (0 : ℝ) 1, cos (u * φ x)| ≤
      2*ε + (2/q + M/q ^ 2)/u := by
  classical
  have hcf : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  have hcp : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hreg : Continuous (reg q) := continuous_iff_continuousAt.mpr fun x =>
    (reg_deriv hq x).continuousAt
  have hslope : Continuous (slope q) := by
    unfold slope
    exact (continuous_const.sub (continuous_id.pow 2)).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun x => by
        change (q ^ 2 + x ^ 2) ^ 2 ≠ 0
        positivity)
  have hsl : Continuous (packetSlope u q φ p d) := by
    unfold packetSlope
    fun_prop
  have hc : Continuous (fun x => u * cos (u * φ x)) := by fun_prop
  let I := Ioc (0 : ℝ) 1
  have hvol : volume.real I = 1 := by simp [I, Real.volume_real_Ioc]
  have hft : (∫ x in I, packetSlope u q φ p d x) = packet u q φ p 1 - packet u q φ p 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => packet_deriv hq hφ hp x)
      (hsl.intervalIntegrable _ _)
  have hbound (x : ℝ) : |packet u q φ p x| ≤ 1/q := by
    rw [packet, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (reg_bound hq _)
  have hdiff : |∫ x in I, packetSlope u q φ p d x| ≤ 2/q := by
    rw [hft]
    refine (abs_sub _ _).trans ((add_le_add (hbound 1) (hbound 0)).trans_eq ?_)
    ring
  let c := u * ε + M/q ^ 2
  have hmaj : ∀ᵐ x ∂volume.restrict I,
      ‖u * cos (u * φ x) - packetSlope u q φ p d x‖ ≤ E.indicator (fun _ => u) x + c := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    apply (packet_error hu hq x (hd x hx)).trans
    have h0 : 0 < q ^ 2 + p x ^ 2 := by positivity
    unfold c error
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      have h1 : q ^ 2 / (q ^ 2 + p x ^ 2) ≤ 1 :=
        (div_le_one h0).mpr (le_add_of_nonneg_right (sq_nonneg _))
      nlinarith
    · rw [indicator_of_notMem h, zero_add]
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ h0).mpr
        (by nlinarith [hlarge x hx h, mul_nonneg he (sq_nonneg q)])) hu.le
  have : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
  have hi : Integrable (E.indicator (fun _ => u)) (volume.restrict I) :=
    (integrable_const u).indicator hE
  have hrestr : (volume.restrict I).real E = volume.real E := by
    rw [measureReal_def, Measure.restrict_apply hE, inter_eq_self_of_subset_left hsub]
    rfl
  have hint := norm_integral_le_of_norm_le (hi.add (integrable_const c)) hmaj
  rw [Real.norm_eq_abs, integral_sub hc.integrableOn_Ioc hsl.integrableOn_Ioc,
    integral_add' hi (integrable_const c), integral_indicator_const _ hE,
    integral_const, smul_eq_mul, smul_eq_mul, hrestr, measureReal_restrict_apply_univ, hvol] at hint
  have haux := abs_add_le ((∫ x in I, u * cos (u * φ x)) -
    (∫ x in I, packetSlope u q φ p d x)) (∫ x in I, packetSlope u q φ p d x)
  rw [sub_add_cancel, integral_const_mul, abs_mul, abs_of_pos hu] at haux
  unfold c at hint
  apply (mul_le_mul_iff_left₀ hu).mp
  rw [add_mul, div_mul_cancel₀ _ hu.ne']
  rw [integral_const_mul] at hint
  dsimp only [I] at haux hdiff
  nlinarith [mul_le_mul_of_nonneg_right hsmall hu.le]

/-- Derivatives in terms of the unexponentiated Poisson field. -/
def phase (H : ℝ → ℝ) (x : ℝ) := log (exp (4 * π) + exp (-H x))
def velocity (H P : ℝ → ℝ) (x : ℝ) := -(P x) / (1 + exp (4 * π + H x))
def acceleration (H P D : ℝ → ℝ) (x : ℝ) :=
  -(D x) / (1 + exp (4 * π + H x)) + P x ^ 2 *
    (exp (4 * π + H x) / (1 + exp (4 * π + H x)) ^ 2)

variable {H P D : ℝ → ℝ} {L C β : ℝ}

theorem phase_deriv (h : ∀ x, HasDerivAt H (P x) x) (x : ℝ) :
    HasDerivAt (phase H) (velocity H P x) x := by
  have he : HasDerivAt (fun v => exp (4 * π) + exp (-H v))
      (exp (-H x) * -P x) x := ((h x).neg.exp).const_add _
  have hlog := he.log (by positivity)
  change HasDerivAt _ (velocity H P x) x
  rw [show velocity H P x = (exp (-H x)* -P x) / (exp (4 * π) + exp (-H x)) by
    unfold velocity
    rw [Real.exp_add, Real.exp_neg]
    field_simp
    ring]
  exact hlog

theorem velocity_deriv (h : ∀ x, HasDerivAt H (P x) x)
    (h' : ∀ x, HasDerivAt P (D x) x) (x : ℝ) :
    HasDerivAt (velocity H P) (acceleration H P D x) x := by
  have he : HasDerivAt (fun v => 1 + exp (4 * π + H v))
      (exp (4 * π + H x) * P x) x := ((h x).const_add _).exp.const_add _
  have hh := (h' x).neg.div he (by positivity)
  rw [show acceleration H P D x =
      (-D x*(1+exp (4*π + H x)) - -P x * (exp (4*π + H x)*P x)) /
      (1+exp (4*π + H x)) ^ 2 by
    unfold acceleration
    field_simp
    ring]
  exact hh

theorem acceleration_bound {x K : ℝ} (hK : 1 ≤ K)
    (hp : |P x| ≤ C * K) (hd : |D x| ≤ C * K) :
    |acceleration H P D x| ≤ (C + C ^ 2) * K ^ 2 := by
  let y := exp (4 * π + H x)
  have hy : 0 < y := Real.exp_pos _
  have hq : y / (1 + y) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith)
  unfold acceleration
  apply (abs_add_le _ _).trans
  change |-D x / (1 + y)| + |P x ^ 2 * (y / (1 + y) ^ 2)| ≤ _
  rw [abs_div, abs_neg, abs_of_pos (show 0 < 1 + y by positivity),
    abs_of_nonneg (show 0 ≤ P x ^ 2 * (y / (1 + y) ^ 2) by positivity), add_mul]
  apply add_le_add
  · refine (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1+y)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hK ((abs_nonneg _).trans hp)]
  · refine (mul_le_of_le_one_right (sq_nonneg _) hq).trans ?_
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg (P x)) hp 2

/-- It suffices that the logarithm dominate a fixed quadratic in C. -/
theorem large_velocity {x : ℝ} (hL : 1 < L) (hl : 8 ≤ log L)
    (hc : 0 ≤ C) (hb : β ≤ 1 / 24)
    (hbig : (24 * C) ^ 2 + 48 * log (1 + exp (4 * π)) ≤ L)
    (hH : H x ≤ C * cutoff L)
    (hP : exp (-L / 4) ≤ |P x|) :
    exp (-L / 3) ^ 2 ≤ exp (-β * (L / cutoff L)) * velocity H P x ^ 2 := by
  obtain ⟨hk, hk', hr, he, _⟩ := scale_bounds hL hl
  have hk0 : 0 < cutoff L := by linarith
  have ha : 0 ≤ L / cutoff L := div_nonneg (by linarith) hk0.le
  have hbudget : C * cutoff L + log (1 + exp (4 * π)) ≤ L / 24 := by
    nlinarith [sq_nonneg (cutoff L - 24 * C)]
  have hsmall : β * (L / cutoff L) ≤ L / 12 := by
    rw [he] at hr
    nlinarith [mul_le_mul_of_nonneg_right hb ha]
  have hcam : 0 ≤ C * cutoff L := mul_nonneg hc hk0.le
  have hden : 1 + exp (4 * π + H x) ≤ exp (L / 24) := by
    apply le_trans _ (Real.exp_le_exp.mpr hbudget)
    rw [Real.exp_add (C * cutoff L), Real.exp_log (by positivity), Real.exp_add, mul_add, mul_one]
    exact add_le_add (Real.one_le_exp hcam)
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hH)
        (Real.exp_pos _).le))
  have hv : exp (-L/4 - L/24) ≤ |velocity H P x| := by
    rw [Real.exp_sub, velocity, abs_div, abs_neg,
      abs_of_pos (show 0 < 1 + exp (4 * π + H x) by positivity)]
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden).trans
      (div_le_div_of_nonneg_right hP (by positivity))
  have hv2 := pow_le_pow_left₀ (Real.exp_pos _).le hv 2
  rw [sq_abs] at hv2
  apply le_trans _ (mul_le_mul_of_nonneg_left hv2 (Real.exp_pos _).le)
  rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Uniform consequences of the derivative bounds and the exceptional-set
estimate (3). There is no bound on the number of zeros of H'. -/
theorem good_event (hu : 0 < u) (hL : 1 < log u) (hl : 8 ≤ log (log u))
    (hc : 0 ≤ C) (hb : β ≤ 1 / 24)
    (hbig : (24 * C) ^ 2 + 48 * log (1 + exp (4 * π)) ≤ log u)
    (h : ∀ x, HasDerivAt H (P x) x) (h' : ∀ x, HasDerivAt P (D x) x)
    (hcd : Continuous D)
    (hbound : ∀ x ∈ Ioc (0 : ℝ) 1, H x ≤ C * cutoff (log u) ∧
      |P x| ≤ C * cutoff (log u) ∧ |D x| ≤ C * cutoff (log u))
    (hflat : volume.real {x | x ∈ Ioc (0 : ℝ) 1 ∧ |P x| ≤ exp (-log u / 4)} ≤
      exp (-β * (log u / cutoff (log u)))) :
    |shifted H u| ≤ (2 + C + C ^ 2) * oscillation β (log u) := by
  have hch : Continuous H := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hcp : Continuous P := continuous_iff_continuousAt.mpr fun x => (h' x).continuousAt
  have hca : Continuous (acceleration H P D) := by
    unfold acceleration
    fun_prop (disch := intro x; positivity)
  have hmeas : MeasurableSet {x | x ∈ Ioc (0 : ℝ) 1 ∧ |P x| ≤ exp (-log u / 4)} :=
    measurableSet_Ioc.inter (measurableSet_le hcp.abs.measurable measurable_const)
  have hk : 1 ≤ cutoff (log u) := by linarith [(scale_bounds hL hl).1]
  have haux := regularized_bound hu (Real.exp_pos (-log u / 3)) (Real.exp_pos _).le
    (phase_deriv h) (velocity_deriv h h') hca
    (fun x hx => acceleration_bound hk (hbound x hx).2.1 (hbound x hx).2.2)
    hmeas (fun _ hx => hx.1) hflat (fun x hx he =>
      large_velocity hL hl hc hb hbig (hbound x hx).1
        (le_of_not_ge (fun hxp => he ⟨hx,hxp⟩)))
  apply haux.trans
  have hr (M : ℝ) :
      (2/exp (-log u / 3) + M/exp (-log u / 3) ^ 2)/u =
        2*exp (-2*log u / 3) + M*exp (-log u / 3) := by
    rw [sq, ← exp_add, add_div]
    have he (a b : ℝ) : a / exp b / u = a * exp (-b + -log u) := by
      rw [exp_add, exp_neg, exp_neg, exp_log hu, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    rw [he, he, show -(-log u / 3) + -log u = -2*log u/3 by ring,
      show -(-log u / 3 + -log u / 3) + -log u = -log u/3 by ring]
  rw [hr, oscillation]
  have hρ : 0 ≤ exp (-β * (log u / cutoff (log u))) := by positivity
  have hτ : 0 ≤ exp (-2*log u / 3) := by positivity
  have hσ : 0 ≤ cutoff (log u) ^ 2 * exp (-log u / 3) := by positivity
  nlinarith [mul_nonneg (show 0 ≤ C+C ^ 2 by positivity) (add_nonneg hρ hτ)]

end RiemannResearch.Analysis.MellinSampleOscillation
