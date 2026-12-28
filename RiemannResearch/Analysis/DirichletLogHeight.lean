import RiemannResearch.Analysis.DirichletHeightOne
import RiemannResearch.Analysis.DirichletBlockGram
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.NumberTheory.GRHProgressions.ZeroSum
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Lean.Util.CollectAxioms

/-!
# Fixed-band recovery from logarithmic Dirichlet zero heights

Source: user-provided window and conductor tradeoff, extending the height-one
calculation in this project. For the analytic input see Chirre, Pereira Júnior
and de Laat, arXiv:2005.02393, (2.1). The specialized explicit formula remains
a hypothesis. The zero tail and the Fourier lower bound are separate results.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.DirichletLogHeight
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open DirichletBlockGram DirichletHeightOne ParetoCharacterTrace TwinJointGram

def window (T t : ℝ) : ℝ :=
  ((if |t| ≤ T then Real.cosh (Real.sqrt (T^2 - t^2))
    else Real.cos (Real.sqrt (t^2 - T^2))) / Real.cosh T)^2 *
    (if t = 0 then 1 else Real.sin t / t)^4

def oscillation (T L t : ℝ) : ℂ :=
  window T t * Complex.exp (↑(L * t) * Complex.I)

theorem positive (T t : ℝ) : 0 ≤ window T t := by
  unfold window
  positivity

def integrand (T u t : ℝ) := window T t * Real.cos (u*t)

def transform (T u : ℝ) :=
  ((∫ t in Set.Ioc (0 : ℝ) 1, integrand T u t) +
    ∫ t in Set.Ioi (1 : ℝ), integrand T u t) / Real.pi

theorem window_le (T t : ℝ) (hT : 0 ≤ T) :
    window T t ≤ (if t = 0 then 1 else Real.sin t / t)^4 := by
  have hc := Real.cosh_pos T
  unfold window
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [div_pow, div_le_iff₀ (by positivity), one_mul, ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  split
  · rw [abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hT]
    exact Real.sqrt_le_iff.mpr ⟨hT, by nlinarith⟩
  · exact (Real.abs_cos_le_one _).trans (Real.one_le_cosh _)

private theorem join_loss {x y a b : ℝ} (hx : 1 - a ≤ x) (hy : 1 - b ≤ y)
    (h : 0 ≤ y) (h' : y ≤ 1) (ha : 0 ≤ a) : 1-(a+b) ≤ x*y := by
  nlinarith [mul_le_mul_of_nonneg_right hx h, mul_le_mul_of_nonneg_left h' ha]

theorem core_bound {T u t : ℝ} (hT : 8 ≤ T)
    (hu : |u| ≤ 6 / 5) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    1 - 5/3 * t^2 ≤ integrand T u t := by
  have hp := ht.1
  have h1 := ht.2
  have h0 : 0 < T := by linarith
  have hs : 1 - t^2/6 ≤ Real.sin t / t := by
    rw [le_div_iff₀ hp]
    linarith only [Real.sin_ge_sub_cube hp.le]
  have hs' : Real.sin t / t ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    exact Real.sin_le hp.le
  have hv : 0 ≤ Real.sin t / t := by nlinarith
  have h2 := join_loss hs hs hv hs' (by positivity)
  rw [← sq] at h2
  have h4 := join_loss h2 h2 (sq_nonneg _) (pow_le_one₀ hv hs') (by positivity)
  rw [← sq, ← pow_mul] at h4
  have hcos : 1 - 18/25 * t^2 ≤ Real.cos (u*t) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hh
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=u*t),
      mul_le_mul_of_nonneg_right hh (sq_nonneg t)]
  let v := Real.sqrt (T^2-t^2)
  have hsq : v^2 = T^2 - t^2 := Real.sq_sqrt (by nlinarith)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hvT : v ≤ T := by nlinarith
  have hd : T-v ≤ t^2/8 := by
    nlinarith [mul_nonneg (show 0 ≤ T-v by linarith) (show 0 ≤ T+v-8 by linarith)]
  have hh : Real.exp (v-T) ≤ Real.cosh v / Real.cosh T := by
    rw [le_div_iff₀ (Real.cosh_pos T), Real.cosh_eq, Real.cosh_eq, ← mul_div_assoc,
      mul_add, ← Real.exp_add, ← Real.exp_add, sub_add_cancel]
    linarith only [Real.exp_le_exp.mpr (show v-T + -T ≤ -v by linarith)]
  have hh' : 1 - t^2/4 ≤ (Real.cosh v / Real.cosh T)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hh 2)
    rw [sq (Real.exp _), ← Real.exp_add]
    linarith only [Real.add_one_le_exp (v-T+(v-T)),hd]
  have hj := join_loss hh' h4 (by positivity) (pow_le_one₀ hv hs') (by positivity)
  have hk := join_loss hj hcos (by linarith only [cos_lower hu ht])
    (Real.cos_le_one _) (by positivity)
  rw [integrand, window, if_pos (show |t| ≤ T by rw [abs_of_pos hp]; linarith),
    if_neg hp.ne']
  exact le_trans (by linarith only [sq_nonneg t]) hk

theorem inner_integral {T u : ℝ} (hT : 8 ≤ T) (hu : |u| ≤ 6 / 5) :
    4 / 9 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, integrand T u t := by
  have hi : IntegrableOn (integrand T u) (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (C := (1:ℝ)) (by simp :
      volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)).mono' ?_ ?_
    · have hmc : Measurable (integrand T u) := by
        unfold integrand window
        have hm : Measurable (fun t : ℝ => if |t| ≤ T then Real.cosh (Real.sqrt (T^2 - t^2))
            else Real.cos (Real.sqrt (t^2 - T^2))) :=
          Measurable.ite (measurableSet_le measurable_id.abs measurable_const) (by fun_prop)
            (by fun_prop)
        have hn : Measurable (fun t : ℝ => if t = 0 then (1:ℝ) else Real.sin t / t) :=
          Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
        exact (((hm.div_const _).pow_const 2).mul (hn.pow_const 4)).mul (by fun_prop)
      exact hmc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hp := ht.1
      have hs : |Real.sin t / t| ≤ 1 := by
        rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
        exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hp)
      have hw := window_le T t (by linarith)
      rw [if_neg hp.ne'] at hw
      rw [integrand, Real.norm_eq_abs, abs_mul, abs_of_nonneg (positive T t)]
      refine (mul_le_of_le_one_right (positive T t) (Real.abs_cos_le_one _)).trans (hw.trans ?_)
      exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs)
  have hil : IntegrableOn (fun t : ℝ => 1 - 5/3*t^2) (Set.Ioc (0 : ℝ) 1) :=
    (show Continuous (fun t : ℝ => 1 - 5/3*t^2) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  refine le_trans ?_ (setIntegral_mono_on hil hi measurableSet_Ioc
    (fun t ht => core_bound hT hu ht))
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => 5/3*t^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  norm_num

theorem outer_integral {T : ℝ} (hT : 0 ≤ T) (u : ℝ) :
    |∫ t in Set.Ioi (1 : ℝ), integrand T u t| ≤ 1/3 := by
  let g (t : ℝ) := t ^ (-4 : ℝ)
  have hg : IntegrableOn g (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hm : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)), ‖integrand T u t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := lt_trans zero_lt_one ht
    have hs : |Real.sin t / t| ≤ 1 / t := by
      rw [abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hp.le
    have hw := window_le T t hT
    rw [if_neg hp.ne'] at hw
    rw [integrand, Real.norm_eq_abs, abs_mul, abs_of_nonneg (positive T t)]
    refine (mul_le_of_le_one_right (positive T t) (Real.abs_cos_le_one _)).trans (hw.trans ?_)
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hs 4).trans_eq ?_
    unfold g
    rw [Real.rpow_neg hp.le, show (4 : ℝ) = ((4:ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, one_pow, one_div]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (show Integrable g (volume.restrict (Set.Ioi (1 : ℝ))) from hg) hm).trans ?_
  unfold g
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) zero_lt_one]
  norm_num

theorem transform_lower {T u : ℝ} (hT : 8 ≤ T) (hu : |u| ≤ 6 / 5) :
    1/36 ≤ transform T u := by
  unfold transform
  rw [le_div_iff₀ Real.pi_pos]
  linarith only [Real.pi_lt_four, inner_integral hT hu,
    (abs_le.mp (outer_integral (by linarith : 0 ≤ T) u)).1]

theorem oscillation_bound (T L t : ℝ) (hT : 1 ≤ T) (ht : T < |t|) :
    ‖oscillation T L t‖ ≤ (4 / (T^2 * Real.cosh T ^ 2)) / ((band t : ℝ) + 1)^2 := by
  have hn : t ≠ 0 := by intro e; rw [e,abs_zero] at ht; linarith
  have hp : 0 < |t| := by linarith
  have h0 : 0 < T := by linarith
  have hc := Real.cosh_pos T
  have hb : (band t : ℝ) + 1 ≤ 2 * |t| := by
    unfold band
    linarith [Nat.floor_le (abs_nonneg t)]
  have hs : |Real.sin t / t| ≤ 1 / |t| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hp.le
  have hj : |Real.cos (Real.sqrt (t^2 - T^2)) / Real.cosh T| ≤ 1 / Real.cosh T := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hc.le
  rw [oscillation, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, window, if_neg (not_le_of_gt ht), if_neg hn, abs_mul, abs_pow, abs_pow]
  calc
    _ ≤ (1 / Real.cosh T)^2 * (1 / |t|)^4 := by gcongr
    _ = (4 / (|t|^2 * Real.cosh T ^ 2)) / (2 * |t|)^2 := by field_simp; ring
    _ ≤ _ := by gcongr

variable {q : ℕ} [NeZero q]

def summand (T L : ℝ) (χ : Char q) (z : ℂ) : ℂ :=
  (analyticOrderNatAt (regularizedL χ) z : ℂ) * oscillation T L z.im

def reading (T L : ℝ) (χ : Char q) : ℂ :=
  ∑ᶠ z : ℂ, if 0 < z.re ∧ regularizedL χ z = 0 ∧ |z.im| ≤ T then summand T L χ z else 0

def omitted (T L : ℝ) (χ : Char q) (z : ℂ) : ℂ :=
  if 0 < z.re ∧ regularizedL χ z = 0 ∧ T < |z.im| then summand T L χ z else 0

def total (T L : ℝ) (χ : Char q) := reading T L χ + ∑' z : ℂ, omitted T L χ z

def budget (D : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  (4 / (T^2 * Real.cosh T ^ 2)) *
    (D * Real.log (2 * q * ((⌊T⌋₊ : ℝ) + 1)) / ((⌊T⌋₊ : ℝ) + 1))

theorem zero_tail (grh : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : Char q) (T L : ℝ), 1 ≤ T →
      Summable (omitted T L χ) ∧ ‖∑' z : ℂ, omitted T L χ z‖ ≤ budget D q T := by
  classical
  obtain ⟨D,hD,h⟩ := finite_envelope grh
  refine ⟨D,hD,?_⟩
  intro q _ χ T L hT
  have hb (S : Finset ℂ) : (∑ z ∈ S, ‖omitted T L χ z‖) ≤ budget D q T := by
    let P (z : ℂ) := 0 < z.re ∧ regularizedL χ z = 0 ∧ T < |z.im|
    have he := h q χ ⌊T⌋₊ (4 / (T^2 * Real.cosh T ^ 2)) (oscillation T L) (S.filter P)
      ((Nat.one_le_floor_iff _).mpr hT) (by positivity)
      (fun z hz => ⟨(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2.1⟩)
      (fun z hz => Nat.floor_mono (mem_filter.mp hz).2.2.2.le)
      (fun z hz => oscillation_bound T L _ hT (mem_filter.mp hz).2.2.2)
    simpa only [budget, omitted, summand, sum_filter, P, apply_ite norm, norm_zero] using he
  have hs : Summable (fun z : ℂ => ‖omitted T L χ z‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hb
  exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto hs.hasSum
    (Eventually.of_forall hb))⟩

def response (T L : ℝ) (n : ℕ) :=
  transform T (Real.log n - L) / Real.sqrt n

theorem calibrated_budget {D T L : ℝ} {q : ℕ} (hD : 0 < D)
    (hT : 8 ≤ T) (ht : T = L / 4) (hsize : 55296 * D ≤ T ^ 3)
    (hq : Real.log (2 * q * ((⌊T⌋₊ : ℝ) + 1)) ≤ 3 * L) :
    budget D q T ≤ (1 / (72 * Real.exp (L/2))) * L / 16 := by
  have h0 : 0 < T := by linarith
  have hl : 0 < L := by linarith
  have hc := Real.cosh_pos T
  have hw : Real.exp (L/2) ≤ 4 * Real.cosh T ^ 2 := by
    have he : Real.exp T ≤ 2 * Real.cosh T := by
      rw [Real.cosh_eq]
      linarith only [Real.exp_pos (-T)]
    rw [show L/2 = T+T by linarith, Real.exp_add, ← sq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he 2).trans_eq (by ring)
  unfold budget
  calc
    _ ≤ (4 / (T^2 * Real.cosh T ^ 2)) * (D * (3 * L) / T) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hD.le)
        (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) h0
          (Nat.lt_floor_add_one T).le)
    _ ≤ _ := by
      have hw' := mul_le_mul_of_nonneg_left hw hD.le
      have hs := mul_le_mul_of_nonneg_right hsize (sq_nonneg (Real.cosh T))
      field_simp
      nlinarith only [hw',hs]

theorem response_lower {T : ℝ} {X n : ℕ} (hx : 3 ≤ X) (hn : n ∈ support X)
    (hT : 8 ≤ T) :
    1 / (72 * Real.exp (Real.log X/2)) ≤ response T (Real.log X) n := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
  have hp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : Real.sqrt n ≤ 2 * Real.exp (Real.log X/2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, Real.exp_log hp]
    norm_num
    exact_mod_cast (show n ≤ 4 * X by omega)
  unfold response
  calc
    _ = (1/36) / (2 * Real.exp (Real.log X/2)) := by ring
    _ ≤ (1/36) / Real.sqrt n := div_le_div_of_nonneg_left (by norm_num) (by positivity) hs
    _ ≤ _ := div_le_div_of_nonneg_right (transform_lower hT (frequency hx hn)) (by positivity)

theorem conductor_log {X q : ℕ} [NeZero q] (hx : 3 ≤ X) (hl : 32 ≤ Real.log X)
    (hq : q ≤ 2000 * X) :
    Real.log (2 * q * ((⌊Real.log X / 4⌋₊ : ℝ) + 1)) ≤ 3 * Real.log X := by
  let L := Real.log X
  have hL : 32 ≤ L := hl
  have hX : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq' : (q : ℝ) ≤ 2000 * X := by exact_mod_cast hq
  have h₁ : (4000 : ℝ) ≤ Real.exp 12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1+1) (Real.add_one_le_exp 1) 12
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h₂ : (⌊L / 4⌋₊ : ℝ) + 1 ≤ Real.exp (L/4) :=
    (add_le_add (Nat.floor_le (by linarith : 0 ≤ L/4)) (le_refl 1)).trans
      (Real.add_one_le_exp _)
  have hpos : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ 2 * (2000 * (X:ℝ)) * Real.exp (L/4) := by gcongr
    _ = 4000 * Real.exp L * Real.exp (L/4) := by rw [show Real.exp L = X from Real.exp_log hX]; ring
    _ ≤ Real.exp 12 * Real.exp L * Real.exp (L/4) := by gcongr
    _ ≤ Real.exp (3 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

def cutoff (X : ℕ) := Real.log X / 4
def weights (X : ℕ) := response (cutoff X) (Real.log X)
def data (X : ℕ) (χ : Char q) := reading (cutoff X) (Real.log X) χ

/-- The remaining analytic input is the primitive explicit formula specialized
to the compact Fourier band. Only its odd character equations are used. -/
def BandFormula (q : ℕ) [NeZero q] (X : ℕ) : Prop :=
  let M := ⌊Real.exp 6 * X⌋₊
  q.Prime ∧ 2 * X + 2 ≤ M ∧ M + (2 * X + 2) < q ∧ q ≤ 2000 * X ∧
    ∃ c : ℂ, ∀ χ : Char q, χ (-1) = -1 →
      total (cutoff X) (Real.log X) χ = c - ∑ y ∈ indices q M, χ y * mass (weights X) y

/-- Only the specialized identity for the exact window. The numerical conductor
conditions and the existence of a suitable prime are handled separately. -/
def ExplicitAt (X : ℕ) : Prop :=
  let M := ⌊Real.exp 6 * X⌋₊
  ∀ (q : ℕ) [NeZero q], q.Prime → M + (2 * X + 2) < q → q ≤ 2000 * X →
    ∃ c : ℂ, ∀ χ : Char q, χ (-1) = -1 →
      total (cutoff X) (Real.log X) χ = c - ∑ y ∈ indices q M, χ y * mass (weights X) y

theorem admissible {X : ℕ} (hx : 3 ≤ X) (he : ExplicitAt X) :
    ∃ (q : ℕ) (h : NeZero q), @BandFormula q h X := by
  let M := ⌊Real.exp 6 * X⌋₊
  have h₀ : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h₁ : Real.exp 6 ≤ 729 := by
    rw [h₀]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 3 by linarith only [Real.exp_one_lt_d9]) 6).trans (by norm_num)
  have hm : 2 * X + 2 ≤ M := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ Real.exp 6 * X)).mpr
    have hX : (3 : ℝ) ≤ X := by exact_mod_cast hx
    push_cast
    linarith only [hX, mul_le_mul_of_nonneg_right (Real.add_one_le_exp 6)
      (Nat.cast_nonneg (α := ℝ) X)]
  have hm' : M ≤ 729 * X := by
    have h : (M : ℝ) ≤ 729 * X := (Nat.floor_le (by positivity :
      0 ≤ Real.exp 6 * X)).trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
    exact_mod_cast h
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (M + (2 * X + 2)) (by omega)
  have hq' : q ≤ 2000 * X := by omega
  letI : NeZero q := ⟨hq.ne_zero⟩
  exact ⟨q,inferInstance,hq,hm,hlo,hq',he q hq hlo hq'⟩

/-- Every sufficiently large admissible linear conductor works simultaneously
for all nine entries. The cutoff, weights and zero readings are fixed. -/
theorem logarithmic_recovery (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], BandFormula q X →
      Accurate X (data X : Char q → ℂ) (weights X) ∧
      ∀ r ≤ 2, ∀ s ≤ 2, oddGram X (data X : Char q → ℂ) (weights X) r s =
        entry X (mask r) (mask s) := by
  obtain ⟨D,hD,h⟩ := zero_tail grh
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_ge_atTop 32),
    ht.eventually (eventually_ge_atTop (4 * (55296 * D)))] with X hx hl hd
  rintro q _ ⟨hq,hm,hs,hq',c,hc⟩
  let T := cutoff X
  let L := Real.log X
  have hT : 8 ≤ T := by change 8 ≤ Real.log X / 4; linarith
  have hT' : 1 ≤ T := by linarith
  have ht' : 55296 * D ≤ T^3 :=
    le_trans (by change 55296 * D ≤ Real.log X / 4; linarith only [hd])
      (le_self_pow₀ hT' (by decide : (3:ℕ) ≠ 0))
  have hb := calibrated_budget hD hT (show T = Real.log X / 4 from rfl) ht'
    (conductor_log hx hl hq')
  have hne : (1 : ZMod q) ≠ -1 := by
    simpa using (no_alias (m:=1) (n:=1) (q:=q) (by omega) (by omega)).symm
  have ha : Accurate X (data X : Char q → ℂ) (weights X) := by
    intro n hn
    obtain ⟨hu,hi,ha,h₁,h₂,hf⟩ := sites hq hx hm hs (weights X) hn
    have he := odd_stability hu hne (data X) (total T L)
      (E := budget D q T) (fun χ => by
        change ‖reading T L χ - total T L χ‖ ≤ _
        simpa [total] using (h q χ T L hT').2)
    rw [odd_inversion _ _ hu hi ha h₁ h₂ _ c hc, hf] at he
    have hw : 1 / (72 * Real.exp (Real.log X/2)) ≤ weights X n :=
      response_lower hx hn hT
    have hp : 0 < weights X n := lt_of_lt_of_le (by positivity) hw
    have hX : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hn' : (X : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
    exact ⟨hp, le_trans (he.trans hb) (div_le_div_of_nonneg_right
      (mul_le_mul hw (Real.log_le_log hX hn') (by linarith only [hl]) hp.le) (by norm_num))⟩
  exact ⟨ha, recover hx ha⟩

theorem cofinal_iff (grh : GRH)
    (hF : ∀ᶠ X : ℕ in atTop, ExplicitAt X) :
    (∀ N : ℕ, ∃ X ≥ N, ∃ (q : ℕ) (h : NeZero q), @BandFormula q h X ∧
      0 < @oddGram q X (@data q h X) (weights X) 0 2) ↔
    ∀ B : ℕ, ∃ p > B, p.Prime ∧ (p+2).Prime := by
  have hB : ∀ᶠ X : ℕ in atTop, ∃ (q : ℕ) (h : NeZero q), @BandFormula q h X := by
    filter_upwards [eventually_ge_atTop 3,hF] with X hx he using admissible hx he
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hB.and (logarithmic_recovery grh))
  constructor
  · intro h B
    obtain ⟨X,hx,q,hq,hf,hg⟩ := h (A+B)
    rw [((hA X (by omega)).2 q hf).2 0 (by decide) 2 le_rfl] at hg
    obtain ⟨p,hp,hp'⟩ := (prime_entry_iff X).mp hg
    exact ⟨p,by have := (mem_Ioc.mp hp).1; omega,hp'⟩
  · intro h N
    obtain ⟨p,hp,h₁,h₂⟩ := h (A+N+3)
    obtain ⟨⟨q,hq,hf⟩,hs⟩ := hA (p-1) (by omega)
    refine ⟨p-1,by omega,q,hq,hf,?_⟩
    rw [(hs q hf).2 0 (by decide) 2 le_rfl, prime_entry_iff]
    exact ⟨p,mem_Ioc.mpr ⟨by omega,by omega⟩,h₁,h₂⟩

#print axioms transform_lower
#print axioms zero_tail
#print axioms logarithmic_recovery
#print axioms cofinal_iff

run_cmd do
  for decl in [``positive, ``window_le, ``core_bound, ``inner_integral, ``outer_integral,
      ``transform_lower, ``oscillation_bound, ``zero_tail, ``calibrated_budget,
      ``response_lower, ``conductor_log, ``admissible, ``logarithmic_recovery, ``cofinal_iff] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.DirichletLogHeight
end
