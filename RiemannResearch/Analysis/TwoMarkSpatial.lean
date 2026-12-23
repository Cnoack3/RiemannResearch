import RiemannResearch.Analysis.TwoMarkArithmetic
import RiemannResearch.Analysis.TwoMarkPassage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact approximation of translated prime-power layers

See TwoMarkGaussianLimit.md §§3–4. This module treats windows whose positive
support is contained in a compact subinterval of (0,∞).
-/

noncomputable section
open Filter MeasureTheory Zeta23 Set
open scoped Topology BigOperators ENNReal
namespace RiemannResearch.Analysis.TwoMarkArithmetic
open TwoMarkPassage TwoMarkLimit ActualZeroOrdinate PrimeTorusHaar ActualPrimeTorusFMZ
open MontgomeryLocalMass


section Spatial
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

def cosSum (a θ : ι → ℝ) := ∑ i, a i * Real.cos (θ i)
def sinSum (a θ : ι → ℝ) := ∑ i, a i * Real.sin (θ i)

theorem wave_square (a θ : ι → ℝ) :
    cosSum a θ ^ 2 + sinSum a θ ^ 2 =
      ∑ i, ∑ j, a i * a j * Real.cos (θ i - θ j) := by
  unfold cosSum sinSum
  rw [sq, sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]
  ring

/-- Arbitrary deterministic phases are allowed in every column. -/
def Separated (θ : Ω → ι → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ t : ℝ,
    |∑ w, Real.cos (θ w i - θ w j + t)| ≤ Fintype.card Ω * ε

theorem wave_energy (a : ι → ℝ) (θ : Ω → ι → ℝ) (u : ι → ℝ)
    {ε : ℝ} (hp : 0 ≤ ε) (h : Separated θ ε) :
    (∑ w, (cosSum a (fun i => θ w i + u i) ^ 2 + sinSum a (fun i => θ w i + u i) ^ 2)) ≤
      (Fintype.card Ω : ℝ) * (1 + Fintype.card ι * ε) * ∑ i, a i ^ 2 := by
  classical
  let N : ℝ := Fintype.card Ω
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have ht (i j : ι) :
      (∑ w, a i * a j * Real.cos (θ w i + u i - (θ w j + u j))) ≤
        (if i = j then N * (a i ^ 2) else 0) + N * ε * |a i| * |a j| := by
    by_cases he : i = j
    · subst j
      simp only [sub_self, Real.cos_zero, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, if_true, ← sq]
      exact le_add_of_nonneg_right (by positivity)
    rw [if_neg he, zero_add, ← Finset.mul_sum]
    have hw : ∀ w, θ w i + u i - (θ w j + u j) = θ w i - θ w j + (u i - u j) :=
      fun w => by ring
    simp_rw [hw]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (h i j he (u i - u j)) (by positivity)).trans_eq
      (by unfold N; ring)
  simp_rw [wave_square]
  rw [Finset.sum_comm]
  simp_rw [show ∀ i, (∑ w, ∑ j, a i * a j * Real.cos (θ w i + u i - (θ w j + u j))) =
      ∑ j, ∑ w, a i * a j * Real.cos (θ w i + u i - (θ w j + u j)) from
      fun i => Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hcs : (∑ i, |a i|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, a i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (fun i => |a i|)
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  change _ ≤ N * _ * _
  nlinarith only [mul_le_mul_of_nonneg_left hcs (mul_nonneg hn hp)]

end Spatial

section Spatial
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

def oscillation (R : ℝ) (g : ℝ → ℝ) := ∫ t in -R..R, |g t|

theorem oscillation_bound (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (hc : Continuous g) {R x : ℝ} (hx : |x| ≤ R) :
    |f x - f 0| ≤ oscillation R g := by
  have hr := (abs_nonneg x).trans hx
  have he (a b : ℝ) (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
      |f b - f a| ≤ oscillation R g := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable a b), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    simp only [Real.norm_eq_abs]
    exact intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall fun t => abs_nonneg _) (hc.abs.intervalIntegrable _ _)
  rcases le_total 0 x with h | h
  · exact he 0 x (by linarith) h (abs_le.mp hx).2
  · rw [abs_sub_comm]
    exact he x 0 (abs_le.mp hx).1 h hr

def speedC (a θ d : ι → ℝ) (x : ℝ) :=
  cosSum (fun i => a i * d i) (fun i => θ i + d i * x)
def speedS (a θ d : ι → ℝ) (x : ℝ) :=
  sinSum (fun i => a i * d i) (fun i => θ i + d i * x)
def envelope (R : ℝ) (a θ d : ι → ℝ) :=
  oscillation R (speedC a θ d) + oscillation R (speedS a θ d)

/-- The error uses the slowly varying factor after removing a common rotation.
The bound is simultaneous on the entire compact interval. -/
theorem carrier_bound (a θ d : ι → ℝ) (v : ℝ) {R x : ℝ} (hx : |x| ≤ R) :
    |cosSum a (fun i => θ i + d i * x + v) -
      (cosSum a θ * Real.cos v - sinSum a θ * Real.sin v)| ≤ envelope R a θ d := by
  let C := fun t => cosSum a (fun i => θ i + d i * t)
  let S := fun t => sinSum a (fun i => θ i + d i * t)
  have dc (t : ℝ) : HasDerivAt C (-speedS a θ d t) t := by
    unfold C cosSum speedS sinSum
    rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum (A := fun i y => a i * Real.cos (θ i + d i * y))
    intro i _
    convert ((((hasDerivAt_id' t).const_mul (d i)).const_add (θ i)).cos.const_mul (a i)) using 1
      <;> first | rfl | ring
  have ds (t : ℝ) : HasDerivAt S (speedC a θ d t) t := by
    unfold S sinSum speedC cosSum
    apply HasDerivAt.fun_sum (A := fun i y => a i * Real.sin (θ i + d i * y))
    intro i _
    convert ((((hasDerivAt_id' t).const_mul (d i)).const_add (θ i)).sin.const_mul (a i)) using 1
      <;> first | rfl | ring
  have hc := oscillation_bound C (fun t => -speedS a θ d t) dc
    (by unfold speedS sinSum; fun_prop) hx
  have hs := oscillation_bound S (speedC a θ d) ds
    (by unfold speedC cosSum; fun_prop) hx
  have h0c : C 0 = cosSum a θ := by simp [C]
  have h0s : S 0 = sinSum a θ := by simp [S]
  rw [h0c] at hc
  rw [h0s] at hs
  simp only [oscillation, abs_neg] at hc
  have he : cosSum a (fun i => θ i + d i * x + v) =
      C x * Real.cos v - S x * Real.sin v := by
    unfold C S cosSum sinSum
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.cos_add]
    ring
  rw [he, show C x * Real.cos v - S x * Real.sin v -
    (cosSum a θ * Real.cos v - sinSum a θ * Real.sin v) =
    (C x - cosSum a θ) * Real.cos v - (S x - sinSum a θ) * Real.sin v by ring]
  unfold envelope
  rw [add_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hc
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hs

end Spatial

section Spatial
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem mean_envelope (a d : ι → ℝ) (θ : Ω → ι → ℝ) {R ε η : ℝ} (hr : 0 ≤ R)
    (he : 0 ≤ ε) (h : Separated θ ε) (hp : 0 < η)
    (hd : (1 + Fintype.card ι * ε) * (∑ i, (a i * d i) ^ 2) ≤ η ^ 2) :
    ∑ w, envelope R a (θ w) d ≤ (Fintype.card Ω : ℝ) * (4 * R * η) := by
  let V := fun w t => |speedC a (θ w) d t| + |speedS a (θ w) d t|
  have hc (w : Ω) : Continuous (speedC a (θ w) d) := by unfold speedC cosSum; fun_prop
  have hs (w : Ω) : Continuous (speedS a (θ w) d) := by unfold speedS sinSum; fun_prop
  have hi (w : Ω) : IntervalIntegrable (V w) volume (-R) R :=
    ((hc w).abs.add (hs w).abs).intervalIntegrable _ _
  have iden (w : Ω) : envelope R a (θ w) d = ∫ t in -R..R, V w t := by
    unfold envelope oscillation V
    rw [intervalIntegral.integral_add ((hc w).abs.intervalIntegrable _ _)
      ((hs w).abs.intervalIntegrable _ _)]
  have hb (t : ℝ) : ∑ w, V w t ≤ (Fintype.card Ω : ℝ) * (2 * η) := by
    have hh : ∑ w, (speedC a (θ w) d t ^ 2 + speedS a (θ w) d t ^ 2) ≤
        (Fintype.card Ω : ℝ) * η ^ 2 :=
      (wave_energy (fun i => a i * d i) θ (fun i => d i * t) he h).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    have hv : ∀ w, 2 * η * V w t ≤
        (speedC a (θ w) d t ^ 2 + speedS a (θ w) d t ^ 2) + 2 * η ^ 2 := by
      intro w
      unfold V
      have h1 := sq_nonneg (|speedC a (θ w) d t| - η)
      have h2 := sq_nonneg (|speedS a (θ w) d t| - η)
      rw [sub_sq, sq_abs] at h1 h2
      linarith
    have hh' := Finset.sum_le_sum (s := Finset.univ) fun w _ => hv w
    rw [← Finset.mul_sum] at hh'
    conv at hh' =>
      rhs
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply le_of_mul_le_mul_left _ (show 0 < 2 * η by positivity)
    nlinarith only [hh, hh', mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)) (sq_nonneg η)]
  simp_rw [iden]
  rw [← intervalIntegral.integral_finsetSum (fun w _ => hi w)]
  refine (intervalIntegral.integral_mono_on (by linarith : -R ≤ R)
    (by apply Continuous.intervalIntegrable; unfold V speedC speedS cosSum sinSum; fun_prop)
    intervalIntegrable_const (fun t _ => hb t)).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Energy of the frequency deviations under the exact layer weights. -/
theorem speed_energy (s : Layer) (d : Fin s.size → ℝ) {D : ℝ} (h : ∀ i, |d i| ≤ D) :
    ∑ i, (s.a i * d i) ^ 2 ≤ 2 * D^2 := by
  have hh := s.unit
  rw [← Finset.sum_div, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), one_mul] at hh
  rw [← hh, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (d i)) (h i) 2

end Spatial

/-- A rational frequency with unequal numerator and denominator has no
constant term. This statement holds uniformly in an arbitrary phase. -/
theorem rational_cos {T C : ℝ} {a b : ℕ} (hab : a ≠ b) (ht : 0 ≤ T)
    (hn : 0 < Ncount T (2 * T))
    (hb : ‖(centeredRationalOrdinate (2 * T) a b - centeredRationalOrdinate T a b) /
        (Ncount T (2 * T) : ℂ)‖ ≤ C) (v : ℝ) :
    |∑ w : WindowCopies T (2 * T),
      Real.cos (Real.log ((a:ℝ) / b) * w.1.val.im + v)| ≤
      (Fintype.card (WindowCopies T (2 * T)) : ℝ) * C := by
  classical
  let l := Real.log ((a:ℝ) / b)
  have he : (∑ w : WindowCopies T (2 * T), ZeroOrdinate.phase l w.1.val.im) =
      ordinateSum (2 * T) l - ordinateSum T l := by
    unfold ordinateSum
    rw [sum_sub_eq_window_sum T (2 * T) ht (by linarith)]
    simpa [WindowCopies, Fintype.sum_sigma] using
      Finset.sum_attach (zerosIn_finite T (2 * T)).toFinset
        (fun ρ : ℂ => (zeroMult ρ : ℂ) * ZeroOrdinate.phase l ρ.im)
  have hp : (0:ℝ) < Ncount T (2 * T) := by exact_mod_cast hn
  simp only [centeredRationalOrdinate, if_neg hab, sub_zero, norm_div, Complex.norm_natCast,
    div_le_iff₀ hp] at hb
  have hr (x : ℝ) : Real.cos (l * x + v) =
      (ZeroOrdinate.phase l x * Complex.exp ((v:ℂ) * Complex.I)).re := by
    rw [← Complex.exp_ofReal_mul_I_re]
    simp only [ZeroOrdinate.phase, Complex.ofReal_add, add_mul, Complex.exp_add]
  change |∑ w : WindowCopies T (2 * T), Real.cos (l * w.1.val.im + v)| ≤ _
  simp_rw [hr]
  rw [← Complex.re_sum, ← Finset.sum_mul, he, card_windowCopies]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm _ C]
  exact hb

def angle (s : Layer) (γ : ℝ) (i : Fin s.size) :=
  γ * s.k i * Real.log (s.p i)

theorem layer_separated (A : ℝ) (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (_hN : 0 < Ncount T (2 * T))
      (s : Layer), (∀ i, 1 + 2 * Real.log ((s.p i : ℝ) ^ s.k i) ≤
        A * Real.log (Real.log T)) →
      Separated (fun w : WindowCopies T (2 * T) => angle s w.1.val.im) (C / Real.log T) := by
  obtain ⟨C,hc,h⟩ := rational_window
  have ht : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  refine ⟨C,hc,?_⟩
  filter_upwards [h,loglog_budget A, ht.eventually (loglog_budget A), eventually_gt_atTop (1:ℝ)]
    with T hT h1 h2 ht' hn s hs i j hij v
  let m := fun i => s.p i ^ s.k i
  have hm (i) : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (s.prime i).ne_zero)
  have hm' (i) : (1:ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm i
  have hpos (i) := zero_lt_one.trans_le (hm' i)
  have hlog (i) : 1 + 2 * Real.log (m i : ℝ) ≤ A * Real.log (Real.log T) := by
    simpa [m] using hs i
  have hv : 0 ≤ rationalModeWeight (m i) (m j) := by unfold rationalModeWeight; positivity
  have hw : rationalModeWeight (m i) (m j) ≤ A * Real.log (Real.log T) := by
    rw [rationalModeWeight, abs_of_nonneg (add_nonneg (Real.log_nonneg (hm' i))
      (Real.log_nonneg (hm' j)))]
    linarith [hlog i, hlog j]
  have hw' := hw.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (Real.log_pos ht')
    (Real.log_le_log (by linarith) (by linarith : T ≤ 2 * T))) ha)
  have he (x : ℝ) : angle s x i - angle s x j =
      Real.log ((m i:ℝ) / m j) * x := by
    rw [Real.log_div (hpos i).ne' (hpos j).ne']
    simp only [m, angle, Nat.cast_pow, Real.log_pow]
    ring
  simp_rw [he]
  exact rational_cos (s.ordered.injective.ne hij) (by linarith) hn
    (hT hn (m i) (m j) (hm i) (hm j) (h1 _ hv hw) (h2 _ hv hw')) v

/-- Residual angular frequency after removal of the common wave. -/
def detune (s : Layer) (H c : ℝ) (i : Fin s.size) :=
  2 * Real.pi * (Real.log ((s.p i : ℝ) ^ s.k i) / H - c)

def error (s : Layer) (H c R γ : ℝ) :=
  envelope R s.a (angle s γ) (detune s H c)

theorem spatial_point (I : Set ℝ) (s : Bool → Layer) (H c R γ : ℝ) (b : Bool)
    (u : I) (hu : |u.val| ≤ R) :
    |translated I s H 1 0 γ b u - carrier I c (quadratures s γ) b u| ≤
      error (s b) H c R γ := by
  have he (i : Fin (s b).size) :
      (γ + 2 * Real.pi * u.val / H) * ((s b).k i : ℝ) * Real.log ((s b).p i) =
      angle (s b) γ i + detune (s b) H c i * u.val + 2 * Real.pi * c * u.val := by
    unfold angle detune
    rw [Real.log_pow]
    ring
  have h := carrier_bound (s b).a (angle (s b) γ) (detune (s b) H c)
    (2 * Real.pi * c * u.val) hu
  simp only [translated, Pi.one_apply, Pi.zero_apply, ContinuousMap.coe_mk,
    ContinuousMap.one_apply, ContinuousMap.zero_apply, one_mul, add_zero, Layer.reward, he]
  change |_ - (cosSum (s b).a (angle (s b) γ) * Real.cos _ +
      (-sinSum (s b).a (angle (s b) γ)) * Real.sin _)| ≤ _
  rw [neg_mul, ← sub_eq_add_neg]
  exact h

theorem spatial_mean (T : ℝ) (hn : 0 < Ncount T (2 * T)) (s : Layer)
    (H c R ε η : ℝ) (hr : 0 ≤ R) (he : 0 ≤ ε) (hp : 0 < η)
    (h : Separated (fun w : WindowCopies T (2 * T) => angle s w.1.val.im) ε)
    (hd : (1 + s.size * ε) * (∑ i, (s.a i * detune s H c i) ^ 2) ≤ η ^ 2) :
    (∫ γ, error s H c R γ ∂(bulkLaw T hn)) ≤ 4 * R * η := by
  have hm := mean_envelope s.a (detune s H c) _ hr he h hp
    (by simpa only [Fintype.card_fin] using hd)
  rw [card_windowCopies] at hm
  change (∫ γ, error s H c R γ ∂((Ncount T (2 * T) : ℝ≥0∞)⁻¹ •
    ∑ i : WindowCopies T (2 * T), Measure.dirac i.1.val.im)) ≤ _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    exact (inv_mul_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < Ncount T (2 * T))).mpr hm
  · intro i _
    apply integrable_dirac
    simp

section Band
variable {W : ℝ → ℝ} {B : ℝ}

theorem detune_le (hw : LogBand W B) (s : Sample W) (b : Bool)
    {H : ℝ} (hp : 0 < H) (c : ℝ) (i : Fin (s.family b).size) :
    |detune (s.family b) H c i| ≤ 2 * Real.pi * (B/H + |Real.log s.X/H - c|) := by
  unfold detune
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub_le _ (Real.log s.X/H) _).trans (add_le_add ?_ le_rfl)
  rw [← sub_div, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (band hw s b i) hp.le

theorem error_nonneg (s : Layer) (H c γ : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    0 ≤ error s H c R γ := by
  unfold error envelope oscillation
  apply add_nonneg <;> exact intervalIntegral.integral_nonneg (by linarith)
    (fun _ _ => abs_nonneg _)

theorem mean_limit (sample : ℕ → Sample W) (hw : LogBand W B)
    (hx : Tendsto (fun n => (sample n).X) atTop atTop)
    (ht : Tendsto (fun n => (sample n).T) atTop atTop)
    (hs : Tendsto (fun n => Real.log (sample n).X / Real.log (Real.log (sample n).T)) atTop (𝓝 0))
    (H : ℕ → ℝ) (hh : Tendsto H atTop atTop) (c : ℝ)
    (hc : Tendsto (fun n => Real.log (sample n).X / H n) atTop (𝓝 c))
    (R : ℝ) (hr : 0 ≤ R) (b : Bool) :
    Tendsto (fun n => ∫ γ, error ((sample n).family b) (H n) c R γ ∂(sample n).law)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := layer_separated 4 (by norm_num)
  have hll := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  have hcost := (power_cost hx ht hs 1).const_mul (Real.exp B * C)
  simp only [pow_one, mul_zero] at hcost
  have hd := ((tendsto_const_nhds (x := B) |>.div_atTop hh).add
    (hc.sub_const c).abs).const_mul (2 * Real.pi)
  simp only [sub_self, abs_zero, add_zero, mul_zero] at hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (4 * R + 1)
  have hp : 0 < η := by unfold η; positivity
  have hη : 4 * R * η < ε := by
    have he : η * (4 * R + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [ht.eventually h, ht.eventually_gt_atTop 1, hll.eventually_gt_atTop 0,
    hll.eventually_gt_atTop (1 + 2*B), hs.eventually_le_const zero_lt_one,
    hcost.eventually_le_const zero_lt_one, hh.eventually_gt_atTop 0,
    hd.eventually_le_const (half_pos hp)] with n hn hT hL hB hs' hk hH hD
  change 0 < Real.log (Real.log (sample n).T) at hL
  change 1 + 2*B < Real.log (Real.log (sample n).T) at hB
  rw [div_le_iff₀ hL] at hs'
  let s := sample n
  let l := s.family b
  have he : 0 ≤ C / Real.log s.T := div_nonneg hC.le (Real.log_pos hT).le
  have hsep := hn s.count l (by
    intro i
    have hi := (abs_le.mp (band hw s b i)).2
    change 1 + 2 * Real.log ((((sample n).family b).p i : ℝ) ^ ((sample n).family b).k i) ≤ _
    unfold s at hi
    linarith)
  have hm : (l.size : ℝ) * (C / Real.log s.T) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (size_bound hw s b) he).trans ?_
    convert hk using 1
    dsimp [s]
    ring
  have he' := speed_energy l (detune l (H n) c) (D := η/2)
    (fun i => (detune_le hw s b hH c i).trans hD)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun γ => error_nonneg _ _ _ γ hr))]
  refine lt_of_le_of_lt (spatial_mean s.T s.count l _ _ _ _ _ hr he hp hsep ?_) hη
  exact (mul_le_mul (by linarith : 1 + (l.size : ℝ) * (C / Real.log s.T) ≤ 2)
    he' (by positivity) (by norm_num)).trans_eq (by ring)

def jointError (s : Bool → Layer) (H c R γ : ℝ) :=
  ∑ b, error (s b) H c R γ

theorem joint_point (I : Set ℝ) [CompactSpace I] (s : Bool → Layer)
    (H c R γ : ℝ) (hr : 0 ≤ R) (hu : ∀ x ∈ I, |x| ≤ R) :
    dist (translated I s H 1 0 γ) (carrier I c (quadratures s γ)) ≤ jointError s H c R γ := by
  have h : 0 ≤ jointError s H c R γ := Finset.sum_nonneg fun _ _ => error_nonneg _ _ _ _ hr
  refine (dist_pi_le_iff h).mpr fun b => (ContinuousMap.dist_le h).mpr fun u => ?_
  rw [Real.dist_eq]
  exact (spatial_point I s H c R γ b u (hu _ u.property)).trans
    (Finset.single_le_sum (f := fun j => error (s j) H c R γ)
      (fun _ _ => error_nonneg _ _ _ _ hr) (Finset.mem_univ b))

theorem integrable_bulk {T : ℝ} (hn : 0 < Ncount T (2 * T)) (f : ℝ → ℝ) :
    Integrable f (bulkLaw T hn) := by
  change Integrable f ((Ncount T (2 * T) : ℝ≥0∞)⁻¹ •
    ∑ i : WindowCopies T (2 * T), Measure.dirac i.1.val.im)
  apply Integrable.smul_measure _ (by simp [hn.ne'])
  apply integrable_finsetSum_measure.mpr
  intro i _
  apply integrable_dirac
  simp

theorem joint_mean_limit (sample : ℕ → Sample W) (hw : LogBand W B)
    (hx : Tendsto (fun n => (sample n).X) atTop atTop)
    (ht : Tendsto (fun n => (sample n).T) atTop atTop)
    (hs : Tendsto (fun n => Real.log (sample n).X / Real.log (Real.log (sample n).T)) atTop (𝓝 0))
    (H : ℕ → ℝ) (hh : Tendsto H atTop atTop) (c : ℝ)
    (hc : Tendsto (fun n => Real.log (sample n).X / H n) atTop (𝓝 c))
    (R : ℝ) (hr : 0 ≤ R) :
    Tendsto (fun n => ∫ γ, jointError (sample n).family (H n) c R γ ∂(sample n).law)
      atTop (𝓝 0) := by
  have h := mean_limit sample hw hx ht hs H hh c hc R hr
  unfold jointError
  simp_rw [Fintype.sum_bool]
  have hi (n : ℕ) (b : Bool) := integrable_bulk (sample n).count
    (error ((sample n).family b) (H n) c R)
  simp_rw [Sample.law, integral_add (hi _ true) (hi _ false)]
  simpa only [add_zero, Sample.law] using (h true).add (h false)

/-- No extra spatial hypothesis is required at Haar scale on a fixed
compact interval. The coefficient-law comparison is a separate input. -/
theorem compact_limit (I : Set ℝ) [CompactSpace I] [MeasurableSpace C(I, ℝ)]
    [BorelSpace C(I, ℝ)] [SecondCountableTopology C(I, ℝ)]
    (sample : ℕ → Sample W) (hw : LogBand W B)
    (hx : Tendsto (fun n => (sample n).X) atTop atTop)
    (ht : Tendsto (fun n => (sample n).T) atTop atTop)
    (hs : Tendsto (fun n => Real.log (sample n).X / Real.log (Real.log (sample n).T)) atTop (𝓝 0))
    (H : ℕ → ℝ) (hh : Tendsto H atTop atTop) (c : ℝ)
    (hc : Tendsto (fun n => Real.log (sample n).X / H n) atTop (𝓝 c))
    (R : ℝ) (hr : 0 ≤ R) (hu : ∀ x ∈ I, |x| ≤ R)
    (h : ∀ t : Coeff, ∃ (B : Blocks) (η : ℕ → ℝ),
      Comparison (fun n => charFun (coefficientLaw (sample n).family ((sample n).law) : Measure Coeff) t) B.cf ∧
      Tendsto B.variance atTop (𝓝 (‖t‖ ^ 2)) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i,
        ‖B.f n i - Complex.exp (-(B.v n i : ℂ) / 2)‖ ≤ η n * B.v n i)
    : Tendsto (fun n => markLaw I (sample n).family ((sample n).law) (H n) 1 0) atTop
      (𝓝 (normal.map (continuous_carrier I c).measurable.aemeasurable)) := by
  exact translated_limit I sample H (fun _ => 1) (fun _ => 0) c h
    (fun n => jointError (sample n).family (H n) c R)
    (fun n => integrable_bulk (sample n).count _)
    (fun n γ => joint_point I _ _ _ _ γ hr hu)
    (joint_mean_limit sample hw hx ht hs H hh c hc R hr)

end Band
end RiemannResearch.Analysis.TwoMarkArithmetic
