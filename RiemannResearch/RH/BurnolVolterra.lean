import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite-interval Volterra energy for half-plane Blaschke factors

Implements the time-domain construction in the Burnol completion agenda, section 4.
The application is Burnol, Theorem 1.2, https://arxiv.org/abs/math/9910055.
Each parameter contributes its own endpoint energy, including repeated factors.
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace RiemannResearch.RH.Burnol.Volterra

/-- Integrating-factor form of convolution with the causal exponential. -/
def state (a : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(conj a * t)) * ∫ u in 0..t, Complex.exp (conj a * u) * f u

def factor (a : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t - (2 * (a.re : ℂ)) * state a f t

theorem state_deriv (a : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (state a f) (f t - conj a * state a f t) t := by
  have hi : Continuous (fun u : ℝ => Complex.exp (conj a * u) * f u) := by fun_prop
  have ht := ((hasDerivAt_id t).ofReal_comp.const_mul (conj a)).neg.cexp
  have h := ht.mul (hi.integral_hasStrictDerivAt 0 t).hasDerivAt
  convert h using 1 <;> first
    | rfl
    | (simp [state, Complex.exp_neg, Pi.neg_apply]; field_simp; ring)

theorem factor_continuous (a : ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (factor a f) := by
  have hs : Continuous (state a f) := continuous_iff_continuousAt.mpr
    (fun t => (state_deriv a hf t).continuousAt)
  unfold factor
  fun_prop

private theorem storage_deriv (a : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x => (2 * a.re) * ‖state a f x‖ ^ 2)
      (‖f t‖ ^ 2 - ‖factor a f t‖ ^ 2) t := by
  have h := state_deriv a hf t
  have hu := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hv := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hs := ((hu.mul hu).add (hv.mul hv)).const_mul (2 * a.re)
  convert hs using 1 <;> try rfl
  · funext x
    simp [Complex.sq_norm, Complex.normSq_apply, Function.comp_def, Pi.mul_def]
  · simp [factor, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im]
    ring

/-- Exact loss at a finite horizon for the actual causal integral state. -/
theorem factor_energy (a : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (R : ℝ) :
    (∫ t in 0..R, ‖factor a f t‖ ^ 2) + 2 * a.re * ‖state a f R‖ ^ 2 =
      ∫ t in 0..R, ‖f t‖ ^ 2 := by
  have hF : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume 0 R :=
    (hf.norm.pow 2).intervalIntegrable (μ := volume) 0 R
  have hT : IntervalIntegrable (fun x => ‖factor a f x‖ ^ 2) volume 0 R :=
    ((factor_continuous a hf).norm.pow 2).intervalIntegrable (μ := volume) 0 R
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => storage_deriv a hf t) (hF.sub hT)
  rw [intervalIntegral.integral_sub hF hT] at h
  have hz : state a f 0 = 0 := by simp [state]
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
  linarith

/-- Apply the innermost (last listed) factor first. -/
def cascade : List ℂ → (ℝ → ℂ) → (ℝ → ℂ)
  | [], f => f
  | a :: rest, f => factor a (cascade rest f)

def endpointLoss : List ℂ → (ℝ → ℂ) → ℝ → ℝ
  | [], _, _ => 0
  | a :: rest, f, R =>
    2 * a.re * ‖state a (cascade rest f) R‖ ^ 2 + endpointLoss rest f R

theorem cascade_continuous (A : List ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (cascade A f) := by
  induction A with
  | nil => exact hf
  | cons a l ih => exact factor_continuous a ih

/-- Every occurrence of a parameter contributes its own endpoint term. -/
theorem cascade_energy (A : List ℂ) {f : ℝ → ℂ} (hf : Continuous f) (R : ℝ) :
    (∫ t in 0..R, ‖cascade A f t‖ ^ 2) + endpointLoss A f R =
      ∫ t in 0..R, ‖f t‖ ^ 2 := by
  induction A with
  | nil => simp [cascade, endpointLoss]
  | cons a l ih =>
    change (∫ t in 0..R, ‖factor a (cascade l f) t‖ ^ 2) +
      (2 * a.re * ‖state a (cascade l f) R‖ ^ 2 + endpointLoss l f R) = _
    rw [← add_assoc, factor_energy a (cascade_continuous l hf), ih]

theorem endpointLoss_nonneg (A : List ℂ) (hA : ∀ a ∈ A, 0 ≤ a.re)
    (f : ℝ → ℂ) (R : ℝ) : 0 ≤ endpointLoss A f R := by
  induction A with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hA a (by simp))) (sq_nonneg _))
      (ih (fun z hz => hA z (List.mem_cons_of_mem _ hz)))

/-- The finite Laplace transform of the Volterra output carries the exact endpoint correction.
The polynomial form also applies at the pole of the rational multiplier. -/
theorem factor_finite_laplace (a z : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (R : ℝ) :
    (z + conj a) * (∫ t in 0..R, Complex.exp (-(z * t)) * factor a f t) =
      (z - a) * (∫ t in 0..R, Complex.exp (-(z * t)) * f t) +
      2 * (a.re : ℂ) * (Complex.exp (-(z * R)) * state a f R) := by
  let w := fun t : ℝ => Complex.exp (-(z * t))
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t => 2 * (a.re : ℂ) * (w t * state a f t))
      ((z + conj a) * (w t * factor a f t) - (z - a) * (w t * f t)) t := by
    have h := (((((hasDerivAt_id t).ofReal_comp.const_mul z).neg.cexp).mul
      (state_deriv a hf t)).const_mul (2 * (a.re : ℂ)))
    have hc := Complex.add_conj a
    push_cast at hc
    convert h using 1 <;> try rfl
    simp only [w, Pi.neg_apply, id_eq, factor, Complex.ofReal_one, mul_one]
    rw [← hc]
    ring
  have hi : IntervalIntegrable (fun t => (z + conj a) * (w t * factor a f t)) volume 0 R :=
    (continuous_const.mul (hw.mul (factor_continuous a hf))).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => (z - a) * (w t * f t)) volume 0 R :=
    (continuous_const.mul (hw.mul hf)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : state a f 0 = 0 := by simp [state]
  rw [h0, mul_zero, mul_zero, sub_zero] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

private theorem energy_mono {f : ℝ → ℂ} (hf : Continuous f) :
    Monotone (fun R => ∫ t in 0..R, ‖f t‖ ^ 2) := by
  intro S T hST
  dsimp only
  have hc : Continuous (fun t => ‖f t‖ ^ 2) := hf.norm.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 S)
    (hc.intervalIntegrable (μ := volume) S T)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hST (fun t _ => sq_nonneg _))

open Filter Topology in
/-- Continuous finite-energy inputs preserve their full half-line energy. -/
theorem factor_energy_tendsto (a : ℂ) (ha : 0 < a.re) {f : ℝ → ℂ} (hf : Continuous f)
    {E : ℝ} (hE : Tendsto (fun R => ∫ t in 0..R, ‖f t‖ ^ 2) atTop (𝓝 E)) :
    Tendsto (fun R => ∫ t in 0..R, ‖factor a f t‖ ^ 2) atTop (𝓝 E) := by
  let F := fun R => ∫ t in 0..R, ‖f t‖ ^ 2
  let G := fun R => ∫ t in 0..R, ‖factor a f t‖ ^ 2
  let L := ⨆ R, G R
  have hFE (R : ℝ) : F R ≤ E := by
    apply ge_of_tendsto hE
    filter_upwards [eventually_ge_atTop R] with T hT using energy_mono hf hT
  have hGF (R : ℝ) : G R ≤ F R := by
    have h := factor_energy a hf R
    change G R + _ = F R at h
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.le) (sq_nonneg ‖state a f R‖)]
  have hb : BddAbove (Set.range G) :=
    ⟨E, by rintro _ ⟨R, rfl⟩; exact (hGF R).trans (hFE R)⟩
  have hGL : Tendsto G atTop (𝓝 L) :=
    tendsto_atTop_ciSup (energy_mono (factor_continuous a hf)) hb
  have hLE : L ≤ E := ciSup_le fun R => (hGF R).trans (hFE R)
  suffices L = E by simpa only [← this] using hGL
  by_contra hne
  have hc : 0 < (E-L)/2 := by linarith [lt_of_le_of_ne hLE hne]
  have hg : ∀ᶠ T in atTop, (E-L)/2 < F T - G T :=
    (hE.sub hGL) (Ioi_mem_nhds (by linarith : (E-L)/2 < E-L))
  obtain ⟨S,hS⟩ := eventually_atTop.1 hg
  let c := a.re * ((E-L)/2)
  have hcp : 0 < c := mul_pos ha hc
  have hpoint (t : ℝ) (ht : S ≤ t) : c ≤ ‖f t‖^2 + ‖factor a f t‖^2 := by
    have h := factor_energy a hf t
    change G t + _ = F t at h
    have hbnd : a.re * (F t - G t) ≤ ‖f t‖^2 + ‖factor a f t‖^2 := by
      rw [show F t - G t = 2 * a.re * ‖state a f t‖^2 by linarith]
      have hp := sq_nonneg ‖f t + factor a f t‖
      simp [Complex.sq_norm, Complex.normSq_apply, factor, Complex.mul_re, Complex.mul_im] at hp ⊢
      nlinarith only [hp]
    exact (mul_le_mul_of_nonneg_left (hS t ht).le ha.le).trans hbnd
  let T := S + (|2*E - F S - G S| + 1)/c
  have hST : S ≤ T := le_add_of_nonneg_right (div_nonneg (by positivity) hcp.le)
  have hf' : Continuous (fun t => ‖f t‖^2) := hf.norm.pow 2
  have hg' : Continuous (fun t => ‖factor a f t‖^2) := (factor_continuous a hf).norm.pow 2
  have hi := intervalIntegral.integral_mono_on hST
    (continuous_const.intervalIntegrable (μ := volume) S T)
    (show IntervalIntegrable (fun t => ‖f t‖^2 + ‖factor a f t‖^2) volume S T from
      (hf'.add hg').intervalIntegrable (μ := volume) S T)
    (fun t ht => hpoint t ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hf'.intervalIntegrable (μ := volume) S T)
      (hg'.intervalIntegrable (μ := volume) S T)] at hi
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf'.intervalIntegrable (μ := volume) 0 S) (hf'.intervalIntegrable (μ := volume) S T)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg'.intervalIntegrable (μ := volume) 0 S) (hg'.intervalIntegrable (μ := volume) S T)
  change F S + _ = F T at h1
  change G S + _ = G T at h2
  have ht : (T-S)*c = |2*E-F S-G S|+1 := by
    dsimp [T]; field_simp; ring
  linarith [hFE T, (hGF T).trans (hFE T), le_abs_self (2*E-F S-G S)]

open Filter Topology in
theorem cascade_energy_tendsto (A : List ℂ) (hA : ∀ a ∈ A, 0 < a.re)
    {f : ℝ → ℂ} (hf : Continuous f) {E : ℝ}
    (hE : Tendsto (fun R => ∫ t in 0..R, ‖f t‖ ^ 2) atTop (𝓝 E)) :
    Tendsto (fun R => ∫ t in 0..R, ‖cascade A f t‖ ^ 2) atTop (𝓝 E) := by
  induction A with
  | nil => exact hE
  | cons a l ih =>
    exact factor_energy_tendsto a (hA a (by simp)) (cascade_continuous l hf)
      (ih (fun z hz => hA z (List.mem_cons_of_mem _ hz)))

open Filter Topology in
theorem state_norm_tendsto_zero (a : ℂ) (ha : 0 < a.re) {f : ℝ → ℂ} (hf : Continuous f)
    {E : ℝ} (hE : Tendsto (fun R => ∫ t in 0..R, ‖f t‖ ^ 2) atTop (𝓝 E)) :
    Tendsto (fun R => ‖state a f R‖) atTop (𝓝 0) := by
  have h := (hE.sub (factor_energy_tendsto a ha hf hE)).div_const (2 * a.re)
  have hc : 2 * a.re ≠ 0 := by positivity
  have hsq : Tendsto (fun R => ‖state a f R‖ ^ 2) atTop (𝓝 0) := by
    apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from (by simpa using h)).congr'
    filter_upwards with R
    apply (div_eq_iff hc).mpr
    linarith [factor_energy a hf R]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

open Filter Topology in
/-- The actual Laplace transform acquires the half-plane Blaschke factor.
The input is specified by its finite energy and its transform at the evaluation point. -/
theorem factor_laplace_tendsto (a z : ℂ) (ha : 0 < a.re) (hz : 0 ≤ z.re)
    {f : ℝ → ℂ} (hf : Continuous f) {E : ℝ} {F : ℂ}
    (hE : Tendsto (fun R => ∫ t in 0..R, ‖f t‖ ^ 2) atTop (𝓝 E))
    (hF : Tendsto (fun R => ∫ t in 0..R, Complex.exp (-(z * t)) * f t) atTop (𝓝 F)) :
    Tendsto (fun R => ∫ t in 0..R, Complex.exp (-(z * t)) * factor a f t) atTop
      (𝓝 (((z-a)/(z+conj a))*F)) := by
  have hd : z + conj a ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hr
    linarith
  have hb : Tendsto (fun R : ℝ => Complex.exp (-(z*R)) * state a f R) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (state_norm_tendsto_zero a ha hf hE)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply Real.exp_le_one_iff.mpr
    simp [Complex.mul_re, mul_nonneg hz hR]
  have h := ((hF.const_mul (z-a)).add (hb.const_mul (2 * (a.re : ℂ)))).div_const (z+conj a)
  have hl : ((z-a)*F + 2 * (a.re : ℂ)*0)/(z+conj a) = (z-a)/(z+conj a)*F := by ring
  rw [hl] at h
  apply h.congr'
  filter_upwards with R
  apply (div_eq_iff hd).mpr
  rw [← factor_finite_laplace a z hf R, mul_comm]

open Filter Topology in
/-- Each occurrence in the finite list contributes a factor, with its multiplicity. -/
theorem cascade_laplace_tendsto (A : List ℂ) (z : ℂ) (hA : ∀ a ∈ A, 0 < a.re)
    (hz : 0 ≤ z.re) {f : ℝ → ℂ} (hf : Continuous f) {E : ℝ} {F : ℂ}
    (hE : Tendsto (fun R => ∫ t in 0..R, ‖f t‖ ^ 2) atTop (𝓝 E))
    (hF : Tendsto (fun R => ∫ t in 0..R, Complex.exp (-(z * t)) * f t) atTop (𝓝 F)) :
    Tendsto (fun R => ∫ t in 0..R, Complex.exp (-(z * t)) * cascade A f t) atTop
      (𝓝 ((A.map (fun a => (z-a)/(z+conj a))).prod * F)) := by
  induction A with
  | nil => simpa [cascade] using hF
  | cons a l ih =>
    have hl : ∀ b ∈ l, 0 < Complex.re b := fun b hb => hA b (List.mem_cons_of_mem _ hb)
    simpa only [cascade, List.map_cons, List.prod_cons, mul_assoc] using
      factor_laplace_tendsto a z (hA a (by simp)) hz (cascade_continuous l hf)
        (cascade_energy_tendsto l hl hf hE) (ih hl)

/-- Logarithmic image of the constant one on the unit interval. -/
def unitInput (t : ℝ) : ℂ := Complex.exp (-(t / 2 : ℝ) : ℝ)

private theorem unitInput_square (t : ℝ) :
    unitInput t * unitInput t = ((Real.exp (-t) : ℝ) : ℂ) := by
  unfold unitInput
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

open Filter Topology in
/-- Concrete finite-product witness at the evaluation point of Burnol's norm formula. -/
theorem unitInput_cascade (A : List ℂ) (hA : ∀ a ∈ A, 0 < a.re) :
    Tendsto (fun R => ∫ t in 0..R, ‖cascade A unitInput t‖^2) atTop (𝓝 1) ∧
    Tendsto (fun R => ∫ t in 0..R, unitInput t * cascade A unitInput t) atTop
      (𝓝 ((A.map (fun a => ((1/2 : ℂ)-a)/((1/2 : ℂ)+conj a))).prod)) := by
  have hf : Continuous unitInput := by unfold unitInput; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
    simpa [Pi.neg_def] using ((hasDerivAt_id t).neg.exp.neg)
  have hc : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
  have hi (R : ℝ) : (∫ t in 0..R, Real.exp (-t)) = 1 - Real.exp (-R) := by
    simpa [sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x (_ : x ∈ Set.uIcc 0 R) => hd x) (hc.intervalIntegrable (μ := volume) 0 R)
  have he : Tendsto (fun R => ∫ t in 0..R, Real.exp (-t)) atTop (𝓝 1) := by
    simpa only [hi, sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hn (t : ℝ) : ‖unitInput t‖^2 = Real.exp (-t) := by
    unfold unitInput
    rw [Complex.norm_exp, pow_two, ← Real.exp_add, Complex.ofReal_re]
    congr 1
    ring
  have hE : Tendsto (fun R => ∫ t in 0..R, ‖unitInput t‖^2) atTop (𝓝 1) := by
    simpa only [hn] using he
  have hker (t : ℝ) : Complex.exp (-((1/2 : ℂ)*t)) = unitInput t := by
    unfold unitInput
    congr 1
    push_cast
    ring
  have hF : Tendsto (fun R => ∫ t in 0..R, Complex.exp (-((1/2 : ℂ)*t)) * unitInput t)
      atTop (𝓝 1) := by
    simpa only [hker, unitInput_square, intervalIntegral.integral_ofReal,
      Complex.ofReal_one, Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp he
  refine ⟨cascade_energy_tendsto A hA hf hE, ?_⟩
  simpa only [hker, mul_one] using cascade_laplace_tendsto A (1/2) hA (by norm_num) hf hE hF

/--
info: 'RiemannResearch.RH.Burnol.Volterra.factor_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms factor_energy

/--
info: 'RiemannResearch.RH.Burnol.Volterra.cascade_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cascade_energy

/--
info: 'RiemannResearch.RH.Burnol.Volterra.state_norm_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms state_norm_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.Volterra.cascade_energy_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cascade_energy_tendsto

/--
info: 'RiemannResearch.RH.Burnol.Volterra.cascade_laplace_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cascade_laplace_tendsto

/--
info: 'RiemannResearch.RH.Burnol.Volterra.unitInput_cascade' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unitInput_cascade

end RiemannResearch.RH.Burnol.Volterra
