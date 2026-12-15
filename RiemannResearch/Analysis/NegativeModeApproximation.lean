import RiemannResearch.RH.ParetoPalmModes
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximation on the half-line by negative shifted modes

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §3. We use the exponential form of the moment integral.
An approximation to a point evaluation at strictly positive time works
uniformly on the unbounded half-line.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.NegativeModes
open RiemannResearch.RH.Pareto.ResidueMellin (mode neg_mode)

structure Stable (C : (ℝ → ℝ) → Prop) : Prop where
  zero : C (fun _ => 0)
  add : ∀ {f g}, C f → C g → C (fun y => f y + g y)
  scale : ∀ (a : ℝ) {f}, C f → C (fun y => a * f y)
  close : ∀ {f : ℝ → ℝ}, (∀ ε : ℝ, 0 < ε → ∃ g, C g ∧ ∀ y, 0 ≤ y → |f y - g y| ≤ ε) → C f

variable {C : (ℝ → ℝ) → Prop}

theorem Stable.eq (h : Stable C) {f g : ℝ → ℝ} (hf : C f)
    (he : ∀ y, 0 ≤ y → g y = f y) : C g :=
  h.close fun ε hε => ⟨f,hf,fun y hy => by rw [he y hy,sub_self,abs_zero]; exact hε.le⟩

def osc (y : ℝ) := Real.sin (Real.pi*y)^2
def damp (u y : ℝ) := Real.exp (-(u*y))
def weight (t : ℝ) := t*Real.exp (-t)
theorem osc_mem (y : ℝ) : osc y ∈ Icc (0:ℝ) 1 := by
  rw [osc,← sq_abs]
  exact ⟨sq_nonneg _,pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)⟩

theorem damp_mem {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) : damp u y ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu hy))⟩

theorem damp_error {t u y : ℝ} (ht : 0 < t) (hu : 0 < u) (hy : 0 ≤ y)
    {ε : ℝ} (h : |t - u| ≤ ε * (min t u)) : |damp t y - damp u y| ≤ ε := by
  have step (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hh : b-a ≤ ε*a) :
      damp a y - damp b y ≤ ε := by
    have hn : 0 ≤ ε := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hab).trans hh) ha
    have he := Real.add_one_le_exp (-(b-a)*y)
    have hf := mul_le_mul_of_nonneg_left he (Real.exp_pos (-(a*y))).le
    rw [← Real.exp_add,show -(a*y) + -(b-a)*y = -(b*y) by ring] at hf
    apply le_trans (b := Real.exp (-(a*y))*((b-a)*y))
    · unfold damp; linarith only [hf]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hy)
      (Real.exp_pos _).le)
    rw [Real.exp_neg]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*y)) hn]
  rcases le_total t u with hh|hh
  · rw [min_eq_left hh] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (show damp u y ≤ damp t y from
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hh hy))))]
    exact step _ _ ht hh (by linarith [(abs_le.mp h).1])
  · rw [min_eq_right hh] at h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show damp t y ≤ damp u y from
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hh hy))))]
    exact step _ _ hu hh ((abs_le.mp h).2)

def ray (f : ℝ → ℝ) (y : ℝ) :=
  osc y * ∫ t in Ioi (0:ℝ), weight t * f (Real.exp (-t)) * damp t y

theorem weight_integral : (∫ t in Ioi (0:ℝ), weight t) = 1 := by
  have hG : Real.Gamma 2 = 1 := by simp
  have hh := Real.Gamma_eq_integral (show (0:ℝ) < 2 by norm_num)
  rw [hG,show (2:ℝ)-1=1 by ring] at hh
  simpa [weight,mul_comm] using hh.symm

theorem weight_int : Integrable weight (volume.restrict (Ioi 0)) := by
  by_contra h
  exact one_ne_zero (weight_integral.symm.trans (integral_undef h))

theorem ray_pow (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ray (fun x => x^n) y = Real.pi^2 * mode (-((n+1:ℕ):ℤ)) y := by
  let z : ℝ := y+(n+1:ℕ)
  have hz : 0 < z := by unfold z; positivity
  have hv := integral_comp_mul_left_Ioi weight 0 hz
  rw [mul_zero,weight_integral,smul_eq_mul,mul_one] at hv
  have he : (fun t => weight t * Real.exp (-t)^n * damp t y) = fun t => z⁻¹ * weight (z*t) := by
    funext t
    rw [weight,weight,damp,← Real.exp_nat_mul,mul_assoc t,← Real.exp_add,
      mul_assoc t,← Real.exp_add,show -t+(n:ℝ)* -t+ -(t*y) = -(z*t) by
        dsimp [z]; push_cast; ring]
    field_simp
  rw [ray,he,integral_const_mul,hv,neg_mode hy (by omega)]
  change osc y * (z⁻¹ * z⁻¹) = Real.pi^2 * (osc y / (Real.pi^2*z^2))
  field_simp
theorem ray_int {f : ℝ → ℝ} (hf : Continuous f) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun t => weight t * f (Real.exp (-t)) * damp t y)
      (volume.restrict (Ioi 0)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn f (Icc (0:ℝ) 1) from hf.continuousOn)
  apply (weight_int.mul_const M).mono'
    (Continuous.aestronglyMeasurable (by unfold weight damp; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hw : 0 ≤ weight t := mul_nonneg ht'.le (Real.exp_pos _).le
  have hd := damp_mem ht'.le hy
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hw,Real.norm_of_nonneg hd.1]
  apply (mul_le_of_le_one_right (mul_nonneg hw (norm_nonneg _)) hd.2).trans
  exact mul_le_mul_of_nonneg_left (hM _ ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'.le)⟩) hw

def Known (C : (ℝ → ℝ) → Prop) := ∀ m : ℕ, 0 < m → C (mode (-(m:ℤ)))

theorem Stable.polynomial (h : Stable C) (H : Known C) (p : Polynomial ℝ) :
    C (ray (fun t => p.eval t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply h.eq (h.add hp hq)
    intro y hy
    simp only [ray,Polynomial.eval_add,mul_add,add_mul]
    rw [integral_add (ray_int (f := fun x => p.eval x) (by fun_prop) hy)
      (ray_int (f := fun x => q.eval x) (by fun_prop) hy),mul_add]
  | monomial n a =>
    apply h.eq (h.scale a (h.scale (Real.pi^2) (H (n+1) (by omega))))
    intro y hy
    rw [← ray_pow n hy]
    simp only [ray,Polynomial.eval_monomial]
    simp_rw [show ∀ t : ℝ, weight t*(a*Real.exp (-t)^n)*damp t y =
      a*(weight t * Real.exp (-t)^n * damp t y) from fun t => by ring]
    rw [integral_const_mul]
    ring
theorem Stable.ray_mem (h : Stable C) (H : Known C) {f : ℝ → ℝ} (hf : Continuous f) :
    C (ray f) := by
  apply h.close
  intro ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f
    (show ContinuousOn f (Icc (0:ℝ) 1) from hf.continuousOn) ε he
  refine ⟨_,h.polynomial H p,?_⟩
  intro y hy
  have hi := ray_int hf hy
  have hj := ray_int (f := fun x => p.eval x) (by fun_prop) hy
  rw [ray,ray,← mul_sub,abs_mul,abs_of_nonneg (osc_mem y).1,← integral_sub hi hj]
  apply (mul_le_of_le_one_left (abs_nonneg _) (osc_mem y).2).trans
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (hi.sub hj).norm (weight_int.mul_const ε) _).trans
  · rw [integral_mul_const,weight_integral,one_mul]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hw : 0 ≤ weight t := mul_nonneg ht'.le (Real.exp_pos _).le
  have hd := damp_mem ht'.le hy
  have hx := hp (Real.exp (-t)) ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'.le)⟩
  simp only [Pi.sub_apply,← sub_mul,← mul_sub,norm_mul,
    Real.norm_of_nonneg hw,Real.norm_of_nonneg hd.1]
  apply (mul_le_of_le_one_right (mul_nonneg hw (norm_nonneg _)) hd.2).trans
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs,abs_sub_comm] using hx.le) hw
def bump (a δ x : ℝ) := max (δ - |x-Real.exp (-a)|) 0

theorem bump_cont (a δ : ℝ) : Continuous (bump a δ) := by
  unfold bump
  fun_prop

theorem bump_positive {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    0 < ∫ t in Ioi (0:ℝ), weight t * bump a δ (Real.exp (-t)) := by
  have hi : Integrable (fun t => weight t * bump a δ (Real.exp (-t)))
      (volume.restrict (Ioi 0)) := by
    simpa [damp] using ray_int (bump_cont a δ) (le_refl (0:ℝ))
  have hn : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ weight t*bump a δ (Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le) (le_max_right _ _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi]
  apply IsOpen.measure_pos _
  · exact (isOpen_ne_fun (by unfold weight bump; fun_prop) continuous_const).inter isOpen_Ioi
  · exact ⟨a, by
      have hw : 0 < weight a := mul_pos ha (Real.exp_pos _)
      simp [Function.mem_support,hw.ne',bump,hd,ha]⟩
theorem Stable.damped (h : Stable C) (H : Known C) {a : ℝ} (ha : 0 < a) :
    C (fun y => osc y * damp a y) := by
  apply h.close
  intro ε he
  let F := fun t : ℝ => ε * min t a - |t-a|
  have hF : Continuous F := by unfold F; fun_prop
  have ha' : 0 < F (-Real.log (Real.exp (-a))) := by
    simpa [F] using mul_pos he ha
  have hc : ContinuousAt (fun x => F (-Real.log x)) (Real.exp (-a)) :=
    hF.continuousAt.comp (Real.continuousAt_log (Real.exp_pos _).ne').neg
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (lt_mem_nhds ha'))
  let w := fun t => weight t * bump a δ (Real.exp (-t))
  let A := ∫ t in Ioi (0:ℝ), w t
  have hp : 0 < A := bump_positive ha hδ
  have hi : Integrable w (volume.restrict (Ioi 0)) := by
    simpa [w,damp] using ray_int (bump_cont a δ) (le_refl (0:ℝ))
  refine ⟨_,h.scale A⁻¹ (h.ray_mem H (bump_cont a δ)),?_⟩
  intro y hy
  let D := ∫ t in Ioi (0:ℝ), w t * damp t y
  have hi' : Integrable (fun t => w t * damp t y) (volume.restrict (Ioi 0)) :=
    ray_int (bump_cont a δ) hy
  have hb : |D-A*damp a y| ≤ A*ε := by
    unfold D A
    rw [← integral_mul_const,← integral_mul_const,← integral_sub hi' (hi.mul_const _),
      ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae (hi'.sub (hi.mul_const _)).norm (hi.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hw : 0 ≤ w t := mul_nonneg (mul_nonneg ht'.le (Real.exp_pos _).le) (le_max_right _ _)
    by_cases hs : |Real.exp (-t)-Real.exp (-a)| < δ
    · have hk := hd (show dist (Real.exp (-t)) (Real.exp (-a)) < δ by rwa [Real.dist_eq])
      change 0 < F (-Real.log (Real.exp (-t))) at hk
      rw [Real.log_exp,neg_neg] at hk
      rw [Pi.sub_apply,← mul_sub,norm_mul,Real.norm_of_nonneg hw,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (damp_error ht' ha hy (sub_pos.mp hk).le) hw
    · have hz : w t = 0 := by
        simp [w,bump,max_eq_right (sub_nonpos.mpr (not_lt.mp hs))]
      simp [hz]
  change |osc y*damp a y-A⁻¹*(osc y*D)| ≤ ε
  rw [show osc y*damp a y-A⁻¹*(osc y*D) = -(osc y*((D-A*damp a y)/A)) by
    field_simp; ring,abs_neg,abs_mul,abs_of_nonneg (osc_mem y).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (osc_mem y).2).trans
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm ε]
  exact hb
theorem Stable.damped_polynomial (h : Stable C) (H : Known C) {a : ℝ} (ha : 0 < a)
    (p : Polynomial ℝ) : C (fun y => osc y * damp a y * p.eval (Real.exp (-y))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply h.eq (h.add hp hq)
    intro y _
    rw [Polynomial.eval_add,mul_add]
  | monomial n c =>
    apply h.eq (h.scale c (h.damped H (show 0 < a+n by positivity)))
    intro y _
    rw [Polynomial.eval_monomial,← Real.exp_nat_mul,damp,damp,
      show -((a+(n:ℝ))*y) = -(a*y)+n* -y by ring,Real.exp_add]
    ring

theorem Stable.damped_continuous (h : Stable C) (H : Known C) {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Continuous f) : C (fun y => osc y * damp a y * f (Real.exp (-y))) := by
  apply h.close
  intro ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε he
  refine ⟨_,h.damped_polynomial H ha p,?_⟩
  intro y hy
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (osc_mem y).1 (damp_mem ha.le hy).1)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (osc_mem y).2
    (damp_mem ha.le hy).1 (damp_mem ha.le hy).2)).trans
  rw [abs_sub_comm]
  exact (hp _ ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩).le

def clip (δ y : ℝ) := osc y / (δ+osc y) * damp δ y

theorem clip_mem {δ y : ℝ} (hd : 0 < δ) (hy : 0 ≤ y) : clip δ y ∈ Icc (0:ℝ) 1 := by
  have hn := (osc_mem y).1
  have hh := div_nonneg hn (by positivity : 0 ≤ δ+osc y)
  have hv := damp_mem hd.le hy
  exact ⟨mul_nonneg hh hv.1, mul_le_one₀ (div_le_one_of_le₀ (by linarith)
    (by positivity)) hv.1 hv.2⟩

theorem clip_cont {δ : ℝ} (hd : 0 < δ) : Continuous (clip δ) := by
  have hn (y : ℝ) : δ+osc y ≠ 0 := (add_pos_of_pos_of_nonneg hd (osc_mem y).1).ne'
  have ho : Continuous osc := by unfold osc; fun_prop
  unfold clip damp
  fun_prop

theorem clip_limit {y : ℝ} (hy : osc y ≠ 0) :
    Tendsto (fun δ => clip δ y) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hc : ContinuousAt (fun δ => clip δ y) 0 := by
    have hh : (0:ℝ)+osc y ≠ 0 := by simpa using hy
    unfold clip damp
    fun_prop
  simpa [clip,damp,hy] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
private def envelope (δ x : ℝ) := |x|^(δ/2) / (δ + osc (-Real.log x))

private theorem envelope_cont {δ : ℝ} (hd : 0 < δ) : Continuous (envelope δ) := by
  have hr : Continuous (fun x : ℝ => |x|^(δ/2)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (half_pos hd).le)
  have ho : Continuous osc := by unfold osc; fun_prop
  have hn (x : ℝ) : δ + osc (-Real.log x) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hd (osc_mem _).1).ne'
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have ht := (hr.continuousAt (x := 0)).tendsto.div_const δ
    rw [abs_zero,Real.zero_rpow (half_pos hd).ne',zero_div] at ht
    change Tendsto (envelope δ) (𝓝 0) (𝓝 (envelope δ 0))
    rw [show envelope δ 0 = 0 by simp [envelope,Real.zero_rpow (half_pos hd).ne']]
    apply squeeze_zero _ _ ht
    · intro u
      have hp := (osc_mem (-Real.log u)).1
      unfold envelope
      positivity
    intro u
    exact div_le_div_of_nonneg_left (by positivity) hd (le_add_of_nonneg_right (osc_mem _).1)
  exact hr.continuousAt.div (continuousAt_const.add
    (ho.continuousAt.comp (Real.continuousAt_log hx).neg)) (hn x)

theorem Stable.clipped (h : Stable C) (H : Known C) {δ c : ℝ} (hd : 0 < δ) (hc : 0 ≤ c) :
    C (fun y => clip δ y * damp c y) := by
  apply h.eq (h.damped_continuous H (show 0 < δ/2+c by positivity) (envelope_cont hd))
  intro y _
  rw [clip,envelope,abs_of_pos (Real.exp_pos _),Real.log_exp,neg_neg,← Real.exp_mul]
  have he : damp δ y * damp c y = damp (δ/2+c) y * Real.exp (-y*(δ/2)) := by
    unfold damp
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc (osc y / _) _ _,he]
  ring
def Approximable (P : (ℝ → ℝ) → Prop) (f : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ g, P g ∧ ∀ y, 0 ≤ y → |f y - g y| ≤ ε

theorem approx_of {P : (ℝ → ℝ) → Prop} {f : ℝ → ℝ} (hf : P f) : Approximable P f :=
  fun _ he => ⟨f,hf,fun _ _ => by rw [sub_self,abs_zero]; exact he.le⟩

theorem approx_stable {P : (ℝ → ℝ) → Prop} (hz : P (fun _ => 0))
    (hadd : ∀ {f g}, P f → P g → P (fun y => f y + g y))
    (hsm : ∀ (a : ℝ) {f}, P f → P (fun y => a * f y)) : Stable (Approximable P) where
  zero := approx_of hz
  add := by
    intro f g hf hg ε he
    obtain ⟨u,hu,h₁⟩ := hf _ (half_pos he)
    obtain ⟨v,hv,h₂⟩ := hg _ (half_pos he)
    refine ⟨_,hadd hu hv,fun y hy => ?_⟩
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h₁ y hy)).1,(abs_le.mp (h₁ y hy)).2,
      (abs_le.mp (h₂ y hy)).1,(abs_le.mp (h₂ y hy)).2]
  scale := by
    intro a f hf ε he
    obtain ⟨u,hu,h₁⟩ := hf (ε/(|a|+1)) (by positivity)
    refine ⟨_,hsm a hu,fun y hy => ?_⟩
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith : |a| ≤ |a|+1) (abs_nonneg _)).trans
      ((le_div_iff₀' (by positivity)).mp (h₁ y hy))
  close := by
    intro f h ε he
    obtain ⟨g,hg,h₁⟩ := h _ (half_pos he)
    obtain ⟨u,hu,h₂⟩ := hg _ (half_pos he)
    refine ⟨_,hu,fun y hy => ?_⟩
    exact (abs_sub_le _ (g y) _).trans ((add_le_add (h₁ y hy) (h₂ y hy)).trans_eq
      (add_halves _))
end RiemannResearch.Analysis.NegativeModes
