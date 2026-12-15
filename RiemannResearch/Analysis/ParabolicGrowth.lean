/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Parabolic kernels, logarithmic integrals and variational heights

Source: the Critical Line site, KPZ and Airy chapters. The normalization of
the pathwise hypothesis is motivated by Janjigian, Rassoul-Agha and Seppäläinen,
arXiv:2211.06779 Thm 3.8, and Dauvergne, Ortmann and Virág, arXiv:1812.00309
Cor. 10.7. Neither stochastic construction nor its shape estimate is assumed
as a global axiom. The two heights below use the same clock: the log kernel
of the stochastic heat equation would be evaluated at t/2 and centered by t/48.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.ArithmeticKPZ

/-- Uniform sublinear error on the full spatial line. -/
def Shape (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ t : ℝ in atTop, ∀ x : ℝ,
    |K t x + x^2/t| ≤ e * (t + |x|)

/-- Initial mass, as opposed to its logarithm. -/
def Envelope (Z : ℝ → ℝ) (D : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ Z x ∧ Z x ≤ C * Real.exp (D * |x|)

/-- Thin intervals suffice: their logarithmic length cost vanishes as p tends to D. -/
def Peaks (Z : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < D → ∀ᶠ U : ℝ in atTop,
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧
      ∀ v ∈ Icc (u - Real.exp (-(4*(D-p))*U)) u, 0 ≤ v ∧ Real.exp (p*U) ≤ Z v

def airy (Z : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) :=
  ⨆ x : ℝ, Real.log (Z x) + K t x

def kpz (Z : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (t : ℝ) :=
  Real.log (∫ x : ℝ, Z x * Real.exp (K t x))

def Speed (H : ℝ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun t : ℝ => H t / t) atTop (𝓝 r)

variable {Z : ℝ → ℝ} {D : ℝ} {K : ℝ → ℝ → ℝ}

/-- Exact square loss at the optimizing velocity. -/
theorem square_loss (x b t : ℝ) (ht : 0 < t) :
    b*|x| - x^2/t = b^2/4*t - (|x|-b*t/2)^2/t := by
  field_simp
  nlinarith [sq_abs x]

/-- An integrable majorant retaining arbitrarily little excess velocity. -/
theorem envelope_bound (hZ : Envelope Z D) (hK : Shape K)
    {b : ℝ} (hb : D ^ 2 / 4 < b) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ t : ℝ in atTop, ∀ x : ℝ,
      Real.log (Z x) + K t x ≤ b*t + -(e * |x|) := by
  obtain ⟨C,hC,hz⟩ := hZ
  have hcont : Continuous (fun r : ℝ => (D+2*r)^2/4+r) := by fun_prop
  have hs : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), (D+2*r)^2/4+r < b :=
    ((hcont.continuousWithinAt :
        ContinuousWithinAt (fun r : ℝ => (D+2*r)^2/4+r) (Ioi (0:ℝ)) 0).eventually
      (gt_mem_nhds (by simpa using hb)))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨e,he,he'⟩ := (hpos.and hs).exists
  change 0 < e at he
  let a := (D+2*e)^2/4+e
  have hgap : 0 < b-a := sub_pos.mpr he'
  refine ⟨e,he,?_⟩
  filter_upwards [hK e he, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (Real.log C/(b-a))] with t hk ht hc x
  have hc' := (div_le_iff₀ hgap).mp hc
  have hz' := Real.log_le_log (lt_of_lt_of_le zero_lt_one (hz x).1) (hz x).2
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hz'
  have hsq := square_loss x (D+2*e) t ht
  have hn : 0 ≤ (|x|-(D+2*e)*t/2)^2/t := by positivity
  dsimp [a] at hc'
  linarith only [hz', (abs_le.mp (hk x)).2, hsq, hn, hc']

theorem pos_mass (hZ : Envelope Z D) (x : ℝ) : 0 < Z x := by
  obtain ⟨_,_,h⟩ := hZ
  exact zero_lt_one.trans_le (h x).1

theorem airy_upper (hZ : Envelope Z D) (hK : Shape K) {b : ℝ}
    (hb : D ^ 2 / 4 < b) :
    ∀ᶠ t : ℝ in atTop, airy Z K t / t < b := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨e,he,h⟩ := envelope_bound hZ hK ha
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t h ht
  apply (div_lt_iff₀ ht).mpr
  refine lt_of_le_of_lt (ciSup_le fun x => (h x).trans ?_) (mul_lt_mul_of_pos_right hab ht)
  exact add_le_of_nonpos_right (neg_nonpos.mpr (by positivity))

theorem airy_bounded (hZ : Envelope Z D) (hK : Shape K) :
    ∀ᶠ t : ℝ in atTop, BddAbove (range fun x => Real.log (Z x) + K t x) := by
  obtain ⟨e,he,h⟩ := envelope_bound hZ hK (show D ^ 2 / 4 < D ^ 2 / 4+1 by linarith)
  filter_upwards [h] with t h
  refine ⟨(D ^ 2 / 4+1)*t, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact (h x).trans (add_le_of_nonpos_right (neg_nonpos.mpr (by positivity)))

-- The two half-line bounds also appear in RH/NymanReturnKernelMoments.
private theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
  have hp : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [abs_of_pos (show 0 < t from ht)]
  have hn : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic ha 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [abs_of_nonpos (show t ≤ 0 from ht), mul_neg, neg_mul, neg_neg]
  have hu := hn.union hp
  rwa [Iic_union_Ioi, integrableOn_univ] at hu


theorem integral_bound (hZ : Envelope Z D) (hK : Shape K)
    (hm : Measurable Z) (hk : ∀ t, Measurable (K t)) {a : ℝ} (ha : D ^ 2 / 4 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      Integrable (fun x => Z x * Real.exp (K t x)) ∧
      (∫ x, Z x * Real.exp (K t x)) ≤ Real.exp (a*t)*C := by
  obtain ⟨e,he,h⟩ := envelope_bound hZ hK ha
  let g (x : ℝ) := Real.exp (-e * |x|)
  have hi : Integrable g := integrable_exp_neg_mul_abs he
  refine ⟨max 1 (∫ x, g x),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [h] with t h
  have hub (x : ℝ) : Z x * Real.exp (K t x) ≤ Real.exp (a*t)*g x := by
    have hx := Real.exp_le_exp.mpr (h x)
    rw [Real.exp_add, Real.exp_log (pos_mass hZ x), Real.exp_add, ← neg_mul] at hx
    exact hx
  have hi' : Integrable (fun x => Real.exp (a*t) * g x) := hi.const_mul _
  have hz : Integrable (fun x => Z x * Real.exp (K t x)) := by
    apply hi'.mono' (hm.mul (hk t).exp).aestronglyMeasurable
    filter_upwards with x
    change ‖Z x * Real.exp (K t x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pos_mass hZ x) (Real.exp_pos _))]
    exact hub x
  refine ⟨hz,(integral_mono hz hi' hub).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

theorem kpz_upper (hZ : Envelope Z D) (hK : Shape K)
    (hm : Measurable Z) (hk : ∀ t, Measurable (K t)) {b : ℝ} (hb : D ^ 2 / 4 < b) :
    ∀ᶠ t : ℝ in atTop, kpz Z K t / t < b := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨C,hC,h⟩ := integral_bound hZ hK hm hk ha
  have hg := sub_pos.mpr hab
  filter_upwards [h,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (Real.log C/(b-a))]
    with t h ht ht'
  apply (div_lt_iff₀ ht).mpr
  unfold kpz
  have hn : 0 ≤ ∫ x, Z x * Real.exp (K t x) :=
    integral_nonneg fun x => (mul_pos (pos_mass hZ x) (Real.exp_pos _)).le
  rcases hn.eq_or_lt with hz|hz
  · rw [← hz, Real.log_zero]
    exact mul_pos (lt_of_le_of_lt (by positivity) hb) ht
  have hu := Real.log_le_log hz h.2
  rw [Real.log_mul (Real.exp_pos _).ne' hC.ne', Real.log_exp] at hu
  linarith only [hu,(div_lt_iff₀ hg).mp ht']

/-- A shared witness for the maximum and the integral: pay the logarithm
of the interval length in full before comparing to the target slope. -/
theorem witness {R : ℝ} (hD : 0 ≤ D) (hZ : Envelope Z R) (hP : Peaks Z D)
    (hK : Shape K) {b : ℝ} (hb : b < D ^ 2 / 4) :
    ∀ᶠ t : ℝ in atTop, ∃ u w L : ℝ, 0 < w ∧ w ≤ 1 ∧ b*t < L + Real.log w ∧
      ∀ x ∈ Icc (u-w) u, L ≤ Real.log (Z x) + K t x := by
  rcases hD.eq_or_lt with hd|hd
  · have hb0 : b < 0 := by rw [← hd] at hb; norm_num at hb; exact hb
    have he : 0 < -b/4 := by linarith
    filter_upwards [hK _ he, eventually_gt_atTop (1:ℝ),
       eventually_gt_atTop (1/(-b/2))] with t h ht ht'
    have ht0 : 0 < t := by linarith
    have hl := (div_lt_iff₀ (by linarith : 0 < -b/2)).mp ht'
    refine ⟨0,1,b/2*t-1,by norm_num,le_rfl,by rw [Real.log_one]; linarith,?_⟩
    intro x hx
    have ha : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hs : x^2/t ≤ 1 := (div_le_iff₀ ht0).mpr (by
      nlinarith [sq_abs x,abs_nonneg x])
    have hc := (abs_le.mp (h x)).1
    have hu := mul_le_mul_of_nonneg_left (ha.trans ht.le) he.le
    obtain ⟨_,_,h⟩ := hZ
    linarith only [hs,hc,hu, Real.log_nonneg (h x).1]
  let rate (e : ℝ) := (D-e)*(D/2) - (D/2)^2 - e*(1+D/2) - 4*e*(D/2)
  have hr : b < rate 0 := by dsimp [rate]; linarith
  have hc : Continuous rate := by unfold rate; fun_prop
  have hs : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), b < rate e :=
    (hc.continuousWithinAt : ContinuousWithinAt rate (Ioi 0) 0).eventually
      (lt_mem_nhds hr)
  have hs' : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < D :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨e,he,hr',hed⟩ := (hpos.and (hs.and hs')).exists
  change 0 < e at he
  have hp := hP (D-e) (sub_pos.mpr hed) (by linarith)
  have hu : Tendsto (fun t : ℝ => D/2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (half_pos hd)
  filter_upwards [hK _ he,hu.eventually hp,eventually_gt_atTop (0:ℝ)] with t h hp ht
  let U := D/2*t
  obtain ⟨u,hu0,huU,hpeak⟩ := hp
  change u ≤ U at huU
  let w := Real.exp (-(4*(D-(D-e)))*U)
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hu0.trans huU))
  refine ⟨u,w,(D-e)*U - U^2/t - e*(t+U),Real.exp_pos _,hw,?_,?_⟩
  · have heq : U^2/t = (D/2)^2*t := by dsimp [U]; field_simp
    rw [heq]
    unfold w
    rw [Real.log_exp]
    have hl := mul_lt_mul_of_pos_right hr' ht
    dsimp [rate,U] at hl ⊢
    linarith only [hl]
  intro x hx
  obtain ⟨hx0,hx1⟩ := hpeak x hx
  have hxU := hx.2.trans huU
  have ha := (abs_le.mp (h x)).1
  rw [abs_of_nonneg hx0] at ha
  have hb' := Real.log_le_log (Real.exp_pos _) hx1
  rw [Real.log_exp] at hb'
  have hsq := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hxU 2) ht.le
  have hel := mul_le_mul_of_nonneg_left hxU he.le
  change (D-e)*U ≤ Real.log (Z x) at hb'
  linarith only [ha,hb',hsq,hel]

theorem airy_lower {R : ℝ} (hD : 0 ≤ D) (hZ : Envelope Z R) (hP : Peaks Z D)
    (hK : Shape K) {b : ℝ} (hb : b < D ^ 2 / 4) :
    ∀ᶠ t : ℝ in atTop, b < airy Z K t / t := by
  filter_upwards [witness hD hZ hP hK hb,airy_bounded hZ hK,
    eventually_gt_atTop (0:ℝ)] with t hw hbdd ht
  obtain ⟨u,w,L,hw0,hw1,hlt,h⟩ := hw
  apply (lt_div_iff₀ ht).mpr
  have hl : L ≤ airy Z K t :=
    (h u ⟨by linarith,le_rfl⟩).trans (le_ciSup hbdd u)
  linarith only [hl,hlt,Real.log_nonpos hw0.le hw1]

theorem kpz_lower {R : ℝ} (hD : 0 ≤ D) (hZ : Envelope Z R) (hP : Peaks Z D)
    (hK : Shape K) (hm : Measurable Z) (hk : ∀ t, Measurable (K t))
    {b : ℝ} (hb : b < D ^ 2 / 4) : ∀ᶠ t : ℝ in atTop, b < kpz Z K t / t := by
  obtain ⟨_,_,hh⟩ := integral_bound hZ hK hm hk (show R ^ 2 / 4 < R ^ 2 / 4+1 by linarith)
  filter_upwards [witness hD hZ hP hK hb,hh,eventually_gt_atTop (0:ℝ)]
    with t hw hi ht
  obtain ⟨u,w,L,hw0,_,hlt,h⟩ := hw
  apply (lt_div_iff₀ ht).mpr
  let f (x : ℝ) := Z x * Real.exp (K t x)
  have hfi : Integrable f := hi.1
  have lower : w * Real.exp L ≤ ∫ x, f x := by
    calc
      _ = ∫ _x in Icc (u-w) u, Real.exp L := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : u-w ≤ u),
          smul_eq_mul, show u-(u-w) = w by ring]
      _ ≤ ∫ x in Icc (u-w) u, f x := by
        apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
          hfi.integrableOn measurableSet_Icc
        intro x hx
        have h1 := Real.exp_le_exp.mpr (h x hx)
        rw [Real.exp_add, Real.exp_log (pos_mass hZ x)] at h1
        exact h1
      _ ≤ _ := setIntegral_le_integral hfi
        (Eventually.of_forall fun x => (mul_pos (pos_mass hZ x) (Real.exp_pos _)).le)
  have hlog := Real.log_le_log (mul_pos hw0 (Real.exp_pos _)) lower
  rw [Real.log_mul hw0.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  change b*t < Real.log (∫ x, f x)
  linarith only [hlt,hlog]

theorem airy_speed (hD : 0 ≤ D) (hZ : Envelope Z D) (hP : Peaks Z D)
    (hK : Shape K) : Speed (airy Z K) (D ^ 2 / 4) :=
  tendsto_order.2 ⟨fun _ hb => airy_lower hD hZ hP hK hb, fun _ hb => airy_upper hZ hK hb⟩

theorem kpz_speed (hD : 0 ≤ D) (hZ : Envelope Z D) (hP : Peaks Z D)
    (hK : Shape K) (hm : Measurable Z) (hk : ∀ t, Measurable (K t)) :
    Speed (kpz Z K) (D ^ 2 / 4) :=
  tendsto_order.2 ⟨fun _ hb => kpz_lower hD hZ hP hK hm hk hb,
    fun _ hb => kpz_upper hZ hK hm hk hb⟩

/-- The origin slice of one parabolic Airy sheet, reused at every time.
The cube root is written as exp(log t / 3) for positive t. -/
def sheetKernel (S : ℝ → ℝ → ℝ) (t x : ℝ) :=
  let r := Real.exp (Real.log t / 3)
  r * S (x / r^2) 0

/-- Even a linear bound for the residual of a single unit sheet suffices. -/
theorem sheet_shape {S : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v, |S v 0 + v^2| ≤ C * (1 + |v|)) :
    Shape (sheetKernel S) := by
  intro e he
  have htend : Tendsto (fun t : ℝ => Real.exp (Real.log t / 3)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<3))
  filter_upwards [eventually_gt_atTop (0:ℝ),htend.eventually (eventually_ge_atTop (1:ℝ)),
    htend.eventually (eventually_ge_atTop (C/e))] with t ht h1 h2 x
  let r := Real.exp (Real.log t / 3)
  have hr : 0 < r := Real.exp_pos _
  change 1 ≤ r at h1
  have hc : C ≤ r * e := (div_le_iff₀ he).mp h2
  have h3 : r^3 = t := by
    unfold r
    rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add,
      show Real.log t/3 + Real.log t/3 + Real.log t/3 = Real.log t by ring,Real.exp_log ht]
  change |r * S (x / r^2) 0 + x^2/t| ≤ _
  rw [← h3, show r * S (x / r^2) 0 + x^2/r^3 = r * (S (x/r^2) 0 + (x/r^2)^2) by
        field_simp, abs_mul, abs_of_pos hr]
  calc
    _ ≤ r * (r * e * (1 + |x/r^2|)) :=
      mul_le_mul_of_nonneg_left ((h _).trans (mul_le_mul_of_nonneg_right hc (by positivity))) hr.le
    _ = e * (r^2 + |x|) := by
      rw [abs_div,abs_of_pos (sq_pos_of_pos hr)]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h1)] : r^2 ≤ r^3)
        (le_refl |x|)) he.le

theorem parabola_shape : Shape (fun t x => -(x^2/t)) := by
  intro e he
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht x
  rw [neg_add_cancel,abs_zero]
  positivity

#print axioms airy_speed
#print axioms kpz_speed
end RiemannResearch.Analysis.ArithmeticKPZ
