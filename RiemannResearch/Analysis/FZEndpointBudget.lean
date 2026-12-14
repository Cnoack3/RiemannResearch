import RiemannResearch.Analysis.FZPrimeScale
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# A one-sided test for Ford–Zaharescu interval discrepancy

Ford–Zaharescu, https://arxiv.org/abs/math/0405459, Theorem 4 and
Conjecture A. Ford–Soundararajan–Zaharescu, https://arxiv.org/abs/0805.2745,
Theorem 1(ii) and Conjecture 1. We use only order on the sample CDF.
The hypotheses below compare *integrated* errors, not sharp counts.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators NNReal
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩


def residual (α : ℝ) (G : ℝ → ℝ) (T y : ℝ) := M α T y - G y

def slide (F : ℝ → ℝ) (d x : ℝ) := (∫ t in x..x + d, F t) / d

def Slope (F : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → F x - F y ≤ B * (y-x)

theorem M_slope {T : ℝ} (hT : 0 < T) (α : ℝ) :
    Slope (M α T) ((Ncount 0 T : ℝ) / T) := by
  intro x y _ hxy _
  have h : starCount α T x ≤ starCount α T y := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hx : point α T i < x
    · simp [hx,hx.trans_le hxy]
    · simp only [if_neg hx]
      split <;> norm_num
  unfold M
  rw [← sub_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hT.le

theorem M_ends (α T : ℝ) : M α T 0 = 0 ∧ M α T 1 = 0 := by
  constructor
  · have hh (i : Copies T) := not_lt.mpr (point_mem α T i).1
    simp [M,starCount,hh]
  · have hh (i : Copies T) : point α T i < 1 := Int.fract_lt_one _
    simp only [M,starCount,hh,if_true,Finset.sum_const,Finset.card_univ,card_copies]
    simp

/-- Compare all windows to the right endpoint from above and the left from below. -/
def Anchored (F : ℝ → ℝ) (d A : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x + d ≤ 1 →
    slide F d x - slide F d (1-d) ≤ A ∧ slide F d 0 - slide F d x ≤ A

theorem slide_bounds {F : ℝ → ℝ} {x d B : ℝ}
    (hi : Integrable F unitMeasure) (hb : Slope F B) (hd : 0 < d)
    (h0 : 0 ≤ x) (h1 : x + d ≤ 1) :
    F x - B*d/2 ≤ slide F d x ∧ slide F d x ≤ F (x + d) + B*d/2 := by
  have h : x ≤ x + d := by linarith
  have hF : IntervalIntegrable F volume x (x + d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
    exact (show IntegrableOn F (Ioc 0 1) volume from hi).mono_set (Ioc_subset_Ioc h0 h1)
  have ha (C : ℝ) : IntervalIntegrable (fun t => C - B*t) volume x (x + d) :=
    (by fun_prop : Continuous (fun t : ℝ => C - B*t)).intervalIntegrable _ _
  have hn (C : ℝ) : (∫ t in x..x + d, C - B*t) = C*d - B*(x*d+d^2/2) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun t : ℝ => B*t)).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      integral_id,smul_eq_mul]
    ring
  unfold slide
  constructor
  · rw [le_div_iff₀ hd]
    have hl := intervalIntegral.integral_mono_on h (ha (F x+B*x)) hF
      (fun t ht => by linarith [hb x t h0 ht.1 (ht.2.trans h1)])
    rw [hn] at hl
    linarith
  · rw [div_le_iff₀ hd]
    have hu := intervalIntegral.integral_mono_on h hF (ha (F (x + d)+B*(x + d)))
      (fun t ht => by linarith [hb t (x + d) (h0.trans ht.1) ht.2 h1])
    rw [hn] at hu
    linarith

theorem anchored_bound {F : ℝ → ℝ} {d B A : ℝ}
    (hi : Integrable F unitMeasure) (hb : Slope F B)
    (hB : 0 ≤ B) (hd : 0 < d) (hd' : d ≤ 1) (ha : 0 ≤ A)
    (h0 : F 0 = 0) (h1 : F 1 = 0) (hw : Anchored F d A)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : |F y| ≤ A + B*d := by
  have h {x : ℝ} := slide_bounds (x:=x) hi hb hd
  obtain ⟨hl,hu⟩ := hy
  rw [abs_le]
  constructor
  · by_cases hc : d ≤ y
    · have ht := (h (x:=y-d) (by linarith) (by linarith)).2
      rw [sub_add_cancel] at ht
      linarith [(hw (y-d) (by linarith) (by linarith)).2,
        (h (x:=0) le_rfl (by linarith)).1]
    · nlinarith [hb 0 y le_rfl hl hu]
  · by_cases hc : y+d ≤ 1
    · have ht := (h (x:=1-d) (by linarith) (by linarith)).2
      rw [sub_add_cancel] at ht
      linarith [(hw y hl hc).1,(h hl hc).1]
    · nlinarith [hb y 1 hl hu le_rfl]


theorem slope_residual {G : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzOnWith K G (Icc 0 1)) {T : ℝ} (hT : 0 < T) (α : ℝ) :
    Slope (residual α G T) ((Ncount 0 T : ℝ) / T + K) := by
  intro x y hx hxy hy
  have h := hg.dist_le_mul y ⟨hx.trans hxy,hy⟩ x ⟨hx,hxy.trans hy⟩
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  unfold residual
  linarith [M_slope hT α x y hx hxy hy,le_abs_self (G y - G x)]

theorem width_cost (K c : ℝ) :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℝ) / T + K) * (c / Real.log T))
      atTop (𝓝 (c / (2 * Real.pi))) := by
  have h := (tendsto_count_div_mainTerm.mul_const (c / (2 * Real.pi))).add
    (Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (K*c))
  convert h using 1
  · ext T
    simp only [Pi.inv_apply,div_eq_mul_inv,mul_inv_rev,inv_inv]
    field_simp
    <;> ring
  · simp

/-- The allowed error is a limsup. Width is fixed in units of 1/log T. -/
def RampUpper (α : ℝ) (G : ℝ → ℝ) (c A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    Anchored (residual α G T) (c / Real.log T) (A + ε)

theorem ramp_upper {α c A : ℝ} (hc : 0 < c) (ha : 0 ≤ A)
    {G : ℝ → ℝ} (hg : ContDiff ℝ 1 G) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hw : RampUpper α G c A) {b : ℝ} (hb : A + c / (2 * Real.pi) < b) :
    ∀ᶠ T : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) 1, |residual α G T y| < b := by
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  let ε := (b - (A + c / (2 * Real.pi)))/2
  have he : 0 < ε := by unfold ε; linarith
  filter_upwards [hw ε he, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop c),
      (width_cost K c).eventually_lt_const
        (show c / (2 * Real.pi) < b - (A + ε) by unfold ε; linarith)]
    with T ht hT hcT hbT
  have ht0 : 0 < T := lt_trans zero_lt_one hT
  have hl := Real.log_pos hT
  have hi : Integrable (residual α G T) unitMeasure :=
    (int_M α T).sub' (on_unit hg.continuous)
  intro y hy
  refine (anchored_bound hi (slope_residual hK ht0 α) (by positivity)
    (div_pos hc hl) ((div_le_one hl).mpr hcT) (by positivity)
    (by simp [residual,(M_ends α T).1,h0])
    (by simp [residual,(M_ends α T).2,h1]) ht y hy).trans_lt ?_
  linarith

/-- One bounded width suffices for all periodic AC tests. -/
theorem ac_of_ramps {α c A : ℝ} (hα : 0 < α) (hc : 0 < c) (ha : 0 ≤ A)
    {G : ℝ → ℝ} (h : Profile α G)
    (hG : AbsolutelyContinuousOnInterval G 0 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hw : RampUpper α (fun _ => 0) c A)
    {f : ℝ → ℂ} (hf : AbsolutelyContinuousOnInterval f 0 1) (he : f 1 = f 0) :
    Tendsto (fun T => reading α T f) atTop
      (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) := by
  apply ac_complex hα h _ hG h0 h1 hf he
  let B := A + c / (2 * Real.pi) + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,?_⟩
  filter_upwards [ramp_upper hc ha contDiff_const rfl rfl hw
    (show A + c / (2 * Real.pi) < B by unfold B; linarith)] with T ht
  apply star_le hb.le
  exact fun y hy => by simpa [residual] using (ht y hy).le

def UniformLimit (α : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∀ y ∈ Icc (0 : ℝ) 1, |residual α G T y| < ε

/-- A sequence of fixed positive widths suffices. The heights may depend on width. -/
theorem uniform_of_ramps {α : ℝ} {G : ℝ → ℝ} (hg : ContDiff ℝ 1 G)
    (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hw : ∀ η : ℝ, 0 < η → ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧
      A + c / (2 * Real.pi) < η ∧ RampUpper α G c A) : UniformLimit α G := by
  intro ε he
  obtain ⟨c,A,hc,ha,hb,hr⟩ := hw ε he
  exact ramp_upper hc ha hg h0 h1 hr hb


/-- Ford–Soundararajan–Zaharescu Theorem 1(ii), with a signed ramp premise.
The interval error here uses the half-open arc from x to y, modulo 1. -/
theorem fsz_of_ramps {α c A : ℝ} (hc : 0 < c) (ha : 0 ≤ A)
    {G : ℝ → ℝ} (hg : ContDiff ℝ 1 G) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hw : RampUpper α G c A) (hcost : 2*(A + c / (2 * Real.pi)) ≤ α/2)
    {b : ℝ} (hb : α/2 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(M α T y - M α T x) - (G y - G x)| < b := by
  filter_upwards [ramp_upper hc ha hg h0 h1 hw
    (show A + c / (2 * Real.pi) < b/2 by linarith)] with T ht
  intro x hx y hy
  rw [show M α T y - M α T x - (G y - G x) =
    residual α G T y - residual α G T x by unfold residual; ring]
  exact (abs_sub _ _).trans_lt (by linarith [ht x hx,ht y hy])

theorem star_of_uniform {α : ℝ} {G : ℝ → ℝ} (hu : UniformLimit α G)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hm : ∀ x ∈ Icc (0 : ℝ) 1, |G x| ≤ |G y|) :
    Tendsto (fun T => Real.log T * starD α T) atTop (𝓝 (2 * Real.pi * |G y|)) := by
  have hs : Tendsto (starSize α) atTop (𝓝 |G y|) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hu (ε/2) (by positivity)] with T ht
    have hb := star_le (α:=α) (T:=T) (B:=|G y|+ε/2) (by positivity)
      (fun x hx => by
        have h := abs_sub_abs_le_abs_sub (M α T x) (G x)
        have hx' := ht x hx
        unfold residual at hx'
        linarith [hm x hx])
    have hl := ht y hy
    unfold residual at hl
    rw [Real.dist_eq,abs_lt]
    have hl' := abs_sub_abs_le_abs_sub (G y) (M α T y)
    rw [abs_sub_comm (G y) (M α T y)] at hl'
    constructor <;> linarith [le_star α T hy]
  simpa only [starD,mul_assoc] using star_factor.mul hs

/-- Ford–Zaharescu Corollary 6, resonant branch. -/
theorem prime_star_limit {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hq : 0 < q) (hu : UniformLimit (scale p a q) (resonant p a q)) :
    Tendsto (fun T => Real.log T * starD (scale p a q) T) atTop
      (𝓝 (sharpConstant p a q)) := by
  obtain ⟨hr,hl⟩ := radius_mem hp ha
  have hK := (amp_pos hp hq).le
  obtain ⟨y,hy,he⟩ := bias_attained hr hl hK hq
  rw [sharp_identity hq,← he]
  apply star_of_uniform hu hy
  intro x _
  rw [resonant,he]
  exact bias_bound hr hl hK q x

/-- Ford–Zaharescu Corollary 6, flat branch. -/
theorem flat_star_limit {α : ℝ} (hu : UniformLimit α (fun _ => 0)) :
    Tendsto (fun T => Real.log T * starD α T) atTop (𝓝 0) := by
  simpa using star_of_uniform hu (left_mem_Icc.mpr zero_le_one) (fun _ _ => le_rfl)

#print axioms ac_of_ramps
#print axioms fsz_of_ramps
#print axioms uniform_of_ramps
#print axioms prime_star_limit
#print axioms flat_star_limit

end RiemannResearch.Analysis.FZInterval
