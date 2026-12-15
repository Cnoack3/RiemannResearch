import RiemannResearch.Analysis.FZEndpointBudget
import RiemannResearch.Analysis.FZStripTransfer
import RiemannResearch.Analysis.FZSharpInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Two fixed microscopic box averages characterize the sharp interval conjecture

Target from Ford, Soundararajan and Zaharescu, arXiv:0805.2745, Conjecture 1.
Subtract adjacent integrals before taking absolute values. The two widths need
only have the ratio r with 1 - r=r². The proof uses a finite number of differences
for any given tolerance. No rate of convergence uniform in depth is required.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FZInterval

def BoxSmall (α : ℝ) (G : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
    x + c / Real.log T ≤ 1 → |slide (residual α G T) (c / Real.log T) x| ≤ ε

theorem slide_split {F : ℝ → ℝ} (hi : Integrable F unitMeasure)
    {x d e : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (he : 0 < e) (hx' : x + d + e ≤ 1) :
    (d+e)*slide F (d+e) x = d*slide F d x + e*slide F e (x+d) := by
  have ha {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (show IntegrableOn F (Ioc 0 1) volume from hi).mono_set (Ioc_subset_Ioc ha hb)
  unfold slide
  rw [mul_div_cancel₀ _ (by positivity : d+e ≠ 0),mul_div_cancel₀ _ hd.ne',
    mul_div_cancel₀ _ he.ne',← add_assoc]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (ha hx (by linarith) (by linarith)) (ha (by linarith) hx' (by linarith))).symm

theorem smaller_box {F : ℝ → ℝ} (hi : Integrable F unitMeasure)
    {d e ε : ℝ} (hd : 0 < d) (he : 0 < e) (hsmall : d + e ≤ 1 / 2)
    (hu : ∀ x : ℝ, 0 ≤ x → x+(d+e) ≤ 1 → |slide F (d+e) x| ≤ ε)
    (hv : ∀ x : ℝ, 0 ≤ x → x+e ≤ 1 → |slide F e x| ≤ ε)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x+d ≤ 1) :
    d * |slide F d x| ≤ (d+2*e)*ε := by
  have aux (a b : ℝ) (ha : |a| ≤ ε) (hb : |b| ≤ ε)
      (hs : (d+e)*a = d*slide F d x + e*b) : d * |slide F d x| ≤ (d+2*e)*ε := by
    rw [show d * |slide F d x| = |d * slide F d x| by rw [abs_mul,abs_of_pos hd],
      show d*slide F d x = (d+e)*a-e*b by linarith]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < d+e),abs_of_pos he]
    linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ d+e),
      mul_le_mul_of_nonneg_left hb he.le]
  by_cases ht : x ≤ 1/2
  · exact aux _ _ (hu x hx (by linarith)) (hv (x+d) (by linarith) (by linarith))
      (slide_split hi hx hd he (by linarith))
  · apply aux _ _ (hu (x-e) (by linarith) (by linarith)) (hv (x-e) (by linarith) (by linarith))
    have hs := slide_split hi (x:=x-e) (by linarith) he hd (by linarith)
    rw [sub_add_cancel,add_comm e d] at hs
    linarith

theorem boxes_sub {α c a : ℝ} {G : ℝ → ℝ} (hg : Continuous G)
    (ha : 0 < a) (hac : a < c) (h : BoxSmall α G c) (h' : BoxSmall α G a) :
    BoxSmall α G (c-a) := by
  intro ε hε
  have hc := ha.trans hac
  let η := (c-a)*ε/(c+a)
  have hp : 0 < η := div_pos (mul_pos (sub_pos.mpr hac) hε) (by positivity)
  filter_upwards [h η hp,h' η hp,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*c))] with T hu hv hl
  intro x hx hx'
  let L := Real.log T
  have hL : 0 < L := by unfold L; linarith
  have he : (c-a)/L + a/L = c/L := by ring
  have hi : Integrable (residual α G T) unitMeasure :=
    (int_M α T).sub' (on_unit hg)
  have hd := div_pos (sub_pos.mpr hac) hL
  have hs : (c-a)/L + a/L ≤ 1/2 := by
    rw [he,div_le_iff₀ hL]
    change 2*c ≤ L at hl
    linarith
  have hh := smaller_box hi hd (div_pos ha hL) hs (by rw [he]; exact hu) hv hx hx'
  refine (mul_le_mul_iff_right₀ hd).mp (hh.trans_eq ?_)
  unfold η
  field_simp
  ring

theorem ramp_of_box {α c : ℝ} {G : ℝ → ℝ} (h : BoxSmall α G c) :
    RampUpper α G c 0 := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity)] with T ht
  intro x hx hx'
  have hs : c / Real.log T ≤ 1 := by linarith
  have h1 := abs_le.mp (ht x hx hx')
  have h2 := abs_le.mp (ht (1-c/Real.log T) (by linarith) (by linarith))
  have h3 := abs_le.mp (ht 0 le_rfl (by linarith))
  constructor <;> linarith

theorem uniform_of_two_boxes {α c r : ℝ} {G : ℝ → ℝ} (hg : ContDiff ℝ 1 G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (hc : 0 < c) (hr : 0 < r) (hr' : r < 1)
    (he : 1 - r = r ^ 2) (hb : BoxSmall α G c) (hb' : BoxSmall α G (c*r)) :
    UniformLimit α G := by
  have hseq (n : ℕ) : BoxSmall α G (c*r^n) ∧ BoxSmall α G (c*r^(n+1)) := by
    induction n with
    | zero => simpa using And.intro hb hb'
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hx : c*r^(n+1) < c*r^n := by
        rw [pow_succ,← mul_assoc]
        exact mul_lt_of_lt_one_right (by positivity) hr'
      have hnew := boxes_sub hg.continuous (by positivity) hx ih.1 ih.2
      rw [show c*r^n-c*r^(n+1) = c*r^(n+1+1) by
        rw [show n+1+1 = n+2 by omega,pow_add r n 2,pow_succ r n,← he]; ring] at hnew
      exact hnew
  refine uniform_of_ramps hg h0 h1 (fun η hη => ?_)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul c).div_const
    (2*Real.pi)
  rw [mul_zero,zero_div] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hη).exists
  exact ⟨c*r^n,0,by positivity,le_rfl,by simpa using hn,ramp_of_box (hseq n).1⟩

theorem box_of_uniform {α c : ℝ} {G : ℝ → ℝ} (hc : 0 < c) (h : UniformLimit α G) :
    BoxSmall α G c := by
  intro ε hε
  filter_upwards [h ε hε,eventually_gt_atTop (1:ℝ)] with T ht hT
  intro x hx hx'
  have hd := div_pos hc (Real.log_pos hT)
  rw [slide,abs_div,abs_of_pos hd,div_le_iff₀ hd,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε)
    (fun t hmem => ?_)).trans_eq ?_
  · rw [uIoc_of_le (by linarith : x ≤ x+c/Real.log T)] at hmem
    rw [Real.norm_eq_abs]
    exact (ht t ⟨hx.trans hmem.1.le,hmem.2.trans hx'⟩).le
  · rw [add_sub_cancel_left,abs_of_pos hd]

def IntervalLaw (α : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |sharp α T x y - (G y - G x)| < ε

theorem interval_iff_uniform {α : ℝ} {G : ℝ → ℝ} (h0 : G 0 = 0) :
    IntervalLaw α G ↔ UniformLimit α G := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with T ht
    intro y hy
    simpa only [sharp,residual,(M_ends α T).1,h0,sub_zero] using
      ht 0 (left_mem_Icc.mpr zero_le_one) y hy
  · intro h ε hε
    filter_upwards [h (ε/2) (by positivity)] with T ht
    intro x hx y hy
    rw [show sharp α T x y - (G y - G x) =
      residual α G T y - residual α G T x by unfold sharp residual; ring]
    exact (abs_sub _ _).trans_lt (by linarith [ht x hx,ht y hy])

def ratio : ℝ := (Real.sqrt 5 - 1)/2

/-- The same two constants work at every fixed scale, including prime resonance. -/
theorem interval_iff_two_boxes {α c : ℝ} {G : ℝ → ℝ} (hg : ContDiff ℝ 1 G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (hc : 0 < c) :
    IntervalLaw α G ↔ BoxSmall α G c ∧ BoxSmall α G (c * ratio) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hr : 0 < ratio := by unfold ratio; nlinarith [Real.sqrt_nonneg 5]
  have hr' : ratio < 1 := by unfold ratio; nlinarith
  have he : 1 - ratio = ratio ^ 2 := by unfold ratio; nlinarith
  rw [interval_iff_uniform h0]
  exact ⟨fun h => ⟨box_of_uniform hc h,box_of_uniform (mul_pos hc hr) h⟩,
    fun h => uniform_of_two_boxes hg h0 h1 hc hr hr' he h.1 h.2⟩

#print axioms interval_iff_two_boxes

end RiemannResearch.Analysis.FZInterval
