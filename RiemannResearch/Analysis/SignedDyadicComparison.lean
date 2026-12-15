import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# One-sided dyadic tests for a signed discrepancy

An upper bound of linear growth and a cubic lower error contract in
opposite directions under the comparison 4 F(r) ≤ F(2r). A comparison
between successive errors also works, even when only its positive
part propagates. The factor 8 in this second comparison kills a cubic
term without leaving it in the null space of the bounded problem.

The two endpoint argument is adapted from the project's
`ReverseTriangleDilation`. Here the discrepancy need not include
the atom at zero, and all comparisons concern the same height.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.SignedDyadicComparison

def ScaleBounds (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, -D*r^3 - ε ≤ F T r ∧ F T r ≤ C*(1+r) + ε ∧ -C*(1+r) - ε ≤ F T r

def Vanishes (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → Tendsto (fun T => F T r) atTop (𝓝 0)

def Upper (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, F T r ≤ ε

def step (F : ℝ → ℝ → ℝ) (T r : ℝ) := 4 * F T r - F T (2*r)

def third (F : ℝ → ℝ → ℝ) (T r : ℝ) :=
  32 * F T r - 12 * F T (2*r) + F T (4*r)

theorem third_eq (F : ℝ → ℝ → ℝ) (T r : ℝ) :
    third F T r = 8 * step F T r - step F T (2*r) := by
  unfold third step
  rw [show 2*(2*r) = 4*r by ring]
  ring

/-- A vanishing perturbation is harmless on either side of the upper test. -/
theorem upper_congr {F G : ℝ → ℝ → ℝ}
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun T => F T r - G T r) atTop (𝓝 0)) :
    Upper F ↔ Upper G := by
  constructor
  · intro hu r hr ε he
    filter_upwards [hu r hr _ (half_pos he), (h r (by exact_mod_cast hr)).eventually_const_lt
      (neg_neg_of_pos (half_pos he))] with T ha hb
    linarith
  intro hu r hr ε he
  filter_upwards [hu r hr _ (half_pos he), (h r (by exact_mod_cast hr)).eventually_lt_const
    (half_pos he)] with T ha hb
  linarith

variable {F : ℝ → ℝ → ℝ}

theorem Vanishes.step_limit (h : Vanishes F) : Vanishes (step F) := by
  intro r hr
  have hb := h (2*r) (by positivity)
  push_cast at hb
  simpa only [step,mul_zero,sub_zero] using ((h r hr).const_mul 4).sub hb

theorem Vanishes.third_limit (h : Vanishes F) : Vanishes (third F) := by
  intro r hr
  have hb := h.step_limit (2*r) (by positivity)
  push_cast at hb
  simpa only [third_eq,mul_zero,sub_zero] using ((h.step_limit r hr).const_mul 8).sub hb

theorem Vanishes.upper (h : Vanishes F) : Upper F :=
  fun r hr _ he => (h r hr).eventually_le_const he

theorem step_iterations (hb : ScaleBounds F) (h : Upper (step F)) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ n : ℕ, ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop,
        -((1/2:ℝ)^n * (D*(q:ℝ)^3)) - ε ≤ F T q ∧
        F T q ≤ (1/2:ℝ)^n * (C*(1+(q:ℝ))) + ε := by
  obtain ⟨C,D,hc,hd,hb⟩ := hb
  refine ⟨C,D,hc,hd,?_⟩
  intro n
  induction n with
  | zero =>
    intro q hq ε he
    filter_upwards [hb q (by exact_mod_cast hq) ε he] with T ht
    simpa only [pow_zero,one_mul,neg_mul] using And.intro ht.1 ht.2.1
  | succ n ih =>
    intro q hq ε he
    filter_upwards [h q hq ε he,h (q/2) (by positivity) _ (half_pos he),
      ih (2*q) (by positivity) ε he,ih (q/2) (by positivity) (ε/8) (by positivity)]
      with T hu hl up lo
    unfold step at hu hl
    push_cast at hl up lo
    rw [show 2*((q:ℝ)/2) = q by ring] at hl
    rw [pow_succ]
    exact ⟨by linarith only [lo.1,hl], by
      linarith only [up.2,hu,he,mul_nonneg (show (0:ℝ) ≤ (1/2:ℝ)^n by positivity) hc]⟩

theorem vanishes_iff_step (hb : ScaleBounds F) : Vanishes F ↔ Upper (step F) := by
  refine ⟨fun h => h.step_limit.upper, fun h q hq => ?_⟩
  obtain ⟨C,D,_,_,hstep⟩ := step_iterations hb h
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hl := hh.mul_const (D*(q:ℝ)^3)
  have hu := hh.mul_const (C*(1+(q:ℝ)))
  rw [zero_mul] at hl hu
  obtain ⟨n,hn,hn'⟩ := ((hl.eventually_lt_const (half_pos he)).and
    (hu.eventually_lt_const (half_pos he))).exists
  filter_upwards [hstep n q hq _ (half_pos he)] with T ht
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [ht.1,ht.2,hn,hn']

/-- At each height either the two-width or the three-width comparison
can supply the upper bound. No common choice is imposed on the widths. -/
def Flexible (F : ℝ → ℝ → ℝ) : Prop :=
  Upper (fun T r => min (8 * step F T r) (third F T r))

theorem flexible_step (hb : ScaleBounds F) (h : Flexible F) : Upper (step F) := by
  obtain ⟨C,D,hc,hd,hb⟩ := hb
  have hiter (n : ℕ) : ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, step F T q ≤
        (1/2:ℝ)^n * (6*C*(1+(q:ℝ))) + ε := by
    induction n with
    | zero =>
      intro q hq ε he
      have hp : 0 < (q:ℝ) := by exact_mod_cast hq
      filter_upwards [hb q hp (ε/8) (by positivity),
        hb (2*q) (by positivity) (ε/2) (by positivity)] with T ha ha'
      rw [pow_zero,one_mul,step]
      linarith only [ha.2.1,ha'.2.2,hc]
    | succ n ih =>
      intro q hq ε he
      have hp : 0 < (q:ℝ) := by exact_mod_cast hq
      filter_upwards [ih (2*q) (by positivity) ε he,h q hq ε he] with T hi hu
      push_cast at hi
      rw [third_eq] at hu
      rw [pow_succ]
      have hn : 0 ≤ (1/2:ℝ)^n * C := by positivity
      have hn' : 0 ≤ (1/2:ℝ)^n * C * (q:ℝ) := by positivity
      rcases min_le_iff.mp hu with h1 | h1
      · linarith only [h1,hn,hn',he]
      · linarith only [h1,hi,hn,hn',he]
  intro q hq ε he
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (6*C*(1+(q:ℝ)))
  rw [zero_mul] at hu
  obtain ⟨n,hn⟩ := (hu.eventually_lt_const (half_pos he)).exists
  filter_upwards [hiter n q hq _ (half_pos he)] with T ht
  linarith only [ht,hn]

theorem vanishes_iff_flexible (hb : ScaleBounds F) : Vanishes F ↔ Flexible F := by
  refine ⟨?_,fun h => (vanishes_iff_step hb).mpr (flexible_step hb h)⟩
  intro h q hq ε he
  filter_upwards [h.third_limit.upper q hq ε he] with T ht
  exact (min_le_right _ _).trans ht

theorem vanishes_iff_third (hb : ScaleBounds F) : Vanishes F ↔ Upper (third F) := by
  refine ⟨fun h => h.third_limit.upper,?_⟩
  intro h
  apply (vanishes_iff_flexible hb).mpr
  intro q hq ε he
  filter_upwards [h q hq ε he] with T ht
  exact (min_le_right _ _).trans ht

end RiemannResearch.Analysis.SignedDyadicComparison
