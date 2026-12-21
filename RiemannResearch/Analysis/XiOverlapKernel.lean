import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A half-scale bound for moving Cauchy averages

The product of two translated kernels is bounded by a sum of two integrable
kernels. The resulting bound is summable in the zero ordinate. No spacing
hypothesis and no exact convolution formula are needed.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.XiOverlap

def K (a t : ℝ) := a / (a^2+t^2)
def W (y : ℝ) := (1 / 2:ℝ)^2 / ((1 / 2:ℝ)^2+y^2)

theorem K_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < K a t := by unfold K; positivity

theorem K_cont {a : ℝ} (ha : 0 < a) : Continuous (K a) := by
  unfold K
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

private theorem K_eq {a : ℝ} (ha : 0 < a) :
    K a = fun t => a⁻¹ * (1 + (a⁻¹ * t)^2)⁻¹ := by
  funext t
  unfold K
  field_simp

private theorem K_int {a : ℝ} (ha : 0 < a) : Integrable (K a) := by
  rw [K_eq ha]
  exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul _

private theorem K_mass {a : ℝ} (ha : 0 < a) : ∫ t, K a t = Real.pi := by
  rw [K_eq ha, integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ => (1+x^2)⁻¹) a⁻¹,
    integral_univ_inv_one_add_sq]
  simp [abs_of_pos ha,ha.ne']

private theorem product_bound {h : ℝ} (hh : 0 < h) (ha : h < 1 / 2) (y t : ℝ) :
    K (1 / 2-h) t * K h (t-y) ≤
      8 * W y * (h * K (1 / 2-h) t + (1 / 2-h) * K h (t-y)) := by
  have hp := sub_pos.mpr ha
  have ht : (1 / 2:ℝ)^2 + y^2 ≤
      2 * (((1 / 2:ℝ)-h)^2 + t^2 + (h^2+(t-y)^2)) := by
    nlinarith [sq_nonneg (2*t-y), sq_nonneg (2*h-1 / 2)]
  let a : ℝ := 1 / 2-h
  let D := (1 / 2:ℝ)^2 + y^2
  have hd : 0 < D := by unfold D; positivity
  have hw : 8 * W y = 2 / D := by unfold W D; ring
  rw [hw,div_mul_eq_mul_div,le_div_iff₀ hd]
  have he (b x : ℝ) (hb : 0 < b) : K b x * (b^2+x^2) = b :=
    div_mul_cancel₀ _ (by positivity)
  change K a t * K h (t-y) * D ≤ 2 * (h * K a t + a * K h (t-y))
  refine (mul_le_mul_of_nonneg_left ht
    (mul_pos (K_pos hp t) (K_pos hh (t-y))).le).trans ?_
  apply le_of_eq
  calc
    _ = 2 * ((K h (t-y) * (h^2+(t-y)^2)) * K a t +
        (K a t * (a^2+t^2)) * K h (t-y)) := by dsimp only [a]; ring
    _ = _ := by rw [he h _ hh,he a _ hp]

def row (f : ℝ → ℝ → ℝ) (h y t : ℝ) :=
  K (1 / 2-h) t * K h (t-y) * f h t

theorem row_bound {f : ℝ → ℝ → ℝ} {h : ℝ} (hh : 0 < h) (ha : h < 1 / 2)
    (hc : Continuous (f h)) (hb : ∀ t, 0 ≤ f h t ∧ f h t ≤ 1) (y : ℝ) :
    Integrable (row f h y) ∧ (∫ t, ‖row f h y t‖) ≤ 4 * Real.pi * W y := by
  let g : ℝ → ℝ := fun t => 8 * W y * (h * K (1 / 2-h) t + (1 / 2-h) * K h (t-y))
  have hi := (K_int (sub_pos.mpr ha)).const_mul h
  have hj := ((K_int hh).comp_sub_right y).const_mul (1 / 2-h)
  have hg : Integrable g := (hi.add hj).const_mul _
  have hle (t : ℝ) : ‖row f h y t‖ ≤ g t := by
    have hp := mul_pos (K_pos (sub_pos.mpr ha) t) (K_pos hh (t-y))
    unfold row
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le (hb t).1)]
    exact (mul_le_of_le_one_right hp.le (hb t).2).trans (product_bound hh ha y t)
  have hr : Continuous (row f h y) :=
    ((K_cont (sub_pos.mpr ha)).mul ((K_cont hh).comp (continuous_id.sub continuous_const))).mul hc
  have hr' := hg.mono' hr.aestronglyMeasurable (Filter.Eventually.of_forall hle)
  refine ⟨hr',(integral_mono hr'.norm hg hle).trans ?_⟩
  dsimp only [g]
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul,
    integral_sub_right_eq_self (K h) y, K_mass hh, K_mass (sub_pos.mpr ha)]
  exact le_of_eq (by ring)

private theorem substitution (f : ℝ → ℝ → ℝ) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    (∫ t, row f h y t) =
      ∫ u : ℝ, K (1 / 2-h) (y+h*u) * (1+u^2)⁻¹ * f h (y+h*u) := by
  have ht : (∫ u : ℝ, row f h y (y+h*u)) = h⁻¹ * ∫ t, row f h y t := by
    rw [Measure.integral_comp_mul_left (fun t => row f h y (y+t)) h,
      integral_add_left_eq_self (row f h y) y]
    simp [abs_of_pos hh]
  calc
    _ = h * ∫ u : ℝ, row f h y (y+h*u) := by rw [ht]; field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      have hk : h * K h (y+h*u-y) = (1+u^2)⁻¹ := by
        rw [add_sub_cancel_left]
        unfold K
        field_simp
      unfold row
      rw [← hk]
      ring

theorem row_limit {f : ℝ → ℝ → ℝ} (hc : ∀ h, 0 < h → Continuous (f h))
    (hb : ∀ h, 0 < h → ∀ t, 0 ≤ f h t ∧ f h t ≤ 1) (y l : ℝ)
    (hf : ∀ u : ℝ, Tendsto (fun h : ℝ => f h (y+h*u)) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun h => ∫ t, row f h y t) (𝓝[>] 0) (𝓝 (2 * Real.pi * W y * l)) := by
  let G := fun h u : ℝ => K (1 / 2-h) (y+h*u) * (1+u^2)⁻¹ * f h (y+h*u)
  let g := fun u : ℝ => K (1 / 2) y * (1+u^2)⁻¹ * l
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 / 4 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 4)
  have hg : Tendsto (fun h => ∫ u, G h u) (𝓝[>] 0) (𝓝 (∫ u, g u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => 4 * (1+u^2)⁻¹)
    · filter_upwards [he] with h hh
      have hp : 0 < 1 / 2-h := by linarith [hh.2]
      have hc' := hc h hh.1
      have hk := K_cont hp
      have hi : Continuous (fun u : ℝ => (1+u^2)⁻¹) :=
        Continuous.inv₀ (by fun_prop) (fun u => by positivity)
      have hm : Continuous (fun u : ℝ => y+h*u) := by fun_prop
      have hv : Continuous (G h) := ((hk.comp hm).mul hi).mul (hc'.comp hm)
      exact hv.aestronglyMeasurable
    · filter_upwards [he] with h hh
      filter_upwards with u
      have hp : 0 < 1 / 2-h := by linarith [hh.2]
      have hk : K (1 / 2-h) (y+h*u) ≤ 4 := by
        unfold K
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (y+h*u), mul_nonneg hp.le (sub_nonneg.mpr hh.2.le)]
      have hv := hb h hh.1 (y+h*u)
      have hv' := K_pos hp (y+h*u)
      simp only [G,Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (by positivity) hv.1)]
      exact (mul_le_of_le_one_right (by positivity) hv.2).trans
        (mul_le_mul_of_nonneg_right hk (by positivity))
    · exact integrable_inv_one_add_sq.const_mul _
    · filter_upwards with u
      have hk : Tendsto (fun h => K (1 / 2-h) (y+h*u)) (𝓝[>] 0) (𝓝 (K (1 / 2) y)) := by
        have hv : ContinuousAt (fun h => K (1 / 2-h) (y+h*u)) 0 := by
          unfold K
          fun_prop (disch := norm_num; positivity)
        simpa using hv.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      exact (hk.mul_const _).mul (hf u)
  have hi : (∫ u, g u) = 2 * Real.pi * W y * l := by
    dsimp only [g]
    rw [integral_mul_const,integral_const_mul,integral_univ_inv_one_add_sq]
    unfold K W
    ring
  rw [hi] at hg
  apply hg.congr'
  filter_upwards [he] with h hh
  exact (substitution f hh.1 y).symm

end RiemannResearch.Analysis.XiOverlap
