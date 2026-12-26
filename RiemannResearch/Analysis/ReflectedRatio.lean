import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reflected completed-ratio test for a two-scale Laplace comparison

The paper note TwoScaleLaplace.md derives the limiting entries by Mellin
coefficient extraction. Here the entries are explicit inputs. All three
prelimit defects are retained, even away from an orthogonal projection.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.ReflectedRatio

def cross (p : ℝ) := (1 - p^3) / 3
def mass (p : ℝ) := (1 - p^4) / 2
def weight (p : ℝ) := cross p / mass p
def cost (p : ℝ) := (1-p)^4 * (1 + 4*p + p^2) / (36 * (1 - p^4))

theorem mass_pos {p : ℝ} (h : 0 < p) (hp : p < 1) : 0 < mass p := by
  unfold mass
  have h4 := pow_lt_one₀ h.le hp (by decide : (4 : ℕ) ≠ 0)
  linarith

theorem cost_split {p : ℝ} (h : 0 < p) (hp : p < 1) :
    cost p + (cross p)^2 / mass p = (1 - p^2) / 4 := by
  have hd : 0 < 1 - p^4 := sub_pos.mpr (pow_lt_one₀ h.le hp (by decide))
  unfold cost cross mass
  field_simp
  ring

theorem cost_bounds {p : ℝ} (h : 0 < p) (hp : p < 1) :
    0 < cost p ∧ cost p < 1 / 36 := by
  have hd : 0 < 1 - p^4 := sub_pos.mpr (pow_lt_one₀ h.le hp (by decide))
  have ht : 0 < 1 - p := by linarith
  unfold cost
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  have hq : 0 < 9 - 7*p + p^2 + p^3 := by
    linarith [sq_nonneg p, pow_pos h 3]
  nlinarith only [mul_pos (mul_pos (sq_pos_of_pos h) ht) hq]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For lists of shifts the Gram constants can vary. This identity requires
no division by the reflected mass, which could a priori vanish. -/
theorem joint_identity (D U K : H) (b F r d W : ℝ) :
    ‖D + U‖ ^ 2 - W =
      (‖U - b • K‖ ^ 2 - (W - F - 2 * b * r + b ^ 2 * d)) +
      (‖D‖ ^ 2 + 2 * inner ℝ D U - F) +
      2 * b * (inner ℝ U K - r) - b ^ 2 * (‖K‖ ^ 2 - d) := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Conditional reduction for any finite list, using a common bandwidth. -/
theorem joint_match_iff (D U K : ℝ → H) (b F r d W : ℝ)
    (hd : Tendsto (fun t => ‖D t‖ ^ 2 + 2 * inner ℝ (D t) (U t)) atTop (𝓝 F))
    (hr : Tendsto (fun t => inner ℝ (U t) (K t)) atTop (𝓝 r))
    (hk : Tendsto (fun t => ‖K t‖ ^ 2) atTop (𝓝 d)) :
    Tendsto (fun t => ‖D t + U t‖ ^ 2) atTop (𝓝 W) ↔
      Tendsto (fun t => ‖U t - b • K t‖ ^ 2) atTop
        (𝓝 (W - F - 2 * b * r + b ^ 2 * d)) := by
  let M := W - F - 2 * b * r + b ^ 2 * d
  have he : Tendsto (fun t => (‖D t + U t‖ ^ 2 - W) -
      (‖U t - b • K t‖ ^ 2 - M)) atTop (𝓝 0) := by
    have ht := ((hd.sub_const F).add ((hr.sub_const r).const_mul (2 * b))).sub
      ((hk.sub_const d).const_mul (b ^ 2))
    simp only [sub_self, mul_zero, add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun t => ?_)
    dsimp only [M]
    rw [joint_identity (D t) (U t) (K t) b F r d W]
    ring
  constructor
  · intro hm
    have ht := ((hm.sub_const W).sub he).add_const M
    simpa only [sub_self, sub_zero, zero_add, sub_sub_cancel, sub_add_cancel] using ht
  · intro hm
    have ht := (he.add (hm.sub_const M)).add_const W
    simpa only [M, sub_self, zero_add, sub_add_cancel] using ht

/-- D is the Dirichlet head, H is the residual after removing it, and K
is the reflected test residual. No vanishing cross terms are assumed. -/
theorem energy_identity {p : ℝ} (h : 0 < p) (hp : p < 1) (A : ℝ) (D U K : H) :
    ‖D + U‖^2 - (1 + A / 2) =
      (‖U - weight p • K‖^2 - cost p) +
      (‖D‖^2 + 2 * inner ℝ D U - (1 + A / 2 - (1 - p^2) / 4)) +
      2 * weight p * (inner ℝ U K - cross p) -
      (weight p)^2 * (‖K‖^2 - mass p) := by
  have hm := mass_pos h hp
  have hw : weight p * mass p = cross p := div_mul_cancel₀ _ hm.ne'
  have he : cost p + weight p * cross p = (1 - p^2) / 4 := by
    rw [weight, div_mul_eq_mul_div, ← sq]
    exact cost_split h hp
  have hw' : weight p * (weight p * mass p) = weight p * cross p := by rw [hw]
  have hh := joint_identity D U K (weight p) (1 + A / 2 - (1 - p^2) / 4)
    (cross p) (mass p) (1 + A / 2)
  linarith only [he, hw', hh]

theorem defect_tends {p A : ℝ} (h : 0 < p) (hp : p < 1) (D U K : ℝ → H)
    (hd : Tendsto (fun t => ‖D t‖ ^ 2 + 2 * inner ℝ (D t) (U t)) atTop
      (𝓝 (1 + A / 2 - (1 - p ^ 2) / 4)))
    (hr : Tendsto (fun t => inner ℝ (U t) (K t)) atTop (𝓝 (cross p)))
    (hk : Tendsto (fun t => ‖K t‖ ^ 2) atTop (𝓝 (mass p))) :
    Tendsto (fun t => (‖D t + U t‖ ^ 2 - (1 + A / 2)) -
    (‖U t - weight p • K t‖ ^ 2 - cost p)) atTop (𝓝 0) := by
  have ht := ((hd.sub_const (1 + A / 2 - (1 - p ^ 2) / 4)).add
    ((hr.sub_const (cross p)).const_mul (2 * weight p))).sub
    ((hk.sub_const (mass p)).const_mul ((weight p)^2))
  simp only [sub_self, mul_zero, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [energy_identity h hp]
  ring

/-- A one-sided strict comparison on the normalized scale. -/
theorem eventually_lower {p A : ℝ} (h : 0 < p) (hp : p < 1) (D U K : ℝ → H)
    (hd : Tendsto (fun t => ‖D t‖ ^ 2 + 2 * inner ℝ (D t) (U t)) atTop
      (𝓝 (1 + A / 2 - (1 - p ^ 2) / 4)))
    (hr : Tendsto (fun t => inner ℝ (U t) (K t)) atTop (𝓝 (cross p)))
    (hk : Tendsto (fun t => ‖K t‖ ^ 2) atTop (𝓝 (mass p))) :
    ∀ᶠ t in atTop, 1 + A / 2 - 1 / 36 < ‖D t + U t‖ ^ 2 := by
  have he := defect_tends h hp D U K hd hr hk
  filter_upwards [he.eventually_const_lt
    (show cost p - 1 / 36 < 0 from sub_neg.mpr (cost_bounds h hp).2)] with t ht
  linarith only [ht, sq_nonneg ‖U t - weight p • K t‖]

/-- The three limiting Gram entries identify the remaining positive
energy needed for a one-point Laplace match. -/
theorem match_iff {p A : ℝ} (h : 0 < p) (hp : p < 1) (D U K : ℝ → H)
    (hd : Tendsto (fun t => ‖D t‖ ^ 2 + 2 * inner ℝ (D t) (U t)) atTop
      (𝓝 (1 + A / 2 - (1 - p ^ 2) / 4)))
    (hr : Tendsto (fun t => inner ℝ (U t) (K t)) atTop (𝓝 (cross p)))
    (hk : Tendsto (fun t => ‖K t‖ ^ 2) atTop (𝓝 (mass p))) :
    Tendsto (fun t => ‖D t + U t‖ ^ 2) atTop (𝓝 (1 + A / 2)) ↔
      Tendsto (fun t => ‖U t - weight p • K t‖ ^ 2) atTop (𝓝 (cost p)) := by
  have he := defect_tends h hp D U K hd hr hk
  constructor
  · intro hm
    have ht := ((hm.sub_const (1 + A / 2)).sub he).add_const (cost p)
    simpa only [sub_self, sub_zero, zero_add, sub_sub_cancel, sub_add_cancel] using ht
  · intro hm
    have ht := (he.add (hm.sub_const (cost p))).add_const (1 + A / 2)
    simpa only [sub_self, zero_add, sub_add_cancel] using ht

/-- The line mean square F is tilted by a Dirichlet cutoff. If F has a
lower curvature bound -2e then F(u)+e u² is convex. This keeps the exact
chord correction including the far boundary contribution. -/
theorem tilted_chord (F : ℝ → ℝ) (a b e t : ℝ)
    (h : ConvexOn ℝ (Set.Icc a b) (fun u => F u + e * u ^ 2))
    (hab : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    F ((1 - t) * a + t * b) ≤
      (1 - t) * F a + t * F b + e * t * (1 - t) * (b - a) ^ 2 := by
  have hc := h.2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hc
  linarith only [hc]

end RiemannResearch.Analysis.ReflectedRatio
