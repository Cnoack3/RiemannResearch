import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive mark with double zeros on both Landau edges

At frequency `u = log p`, the seven monomials have frequencies `k log p`
for `0 ≤ k ≤ 6`. The double roots at the outer radii give quadratic
suppression of both vertical integrands after centering each height cell.
The interior double root detects horizontal displacement. These identities
are elementary polynomial and phase estimates for the signed Landau contour.
-/

noncomputable section
open scoped BigOperators
open Complex RiemannResearch.Analysis.OrdinateLagPhase

namespace RiemannResearch.Analysis.PrimeBoundaryMask

/-- A square with roots at the two vertical edges and at the critical line. -/
def mask {K : Type*} [CommRing K] (a b x : K) : K :=
  ((x - 1) * (x - a) * (x - b)) ^ 2

/-- Coefficients of the degree-six square, in increasing frequency order. -/
def coefficient {K : Type*} [CommRing K] (a b : K) : ℕ → K
  | 0 => (a * b) ^ 2
  | 1 => -2 * (a * b) * (a + b + a * b)
  | 2 => (a + b + a * b) ^ 2 + 2 * (1 + a + b) * (a * b)
  | 3 => -2 * (a * b + (1 + a + b) * (a + b + a * b))
  | 4 => (1 + a + b) ^ 2 + 2 * (a + b + a * b)
  | 5 => -2 * (1 + a + b)
  | 6 => 1
  | _ => 0

theorem mask_eq_sum {K : Type*} [CommRing K] (a b x : K) :
    mask a b x = ∑ k ∈ Finset.range 7, coefficient a b k * x ^ k := by
  simp [mask, Finset.sum_range_succ, coefficient]
  ring

def leftRadius (u : ℝ) : ℝ := Real.exp (-3 * u / 2)
def rightRadius (u : ℝ) : ℝ := Real.exp (3 * u / 2)

/-- The real charge of a mark at displacement d. -/
def mark (u d : ℝ) : ℝ := mask (leftRadius u) (rightRadius u) (Real.exp (u * d))

theorem mark_nonneg (u d : ℝ) : 0 ≤ mark u d := sq_nonneg _

theorem mark_zero (u : ℝ) : mark u 0 = 0 := by simp [mark, mask]

theorem mark_pos {u d : ℝ} (hu : 0 < u) (hlo : -(1 / 2 : ℝ) ≤ d)
    (hhi : d ≤ 1 / 2) (hd : d ≠ 0) : 0 < mark u d := by
  have h₁ : Real.exp (u * d) ≠ 1 := by
    intro he
    apply mul_ne_zero hu.ne' hd
    apply Real.exp_strictMono.injective
    simpa using he
  have h₂ : leftRadius u < Real.exp (u * d) := by
    rw [leftRadius, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_left hlo hu.le]
  have h₃ : Real.exp (u * d) < rightRadius u := by
    rw [rightRadius, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_left hhi hu.le]
  exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁)
    (sub_ne_zero.mpr h₂.ne')) (sub_ne_zero.mpr h₃.ne))

theorem mark_eq_zero_iff {u d : ℝ} (hu : 0 < u) (hlo : -(1 / 2 : ℝ) ≤ d)
    (hhi : d ≤ 1 / 2) : mark u d = 0 ↔ d = 0 := by
  constructor
  · exact fun h => by_contra fun hd => (mark_pos hu hlo hhi hd).ne' h
  · rintro rfl
    exact mark_zero _

/-- Either vertical edge has quadratic suppression in the chord distance.
All radii and the full polynomial are retained. -/
theorem norm_mask_edge_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : r = a ∨ r = b) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖mask (a : ℂ) (b : ℂ) (r * z)‖ ≤
      (r * (r + 1) * (a + b)) ^ 2 * ‖z - 1‖ ^ 2 := by
  have hr₀ : 0 ≤ r := hr.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  have hnorm : ‖(r : ℂ) * z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀, hz, mul_one]
  have h₁ : ‖(r : ℂ) * z - 1‖ ≤ r + 1 := by
    simpa only [hnorm, norm_one] using norm_sub_le ((r : ℂ) * z) 1
  have hs : ‖(r : ℂ) * z - r‖ = r * ‖z - 1‖ := by
    rw [show (r : ℂ) * z - r = (r : ℂ) * (z - 1) by ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀]
  have hmul : ‖((r : ℂ) * z - 1) * (r * z - a) * (r * z - b)‖ ≤
      (r * (r + 1) * (a + b)) * ‖z - 1‖ := by
    simp only [norm_mul]
    rcases hr with he | he
    · subst r
      have hother : ‖(a : ℂ) * z - b‖ ≤ a + b := by
        simpa only [hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb] using
          norm_sub_le ((a : ℂ) * z) (b : ℂ)
      rw [hs]
      calc
        _ ≤ (a + 1) * (a * ‖z - 1‖) * (a + b) := by gcongr
        _ = _ := by ring
    · subst r
      have hother : ‖(b : ℂ) * z - a‖ ≤ a + b := by
        simpa only [hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
          add_comm b a] using norm_sub_le ((b : ℂ) * z) (a : ℂ)
      rw [hs]
      calc
        _ ≤ (b + 1) * (a + b) * (b * ‖z - 1‖) := by gcongr
        _ = _ := by ring
  rw [mask, norm_pow]
  calc
    _ ≤ ((r * (r + 1) * (a + b)) * ‖z - 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmul 2
    _ = _ := mul_pow _ _ 2

theorem norm_mask_edge_phase_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : r = a ∨ r = b) (u h : ℝ) :
    ‖mask (a : ℂ) (b : ℂ) (r * phase u h)‖ ≤
      (r * (r + 1) * (a + b)) ^ 2 * (u * h) ^ 2 := by
  have hh : ‖phase u h - 1‖ ≤ |u * h| := by
    simpa [phase, abs_mul] using phase_norm_sub_le u h 0
  refine (norm_mask_edge_le ha hb hr (norm_phase u h)).trans ?_
  have hsq : ‖phase u h - 1‖ ^ 2 ≤ (u * h) ^ 2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

end RiemannResearch.Analysis.PrimeBoundaryMask
