import RiemannResearch.Analysis.ShiftTwoRigidity
import RiemannResearch.Analysis.ShiftTwoBias
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A two-width sign test for the diagonal-corrected surplus

Source: user-provided two-width argument and *Prime powers, zeta ordinates and
the twin-prime surplus*, pp. 16–18. The Guinand–Weil analysis, weighted prime
estimate and tail bounds are separate paper inputs. The results below prove
finite identities, quantitative stability and implications of those estimates.
-/

noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.ShiftTwoBias

/-- First input is the corrected surplus at A and the second at 2A. -/
def twoWidth (e f : ℝ) : ℝ := (8 * f - e) / 7

/-- Evaluate at the center and the signed difference of two occurrences.
Here x and y stand for the two *logarithms*. -/
def centerTerm (w : ℝ → ℝ) (x y c d : ℝ) : ℝ :=
  w (c + d / 2) * w (c - d / 2) * Real.cos (d * ((x + y) / 2) - c * (y - x))

theorem center_factor (w : ℝ → ℝ) (x y g h : ℝ) :
    centerTerm w x y ((g + h) / 2) (g - h) =
      (w g * Real.cos (g * x)) * (w h * Real.cos (h * y)) +
      (w g * Real.sin (g * x)) * (w h * Real.sin (h * y)) := by
  unfold centerTerm
  rw [show (g + h) / 2 + (g - h) / 2 = g by ring,
      show (g + h) / 2 - (g - h) / 2 = h by ring,
      show (g - h) * ((x + y) / 2) - (g + h) / 2 * (y - x) = g * x - h * y by ring,
      Real.cos_sub]
  ring

/-- Sum over occurrences, with the index diagonal. The sine product is kept
explicit so this identity also works for nonsymmetric finite lists. -/
theorem center_sum {ι : Type*} (s : Finset ι) (γ : ι → ℝ) (w : ℝ → ℝ) (x y : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, centerTerm w x y ((γ i+γ j) / 2) (γ i-γ j)) =
      (∑ i ∈ s, w (γ i) * Real.cos (γ i * x)) * (∑ j ∈ s, w (γ j) * Real.cos (γ j * y)) +
      (∑ i ∈ s, w (γ i) * Real.sin (γ i * x)) * (∑ j ∈ s, w (γ j) * Real.sin (γ j * y)) := by
  simp only [center_factor, sum_add_distrib, sum_mul_sum]

theorem cosh_contraction (t : ℝ) :
    Real.cosh t ≤ Real.cosh (2 * t) := by
  have h : 1 ≤ Real.cosh t := by
    nlinarith only [Real.cosh_pos t, Real.cosh_sq t, sq_nonneg (Real.sinh t)]
  rw [Real.cosh_two_mul]
  nlinarith only [h, sq_nonneg (Real.sinh t)]

/-- The k = 1 quadratic coefficient with both dilations and the factor 1 / 7. -/
theorem sixth_coefficient :
    (((5 / 2 : ℝ) ^ 2 - 1 / 4) / 2) * ((5 / 2) ^ 2 / 2) * (1 - (1 / 2) ^ 2) / (7 * 4 ^ 5) =
      225 / 229376 := by norm_num

theorem corrected_deficit (a b u v u' v' : ℝ) :
    a * b - twoWidth ((a + u) * (b + v)) ((a + u') * (b + v')) =
      (a * (v - 8 * v') + b * (u - 8 * u') + (u * v - 8 * u' * v')) / 7 := by
  unfold twoWidth
  ring

/-- Quantitative margin even when both Mangoldt values vanish. -/
theorem corrected_margin {a b u v u' v' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u') (hv : 0 ≤ v')
    (du : 8 * u' ≤ u) (dv : 8 * v' ≤ v) :
    u * v / 8 ≤ a * b - twoWidth ((a + u) * (b + v)) ((a + u') * (b + v')) ∧
    a * b - twoWidth ((a + u) * (b + v)) ((a + u') * (b + v')) ≤ (a * v + b * u + u * v) / 7 := by
  obtain ⟨lo,hi⟩ := dilation_bounds (B := 0) (B' := 0) ha hb hu hv le_rfl du dv
    (by norm_num)
  unfold rawRow at lo hi
  unfold twoWidth
  constructor <;> linarith only [lo,hi]

/-- Exact row error after removing the first nonzero mixed terms.
The inputs p,q are the leading parts of u - 8u' and v - 8v'. -/
theorem corrected_remainder (a b u v u' v' p q : ℝ) :
    a * b - twoWidth ((a + u) * (b + v)) ((a + u') * (b + v')) - (a * q + b * p) / 7 =
      (a * (v - 8 * v' - q) + b * (u - 8 * u' - p) + (u * v - 8 * u' * v')) / 7 := by
  rw [corrected_deficit]
  ring

/-- Block form with all mixed errors and the full quadratic error retained.
The factor c specializes to 225 M₄ / (32 A^5), and p,q to inverse squares. -/
theorem corrected_block {ι : Type*} (s : Finset ι) (a b u v U V p q : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, a i * b i) - twoWidth
      (∑ i ∈ s, (a i + u i) * (b i + v i))
      (∑ i ∈ s, (a i + U i) * (b i + V i)) -
      c / 7 * (∑ i ∈ s, (a i * q i + b i * p i)) =
    ∑ i ∈ s, (a i * (v i - 8 * V i - c * q i) +
      b i * (u i - 8 * U i - c * p i) + (u i * v i - 8 * U i * V i)) / 7 := by
  unfold twoWidth
  simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- A common cutoff error at each width costs at most 9 / 7 of that error. -/
theorem cutoff_stability {e f E F ε : ℝ} (he : |e - E| ≤ ε) (hf : |f - F| ≤ ε) :
    |twoWidth e f - twoWidth E F| ≤ 9 * ε / 7 := by
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hf
  unfold twoWidth
  apply abs_le.mpr
  constructor <;> linarith only [he₁,he₂,hf₁,hf₂]

/-- Assemble the scaled sixth-order limit. S is the sum of the two inverse
square mixed terms. The other inputs are the scaled full remainder and tail. -/
theorem scaled_deficit_limit {S E F e f : ℕ → ℝ} {m : ℝ}
    (hS : Tendsto (fun X : ℕ => (X : ℝ) * S X) atTop (𝓝 1))
    (hr : Tendsto (fun X : ℕ => (X : ℝ) ^ 6 * (mass X - twoWidth (E X) (F X)) -
      (225 * m / 229376) * ((X : ℝ) * S X)) atTop (𝓝 0))
    (ht : Tendsto (fun X : ℕ => (X : ℝ) ^ 6 *
      (twoWidth (e X) (f X) - twoWidth (E X) (F X))) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (X : ℝ) ^ 6 * (mass X - twoWidth (e X) (f X)))
      atTop (𝓝 (225 * m / 229376)) := by
  have hc : Tendsto (fun _ : ℕ => 225 * m / 229376) atTop (𝓝 (225 * m / 229376)) :=
    tendsto_const_nhds
  have h := (hr.add (hc.mul hS)).sub ht
  rw [mul_one, zero_add, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  ring

theorem sixth_sign {X : ℕ} {d k : ℝ} (hk : 0 < k)
    (large : 8 * k < (X : ℝ) ^ 6)
    (herr : |(X : ℝ) ^ 6 * (mass X - d) - k| ≤ k / 2) :
    d < mass X ∧ (0 < d ↔ hit X) ∧ (d < 0 ↔ ¬ hit X) := by
  obtain ⟨lo,hi⟩ := abs_le.mp herr
  have hx : 0 < (X : ℝ) ^ 6 := by linarith
  have hlt : d < mass X := sub_pos.mp (pos_of_mul_pos_right
    (by linarith : 0 < (X : ℝ) ^ 6 * (mass X - d)) hx.le)
  refine ⟨hlt, ?_⟩
  rcases weighted_gap X with ⟨hz,hn⟩ | ⟨hm,hp⟩
  · rw [hz] at hlt
    exact ⟨iff_of_false (not_lt.mpr hlt.le) hn, iff_of_true hlt hn⟩
  · have hh := mul_le_mul_of_nonneg_left hm hx.le
    have hd := pos_of_mul_pos_right (by linarith : 0 < (X : ℝ) ^ 6 * d) hx.le
    exact ⟨iff_of_true hd hp, iff_of_false (not_lt.mpr hd.le) (not_not.mpr hp)⟩

theorem eventual_sixth_sign {D : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (h : Tendsto (fun X : ℕ => (X : ℝ) ^ 6 * (mass X - D X)) atTop (𝓝 k)) :
    ∀ᶠ X in atTop, D X < mass X ∧ (0 < D X ↔ hit X) ∧ (D X < 0 ↔ ¬ hit X) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop (8 * k + 1)),
    h.eventually (Ioo_mem_nhds (show k - k / 2 < k by linarith)
      (show k < k + k / 2 by linarith))] with X hx he
  change 8 * k + 1 < (X : ℝ) at hx
  have hpow : (X : ℝ) ≤ (X : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by decide)
  change k - k / 2 < (X : ℝ) ^ 6 * (mass X - D X) ∧ (X : ℝ) ^ 6 * (mass X - D X) < k + k / 2 at he
  exact sixth_sign hk (by linarith only [hk,hx,hpow])
    (abs_le.mpr ⟨by linarith only [he.1],by linarith only [he.2]⟩)

/-- Cofinal positivity is the remaining arithmetic assertion. -/
theorem sixth_cofinal {D : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (h : Tendsto (fun X : ℕ => (X : ℝ) ^ 6 * (mass X - D X)) atTop (𝓝 k)) :
    (∃ᶠ X in atTop, 0 < D X) ↔ ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  change _ ↔ CalibratedTwins.Twins
  rw [← frequent_hit_iff]
  constructor
  · exact fun hf => (hf.and_eventually (eventual_sixth_sign hk h)).mono fun _ hx =>
      hx.2.2.1.mp hx.1
  · exact fun hf => (hf.and_eventually (eventual_sixth_sign hk h)).mono fun _ hx =>
      hx.2.2.1.mpr hx.1

run_cmd do
  for decl in [``center_factor, ``center_sum, ``cosh_contraction, ``sixth_coefficient,
      ``corrected_deficit, ``corrected_margin, ``corrected_remainder, ``corrected_block,
      ``cutoff_stability,
      ``scaled_deficit_limit, ``sixth_sign, ``eventual_sixth_sign, ``sixth_cofinal] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.ShiftTwoBias
end
