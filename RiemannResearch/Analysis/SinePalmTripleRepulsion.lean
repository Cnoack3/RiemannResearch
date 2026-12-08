import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The three-point sine density near a collision

Expanding the two-by-two reduced Palm determinant gives the square of the
Vandermonde at the three points 0, x, y. An eighth-order error holds
uniformly throughout a shrinking box. The sine kernel has unit intensity.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.SinePalmJointGap
open RiemannResearch.RH.Pareto.ResidueMellin SinePalmGapBlockSieve

/-- The sine three-point intensity at 0, x, y. -/
def tripleDensity (x y : ℝ) : ℝ :=
  let A := Real.sinc (Real.pi * x)
  let B := Real.sinc (Real.pi * y)
  let C := Real.sinc (Real.pi * (x - y))
  1 - A ^ 2 - B ^ 2 - C ^ 2 + 2 * A * B * C

theorem reduced_det_two (z : Fin 2 → ℝ) :
    (Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det = tripleDensity (z 0) (z 1) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, reducedSineKernel_diag]
  unfold reducedSineKernel tripleDensity
  rw [show Real.pi * (z 1 - z 0) = -(Real.pi * (z 0 - z 1)) by ring, Real.sinc_neg]
  ring

private theorem nonneg_of_derivative {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (h0 : f 0 = 0)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      exact hg t (interior_subset ht)
  simpa only [h0] using hm (by simp : (0 : ℝ) ∈ Ici 0) (show x ∈ Ici 0 from hx) hx

private theorem sinc_quartic_remainder (x : ℝ) :
    |Real.sinc x - (1 - x ^ 2 / 6 + x ^ 4 / 120)| ≤ |x|^6 / 5040 := by
  let f := fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hf (t : ℝ) : HasDerivAt f (t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) t := by
    apply ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv
    norm_num
    ring
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t :=
    nonneg_of_derivative hf (by simp [f]) (fun _ hu => sub_nonneg.mpr (sin_le_quintic hu)) ht
  let g := fun t : ℝ => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hg (t : ℝ) : HasDerivAt g (f t) t := by
    apply ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
        ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv
    norm_num [f]
    ring
  have hpos (t : ℝ) (ht : 0 < t) :
      |Real.sinc t - (1 - t ^ 2 / 6 + t ^ 4 / 120)| ≤ t ^ 6 / 5040 := by
    have hlo := nonneg_of_derivative hg (by simp [g]) hp ht.le
    change 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) at hlo
    have hhi := sin_le_quintic ht.le
    rw [Real.sinc_of_ne_zero ht.ne', abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ ht]
      nlinarith only [hlo]
    · rw [sub_le_iff_le_add, div_le_iff₀ ht]
      nlinarith only [hhi, pow_nonneg ht.le 7]
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [abs_of_neg hx]
    simpa only [Real.sinc_neg, neg_sq, show (-x) ^ 4 = x ^ 4 by ring] using hpos (-x) (neg_pos.mpr hx)
  · subst x
    norm_num
  · simpa only [abs_of_pos hx] using hpos x hx

private def quadratic (p q r : ℝ) := 2 * (p * q + p * r + q * r) - (p ^ 2 + q ^ 2 + r ^ 2)
private def polar (p q r a b c : ℝ) :=
  2 * (p * b + q * a + p * c + r * a + q * c + r * b - p * a - q * b - r * c)
private def L (x : ℝ) := -x ^ 2 / 6
private def H (x : ℝ) := x ^ 4 / 120

private def errorPoly (t x y a b c : ℝ) : ℝ :=
  let p := L x
  let q := L y
  let r := L (x - y)
  let u := H x + t ^ 2 * a
  let v := H y + t ^ 2 * b
  let w := H (x - y) + t ^ 2 * c
  polar p q r a b c + quadratic u v w +
    2 * (u * (q + t ^ 2 * v) * (r + t ^ 2 * w) + p * v * (r + t ^ 2 * w) + p * q * w)

private theorem determinant_expansion (t x y a b c : ℝ) :
    let p := t ^ 2 * (L x + t ^ 2 * (H x + t ^ 2 * a))
    let q := t ^ 2 * (L y + t ^ 2 * (H y + t ^ 2 * b))
    let r := t ^ 2 * (L (x - y) + t ^ 2 * (H (x - y) + t ^ 2 * c))
    quadratic p q r + 2 * p * q * r =
      t ^ 6 * (x ^ 2 * y ^ 2 * (x - y) ^ 2 / 135) + t ^ 8 * errorPoly t x y a b c := by
  dsimp only
  have hex (p q r u v w : ℝ) :
      quadratic (t ^ 2 * (p + t ^ 2 * u)) (t ^ 2 * (q + t ^ 2 * v)) (t ^ 2 * (r + t ^ 2 * w)) +
          2 * (t ^ 2 * (p + t ^ 2 * u)) * (t ^ 2 * (q + t ^ 2 * v)) * (t ^ 2 * (r + t ^ 2 * w)) =
        t ^ 4 * quadratic p q r + t ^ 6 * (polar p q r u v w + 2 * p * q * r) +
          t ^ 8 * (quadratic u v w + 2 * (u * (q + t ^ 2 * v) * (r + t ^ 2 * w) +
            p * v * (r + t ^ 2 * w) + p * q * w)) := by unfold quadratic polar; ring
  have hp (p q r u v w : ℝ) :
      polar p q r (u + t ^ 2 * a) (v + t ^ 2 * b) (w + t ^ 2 * c) =
        polar p q r u v w + t ^ 2 * polar p q r a b c := by unfold polar; ring
  have hz : quadratic (L x) (L y) (L (x - y)) = 0 := by unfold quadratic L; ring
  have hv : polar (L x) (L y) (L (x - y)) (H x) (H y) (H (x - y)) +
      2 * L x * L y * L (x - y) = x ^ 2 * y ^ 2 * (x - y) ^ 2 / 135 := by unfold polar L H; ring
  rw [hex, hp, hz, mul_zero, zero_add]
  unfold errorPoly
  linear_combination t ^ 6 * hv

private theorem scaled_sinc {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∃ e : ℝ, |e| ≤ |x|^6 / 5040 ∧
      Real.sinc (t * x) - 1 = t ^ 2 * (L x + t ^ 2 * (H x + t ^ 2 * e)) := by
  let e := (Real.sinc (t * x) - (1 - (t * x) ^ 2 / 6 + (t * x) ^ 4 / 120)) / t ^ 6
  refine ⟨e, ?_, ?_⟩
  · dsimp only [e]
    rw [abs_div, abs_of_pos (pow_pos ht _), div_le_iff₀ (pow_pos ht _)]
    calc
      _ ≤ |t * x|^6 / 5040 := sinc_quartic_remainder _
      _ = _ := by rw [abs_mul, abs_of_pos ht, mul_pow]; ring
  · dsimp [e, H, L]
    field_simp [ht.ne'] <;> ring

private theorem triple_as_quadratic (x y : ℝ) :
    let p := Real.sinc (Real.pi * x) - 1
    let q := Real.sinc (Real.pi * y) - 1
    let r := Real.sinc (Real.pi * (x - y)) - 1
    tripleDensity x y = quadratic p q r + 2 * p * q * r := by
  dsimp [tripleDensity, quadratic]
  ring

/-- The leading three-point density is pi^6/135 times the squared
Vandermonde. The error bound is uniform on the full signed box. -/
theorem tripleDensity_vandermonde_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t x y : ℝ}, 0 < t → t ≤ 1 → |x| ≤ t → |y| ≤ t →
      |tripleDensity x y - (Real.pi ^ 6 / 135) * x ^ 2 * y ^ 2 * (x - y) ^ 2| ≤ C * t ^ 8 := by
  let B := (2 * Real.pi) ^ 6 / 5040
  let M := 1 + 2 * Real.pi + B
  let E := fun v : Fin 6 → ℝ => errorPoly (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  have hc : Continuous E := by dsimp [E, errorPoly, quadratic, polar, L, H]; fun_prop
  obtain ⟨K, hK⟩ := (isCompact_univ_pi (fun _ : Fin 6 =>
    isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro t x y ht ht₁ hx hy
  let X := Real.pi * x / t
  let Y := Real.pi * y / t
  have hx' : t * X = Real.pi * x := by dsimp [X]; field_simp [ht.ne']
  have hy' : t * Y = Real.pi * y := by dsimp [Y]; field_simp [ht.ne']
  have hxy' : t * (X - Y) = Real.pi * (x - y) := by rw [mul_sub, hx', hy']; ring
  have hang (u : ℝ) (hu : |u| ≤ t) : |Real.pi * u / t| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ht, div_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  have hX : |X| ≤ Real.pi := hang x hx
  have hY : |Y| ≤ Real.pi := hang y hy
  have hXY : |X - Y| ≤ 2 * Real.pi := (abs_sub _ _).trans (by linarith only [hX, hY])
  obtain ⟨a, ha, ea⟩ := scaled_sinc ht X
  obtain ⟨b, hb, eb⟩ := scaled_sinc ht Y
  obtain ⟨c, hd, ec⟩ := scaled_sinc ht (X - Y)
  let v : Fin 6 → ℝ := ![t, X, Y, a, b, c]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : B ≤ M := by dsimp only [M]; linarith [Real.pi_pos]
  have hs (u : ℝ) (hu : |u| ≤ 2 * Real.pi) : |u|^6 / 5040 ≤ M :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu 6) (by norm_num)).trans hM
  have hπ : Real.pi ≤ M := by dsimp only [M]; linarith [Real.pi_pos]
  have hp : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hv : ∀ i, |v i| ≤ M := by
    intro i
    fin_cases i
    · change |t| ≤ M
      rw [abs_of_pos ht]
      dsimp only [M]
      linarith [Real.pi_pos]
    · exact hX.trans hπ
    · exact hY.trans hπ
    · exact ha.trans (hs X (hX.trans hp))
    · exact hb.trans (hs Y (hY.trans hp))
    · exact hd.trans (hs (X - Y) hXY)
  have herror := hK v (fun i _ => abs_le.mp (hv i))
  change ‖errorPoly t X Y a b c‖ ≤ K at herror
  rw [Real.norm_eq_abs] at herror
  have hlead : t ^ 6 * (X ^ 2 * Y ^ 2 * (X - Y) ^ 2 / 135) = (Real.pi ^ 6 / 135) * x ^ 2 * y ^ 2 * (x - y) ^ 2 := by
    dsimp only [X, Y]
    field_simp [ht.ne']
  rw [triple_as_quadratic, ← hx', ← hy', ← hxy', ea, eb, ec, determinant_expansion,
    hlead, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos ht _), mul_comm]
  exact mul_le_mul_of_nonneg_right (herror.trans (le_max_left _ _)) (pow_nonneg ht.le _)

end RiemannResearch.Analysis.SinePalmJointGap
