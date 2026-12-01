import RiemannResearch.RH.ParetoResiduePalmSineLimit
import RiemannResearch.LinearAlgebra.DeterminantTraceBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Rank truncation for the reduced sine Palm kernel

Shirai and Takahashi, J. Funct. Anal. 205 (2003), Theorem 6.5, give the
reduced Palm kernel. The only probabilistic input below is the defining
factorial moment identity at the specified order.
-/
noncomputable section
open Set MeasureTheory Matrix
open RiemannResearch.RH.Pareto.ResidueMellin
namespace RiemannResearch.Analysis.SinePalmRankTail

private theorem cos_integral (x : ℝ) :
    (∫ t in (0 : ℝ)..1, Real.cos (t * x)) = Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [intervalIntegral.integral_comp_mul_right Real.cos hx, integral_cos,
    Real.sinc_of_ne_zero hx]
  simp [smul_eq_mul, div_eq_inv_mul]

private def cosFeature (x t : ℝ) := Real.cos (t * (Real.pi * x)) - Real.sinc (Real.pi * x)
private def sinFeature (x t : ℝ) := Real.sin (t * (Real.pi * x))

private theorem feature_integral (x y : ℝ) :
    (∫ t in (0 : ℝ)..1, cosFeature x t * cosFeature y t + sinFeature x t * sinFeature y t) =
      reducedSineKernel x y := by
  let C := fun x t : ℝ => Real.cos (t * (Real.pi * x))
  let m := fun x : ℝ => Real.sinc (Real.pi * x)
  have hc (u : ℝ) : Continuous (C u) := by dsimp [C]; fun_prop
  have hid (t : ℝ) : cosFeature x t * cosFeature y t + sinFeature x t * sinFeature y t =
      C (x - y) t - m y * C x t - m x * C y t + m x * m y := by
    dsimp [cosFeature, sinFeature, C, m]
    rw [show t * (Real.pi * (x - y)) = t * (Real.pi * x) - t * (Real.pi * y) by ring, Real.cos_sub]
    ring
  simp_rw [hid]
  have h₁ := (hc (x - y)).sub ((hc x).const_mul (m y))
  have h₂ := h₁.sub ((hc y).const_mul (m x))
  rw [intervalIntegral.integral_add
    (f := fun t => C (x - y) t - m y * C x t - m x * C y t) (g := fun _ => m x * m y)
    (h₂.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_sub (f := fun t => C (x - y) t - m y * C x t)
      (g := fun t => m x * C y t) (h₁.intervalIntegrable 0 1) (((hc y).const_mul _).intervalIntegrable 0 1),
    intervalIntegral.integral_sub (f := C (x - y)) (g := fun t => m y * C x t)
      ((hc _).intervalIntegrable 0 1) (((hc x).const_mul _).intervalIntegrable 0 1)]
  simp only [C, intervalIntegral.integral_const_mul, cos_integral, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, one_mul, m, reducedSineKernel]
  ring

/-- Positive semidefiniteness for every finite tuple, including coincidences. -/
theorem reducedSineKernel_posSemidef {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (Matrix.of (fun i j => reducedSineKernel (x i) (x j))).PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.of_apply, star_trivial]
    rw [← feature_integral, ← feature_integral]
    simp only [mul_comm]
  · intro w
    let F := fun i j t => cosFeature (x i) t * cosFeature (x j) t +
      sinFeature (x i) t * sinFeature (x j) t
    have hc (i j) : Continuous (fun t => w i * (F i j t * w j)) := by
      dsimp [F, cosFeature, sinFeature]; fun_prop
    change 0 ≤ ∑ i, w i * ∑ j, reducedSineKernel (x i) (x j) * w j
    simp_rw [Finset.mul_sum, ← feature_integral, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_const_mul]
    change 0 ≤ ∑ i, ∑ j, ∫ t in (0 : ℝ)..1, w i * (F i j t * w j)
    simp_rw [← intervalIntegral.integral_finsetSum (fun j _ => (hc _ j).intervalIntegrable 0 1)]
    rw [← intervalIntegral.integral_finsetSum (fun i _ => (continuous_finsetSum _
      (fun j _ => hc i j)).intervalIntegrable 0 1)]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    have hid : (∑ i, ∑ j, w i * (F i j t * w j)) =
        (∑ i, w i * cosFeature (x i) t) ^ 2 + (∑ i, w i * sinFeature (x i) t) ^ 2 := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [F]
      ring
    rw [hid]
    positivity

theorem reducedSineKernel_det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    (Matrix.of (fun i j => reducedSineKernel (x i) (x j))).det ≤ 1 := by
  let A := Matrix.of (fun i j => reducedSineKernel (x i) (x j))
  have ht : 0 ≤ (1 - A).trace := by
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ (1 - A) i i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, A, Matrix.of_apply, reducedSineKernel_diag]
    linarith only [sq_nonneg (Real.sinc (Real.pi * x i))]
  exact (reducedSineKernel_posSemidef x).det_le_exp_neg_trace_defect.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

/-- A count above rank J has at least one distinct (J+1)-subset for each
choice of its last point beyond the first J. -/
theorem tail_le_choose (n J : ℕ) : n - J ≤ n.choose (J + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : J ≤ n
    · have hp := Nat.choose_pos h
      rw [Nat.choose_succ_succ']
      omega
    · omega

/-- The sine Palm tail from the one required factorial moment. Volume is
Lebesgue measure on the tuple of J+1 positions in (0,Q]. -/
theorem expected_rank_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℕ) (hX : Measurable X) (Q : ℝ) (hQ : 0 ≤ Q) (J : ℕ)
    (hi : Integrable (fun w => ((X w).choose (J + 1) : ℝ)) μ)
    (hPalm : (∫ w, ((X w).choose (J + 1) : ℝ) ∂μ) =
      (∫ x in (Set.univ.pi (fun _ : Fin (J + 1) => Ioc 0 Q)),
        (Matrix.of (fun i j => reducedSineKernel (x i) (x j))).det) / (J + 1).factorial) :
    (∫ w, ((X w - J : ℕ) : ℝ) ∂μ) ≤ Q ^ (J + 1) / (J + 1).factorial := by
  let box := Set.univ.pi (fun _ : Fin (J + 1) => Ioc 0 Q)
  have hb : (volume box).toReal = Q ^ (J + 1) := by
    simpa [box] using (Real.volume_pi_Ioc_toReal (a := fun _ : Fin (J + 1) => (0 : ℝ))
      (b := fun _ => Q) (fun _ => hQ))
  have hle (w : Ω) : ((X w - J : ℕ) : ℝ) ≤ ((X w).choose (J + 1) : ℝ) := by
    exact_mod_cast tail_le_choose (X w) J
  have hm : Measurable (fun w => ((X w - J : ℕ) : ℝ)) :=
    (measurable_of_countable (f := fun n : ℕ => ((n - J : ℕ) : ℝ))).comp hX
  have hit := hi.mono' hm.aestronglyMeasurable (ae_of_all μ fun w => by
    change ‖((X w - J : ℕ) : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact hle w)
  apply (integral_mono hit hi hle).trans
  rw [hPalm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hbound := norm_integral_le_of_norm_le
    (μ := volume.restrict box) (f := fun x : Fin (J + 1) → ℝ =>
      (Matrix.of (fun i j => reducedSineKernel (x i) (x j))).det)
    (g := fun _ => (1 : ℝ))
    (integrableOn_const (by simp [box, Real.volume_pi_Ioc]))
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (reducedSineKernel_posSemidef x).det_nonneg]
                             exact reducedSineKernel_det_le_one x)
  rw [Real.norm_eq_abs, setIntegral_const, smul_eq_mul, mul_one] at hbound
  exact (le_abs_self _).trans (hbound.trans_eq hb)

end RiemannResearch.Analysis.SinePalmRankTail
