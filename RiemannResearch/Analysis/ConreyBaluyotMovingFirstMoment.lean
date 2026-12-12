/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MovingZetaBoundary
import RiemannResearch.Analysis.ComplexRightBoundary
import RiemannResearch.Analysis.ConreyBaluyotEffectiveCutoff

/-!
# The actual linear moment for any integer clip

Shift the product minus one to Re s = 2. Its right edge has bounded
integral by exponential decay and holomorphy there. Both horizontal
edges together cost O(sqrt(T N)). No zero density or mean value
hypothesis enters the proof.

Source: the moving detector problem and the finite rectangle proof
in ComplexRightBoundary, adapted to a rectangle avoiding the pole.
-/

noncomputable section
open Complex MeasureTheory Set
namespace RiemannResearch.Analysis.ConreyBaluyot

private theorem moving_rectangle_bound {σ T A D : ℝ}
    (hσ : 1 / 2 < σ) (hσ' : σ ≤ 2) (ht : 2 ≤ T) (ha : 0 ≤ A)
    (f : ℂ → ℂ) (hd : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ f z)
    (hh : ∀ z : ℂ, σ ≤ z.re → z.re ≤ 2 → T / 2 ≤ z.im → z.im ≤ T → ‖f z‖ ≤ A)
    (hr : ‖∫ t in T / 2..T, f (2 + (t : ℂ) * I)‖ ≤ D) :
    ‖∫ t in T / 2..T, f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 4 * A + D := by
  have hst : T / 2 ≤ T := by linarith
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn f
    ((σ : ℂ) + ((T / 2 : ℝ) : ℂ) * I) (2 + (T : ℂ) * I) (by
      intro z hz
      apply (hd z ?_).differentiableWithinAt
      have hi : z.im ∈ uIcc (T / 2) T := by simpa using (mem_reProdIm.mp hz).2
      rw [uIcc_of_le hst] at hi
      intro he
      rw [he,one_im] at hi
      linarith only [ht,hi.1])
  let H (t : ℝ) := ∫ x in σ..2, f ((x : ℂ) + (t : ℂ) * I)
  have hH (t : ℝ) (h₁ : T / 2 ≤ t) (h₂ : t ≤ T) : ‖H t‖ ≤ 2 * A := by
    have hu : ‖H t‖ ≤ A * |2 - σ| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hσ'] at hx
      apply hh <;> simp [hx.1.le,hx.2,h₁,h₂]
    rw [abs_of_nonneg (sub_nonneg.mpr hσ')] at hu
    exact hu.trans (by linarith only [mul_nonneg (by linarith : 0 ≤ σ) ha])
  have hz : H (T / 2) - H T + I * (∫ t in T / 2..T, f (2 + (t : ℂ) * I)) -
      I * (∫ t in T / 2..T, f ((σ : ℂ) + (t : ℂ) * I)) = 0 := by
    simpa [H,smul_eq_mul] using hc
  have he := congrArg norm (sub_eq_zero.mp hz).symm
  simp only [norm_mul,norm_I,one_mul] at he
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  exact (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hH _ le_rfl hst) (hH _ hst le_rfl))) hr).trans_eq (by ring)

private theorem moving_right_bound {σ y ε : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    (hn : 1 ≤ ⌊y ^ (1 + ε)⌋₊) (u v : ℝ) :
    ‖∫ t in u..v, mollifiedZeta σ y ε (2 + (t : ℂ) * I) - 1‖ ≤
      2 * (20 / Real.log 2 * Real.exp (-Real.log 2 * 2)) := by
  let f := fun z => mollifiedZeta σ y ε z - 1
  have hd (z : ℂ) (hz : 2 ≤ z.re) : DifferentiableAt ℂ f z := by
    apply (analyticAt_mollifiedZeta σ y ε ?_).differentiableAt.sub_const
    intro he
    rw [he,one_re] at hz
    norm_num at hz
  have he (z : ℂ) (hz : 2 ≤ z.re) :
      ‖f z‖ ≤ 20 * Real.exp (-Real.log 2 * z.re) := by
    have h := norm_mollifiedZeta_sub_one_le_dyadic zero_le_one hn
      (mollifierCoefficient_one (weight_ne_zero_of_pos hσ hy))
      (fun _ hp => norm_mollifierCoefficient_le_one_of_pos hσ hy hp) hz
    apply h.trans_eq
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),Real.rpow_two,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),neg_mul,Real.exp_neg]
    ring
  simpa only [Complex.ofReal_ofNat] using
    norm_integral_vertical_le_of_exp_decay (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (by norm_num : (0 : ℝ) ≤ 20) hd he u v

/-- A uniform absolute constant, independent of the Mellin scale,
shift and cutoff. In particular the cutoff need not be a fixed power. -/
theorem moving_firstMoment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T σ y : ℝ, 2 ≤ T → 1 / 2 < σ → σ ≤ 2 → 1 < y →
    ∀ N : ℕ, 1 ≤ N →
      ‖∫ t in T / 2..T,
        let z := (σ : ℂ) + (t : ℂ) * I
        riemannZeta z * integerMollifier σ y N z - 1‖ ≤
          C * (Real.sqrt T * Real.sqrt N) := by
  let D := 2 * (20 / Real.log 2 * Real.exp (-Real.log 2 * 2))
  have hD : 0 < D := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold D
    positivity
  refine ⟨132 + D,by positivity,?_⟩
  intro T σ y ht hσ hσ' hy N hN
  have hy0 := zero_lt_one.trans hy
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans_le hn1
  let ε := Real.log (N : ℝ) / Real.log y - 1
  have hn : ⌊y ^ (1 + ε)⌋₊ = N := by
    unfold ε
    rw [show 1 + (Real.log (N : ℝ) / Real.log y - 1) = Real.log (N : ℝ) / Real.log y by ring,
      Real.rpow_def_of_pos hy0, mul_div_cancel₀ _ (Real.log_pos hy).ne',
      Real.exp_log hn0, Nat.floor_natCast]
  let f := fun z => mollifiedZeta σ y ε z - 1
  let P := Real.sqrt T * Real.sqrt N
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (by linarith)) (Real.one_le_sqrt.mpr hn1)
  have hhor (z : ℂ) (hx : σ ≤ z.re) (hx' : z.re ≤ 2)
      (hz : T / 2 ≤ z.im) (hz' : z.im ≤ T) : ‖f z‖ ≤ 33 * P := by
    have hx0 := hσ.le.trans hx
    have hv := moving_zeta_sqrt_bound ht hx0 hx' hz hz'
    have hm : ‖nonstandardMollifier σ y ε z‖ ≤ 2 * Real.sqrt N := by
      rw [nonstandardMollifier,hn]
      exact moving_dirichlet_sqrt_bound N _ (fun _ h =>
        norm_mollifierCoefficient_le_one_of_pos hσ hy0 h) hx0
    apply (norm_sub_le _ _).trans
    rw [mollifiedZeta,norm_mul,norm_one]
    have ha := mul_le_mul hv hm (norm_nonneg _) (by positivity)
    unfold P at hp ⊢
    linarith only [ha,hp]
  have h := moving_rectangle_bound hσ hσ' ht (show 0 ≤ 33 * P by positivity) f
    (fun z h => (analyticAt_mollifiedZeta σ y ε h).differentiableAt.sub_const _) hhor
    (moving_right_bound hσ hy0 (ε := ε) (by rwa [hn]) (T / 2) T)
  simp only [f,mollifiedZeta,nonstandardMollifier_eq_integerMollifier,hn] at h
  apply h.trans
  change 4 * (33 * P) + D ≤ (132 + D) * P
  linarith only [le_mul_of_one_le_right hD.le hp]

#print axioms moving_firstMoment_bound

end RiemannResearch.Analysis.ConreyBaluyot
