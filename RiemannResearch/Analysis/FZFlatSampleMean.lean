import RiemannResearch.Analysis.FZFlatFaces
import RiemannResearch.Analysis.FZRemoteInterpolation
import Mathlib.Tactic

/-!
# Localizing the actual sample vector

Only the common critical translates remain as a moment input. The
two cutoffs may depend on the node but stay fixed across the translates.
See RH / FZPhaseSelberg.md, Sections 2 and 4.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def sampleVector (L : ℝ) (t : ℤ → ℝ) (X Y : ℤ → ℕ) (j : ℤ) :=
  flatSample (X j) (Y j) L (t j)

structure FlatRange (J : Finset ℤ) (t : ℤ → ℝ) (X Y : ℤ → ℕ)
    (T p H : ℝ) : Prop where
  height : ∀ j ∈ J, H + 1 ≤ t j ∧ t j ≤ T + 1
  length : ∀ j ∈ J, 1 ≤ X j ∧ X j < Y j ∧ (Y j : ℝ) ≤ T
  start : ∀ j ∈ J, p * Real.log T ≤ Real.log (X j)

def FlatAxis (J : Finset ℤ) (t : ℤ → ℝ) (X Y : ℤ → ℕ) (H M : ℝ) : Prop :=
  ∀ y : ℝ, |y| ≤ H →
    (∑ j ∈ J, ‖productError (X j) (Y j) (t j + y)‖ ^ 2) ≤ M

theorem FlatRange.faces {J : Finset ℤ} {t : ℤ → ℝ} {X Y : ℤ → ℕ}
    {T p R H M : ℝ} (h : FlatRange J t X Y T p H) (ht : 1 < T) (hh : H + 1 ≤ T)
    (hr : 2 ≤ R) (hm : 196 * (J.card : ℝ) ≤ M) :
    let f := sampleVector (Real.log T) t X Y
    let L := Real.log T
    (∀ j ∈ J, AnalyticOnNhd ℂ (f j) (slab (-L / 4) (R * L) (H * L))) ∧
    (∀ z ∈ slab (-L / 4) (R * L) (H * L), (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M * Real.exp (4 * L)) ∧
    (∀ z : ℂ, z.re = R * L → |z.im| ≤ H * L →
      (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M * Real.exp (-(2 * p * (R - 1 / 2)) * L)) := by
  have hl := Real.log_pos ht
  have ht' := zero_lt_one.trans ht
  refine ⟨fun j hj => flatSample_analytic hl (h.height j hj).1 _ _ _ _, ?_, ?_⟩
  · intro z hz
    refine le_trans (b := ∑ _j ∈ J, (14 * T ^ 2) ^ 2) ?_ ?_
    · apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hx, hy, hY⟩ := h.length j hj
      exact pow_le_pow_left₀ (norm_nonneg _) (flatSample_growth hx hy hY ht hh
        (h.height j hj).1 (h.height j hj).2 hz) 2
    · rw [Finset.sum_const, nsmul_eq_mul,
        show Real.exp (4 * Real.log T) = T ^ 4 by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log ht']]
      linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ T ^ 4)]
  · intro z hz _
    refine le_trans (b := ∑ _j ∈ J, 4 * Real.exp (-(2 * p * (R - 1 / 2)) * Real.log T)) ?_ ?_
    · apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hx, hy, _⟩ := h.length j hj
      exact flatSample_right hx hy hl hr (h.start j hj) _ hz
    · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) J.card])
        (Real.exp_nonneg _)

theorem flat_commonShift {J : Finset ℤ} {t : ℤ → ℝ} {X Y : ℤ → ℕ}
    {T p a R d H M : ℝ} (h : FlatRange J t X Y T p H) (ht : 1 < T) (hh : H + 1 ≤ T)
    (hp : FaceParameters p a R d H) (hm : 196 * (J.card : ℝ) ≤ M)
    (h0 : FlatAxis J t X Y H M) :
    CommonShift J (sampleVector (Real.log T) t X Y) (Real.log T) 24 (a / 4) M := by
  have hl := Real.log_pos ht
  have hm' : 0 ≤ M := le_trans (by positivity) hm
  obtain ⟨hf, hg, hr⟩ := h.faces ht hh hp.hR hm
  obtain ⟨hr', he⟩ := remote_edges hl hp hm' hf hg hr
  refine common_of_remote hl hp hm' ?_ hr' he
  intro z hz hzi
  simp only [sampleVector, flatSample_axis hz]
  exact h0 _ (by rw [abs_div, abs_of_pos hl]; exact (div_le_iff₀ hl).mpr hzi)

#print axioms FlatRange.faces
#print axioms flat_commonShift

end RiemannResearch.Analysis.FZInterval
