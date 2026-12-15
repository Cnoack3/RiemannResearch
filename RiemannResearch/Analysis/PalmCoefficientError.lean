import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error in squared Fourier coefficients after restoring the missing mass

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §§3–4. We use the squared-distance form of Parseval and
sum a scaled form of Young's inequality over all coefficients.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ModeArray

variable {ι : Type*}

/-- Young's inequality with an arbitrary positive comparison scale. -/
theorem energy_point (z w : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    d * |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ ‖z-w‖ ^ 2 + d ^ 2/2*(‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))) hd).trans
  nlinarith only [sq_nonneg (‖z-w‖ - d*‖z‖),sq_nonneg (‖z-w‖ - d*‖w‖)]

def restore [DecidableEq ι] (i₀ : ι) (v : ι → ℂ) (m : ℝ) (i : ι) :=
  ‖v i‖ ^ 2 + (if i = i₀ then 1-m else 0)

theorem energy_bound {v w : ι → ℂ} {m d e : ℝ}
    (hv : HasSum (fun i => ‖v i‖ ^ 2) m) (hm : m ≤ 1)
    (hw : HasSum (fun i => ‖w i‖ ^ 2) 1)
    (hd : 0 < d) (he : HasSum (fun i => ‖v i - w i‖ ^ 2) e) (he' : e ≤ d ^ 2) :
    (∑' i, |‖v i‖ ^ 2 - ‖w i‖ ^ 2|) ≤ 2*d := by
  have hu := he.add ((hv.add hw).mul_left (d ^ 2/2))
  have hi := (hv.summable.sub hw.summable).abs.mul_left d
  have h := hi.tsum_le_tsum (fun i => energy_point (v i) (w i) hd.le) hu.summable
  simp only [tsum_mul_left,hu.tsum_eq] at h
  apply le_of_mul_le_mul_left _ hd
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hm)]

theorem restored_energy [DecidableEq ι] (i₀ : ι) {v w : ι → ℂ} {m d e : ℝ}
    (hv : HasSum (fun i => ‖v i‖ ^ 2) m) (hm : m ≤ 1)
    (hw : HasSum (fun i => ‖w i‖ ^ 2) 1)
    (hd : 0 < d) (he : HasSum (fun i => ‖v i - w i‖ ^ 2) e) (he' : e ≤ d ^ 2) :
    HasSum (restore i₀ v m) 1 ∧
      (∑' i, |restore i₀ v m i - ‖w i‖ ^ 2|) ≤ 4*d := by
  have hc : HasSum (fun i => if i = i₀ then 1-m else 0) (1-m) := hasSum_ite_eq _ _
  have hr : HasSum (restore i₀ v m) 1 := by
    have h := hv.add hc
    rw [show m + (1-m) = 1 by ring] at h
    exact h
  have hb := energy_bound hv hm hw hd he he'
  have ha := hv.sub hw
  have hf := norm_tsum_le_tsum_norm ha.summable.norm
  rw [ha.tsum_eq,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hm)] at hf
  simp only [Real.norm_eq_abs] at hf
  have hg := ha.summable.abs.hasSum.add hc
  refine ⟨hr, ?_⟩
  apply ((hr.summable.sub hw.summable).abs.tsum_le_tsum _ hg.summable).trans
  · rw [hg.tsum_eq]
    linarith
  · intro i
    simp only [restore]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [(le_abs_self (‖v i‖ ^ 2 - ‖w i‖ ^ 2)), (neg_le_abs (‖v i‖ ^ 2 - ‖w i‖ ^ 2))]

end RiemannResearch.Analysis.ModeArray
