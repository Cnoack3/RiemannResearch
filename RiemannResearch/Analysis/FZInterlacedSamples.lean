import RiemannResearch.Analysis.FZShiftedEnergy
import RiemannResearch.Analysis.FZShiftedDistribution
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.MontgomeryCauchyGram
import Mathlib.Tactic

/-!
# Joint sampling over an equally spaced mesh of phase translations

Index the translated grids by one finer lattice. This avoids a loss
of log T when the number of phases is comparable to log T.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

open MontgomeryPoisson MontgomeryLocalMass ConreyBaluyot

def phaseMesh (N l : ℕ) := (l:ℝ) / (N:ℝ)

def meshKey (N : ℕ) (p : ℕ × ℤ) : ℤ := N * p.2 + p.1

theorem meshKey_inj (N : ℕ) (J : Finset ℤ) :
    Set.InjOn (meshKey N) ↑((Finset.range N) ×ˢ J) := by
  rintro ⟨l, j⟩ hp ⟨u, k⟩ hq he
  have hl : l < N := Finset.mem_range.mp (Finset.mem_product.mp hp).1
  have hu : u < N := Finset.mem_range.mp (Finset.mem_product.mp hq).1
  change (N:ℤ) * j + l = (N:ℤ) * k + u at he
  have hn : (0:ℤ) ≤ N := by positivity
  have hj : j = k := by
    rcases lt_trichotomy j k with h|h|h
    · have hh := mul_le_mul_of_nonneg_left (show j + 1 ≤ k by omega) hn
      rw [mul_add, mul_one] at hh
      omega
    · exact h
    · have hh := mul_le_mul_of_nonneg_left (show k + 1 ≤ j by omega) hn
      rw [mul_add, mul_one] at hh
      omega
  subst k
  have : l = u := by omega
  subst u
  rfl

theorem cauchy_dilate {x R : ℝ} (hR : 1 ≤ R) :
    cauchyWeight x ≤ R^2 * cauchyWeight (R * x) := by
  unfold cauchyWeight
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 1 ≤ R^2 from one_le_pow₀ hR]

theorem mesh_weight_sum {S D : ℝ} {N : ℕ} (hn : 0 < N)
    (hd : 1 ≤ D) (hN : N ≤ D * Real.log S)
    (α t : ℝ) (J : Finset ℤ) :
    ∑ l ∈ Finset.range N, ∑ j ∈ J, sampleWeight α S (phaseMesh N l) j t ≤ D^2 * 32 := by
  let P := (Finset.range N) ×ˢ J
  have hu := sampleWeight_sum (T := Real.exp 1) (by rw [Real.log_exp])
    ((N:ℝ) * α) 0 t (P.image (meshKey N))
  rw [Finset.sum_image (meshKey_inj N J)] at hu
  rw [← Finset.sum_product']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg D))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  let x := α * t - phaseMesh N p.1 - p.2
  have hx : sampleWeight ((N:ℝ) * α) (Real.exp 1) 0 (meshKey N p) t =
      cauchyWeight ((N:ℝ) * x) := by
    unfold sampleWeight meshKey x phaseMesh
    rw [Real.log_exp]
    congr 1
    push_cast
    have hn' : (0:ℝ) < N := by exact_mod_cast hn
    field_simp
    ring
  rw [hx]
  change cauchyWeight (Real.log S * x) ≤ _
  refine (cauchy_dilate (x := Real.log S * x) hd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold cauchyWeight
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [← mul_assoc D, mul_pow, mul_pow]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hN _) (sq_nonneg _))

theorem mesh_energy_identity {S : ℝ} (ht : 0 < S) (α : ℝ) (N k : ℕ) (J : Finset ℤ) :
    ∑ l ∈ Finset.range N, ∑ j ∈ J, shiftEnergy α S (phaseMesh N l) k j =
      Real.log S * ∫ t in S / 2..S, ‖gridProduct S k 2 t - 1‖ ^ 2 *
        ∑ l ∈ Finset.range N, ∑ j ∈ J, sampleWeight α S (phaseMesh N l) j t := by
  have hi (l : ℕ) (_ : l ∈ Finset.range N) : IntervalIntegrable
      (fun t => ‖gridProduct S k 2 t - 1‖ ^ 2 *
        ∑ j ∈ J, sampleWeight α S (phaseMesh N l) j t) volume (S / 2) S :=
    ((shifted_square_cont ht k).mul (continuous_finsetSum J
      (fun j _ => sampleWeight_cont α S (phaseMesh N l) j)).continuousOn).intervalIntegrable
  simp_rw [Finset.mul_sum] at hi
  simp_rw [shiftEnergy_identity ht, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum hi, Finset.mul_sum]

theorem mesh_energy_bound {S D : ℝ} {N : ℕ} (ht : 1 < S) (hn : 0 < N)
    (hd : 1 ≤ D) (hN : N ≤ D * Real.log S)
    (α : ℝ) (k : ℕ) (J : Finset ℤ) :
    ∑ l ∈ Finset.range N, ∑ j ∈ J, shiftEnergy α S (phaseMesh N l) k j ≤
      Real.log S * (D^2 * 32 * gridEnergy S k 2) := by
  have ht0 := zero_lt_one.trans ht
  have hc := shifted_square_cont ht0 k
  have hw := continuous_finsetSum (Finset.range N) (fun l _ =>
    continuous_finsetSum J (fun j _ => sampleWeight_cont α S (phaseMesh N l) j))
  have hi := (hc.mul hw.continuousOn).intervalIntegrable (μ := volume)
  rw [mesh_energy_identity ht0]
  have hm := intervalIntegral.integral_mono_on (by linarith : S / 2 ≤ S) hi
    ((continuousOn_const.mul hc : ContinuousOn (fun t => D^2 * 32 * ‖gridProduct S k 2 t - 1‖ ^ 2)
      (uIcc (S / 2) S)).intervalIntegrable)
    (fun t _ => by
      simp only [Pi.mul_apply]
      rw [mul_comm (D^2 * 32)]
      exact mul_le_mul_of_nonneg_left (mesh_weight_sum hn hd hN α t J) (sq_nonneg _))
  simp only [Pi.mul_apply] at hm
  rw [intervalIntegral.integral_const_mul] at hm
  exact mul_le_mul_of_nonneg_left hm (Real.log_pos ht).le


end RiemannResearch.Analysis.FZInterval
