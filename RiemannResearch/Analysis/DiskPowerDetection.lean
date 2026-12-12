import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One-sided power detection on the closed disk

The triangular sum has no zero frequency. The identity for its constant
completion keeps the radial defect, including when the point is on the circle.
Modulating by 1 + cos makes every coefficient nonnegative and selects one
boundary point without a separation or a simplicity hypothesis.

The modulation follows Kadiri, Ng and Wong, *The least prime ideal in the
Chebotarev density theorem* (2019), Theorem 2.2, doi:10.1090/proc/14384.
Here the proof is algebraic, for finite multisets. Retaining the unshifted
boundary kernel also on the upper side gives the constant 1/4 below.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.DiskPowerDetection

def triangle (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range L, ∑ m ∈ Finset.range j, f (m+1)

def kernel (L : ℕ) (z : ℂ) : ℝ :=
  (L : ℝ) + 2 * triangle L (fun m => (z^m).re)

def chain (z : ℂ) (j : ℕ) : ℂ := ∑ m ∈ Finset.range j, z^m

theorem chain_succ (z : ℂ) (j : ℕ) : chain z (j+1) = 1 + z * chain z j := by
  simp only [chain, Finset.sum_range_succ', pow_zero, pow_succ', Finset.mul_sum]
  ring

/-- Exact sum of squares. Off the circle the second term must be retained. -/
theorem kernel_identity (z : ℂ) (L : ℕ) :
    kernel L z = ‖chain z L‖^2 +
      (1 - ‖z‖^2) * ∑ j ∈ Finset.range L, ‖chain z j‖^2 := by
  induction L with
  | zero => simp [kernel, triangle, chain]
  | succ j ih =>
    have hs : kernel (j+1) z = kernel j z + 1 + 2 * (z * chain z j).re := by
      unfold kernel triangle
      rw [Finset.sum_range_succ]
      have ha : (z * chain z j).re = ∑ m ∈ Finset.range j, (z^(m+1)).re := by
        simp only [chain, Finset.mul_sum, Complex.re_sum, pow_succ' z]
      rw [ha, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs, ih, Finset.sum_range_succ, chain_succ]
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
      map_one, one_mul, Complex.conj_re]
    ring

theorem kernel_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) : 0 ≤ kernel L z := by
  rw [kernel_identity]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith [norm_nonneg z])
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

@[simp] theorem kernel_one (L : ℕ) : kernel L 1 = (L:ℝ)^2 := by
  simp [kernel_identity, chain]

theorem triangle_const (L : ℕ) (c : ℝ) :
    triangle L (fun _ => c) = (L:ℝ) * ((L:ℝ)-1) / 2 * c := by
  induction L with
  | zero => simp [triangle]
  | succ L ih =>
    unfold triangle at ih ⊢
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

def modulated (L : ℕ) (w z : ℂ) : ℝ :=
  2 * kernel L z + kernel L (w*z) + kernel L (conj w*z)

theorem modulated_identity (L : ℕ) (w z : ℂ) :
    modulated L w z = 4 * (L:ℝ) +
      4 * triangle L (fun m => (1 + (w^m).re) * (z^m).re) := by
  have h (m : ℕ) : (1 + (w^m).re) * (z^m).re =
      (z^m).re + ((w*z)^m).re / 2 + ((conj w*z)^m).re / 2 := by
    rw [mul_pow, mul_pow, ← map_pow]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold modulated kernel triangle
  simp only [h, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  ring

variable {ι : Type*} [Fintype ι]

theorem total_identity (L : ℕ) (w : ℂ) (z : ι → ℂ) :
    ∑ i, modulated L w (z i) = 4 * (L:ℝ) * Fintype.card ι +
      4 * triangle L (fun m => (1 + (w^m).re) * ∑ i, (z i ^ m).re) := by
  simp only [modulated_identity, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, triangle]
  rw [mul_comm (Fintype.card ι : ℝ), Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- A single point on the unit circle supplies the full square. -/
theorem peak_lower (L : ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (i : ι) (hi : ‖z i‖ = 1) :
    (L:ℝ)^2 + 2 * kernel L (z i) ≤ ∑ j, modulated L (z i) (z j) := by
  have hp (j : ι) : 0 ≤ 2 * kernel L (z j) + kernel L (z i * z j) := by
    exact add_nonneg (mul_nonneg (by norm_num) (kernel_nonneg (hz j) L))
      (kernel_nonneg (by rw [norm_mul, hi, one_mul]; exact hz j) L)
  have hq (j : ι) : 0 ≤ kernel L (conj (z i) * z j) := by
    apply kernel_nonneg
    rw [norm_mul, Complex.norm_conj, hi, one_mul]
    exact hz j
  have he : conj (z i) * z i = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hi]
    norm_num
  calc
    _ = kernel L (conj (z i) * z i) + 2 * kernel L (z i) := by rw [he, kernel_one]
    _ ≤ modulated L (z i) (z i) := by
      have hn : 0 ≤ kernel L (z i * z i) := kernel_nonneg (by rw [norm_mul, hi, one_mul]) L
      unfold modulated
      linarith only [hn]
    _ ≤ _ := Finset.single_le_sum (f := fun j => modulated L (z i) (z j))
      (fun j _ => add_nonneg (hp j) (hq j)) (Finset.mem_univ i)

/-- A one-sided upper envelope must pay this amount. Negative real parts
are unrestricted. No independence or phase spacing is required. -/
theorem envelope_cost (L : ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (i : ι) (hi : ‖z i‖ = 1) (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m)
    (h : ∀ m : ℕ, 0 < m → m < L → (∑ j, (z j ^ m).re) ≤ b m) :
    (L:ℝ)^2 ≤ 4 * (L:ℝ) * Fintype.card ι + 8 * triangle L b := by
  have he := peak_lower L z hz i hi
  rw [total_identity] at he
  have ht : triangle L (fun m => (1 + (z i ^ m).re) * ∑ j, (z j ^ m).re) ≤
      2 * triangle L b := by
    unfold triangle
    conv_rhs => simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have hj' := Finset.mem_range.mp hj
    have ha := Complex.abs_re_le_norm (z i ^ (m+1))
    rw [norm_pow, hi, one_pow] at ha
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    exact (mul_le_mul_of_nonneg_left (h _ (Nat.succ_pos m)
      (lt_of_le_of_lt hm' hj')) (by linarith only [hl] : 0 ≤ 1 + (z i ^ (m+1)).re)).trans
      (mul_le_mul_of_nonneg_right (show 1 + (z i ^ (m+1)).re ≤ 2 by linarith only [hu]) (hb _))
  linarith only [he,ht,kernel_nonneg (hz i) L]

/-- Retain the unshifted boundary contribution on both sides. -/
theorem constant_cost (L : ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (i : ι) (hi : ‖z i‖ = 1) {c : ℝ} (hc : c ≤ 1)
    (h : ∀ m : ℕ, 0 < m → m < L → (∑ j, (z j ^ m).re) ≤ c) :
    (L:ℝ)^2 ≤ 4 * (L:ℝ) * Fintype.card ι + 2 * c * L * ((L:ℝ)-2) := by
  have he := peak_lower L z hz i hi
  rw [total_identity] at he
  have ht : triangle L (fun m => (1 + (z i ^ m).re) * ∑ j, (z j ^ m).re) ≤
      triangle L (fun m => (1 + (z i ^ m).re) * c) := by
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => ?_
    have ha := Complex.abs_re_le_norm (z i ^ (m+1))
    rw [norm_pow, hi, one_pow] at ha
    exact mul_le_mul_of_nonneg_left (h (m+1) (Nat.succ_pos m)
      (lt_of_le_of_lt (Finset.mem_range.mp hm) (Finset.mem_range.mp hj)))
      (by linarith only [(abs_le.mp ha).1])
  have hm : triangle L (fun m => (1 + (z i ^ m).re) * c) =
      (triangle L (fun _ => 1) + triangle L (fun m => (z i ^ m).re)) * c := by
    simp only [triangle, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [hm, triangle_const] at ht
  have hd := mul_nonneg (sub_nonneg.mpr hc) (kernel_nonneg (hz i) L)
  unfold kernel at he hd
  linarith only [he,ht,hd]

theorem one_sided_peak (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (i : ι) (hi : ‖z i‖ = 1) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 8 * Fintype.card ι ∧
      1 / 4 < ∑ j, (z j ^ m).re := by
  by_contra! h
  have he := constant_cost (8 * Fintype.card ι + 1) z hz i hi
    (show (1:ℝ) / 4 ≤ 1 by norm_num) (fun m hm hl => h m hm (Nat.le_of_lt_succ hl))
  push_cast at he
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

end RiemannResearch.Analysis.DiskPowerDetection
