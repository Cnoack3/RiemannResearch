/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotProductTail
import RiemannResearch.Analysis.ConreyBaluyotRealCutoff
import RiemannResearch.Analysis.EulerShiftBlock
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff

/-!
# Pointwise removal of the remote end of the moving tail

Use the common product cutoff X = ⌈8T⌉ N. Each row then ends at M = ⌊X/d⌋,
so M ≥ 8T and T N ≤ M d ≤ 9 T N. We keep the integral correction in
the estimate, summing its cost with a harmonic weight. On the moving
grid the squared error beats every fixed inverse power of the logarithm.
-/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open EulerCorrectedZeta ActualZeroOrdinate

def eulerProductCut (T : ℝ) (N : ℕ) : ℕ := ⌈8 * T⌉₊ * N

theorem norm_dirichletWave (σ t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖dirichletWave σ t n‖ = (n : ℝ) ^ (-σ) := by
  rw [dirichletWave_eq_cpow σ t hn, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
  simp

theorem uncorrected_tail_above_height {T σ t : ℝ} (ht : 2 ≤ T)
    (ha : 1 / 2 ≤ σ) (hb : σ ≤ 1) (hi : T / 2 ≤ t) (hi' : t ≤ T)
    {M : ℕ} (hM : 8 * T ≤ (M : ℝ)) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) - ∑ j ∈ Finset.Icc 1 M, dirichletWave σ t j‖ ≤
      (16 + 2 * (M : ℝ) / T) * (M : ℝ) ^ (-σ) := by
  let z := (σ : ℂ) + (t : ℂ) * I
  have hz : z.re = σ := by simp [z]
  have hzi : z.im = t := by simp [z]
  have ht0 : 0 < T := by linarith
  have hm : 0 < (M : ℝ) := by linarith
  have he := value_error_above_height ht hM (s := z) (hz.symm ▸ ha) (hz.symm ▸ hb)
    (hzi.symm ▸ hi) (hzi.symm ▸ hi')
  rw [hz] at he
  have hd : T / 2 ≤ ‖z - 1‖ := by
    have h := Complex.abs_im_le_norm (z - 1)
    rw [sub_im, one_im, sub_zero, hzi] at h
    exact hi.trans ((le_abs_self _).trans h)
  have hc : ‖(M : ℂ) ^ (1 - z) / (z - 1)‖ ≤ 2 * (M : ℝ) / T * (M : ℝ) ^ (-σ) := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm,
      sub_re, one_re, hz, sub_eq_add_neg, Real.rpow_add hm, Real.rpow_one]
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans
    exact le_of_eq (by ring)
  have heq : zetaApprox M z = (∑ j ∈ Finset.Icc 1 M, dirichletWave σ t j) +
      (M : ℂ) ^ (1 - z) / (z - 1) := by
    rw [zetaApprox_eq M (by linarith)]
    congr 1
    exact Finset.sum_congr rfl fun j hj =>
      (dirichletWave_eq_cpow σ t (Finset.mem_Icc.mp hj).1).symm
  rw [add_mul]
  apply le_trans _ (add_le_add he hc)
  rw [heq]
  simpa only [sub_add_eq_sub_sub, sub_add_cancel] using
    norm_add_le (riemannZeta z - ((∑ j ∈ Finset.Icc 1 M, dirichletWave σ t j) +
      (M : ℂ) ^ (1 - z) / (z - 1))) ((M : ℂ) ^ (1 - z) / (z - 1))

theorem eulerProductCut_bounds {T : ℝ} (ht : 2 ≤ T) {N d : ℕ}
    (hd : 0 < d) (hdN : d ≤ N) :
    let M := eulerProductCut T N / d
    8 * T ≤ (M : ℝ) ∧ T * N ≤ (M : ℝ) * d ∧ (M : ℝ) * d ≤ 9 * T * N := by
  let M := eulerProductCut T N / d
  have ht0 : 0 < T := by linarith
  have hhi : (M : ℝ) * d ≤ (⌈8 * T⌉₊ : ℝ) * N := by
    exact_mod_cast Nat.div_mul_le_self (eulerProductCut T N) d
  have hlo : (⌈8 * T⌉₊ : ℝ) * N ≤ (M : ℝ) * d + d := by
    have h := Nat.div_add_mod' (eulerProductCut T N) d
    have h' := Nat.mod_lt (eulerProductCut T N) hd
    have : eulerProductCut T N ≤ M * d + d := by unfold M; omega
    exact_mod_cast this
  have hd' : (d : ℝ) ≤ N := by exact_mod_cast hdN
  refine ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hd).mpr
    (Nat.mul_le_mul_left _ hdN))), ?_, ?_⟩
  · have hh := (mul_le_mul_of_nonneg_right (Nat.le_ceil (8 * T)) (Nat.cast_nonneg N)).trans hlo
    linarith only [hh, hd', mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N),
      (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · exact hhi.trans (mul_le_mul_of_nonneg_right
      (by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * T), ht]) (Nat.cast_nonneg N))

private theorem row_above_height {T σ t y : ℝ} (ht : 2 ≤ T)
    (ha : 1 / 2 < σ) (hb : σ ≤ 1) (hi : T / 2 ≤ t) (hi' : t ≤ T)
    (hy : 0 < y) {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    ‖(mellinRealCoeff σ y d : ℂ) * dirichletWave σ t d *
      (riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
        ∑ j ∈ Finset.Icc 1 (eulerProductCut T N / d), dirichletWave σ t j)‖ ≤
      (16 + 18 * (N : ℝ) * (d : ℝ)⁻¹) / Real.sqrt (T * N) := by
  let M := eulerProductCut T N / d
  have ht0 : 0 < T := by linarith
  have hn : 1 ≤ N := Nat.le_trans hd hdN
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hm, hlo, hhi⟩ := eulerProductCut_bounds ht hd hdN
  have htn : 1 ≤ T * (N : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) hn'
  have hp : (M : ℝ) ^ (-σ) * (d : ℝ) ^ (-σ) ≤ (Real.sqrt (T * N))⁻¹ := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) hd0.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by positivity)]
    apply (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < T * (N : ℝ)) hlo
      (by linarith : -σ ≤ 0)).trans
    exact Real.rpow_le_rpow_of_exponent_le htn (by linarith)
  have hq : 2 * (M : ℝ) / T ≤ 18 * (N : ℝ) * (d : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ ht0 hd0]
    linarith only [hhi]
  rw [norm_mul, norm_mul, norm_dirichletWave σ t hd]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (norm_mellinRealCoeff_le_one ha hy hd) (by positivity))
    (uncorrected_tail_above_height ht ha.le hb hi hi' hm) (norm_nonneg _) (by positivity)).trans
  rw [one_mul, mul_left_comm, mul_comm ((d : ℝ) ^ (-σ)), div_eq_mul_inv
    (16 + 18 * (N : ℝ) * (d : ℝ)⁻¹)]
  exact mul_le_mul (add_le_add le_rfl hq) hp (by positivity) (by positivity)

/-- Sum of the uncorrected row tails at a common product index. -/
theorem weightedZetaTail_above_height {T σ t y : ℝ} (ht : 2 ≤ T) (hl : 1 ≤ Real.log T)
    (ha : 1 / 2 < σ) (hb : σ ≤ 1) (hi : T / 2 ≤ t) (hi' : t ≤ T)
    (hy : 0 < y) {N : ℕ} (hn : 1 ≤ N) (hnT : (N : ℝ) ≤ T) :
    ‖weightedZetaTail σ y N (eulerProductCut T N) t‖ ≤
      52 * (N : ℝ) * Real.log T / Real.sqrt (T * N) := by
  have ht0 : 0 < T := by linarith
  have hn0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have har : ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ ≤ 1 + Real.log T := by
    have h := (harmonic_le_one_add_log N).trans (add_le_add le_rfl (Real.log_le_log hn0 hnT))
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  unfold weightedZetaTail
  apply (_root_.norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.Icc 1 N) (fun d hd =>
    row_above_height ht ha hb hi hi' hy (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2)).trans
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, ← Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left har hn0.le, mul_le_mul_of_nonneg_left hl hn0.le]

theorem weightedZetaTail_sq_above_height {T σ t y : ℝ} (ht : 2 ≤ T) (hl : 1 ≤ Real.log T)
    (ha : 1 / 2 < σ) (hb : σ ≤ 1) (hi : T / 2 ≤ t) (hi' : t ≤ T)
    (hy : 0 < y) {N : ℕ} (hn : 1 ≤ N) (hnT : (N : ℝ) ≤ T) :
    ‖weightedZetaTail σ y N (eulerProductCut T N) t‖ ^ 2 ≤
      2704 * (N : ℝ) * (Real.log T) ^ 2 / T := by
  have ht0 : 0 < T := by linarith
  have hn0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (weightedZetaTail_above_height ht hl ha hb hi hi' hy hn hnT) 2).trans
  rw [div_pow, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by field_simp; ring)

/-- The remote tail is the exact difference between the actual product and
the finite Euler product sum, for the clipped integer length. -/
def gridRemote (T : ℝ) (k j : ℕ) (t : ℝ) : ℂ :=
  weightedZetaTail (movingSigma T k) (movingScale T j) (movingLength T j)
    (eulerProductCut T (movingLength T j)) t

/-- All logarithmic savings hold simultaneously over the entire grid for
each fixed pair of parameters. This bound is pointwise in the height. -/
theorem gridRemote_sq_log_saving {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ k j : ℕ, 2 ≤ j → j ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ∀ t ∈ Icc (T / 2) T,
        ‖gridRemote T k j t‖ ^ 2 * (Real.log T) ^ A ≤ 2704 * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    movingLength_bounds hB, eventually_movingClip_short hB (2 + A + 2 * B),
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
      with T ht hl hlen hclip hcap
  intro k j hj hjk hbk t hi
  have hk := hj.trans hjk
  have hjb := ((Nat.cast_le (α := ℝ)).mpr hjk).trans hbk
  have ht0 : 0 < T := by linarith
  have hl0 : 0 < Real.log T := by linarith
  have hk0 : 0 < k := by omega
  obtain ⟨hy, hn, _, hnT⟩ := hlen j hj hjb
  rw [← mul_div_assoc] at hcap
  have hq := (div_le_div_of_nonneg_right hbk hl0.le).trans hcap
  have ha : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have hb : movingSigma T k ≤ 1 := by unfold movingSigma; linarith only [hq]
  have hh := weightedZetaTail_sq_above_height ht hl ha hb hi.1 hi.2
    (by linarith only [hy] : 0 < movingScale T j) hn hnT
  have hc : (movingLength T j : ℝ) * (Real.log T) ^ (2 + A + 2 * B) ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show movingLength T j ≤ movingClip T j from
      min_le_right _ _)) (by positivity)).trans (hclip j hj hjb)
  rw [Real.rpow_add hl0, Real.rpow_add hl0, Real.rpow_two] at hc
  have he : Real.exp (2 * (k : ℝ)) ≤ (Real.log T) ^ (2 * B) := by
    rw [Real.rpow_def_of_pos hl0, Real.exp_le_exp]
    linarith only [hbk]
  have hmul := mul_le_mul_of_nonneg_left he (show
      0 ≤ (movingLength T j : ℝ) * ((Real.log T) ^ 2 * (Real.log T) ^ A) by positivity)
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (Real.log T) ^ A)).trans
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_div_iff₀ ht0 (Real.exp_pos _)]
  linarith only [hc, hmul]

def movingRemote (T : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  weightedZetaTail (movingSigma T k) (movingScale T k) (movingLength T k)
    (eulerProductCut T (movingLength T k)) t

/-- All logarithmic savings hold simultaneously over the entire grid for
each fixed pair of parameters. This bound is pointwise in the height. -/
theorem movingRemote_sq_log_saving {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ∀ t ∈ Icc (T / 2) T,
        ‖movingRemote T k t‖ ^ 2 * (Real.log T) ^ A ≤ 2704 * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [gridRemote_sq_log_saving hB A] with T hT
  exact fun k hk hb => hT k k hk le_rfl hb

end RiemannResearch.Analysis.ConreyBaluyot
