import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small-width expansion of the stationary sine void

The Fredholm series is the stationary sine void used in the signed contour
comparison, with the determinant convention in Ben Arous and Bourgade,
https://courant.nyu.edu/~bourgade/papers/ExtremeGaps.pdf, §1. A Schur complement at the first point
turns the remaining entries into the translated reduced Palm kernel.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open RiemannResearch.RH.Pareto.ResidueMellin
open SinePalmGapBlockSieve

@[simp] theorem sineWindowCoefficient_zero (q : ℝ) : sineWindowCoefficient q 0 = 1 := by
  let B := univ.pi fun _ : Fin 0 => Ioc (0 : ℝ) q
  have hB : (volume B).toReal = 1 := by
    simp [B, Real.volume_pi_Ioc]
  have hd (x : Fin 0 → ℝ) : (stationarySineGram x).det = 1 := by simp
  change (∫ x in B, (stationarySineGram x).det) / ((0 : ℕ).factorial : ℝ) = 1
  simp_rw [hd]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  change (volume B).toReal / ((0 : ℕ).factorial : ℝ) = 1
  rw [hB]
  norm_num

theorem sineWindowCoefficient_one {q : ℝ} (hq : 0 ≤ q) : sineWindowCoefficient q 1 = q := by
  let B := univ.pi fun _ : Fin 1 => Ioc (0 : ℝ) q
  have hB : (volume B).toReal = q := by
    simpa [B] using Real.volume_pi_Ioc_toReal (a := fun _ : Fin 1 => (0 : ℝ))
      (b := fun _ => q) (fun _ => hq)
  have hd (x : Fin 1 → ℝ) : (stationarySineGram x).det = 1 := by
    rw [Matrix.det_fin_one]
    simp [stationarySineGram]
  change (∫ x in B, (stationarySineGram x).det) / ((1 : ℕ).factorial : ℝ) = q
  simp_rw [hd]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  change (volume B).toReal / ((1 : ℕ).factorial : ℝ) = q
  rw [hB]
  norm_num

set_option maxHeartbeats 1000000 in
/-- A stationary sine Gram determinant is a reduced Palm determinant after
anchoring at any one point. Here the first coordinate is the anchor. -/
theorem stationarySineGram_det_succ {k : ℕ} (x : Fin (k + 1) → ℝ) :
    (stationarySineGram x).det =
      (Matrix.of (fun i j : Fin k =>
        reducedSineKernel (x i.succ - x 0) (x j.succ - x 0))).det := by
  let a (i : Fin k) := Real.sinc (Real.pi * (x i.succ - x 0))
  let B : Matrix Unit (Fin k) ℝ := Matrix.replicateRow Unit a
  let C : Matrix (Fin k) Unit ℝ := Matrix.replicateCol Unit a
  let D : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of (fun i j => Real.sinc (Real.pi * (x i.succ - x j.succ)))
  let e : Unit ⊕ Fin k ≃ Fin (k + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) (fun i => Sum.inr i)
      left_inv := by rintro (⟨⟩ | i) <;> rfl
      right_inv := by intro i; cases i using Fin.cases <;> rfl }
  have hM : Matrix.reindex e.symm e.symm (stationarySineGram x) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B C D := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · change Real.sinc (Real.pi * (x 0 - x 0)) = (1 : Matrix Unit Unit ℝ) () ()
      simp
    · change Real.sinc (Real.pi * (x 0 - x j.succ)) = a j
      rw [show Real.pi * (x 0 - x j.succ) = -(Real.pi * (x j.succ - x 0)) by ring,
        Real.sinc_neg]
    · rfl
    · rfl
  have hS : D - C * B = Matrix.of (fun i j : Fin k =>
      reducedSineKernel (x i.succ - x 0) (x j.succ - x 0)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, C, B,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, D, Matrix.of_apply,
      reducedSineKernel, a]
    rw [show x i.succ - x 0 - (x j.succ - x 0) = x i.succ - x j.succ by ring]
  let : Invertible (1 : Matrix Unit Unit ℝ) := ⟨1, by simp, by simp⟩
  rw [← Matrix.det_reindex_self e.symm (stationarySineGram x), hM, Matrix.det_fromBlocks₁₁]
  change (1 : Matrix Unit Unit ℝ).det * (D - C * (1 : Matrix Unit Unit ℝ) * B).det = _
  rw [Matrix.det_one, one_mul, Matrix.mul_one, hS]

private theorem sineWindowCoefficient_succ_le {q : ℝ} (hq : 0 < q) (k : ℕ) :
    sineWindowCoefficient q (k + 1) ≤
      (q * ((Real.pi ^ 2 / 3) * q ^ 3) ^ k) / (k + 1).factorial := by
  let B := univ.pi fun _ : Fin (k + 1) => Ioc (0 : ℝ) q
  let C := Real.pi ^ 2 / 3
  let M := (C * q ^ 2) ^ k
  have hv : (volume B).toReal = q ^ (k + 1) := by
    simpa [B] using Real.volume_pi_Ioc_toReal (a := fun _ : Fin (k + 1) => (0 : ℝ))
      (b := fun _ => q) (fun _ => hq.le)
  have hm : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  have hi : IntegrableOn (fun _ : Fin (k + 1) → ℝ => M) B :=
    integrableOn_const (by simp [B, Real.volume_pi_Ioc])
  have hd : ∀ᵐ x ∂(volume.restrict B), ‖(stationarySineGram x).det‖ ≤ M := by
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (stationarySineGram_det_bounds x).1,
      stationarySineGram_det_succ]
    apply reduced_det_le_abs_box_power hq
    intro i
    have hi := hx i.succ (mem_univ _)
    have h0 := hx 0 (mem_univ _)
    exact abs_le.mpr ⟨by linarith [hi.1, h0.2], by linarith [hi.2, h0.1]⟩
  have h := norm_integral_le_of_norm_le (μ := volume.restrict B)
    (f := fun x => (stationarySineGram x).det) hi hd
  rw [setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at h
  change |∫ x in B, (stationarySineGram x).det| ≤ (volume B).toReal * M at h
  rw [hv] at h
  unfold sineWindowCoefficient
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (le_abs_self _).trans (h.trans_eq ?_)
  change q ^ (k + 1) * (C * q ^ 2) ^ k = q * (C * q ^ 3) ^ k
  rw [pow_succ q, mul_comm (q ^ k) q, mul_assoc, ← mul_pow]
  congr 2
  ring

/-- At small width the stationary sine void differs from its intensity line
by a quartic error. The constant is uniform on the indicated interval. -/
theorem sineFredholmVoid_sub_linear_bound {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    |sineFredholmVoid q - (1 - q)| ≤
      (Real.pi ^ 2 / 3) * Real.exp (Real.pi ^ 2 / 3) * q ^ 4 := by
  let C := Real.pi ^ 2 / 3
  let a (k : ℕ) := (-1 : ℝ)^k * sineWindowCoefficient q k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : Summable a := by
    apply (NormedSpace.expSeries_div_hasSum_exp q).summable.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs]
    simp only [a, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sineWindowCoefficient_bounds hq.le k).1]
    exact (sineWindowCoefficient_bounds hq.le k).2
  have htail : Summable (fun k => a (k + 2)) := (summable_nat_add_iff 2).mpr hs
  have hg := (NormedSpace.expSeries_div_hasSum_exp C).mul_left (C * q ^ 4)
  have hdom (k : ℕ) : ‖a (k + 2)‖ ≤ (C * q ^ 4) * (C ^ k / k.factorial) := by
    rw [Real.norm_eq_abs]
    simp only [a, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sineWindowCoefficient_bounds hq.le (k + 2)).1]
    refine (sineWindowCoefficient_succ_le hq (k + 1)).trans ?_
    change (q * (C * q ^ 3) ^ (k + 1)) / ((k + 2).factorial : ℝ) ≤ _
    have he : q * (C * q ^ 3) ^ (k + 1) =
        ((C * q ^ 4) * C ^ k) * (q ^ 3) ^ k := by
      rw [pow_succ, mul_pow]
      ring
    rw [he]
    have hp : (q ^ 3) ^ k ≤ 1 := pow_le_one₀ (pow_nonneg hq.le 3) (pow_le_one₀ hq.le hq₁)
    have hn := mul_le_of_le_one_right (show 0 ≤ (C * q ^ 4) * C ^ k by positivity) hp
    exact (div_le_div₀ (by positivity) hn (by positivity)
      (Nat.cast_le.mpr (Nat.factorial_le (show k ≤ k + 2 by omega)))).trans_eq (by ring)
  have hb := (norm_tsum_le_tsum_norm htail.norm).trans
    (htail.norm.tsum_le_tsum hdom hg.summable)
  rw [hg.tsum_eq, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs] at hb
  have h01 : (∑ k ∈ Finset.range 2, a k) = 1 - q := by
    simp [Finset.sum_range_succ, a, sineWindowCoefficient_one hq.le, sub_eq_add_neg]
  have he : sineFredholmVoid q - (1 - q) = ∑' k, a (k + 2) := by
    change (∑' k, a k) - (1 - q) = _
    rw [← hs.sum_add_tsum_nat_add 2, h01]
    ring
  rw [he]
  exact hb.trans_eq (by dsimp [C]; ring)

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.stationarySineGram_det_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stationarySineGram_det_succ

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.sineFredholmVoid_sub_linear_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sineFredholmVoid_sub_linear_bound

end RiemannResearch.Analysis.PrimeCountingWindow
