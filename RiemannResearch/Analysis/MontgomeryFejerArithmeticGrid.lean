/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryIntervalIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An absolute finite frequency enclosure of the actual Fejér energy

For the finite list of zeta-zero occurrences at height `T`, average the
raw Cauchy form factor at the differences of two equally spaced frequency
grids. Each ordered pair of grid nodes has positive weight `1 / M²`. The
finite average majorizes the continuous triangular average, with an explicit
error in units of ordered pairs. The sinc factorization in `FejerFrequencyGrid`
accounts for the portions of the two frequency cells around their centers.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.MontgomeryFormFactor

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPoisson FejerFrequencyGrid

/-- Gap of adjacent grid frequencies in the unnormalized phase variable. -/
def fejerArithmeticGridStep (T R : ℝ) (M : ℕ) : ℝ := R * Real.log T / (M : ℝ)

/-- Average of the raw actual form factor at the differences of `M` grid centers.
The zero tap has multiplicity `M`. Each signed nonzero tap `l` has
multiplicity `M - |l|`. -/
def fejerArithmeticGridEnergy (T R : ℝ) (M : ℕ) : ℝ :=
  (∑ p : Fin M × Fin M, (pairSum (copyOrdinate T)
    ((((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) * fejerArithmeticGridStep T R M)).re) / (M : ℝ)^2

/-- Exact regrouping by zero pairs. Heights and analytic multiplicities are retained. -/
theorem fejerArithmeticGridEnergy_eq_kernelEnergy (T R : ℝ) (M : ℕ) :
    fejerArithmeticGridEnergy T R M = kernelEnergy (copyOrdinate T) (fun d =>
      cauchyWeight d * gridKernel M (fejerArithmeticGridStep T R M * d / 2)) := by
  classical
  let t := copyOrdinate T
  let h := fejerArithmeticGridStep T R M
  let term (p : Fin M × Fin M) (q : Copies T × Copies T) :=
    cauchyWeight (t q.1 - t q.2) *
      Real.cos (((((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) * h) * (t q.1 - t q.2))
  have taps (p : Fin M × Fin M) :
      (pairSum t ((((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) * h)).re =
        ∑ q : Copies T × Copies T, term p q := by
    rw [pairSum_re_cos, Fintype.sum_prod_type]
  have pairs (q : Copies T × Copies T) :
      (∑ p : Fin M × Fin M, term p q) / (M : ℝ)^2 =
        cauchyWeight (t q.1 - t q.2) * gridKernel M (h * (t q.1 - t q.2) / 2) := by
    rw [gridKernel_eq_cosAverage, Fintype.sum_prod_type, ← mul_div_assoc]
    apply congrArg (fun z : ℝ => z / (M : ℝ)^2)
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [term]
    rw [show ((((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * h) * (t q.1 - t q.2) =
      (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (2 * (h * (t q.1 - t q.2) / 2)) by ring]
  change (∑ p : Fin M × Fin M, (pairSum t
    ((((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) * h)).re) / (M : ℝ)^2 = _
  simp_rw [taps]
  rw [Finset.sum_comm]
  calc
    _ = ∑ q : Copies T × Copies T, (∑ p : Fin M × Fin M, term p q) / (M : ℝ)^2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      simp only [div_eq_mul_inv]
    _ = ∑ q : Copies T × Copies T,
        cauchyWeight (t q.1 - t q.2) * gridKernel M (h * (t q.1 - t q.2) / 2) :=
      Finset.sum_congr rfl (fun q _ => pairs q)
    _ = _ := by simp only [Fintype.sum_prod_type, kernelEnergy, t, h]

/-- The grid surplus is nonnegative. Its absolute size is controlled by the
number of distinct occurrence indices and the square of the physical mesh width. -/
theorem fejerArithmeticGridEnergy_surplus {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) :
    let y := fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R
    0 ≤ y ∧ y ≤ (Ncount 0 T : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ) *
      (fejerArithmeticGridStep T R M)^2 / 3 := by
  classical
  let h := fejerArithmeticGridStep T R M
  let t := copyOrdinate T
  let err (d : ℝ) := cauchyWeight d *
    (gridKernel M (h * d / 2) - sincSquared R (Real.log T * d))
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hD : 0 < T * Real.log T / (2 * Real.pi) :=
    div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have hc : (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R =
      kernelEnergy t (fun d => cauchyWeight d * sincSquared R (Real.log T * d)) := by
    rw [fejerFormFactor_eq_kernelEnergy T hR]
    rw [mul_comm (T * Real.log T / (2 * Real.pi)), div_mul_cancel₀ _ hD.ne']
  have hs (d : ℝ) :
      (M : ℝ) * (h * d / 2) = R * (Real.log T * d) / 2 := by
    dsimp [h, fejerArithmeticGridStep]
    field_simp [hMr]
    <;> ring
  have pointwise (d : ℝ) : 0 ≤ err d ∧ err d ≤ h^2 / 3 := by
    have hk := gridKernel_sub_sinc_sq_bounds M hM (h * d / 2)
    rw [hs d] at hk
    have hw : 0 ≤ cauchyWeight d := by unfold cauchyWeight; positivity
    have hw' : cauchyWeight d * d^2 ≤ 4 := by
      unfold cauchyWeight
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 + d ^ 2)]
      nlinarith
    refine ⟨mul_nonneg hw hk.1, ?_⟩
    calc
      err d ≤ cauchyWeight d * ((h*d/2)^2/3) := mul_le_mul_of_nonneg_left hk.2 hw
      _ = (h^2/12) * (cauchyWeight d * d^2) := by ring
      _ ≤ (h^2/12) * 4 := mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by ring
  have ez : err 0 = 0 := by
    have hk := gridKernel_sub_sinc_sq_bounds M hM (0 : ℝ)
    simp only [mul_zero, Real.sinc_zero, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at hk
    simp [err, sincSquared, show gridKernel M 0 = 1 by linarith only [hk.1, hk.2]]
  have he : fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R =
        ∑ i : Copies T, ∑ j : Copies T, err (t i - t j) := by
    rw [hc, fejerArithmeticGridEnergy_eq_kernelEnergy, kernelEnergy, kernelEnergy]
    simp only [err, t, h, mul_sub, Finset.sum_sub_distrib]
  have row (i : Copies T) : (∑ j : Copies T, err (t i - t j)) ≤
      ((Ncount 0 T - 1 : ℕ) : ℝ) * (h^2/3) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), sub_self, ez, add_zero]
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, h^2 / 3 :=
        Finset.sum_le_sum fun j _ => (pointwise (t i - t j)).2
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, card_copies, nsmul_eq_mul]
  dsimp only
  rw [he]
  refine ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (pointwise _).1)), ?_⟩
  calc
    _ ≤ ∑ _i : Copies T, ((Ncount 0 T - 1 : ℕ) : ℝ) * (h^2/3) :=
      Finset.sum_le_sum fun i _ => row i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, h]
      ring

/-- At a fixed positive height and radius, a strict upper threshold for the
continuous average is attained on some finite mesh. -/
theorem exists_fejerArithmeticGridEnergy_lt_iff {T R U : ℝ} (hT : 1 < T) (hR : 0 < R) :
    (∃ M : ℕ, 0 < M ∧ fejerArithmeticGridEnergy T R M < U) ↔
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R < U := by
  constructor
  · rintro ⟨M, hM, he⟩
    have h := (fejerArithmeticGridEnergy_surplus hT hR hM).1
    linarith only [he, h]
  · intro hu
    have hstep : Tendsto (fejerArithmeticGridStep T R) atTop (𝓝 0) := by
      have hi : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      change Tendsto (fun M : ℕ => R * Real.log T / (M : ℝ)) atTop (𝓝 0)
      simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul (R * Real.log T)
    have hbudget : Tendsto (fun M : ℕ => (Ncount 0 T : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ) *
        (fejerArithmeticGridStep T R M)^2 / 3) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] using
        (((hstep.pow 2).const_mul ((Ncount 0 T : ℝ) * ((Ncount 0 T - 1 : ℕ) : ℝ))).div_const (3 : ℝ))
    obtain ⟨M, hM, hm⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (hbudget.eventually (gt_mem_nhds (sub_pos.mpr hu)))).exists
    refine ⟨M, hM, ?_⟩
    have hb := (fejerArithmeticGridEnergy_surplus hT hR hM).2
    linarith only [hb, hm]

/-- Absolute-pair arithmetic certificate with an independent upper bound
for each tap. All finite weights in the upper bound are positive. -/
theorem criticalLine_of_fejerArithmeticGrid_tap_bounds {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) (upper : Fin M × Fin M → ℝ)
    (htap : ∀ p : Fin M × Fin M, (pairSum (copyOrdinate T)
      ((((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) * fejerArithmeticGridStep T R M)).re ≤ upper p)
    (hupper : (∑ p : Fin M × Fin M, upper p) / (M : ℝ)^2 < (analyticPairCount T : ℝ) + 2) :
    ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  have hu : fejerArithmeticGridEnergy T R M ≤ (∑ p : Fin M × Fin M, upper p) / (M : ℝ)^2 :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => htap p) (sq_nonneg _)
  apply (fejer_critical_line_iff hT).mp
  exact ⟨R, hR, (exists_fejerArithmeticGridEnergy_lt_iff hT hR).mp ⟨M, hM, hu.trans_lt hupper⟩⟩

/-- A cofinal family of finite positive grids below the analytic diagonal
plus two is equivalent to RH, with no simplicity assumption. -/
theorem cofinal_fejerArithmeticGrid_lt_two_iff_RH :
    (∀ H : ℝ, ∃ T R : ℝ, ∃ M : ℕ, H ≤ T ∧ 1 < T ∧ 0 < R ∧ 0 < M ∧
      fejerArithmeticGridEnergy T R M < (analyticPairCount T : ℝ) + 2) ↔ RiemannHypothesis := by
  rw [← cofinal_fejer_critical_line_iff_RH]
  constructor
  · intro h H
    obtain ⟨T, R, M, hHT, hT, hR, hM, he⟩ := h H
    exact ⟨T, R, hHT, hT, hR, (exists_fejerArithmeticGridEnergy_lt_iff hT hR).mp ⟨M, hM, he⟩⟩
  · intro h H
    obtain ⟨T, R, hHT, hT, hR, he⟩ := h H
    obtain ⟨M, hM, hgrid⟩ := (exists_fejerArithmeticGridEnergy_lt_iff hT hR).mpr he
    exact ⟨T, R, M, hHT, hT, hR, hM, hgrid⟩

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejerArithmeticGridEnergy_eq_kernelEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejerArithmeticGridEnergy_eq_kernelEnergy

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejerArithmeticGridEnergy_surplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejerArithmeticGridEnergy_surplus

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.criticalLine_of_fejerArithmeticGrid_tap_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms criticalLine_of_fejerArithmeticGrid_tap_bounds

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.cofinal_fejerArithmeticGrid_lt_two_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_fejerArithmeticGrid_lt_two_iff_RH

end RiemannResearch.Analysis.MontgomeryFormFactor
