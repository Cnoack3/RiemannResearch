/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryIntervalIdentity
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.ActualZeroCountUpper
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

/-- Exact grid surplus, with all ordered occurrence pairs retained. -/
theorem fejerArithmeticGridEnergy_surplus_eq {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    (M : ℕ) :
    fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R =
      kernelEnergy (copyOrdinate T) (fun d => cauchyWeight d *
        (gridKernel M (fejerArithmeticGridStep T R M * d / 2) -
          sincSquared R (Real.log T * d))) := by
  have hD : (T * Real.log T / (2 * Real.pi)) ≠ 0 := ne_of_gt
    (div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity))
  rw [fejerFormFactor_eq_kernelEnergy T hR, mul_comm (T * Real.log T / (2 * Real.pi)),
    div_mul_cancel₀ _ hD, fejerArithmeticGridEnergy_eq_kernelEnergy]
  simp only [kernelEnergy, mul_sub, Finset.sum_sub_distrib]

private theorem fejerArithmeticGrid_argument_le_one {T R : ℝ} (hT : 1 < T)
    (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (hmesh : R * Real.log T * T / 2 ≤ (M : ℝ)) (i j : Copies T) :
    |fejerArithmeticGridStep T R M * (copyOrdinate T i - copyOrdinate T j) / 2| ≤ 1 := by
  have hi := mem_cutoff.mp i.1.property
  have hj := mem_cutoff.mp j.1.property
  have hi0 : 0 < copyOrdinate T i := hi.2.1
  have hiT : copyOrdinate T i ≤ T := hi.2.2
  have hj0 : 0 < copyOrdinate T j := hj.2.1
  have hjT : copyOrdinate T j ≤ T := hj.2.2
  have hd : |copyOrdinate T i - copyOrdinate T j| ≤ T := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hh : 0 ≤ fejerArithmeticGridStep T R M := by
    unfold fejerArithmeticGridStep
    exact (div_pos (mul_pos hR (Real.log_pos hT)) hm).le
  calc
    _ = fejerArithmeticGridStep T R M * |copyOrdinate T i - copyOrdinate T j| / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ fejerArithmeticGridStep T R M * T / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hh) (by norm_num)
    _ = (R * Real.log T * T / 2) / (M : ℝ) := by unfold fejerArithmeticGridStep; ring
    _ ≤ 1 := (div_le_one hm).mpr hmesh

/-- Sharpened surplus before discarding its sine factor. The bandwidth is
`R * log T`; the mesh hypothesis puts every half-cell phase in `[-1,1]`.
Source: user-provided argument, December 3, 2026. -/
theorem fejerArithmeticGridEnergy_surplus_sin {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) (hmesh : R * Real.log T * T / 2 ≤ (M : ℝ)) :
    let y := fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R
    0 ≤ y ∧ y ≤ (12 / (25 * (M : ℝ)^2)) *
      kernelEnergy (copyOrdinate T) (fun d => cauchyWeight d *
        Real.sin (R * Real.log T * d / 2)^2) := by
  classical
  dsimp only
  refine ⟨(fejerArithmeticGridEnergy_surplus hT hR hM).1, ?_⟩
  rw [fejerArithmeticGridEnergy_surplus_eq hT hR]
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hs (d : ℝ) : (M : ℝ) * (fejerArithmeticGridStep T R M * d / 2) =
      R * Real.log T * d / 2 := by
    unfold fejerArithmeticGridStep
    field_simp [hm]
    <;> ring
  simp only [kernelEnergy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hk := (gridKernel_sub_sinc_sq_sin_bounds M hM _
    (fejerArithmeticGrid_argument_le_one hT hR hM hmesh i j)).2
  rw [hs] at hk
  have hw : 0 ≤ cauchyWeight (copyOrdinate T i - copyOrdinate T j) := by
    unfold cauchyWeight
    positivity
  rw [show R * Real.log T * (copyOrdinate T i - copyOrdinate T j) / 2 =
    R * (Real.log T * (copyOrdinate T i - copyOrdinate T j)) / 2 by ring] at hk
  rw [show R * Real.log T * (copyOrdinate T i - copyOrdinate T j) / 2 =
    R * (Real.log T * (copyOrdinate T i - copyOrdinate T j)) / 2 by ring]
  simp only [sincSquared]
  convert mul_le_mul_of_nonneg_left hk hw using 1 <;> ring

/-- The requested raw zero-frequency Cauchy bound. All diagonal and tied
occurrences have exactly zero surplus; no simplicity assumption is used. -/
theorem fejerArithmeticGridEnergy_surplus_cauchy {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) (hmesh : R * Real.log T * T / 2 ≤ (M : ℝ)) :
    let y := fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R
    0 ≤ y ∧ y ≤ (12 / (25 * (M : ℝ)^2)) * (pairSum (copyOrdinate T) 0).re := by
  have hs := fejerArithmeticGridEnergy_surplus_sin hT hR hM hmesh
  refine ⟨hs.1, hs.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pairSum_re_cos]
  simp only [zero_mul, Real.cos_zero, mul_one, kernelEnergy]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hw : 0 ≤ cauchyWeight (copyOrdinate T i - copyOrdinate T j) := by
    unfold cauchyWeight
    positivity
  apply mul_le_of_le_one_right hw
  nlinarith only [Real.sin_sq_add_cos_sq (R * Real.log T * (copyOrdinate T i - copyOrdinate T j) / 2),
    sq_nonneg (Real.cos (R * Real.log T * (copyOrdinate T i - copyOrdinate T j) / 2))]

/-- Keeping the oscillation gives a stronger two-tap surplus budget. -/
theorem fejerArithmeticGridEnergy_surplus_two_taps {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) (hmesh : R * Real.log T * T / 2 ≤ (M : ℝ)) :
    fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤
      (6 / (25 * (M : ℝ)^2)) *
        ((pairSum (copyOrdinate T) 0).re - (pairSum (copyOrdinate T) (R * Real.log T)).re) := by
  have hs (d : ℝ) : Real.sin (R * Real.log T * d / 2)^2 =
      (1 - Real.cos (R * Real.log T * d)) / 2 := by
    have h := Real.cos_two_mul (R * Real.log T * d / 2)
    have h' := Real.sin_sq_add_cos_sq (R * Real.log T * d / 2)
    rw [show 2 * (R * Real.log T * d / 2) = R * Real.log T * d by ring] at h
    nlinarith
  have he : kernelEnergy (copyOrdinate T) (fun d => cauchyWeight d *
      Real.sin (R * Real.log T * d / 2)^2) =
      ((pairSum (copyOrdinate T) 0).re -
        (pairSum (copyOrdinate T) (R * Real.log T)).re) / 2 := by
    rw [pairSum_re_cos, pairSum_re_cos]
    simp only [kernelEnergy, zero_mul, Real.cos_zero, mul_one]
    simp_rw [hs]
    simp only [← mul_div_assoc, mul_sub, mul_one, sub_div, Finset.sum_div, Finset.sum_sub_distrib]
  have h := (fejerArithmeticGridEnergy_surplus_sin hT hR hM hmesh).2
  rw [he] at h
  convert h using 1 <;> ring

/-- Local zero counts give an unconditional absolute `N log(T+3) / M²` budget. -/
theorem exists_fejerArithmeticGridEnergy_surplus_le_local_count :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M : ℕ, 1 < T → 0 < R → 0 < M →
      R * Real.log T * T / 2 ≤ (M : ℝ) →
      fejerArithmeticGridEnergy T R M -
        (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤
        C * (Ncount 0 T : ℝ) * Real.log (T+3) / (M : ℝ)^2 := by
  obtain ⟨C, hC, hc⟩ := MontgomeryLocalMass.exists_actual_zero_frequency_bound
  refine ⟨12 * C / 25, by positivity, ?_⟩
  intro T R M hT hR hM hmesh
  calc
    _ ≤ (12 / (25 * (M : ℝ)^2)) * (pairSum (copyOrdinate T) 0).re :=
      (fejerArithmeticGridEnergy_surplus_cauchy hT hR hM hmesh).2
    _ ≤ (12 / (25 * (M : ℝ)^2)) * (C * (Ncount 0 T : ℝ) * Real.log (T+3)) :=
      mul_le_mul_of_nonneg_left (hc T (by linarith)) (by positivity)
    _ = _ := by ring

/-- The natural diameter mesh already has vanishing absolute error for
each fixed positive dimensionless radius. No gap-separation estimate is used. -/
theorem exists_fejerArithmeticGridEnergy_surplus_le_inverse_height :
    ∃ K : ℝ, 0 < K ∧ ∀ T R : ℝ, ∀ M : ℕ, 9 ≤ T → 0 < R → 0 < M →
      R * Real.log T * T / 2 ≤ (M : ℝ) →
      fejerArithmeticGridEnergy T R M -
        (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤ K / (R^2 * T) := by
  obtain ⟨C, hC, hc⟩ := MontgomeryLocalMass.exists_actual_zero_frequency_bound_log
  obtain ⟨B, hB, hb⟩ := ActualZeroOrdinate.exists_count_le_height_log
  refine ⟨48 * C * B / 25, by positivity, ?_⟩
  intro T R M hT hR hM hmesh
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hp : (pairSum (copyOrdinate T) 0).re ≤ C * B * T * (Real.log T)^2 := by
    calc
      _ ≤ C * (Ncount 0 T : ℝ) * Real.log T := hc T hT
      _ ≤ C * (B * T * Real.log T) * Real.log T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb T hT) hC.le) hl.le
      _ = _ := by ring
  have hm2 : (R * Real.log T * T / 2)^2 ≤ (M : ℝ)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hmesh)
      (show 0 ≤ (M : ℝ) + R * Real.log T * T / 2 by positivity)
    nlinarith only [h]
  calc
    _ ≤ (12 / (25 * (M : ℝ)^2)) * (pairSum (copyOrdinate T) 0).re :=
      (fejerArithmeticGridEnergy_surplus_cauchy (by linarith) hR hM hmesh).2
    _ ≤ (12 / (25 * (M : ℝ)^2)) * (C * B * T * (Real.log T)^2) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (48 * C * B / 25) / (R^2 * T) := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ (by positivity : 0 < 25 * (M : ℝ)^2)
        (by positivity : 0 < R^2 * T)).mpr
      have h := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 48 * C * B)
      nlinarith only [h]

/-- A quantitative mesh budget in absolute ordered-pair units. -/
theorem fejerArithmeticGridEnergy_surplus_le_budget {T R ε : ℝ}
    (hT : 1 < T) (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (hmesh : R * Real.log T * T / 2 ≤ (M : ℝ))
    (hbudget : 12 * (pairSum (copyOrdinate T) 0).re ≤ 25 * ε * (M : ℝ)^2) :
    fejerArithmeticGridEnergy T R M -
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R ≤ ε := by
  apply (fejerArithmeticGridEnergy_surplus_cauchy hT hR hM hmesh).2.trans
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 25 * (M : ℝ)^2)).mpr
  nlinarith only [hbudget]

/-- A continuous strict margin plus the mesh budget supplies the finite certificate. -/
theorem criticalLine_of_fejerArithmeticGrid_margin {T R ε : ℝ}
    (hT : 1 < T) (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (hmesh : R * Real.log T * T / 2 ≤ (M : ℝ))
    (hbudget : 12 * (pairSum (copyOrdinate T) 0).re ≤ 25 * ε * (M : ℝ)^2)
    (hmargin : (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R + ε <
      (analyticPairCount T : ℝ) + 2) :
    ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  have hb := fejerArithmeticGridEnergy_surplus_le_budget hT hR hM hmesh hbudget
  have hg : fejerArithmeticGridEnergy T R M < (analyticPairCount T : ℝ) + 2 := by
    linarith only [hb, hmargin]
  apply (fejer_critical_line_iff hT).mp
  exact ⟨R, hR, (exists_fejerArithmeticGridEnergy_lt_iff hT hR).mp ⟨M, hM, hg⟩⟩

/-- Nonnegative frequency taps force this necessary zero-tap mesh cost. -/
theorem fejerArithmeticGridEnergy_ge_zero_tap (T R : ℝ) {M : ℕ} (hM : 0 < M) :
    (pairSum (copyOrdinate T) 0).re / (M : ℝ) ≤ fejerArithmeticGridEnergy T R M := by
  classical
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrow (i : Fin M) : (pairSum (copyOrdinate T) 0).re ≤
      ∑ j : Fin M, (pairSum (copyOrdinate T)
        ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * fejerArithmeticGridStep T R M)).re := by
    simpa only [sub_self, zero_mul] using
      (Finset.single_le_sum
        (f := fun j : Fin M => (pairSum (copyOrdinate T)
          ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * fejerArithmeticGridStep T R M)).re)
        (fun j _ => pairSum_nonneg _ _) (Finset.mem_univ i))
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) => hrow i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold fejerArithmeticGridEnergy
  rw [Fintype.sum_prod_type]
  apply (le_div_iff₀ (pow_pos hm 2)).mpr
  calc
    _ = (M : ℝ) * (pairSum (copyOrdinate T) 0).re := by field_simp [hm.ne']
    _ ≤ _ := hs

/-- At the existing resolving radius, the natural finite mesh resolves the
distinct-zero collision count to its unit interval at every sufficiently large
height. This identifies the remaining strict obstruction without removing it. -/
theorem exists_fejerArithmeticGridEnergy_collision_unit_interval :
    ∃ D : ℝ, 0 < D ∧ ∀ T R : ℝ, ∀ M : ℕ,
      9 ≤ T → D < T → fejerResolvingRadius T ≤ R → 0 < M →
      R * Real.log T * T / 2 ≤ (M : ℝ) →
      let value := fejerArithmeticGridEnergy T R M - (analyticPairCount T : ℝ)
      (distinctZeroCollision T : ℝ) ≤ value ∧
        value < (distinctZeroCollision T : ℝ) + 1 := by
  obtain ⟨D, hD, hbound⟩ := exists_fejerArithmeticGridEnergy_surplus_le_inverse_height
  refine ⟨D, hD, ?_⟩
  intro T R M hT hlarge hresolve hM hmesh
  dsimp only
  have ht : 0 < T := by linarith
  have ht1 : 1 < T := by linarith
  have hradius := fejerResolvingRadius_pos T
  have hR := hradius.trans_le hresolve
  have he := normalized_fejer_sub_analytic_eq ht1 hR
  have hs0 := fejerNonzeroGapRemainder_nonneg T R
  have hs := fejerNonzeroGapRemainder_le_gapBudget ht1 hR
  have hg0 := (fejerArithmeticGridEnergy_surplus ht1 hR hM).1
  have hg := hbound T R M hT hR hM hmesh
  have hrad : fejerResolvingRadius T ^ 2 = fejerGapBudget T + 1 :=
    Real.sq_sqrt (by linarith only [fejerGapBudget_nonneg T])
  have hmul := mul_le_mul hresolve hresolve hradius.le hR.le
  have hR2 : fejerGapBudget T + 1 ≤ R^2 := by nlinarith only [hrad, hmul]
  have hratio : D / T < 1 := (div_lt_one ht).mpr hlarge
  have hrest : fejerGapBudget T / R^2 + D / (R^2 * T) < 1 := by
    rw [show fejerGapBudget T / R^2 + D / (R^2 * T) =
        (fejerGapBudget T + D / T) / R^2 by field_simp [hR.ne', ht.ne']]
    apply (div_lt_one (by positivity : 0 < R^2)).mpr
    linarith only [hR2, hratio]
  exact ⟨by linarith only [he, hs0, hg0], by linarith only [he, hs, hg, hrest]⟩

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejerArithmeticGridEnergy_surplus_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejerArithmeticGridEnergy_surplus_cauchy

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejerArithmeticGridEnergy_surplus_two_taps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejerArithmeticGridEnergy_surplus_two_taps

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.exists_fejerArithmeticGridEnergy_surplus_le_inverse_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fejerArithmeticGridEnergy_surplus_le_inverse_height

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.exists_fejerArithmeticGridEnergy_collision_unit_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fejerArithmeticGridEnergy_collision_unit_interval

end RiemannResearch.Analysis.MontgomeryFormFactor
