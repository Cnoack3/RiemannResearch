import RiemannResearch.Analysis.ReciprocalMellinEnergyLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A finite mesh for the reciprocal phase reading

The mass in each half-open interval is its exact prime-prefix increment. The
two endpoint readings enclose the full multiplicity-weighted phase sum. The
prescribed mesh gives scaled error at most 1/T. Sections 3 and 4 of the supplied
note *The signed Mellin residual at reciprocal height* give the prefix formula
and the endpoint bounds.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open ActualZeroOrdinate PrimeCountingWindow ZeroOrdinate

/-- The lower-height Abel formula on the fixed interval [0,1]. -/
theorem decodedPhaseSum_re_eq_unit_prefix {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 0 < T) :
    (decodedPhaseSum A T T⁻¹).re = primePrefix A T * Real.cos 1 +
      ∫ x in (0:ℝ)..1, primePrefix A (T * x) * Real.sin x := by
  have hmono : Monotone (fun x : ℝ => primePrefix A (T * x)) := by
    intro x y hxy
    simp only [primePrefix_eq_count hA hb]
    exact_mod_cast Ncount_mono (le_refl (0 : ℝ)) (mul_le_mul_of_nonneg_left hxy hT.le)
  have hi : IntervalIntegrable (fun x : ℝ => primePrefix A (T * x) * Real.sin x) volume 0 1 :=
    hmono.intervalIntegrable.mul_continuousOn Real.continuous_sin.continuousOn
  have hc : IntervalIntegrable (fun x : ℝ => primePrefix A T * Real.sin x) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => primePrefix A T * Real.sin x)).intervalIntegrable _ _
  let F (t : ℝ) := (primePrefix A T - primePrefix A t) * (-T⁻¹ * Real.sin (T⁻¹ * t))
  have hchange := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) F T
  have hscaled : (∫ t in (0:ℝ)..T, F t) = ∫ x in (0:ℝ)..1,
      (primePrefix A (T * x) * Real.sin x - primePrefix A T * Real.sin x) := by
    calc
      _ = T * ∫ x in (0:ℝ)..1, F (T * x) := by
        simpa only [smul_eq_mul, mul_zero, mul_one] using hchange.symm
      _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [F]
        simp only [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
        field_simp [hT.ne']
        <;> ring
  have hsin : (∫ x in (0:ℝ)..1, Real.sin x) = 1 - Real.cos 1 := by
    simp only [integral_sin, Real.cos_zero]
  rw [decodedPhaseSum_re_eq_primePrefix_integral hA hb hT.le]
  change primePrefix A T + (∫ t in (0:ℝ)..T, F t) = _
  rw [hscaled, intervalIntegral.integral_sub hi hc, intervalIntegral.integral_const_mul, hsin]
  ring

/-- The exact one-sided arithmetic estimate in the supplied argument
implies the Riemann hypothesis along any cofinal sequence of regular heights. -/
theorem riemannHypothesis_of_reciprocal_prefix_upper {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) {t ε : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ᶠ j in atTop, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t j)
    (hu : ∀ᶠ j in atTop, (primeRectangleAmplitude A (t j) (t j)⁻¹).re ≤
      primePrefix A (t j) * Real.cos 1 +
        (∫ x in (0 : ℝ)..1, primePrefix A (t j * x) * Real.sin x) + ε j / (t j) ^ 2) :
    RiemannHypothesis := by
  apply (cofinal_reciprocal_residual_iff_RH hA hb).mp
  intro δ hδ H
  obtain ⟨j, hj, hreg, hupper, hsmall⟩ :=
    ((ht.eventually_ge_atTop (max H A)).and (hr.and (hu.and (he.eventually_lt_const hδ)))).exists
  have hAT := (le_max_right H A).trans hj
  have hpos := hA.trans_le hAT
  refine ⟨t j, (le_max_left H A).trans hj, hAT, hreg, lt_of_le_of_lt ?_ hsmall⟩
  rw [contourResidual, Complex.sub_re, decodedPhaseSum_re_eq_unit_prefix hA hb hpos, mul_comm]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mp
  linarith only [hupper]

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.riemannHypothesis_of_reciprocal_prefix_upper'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemannHypothesis_of_reciprocal_prefix_upper

private theorem phase_eq_realSum {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (decodedPhaseSum A T T⁻¹).re = realSum T (fun ρ => Real.cos (ρ.im / T)) := by
  have hre (u t : ℝ) : (phase u t).re = Real.cos (u * t) := by
    simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [decodedPhaseSum_eq hA hb, ordinateSum, sum_eq_copies, realSum_eq_copies, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [hre, div_eq_mul_inv, mul_comm]

private theorem sum_in_cell {s t : ℝ} (hst : s ≤ t) (f : ℂ → ℝ) :
    realSum t f - realSum s f = ∑ ρ ∈ cutoff t \ cutoff s, (zeroMult ρ : ℝ) * f ρ := by
  classical
  unfold realSum
  exact (Finset.sum_sdiff_eq_sub (ActualZeroCoshMass.cutoff_subset_of_le hst)).symm

private theorem phase_cell_bounds {A T a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    let B := primePrefix A (b * T) - primePrefix A (a * T)
    let F := fun H => realSum H (fun ρ => Real.cos (ρ.im / T))
    B * Real.cos b ≤ F (b * T) - F (a * T) ∧
      F (b * T) - F (a * T) ≤ B * Real.cos a := by
  classical
  have hst := mul_le_mul_of_nonneg_right hab hT.le
  have hB : primePrefix A (b * T) - primePrefix A (a * T) =
      ∑ ρ ∈ cutoff (b * T) \ cutoff (a * T), (zeroMult ρ : ℝ) := by
    simpa [primePrefix_eq_count hA hb] using sum_in_cell hst (fun _ => 1)
  have hcos (ρ : ℂ) (hρ : ρ ∈ cutoff (b * T) \ cutoff (a * T)) :
      Real.cos b ≤ Real.cos (ρ.im / T) ∧ Real.cos (ρ.im / T) ≤ Real.cos a := by
    obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hz, hi, ht⟩ := mem_cutoff.mp hr
    have hl : a * T < ρ.im := lt_of_not_ge (fun h => hn (mem_cutoff.mpr ⟨hz, hi, h⟩))
    have hlo : a ≤ ρ.im / T := (le_div_iff₀ hT).mpr hl.le
    have hhi : ρ.im / T ≤ b := (div_le_iff₀ hT).mpr ht
    have hpi : b ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans hlo) hpi hhi,
      Real.cos_le_cos_of_nonneg_of_le_pi ha (hhi.trans hpi) hlo⟩
  dsimp only
  rw [hB, sum_in_cell hst, Finset.sum_mul, Finset.sum_mul]
  constructor
  · exact Finset.sum_le_sum fun ρ hρ =>
      mul_le_mul_of_nonneg_left (hcos ρ hρ).1 (Nat.cast_nonneg _)
  · exact Finset.sum_le_sum fun ρ hρ =>
      mul_le_mul_of_nonneg_left (hcos ρ hρ).2 (Nat.cast_nonneg _)

/-- Prime count on the cell with normalized endpoints j/M and (j+1)/M. -/
def primeMeshCount (A T : ℝ) (M j : ℕ) : ℝ :=
  primePrefix A (((j + 1 : ℕ) : ℝ) / M * T) - primePrefix A ((j : ℝ) / M * T)

def primeMeshLower (A T : ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, primeMeshCount A T M j * Real.cos (((j + 1 : ℕ) : ℝ) / M)

def primeMeshUpper (A T : ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, primeMeshCount A T M j * Real.cos ((j : ℝ) / M)

/-- Both endpoint sums use the inclusive cumulative readings. Their total
width is at most the total multiplicity divided by the number of cells. -/
theorem primeMesh_phase_enclosure {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 < T) {M : ℕ} (hM : 0 < M) :
    primeMeshLower A T M ≤ (decodedPhaseSum A T T⁻¹).re ∧
      (decodedPhaseSum A T T⁻¹).re ≤ primeMeshUpper A T M ∧
      primeMeshUpper A T M - primeMeshLower A T M ≤ primePrefix A T / M := by
  classical
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  let x (j : ℕ) := (j:ℝ) / M
  let F (j : ℕ) := realSum (x j * T) (fun ρ => Real.cos (ρ.im / T))
  have hx0 : x 0 = 0 := by simp [x]
  have hxM : x M = 1 := by simp [x, hm.ne']
  have hxstep (j : ℕ) : x j ≤ x (j + 1) := by
    dsimp [x]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm.le
  have hx1 (j : ℕ) (hj : j ∈ Finset.range M) : x (j + 1) ≤ 1 := by
    apply (div_le_one hm).mpr
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hc0 : cutoff 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ρ hρ
    obtain ⟨_, hi, hle⟩ := mem_cutoff.mp hρ
    exact hi.not_ge hle
  have hP0 : primePrefix A 0 = 0 := by
    rw [primePrefix_eq_count hA hb, count_eq_sum, hc0]
    simp
  have hphase : (∑ j ∈ Finset.range M, (F (j + 1) - F j)) = (decodedPhaseSum A T T⁻¹).re := by
    rw [Finset.sum_range_sub, phase_eq_realSum hA hb]
    simp [F, hxM, hx0, realSum, hc0]
  have hcounts : (∑ j ∈ Finset.range M, primeMeshCount A T M j) = primePrefix A T := by
    change (∑ j ∈ Finset.range M, (primePrefix A (x (j + 1) * T) - primePrefix A (x j * T))) = _
    rw [Finset.sum_range_sub (fun j => primePrefix A (x j * T))]
    simp [hxM, hx0, hP0]
  have hcell (j : ℕ) (hj : j ∈ Finset.range M) :=
    phase_cell_bounds hA hb hT (show 0 ≤ x j from div_nonneg (Nat.cast_nonneg _) hm.le)
      (hxstep j) (hx1 j hj)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hphase]
    exact Finset.sum_le_sum fun j hj => (hcell j hj).1
  · rw [← hphase]
    exact Finset.sum_le_sum fun j hj => (hcell j hj).2
  · rw [primeMeshUpper, primeMeshLower, ← Finset.sum_sub_distrib, ← hcounts, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    have hB : 0 ≤ primeMeshCount A T M j := by
      simp only [primeMeshCount, primePrefix_eq_count hA hb, sub_nonneg, Nat.cast_le]
      exact Ncount_mono le_rfl (mul_le_mul_of_nonneg_right (hxstep j) hT.le)
    have hdiff : |x j - x (j + 1)| = 1 / (M:ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hxstep j))]
      dsimp [x]
      push_cast
      ring
    have hle := (le_abs_self (Real.cos (x j) - Real.cos (x (j + 1)))).trans
      ((Real.abs_cos_sub_cos_le _ _).trans hdiff.le)
    change primeMeshCount A T M j * Real.cos (x j) -
      primeMeshCount A T M j * Real.cos (x (j + 1)) ≤ _
    rw [← mul_sub, div_eq_mul_inv]
    simpa [one_div] using mul_le_mul_of_nonneg_left hle hB

/-- Mesh prescribed from the total zero-frequency count. -/
def reciprocalMeshSize (A T : ℝ) := ⌈T ^ 3 * (1 + primePrefix A T)⌉₊

theorem reciprocalMesh_scaled_error {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hT : 1 ≤ T) :
    let M := reciprocalMeshSize A T
    let upper := T ^ 2 * ((primeRectangleAmplitude A T T⁻¹).re - primeMeshLower A T M)
    0 ≤ upper - T ^ 2 * contourResidual A T T⁻¹ ∧
      upper - T ^ 2 * contourResidual A T T⁻¹ ≤ 1 / T := by
  have ht := zero_lt_one.trans_le hT
  have hp : 0 ≤ primePrefix A T := by rw [primePrefix_eq_count hA hb]; positivity
  let M := reciprocalMeshSize A T
  have hceil : T ^ 3 * (1 + primePrefix A T) ≤ (M:ℝ) := Nat.le_ceil _
  have hM : 0 < M := by
    have h : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) hceil
    exact_mod_cast h
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨hl, hu, hw⟩ := primeMesh_phase_enclosure hA hb ht hM
  have herr : (decodedPhaseSum A T T⁻¹).re - primeMeshLower A T M ≤ primePrefix A T / M :=
    (sub_le_sub_right hu _).trans hw
  have hscale : T ^ 2 * (primePrefix A T / M) ≤ 1 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ hm ht]
    nlinarith only [hceil, pow_nonneg ht.le 3]
  dsimp only
  change 0 ≤ T ^ 2 * (_ - primeMeshLower A T M) - T ^ 2 * contourResidual A T T⁻¹ ∧ _
  rw [contourResidual, Complex.sub_re]
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hl)]
  · nlinarith only [(mul_le_mul_of_nonneg_left herr (sq_nonneg T)).trans hscale]

/-- Right-edge truncation and the lower prime-count mesh give an upper
reading with the other three sides of the signed rectangle retained. -/
def reciprocalPrimeMeshUpper (A T : ℝ) : ℝ :=
  T ^ 2 * ((truncatedPrimeRectangle ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ A T T⁻¹).re -
    primeMeshLower A T (reciprocalMeshSize A T)) + chebyshevTailFactor / Real.sqrt (Real.log T)

private theorem mesh_sub_truncated {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hT : 1 ≤ T) :
    let X := ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊
    let r := chebyshevTailFactor / Real.sqrt (Real.log T)
    0 ≤ reciprocalPrimeMeshUpper A T - (truncatedReciprocalScore A T X + r) ∧
      reciprocalPrimeMeshUpper A T - (truncatedReciprocalScore A T X + r) ≤ 1 / T := by
  have h := reciprocalMesh_scaled_error hA hb hT
  simp only [reciprocalPrimeMeshUpper, truncatedReciprocalScore, contourResidual, Complex.sub_re]
    at h ⊢
  constructor <;> nlinarith only [h.1, h.2]

theorem reciprocalPrimeMeshUpper_error {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hT : 2 ≤ T) :
    0 ≤ reciprocalPrimeMeshUpper A T - T ^ 2 * contourResidual A T T⁻¹ ∧
      reciprocalPrimeMeshUpper A T - T ^ 2 * contourResidual A T T⁻¹ ≤
        2 * (chebyshevTailFactor / Real.sqrt (Real.log T)) + 1 / T := by
  have hm := mesh_sub_truncated hA hb (by linarith : 1 ≤ T)
  have ht := abs_le.mp (reciprocal_error_subquadratic_le hAT hT)
  constructor <;> linarith only [hm.1, hm.2, ht.1, ht.2]

/-- The residual arithmetic obligation in terms of finite prefix readings
and the prescribed right-edge prime cutoff. -/
theorem cofinal_reciprocalPrimeMeshUpper_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧ 2 ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧ reciprocalPrimeMeshUpper A T < ε) ↔
      RiemannHypothesis := by
  rw [← cofinal_subquadratic_reciprocal_iff_RH hA hb]
  constructor
  · intro h ε he B
    obtain ⟨T, hB, hAT, hT, hr, hu⟩ := h ε he B
    refine ⟨T, hB, hAT, hT, hr, ?_⟩
    have hm := (mesh_sub_truncated hA hb (by linarith : 1 ≤ T)).1
    linarith only [hm, hu]
  · intro h ε he B
    obtain ⟨T, hB, hAT, hT, hr, hs⟩ := h (ε / 2) (by positivity) (max B (2 / ε))
    have hbig : 2 / ε ≤ T := (le_max_right B _).trans hB
    have ht : 0 < T := by linarith
    have hi : 1 / T ≤ ε / 2 := (div_le_iff₀ ht).mpr (by
      have hprod := (div_le_iff₀ he).mp hbig
      linarith only [hprod])
    have hm := (mesh_sub_truncated hA hb (by linarith : 1 ≤ T)).2
    exact ⟨T, (le_max_left B _).trans hB, hAT, hT, hr, by linarith only [hm, hi, hs]⟩

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.reciprocalPrimeMeshUpper_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocalPrimeMeshUpper_error
/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.cofinal_reciprocalPrimeMeshUpper_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_reciprocalPrimeMeshUpper_iff_RH

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.decodedPhaseSum_re_eq_unit_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decodedPhaseSum_re_eq_unit_prefix
/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.primeMesh_phase_enclosure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeMesh_phase_enclosure
/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.reciprocalMesh_scaled_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocalMesh_scaled_error

end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
