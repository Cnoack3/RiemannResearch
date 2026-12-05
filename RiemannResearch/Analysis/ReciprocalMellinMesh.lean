import RiemannResearch.Analysis.ReciprocalMellinEnergyLimit
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.PrimeRectangleTruncation
import RiemannResearch.Analysis.PrimeRectangleRightEnergy
import RiemannResearch.Analysis.ReciprocalMellinSides
import RiemannResearch.Analysis.ReciprocalMellinAbelRight
import RiemannResearch.Analysis.ShiftedXiZeroCount
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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

/-! The dyadic traversal below formalizes the user-provided prefix-count argument.
Its cost model charges one exact prefix reading at a newly queried endpoint.
The two root readings are cached, and every occupied internal node queries only
its midpoint. Coarse cells and fine cells both use (left, right]. -/
namespace RiemannResearch.DyadicPrefix

/-- Only occupied fine cells carry a mass. Each branch records one midpoint query. -/
inductive Tree where
  | empty
  | leaf (index mass : ℕ)
  | branch (left right : Tree)

/-- The cached values `lo` and `hi` belong to indices `a` and `a + 2^k`.
In the recursive case the midpoint value is read once and passed to both children. -/
def build (P : ℕ → ℕ) : (k a lo hi : ℕ) → Tree
  | 0, a, lo, hi => if lo < hi then .leaf a (hi - lo) else .empty
  | k + 1, a, lo, hi =>
      if lo < hi then
        let b := a + 2 ^ k
        let mid := P b
        .branch (build P k a lo mid) (build P k b mid hi)
      else .empty

theorem build_empty (P : ℕ → ℕ) (k a lo hi : ℕ) (h : hi ≤ lo) :
    build P k a lo hi = .empty := by
  cases k <;> simp [build, not_lt.mpr h]

/-- Reading any weight uses the stored leaves and makes no further prefix queries. -/
def Tree.read (w : ℕ → ℝ) : Tree → ℝ
  | .empty => 0
  | .leaf i m => (m : ℝ) * w i
  | .branch l r => l.read w + r.read w

def Tree.midpoints : Tree → ℕ
  | .empty | .leaf _ _ => 0
  | .branch l r => 1 + l.midpoints + r.midpoints

/-- Number of occupied cells at depth `j`, including occupied leaves. -/
def Tree.occupied : Tree → ℕ → ℕ
  | .empty, _ => 0
  | .leaf _ _, 0 | .branch _ _, 0 => 1
  | .leaf _ _, _ + 1 => 0
  | .branch l r, j + 1 => l.occupied j + r.occupied j

/-- Full unit-cell sum on the index interval (a, a+n]. -/
def full (P : ℕ → ℕ) (w : ℕ → ℝ) (a n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ((P (a + j + 1) - P (a + j) : ℕ) : ℝ) * w (a + j)

theorem full_zero_of_empty {P : ℕ → ℕ} (hP : Monotone P) (w : ℕ → ℝ)
    {a n : ℕ} (h : P (a + n) ≤ P a) : full P w a n = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h₁ := hP (show a + j + 1 ≤ a + n by omega)
  have h₂ := hP (show a ≤ a + j by omega)
  have hz : P (a + j + 1) - P (a + j) = 0 := by omega
  simp [hz]

private theorem double_width (k : ℕ) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [pow_succ]
  omega

private theorem full_split (P : ℕ → ℕ) (w : ℕ → ℝ) (k a : ℕ) :
    full P w a (2 ^ (k + 1)) =
      full P w a (2 ^ k) + full P w (a + 2 ^ k) (2 ^ k) := by
  simp only [full, double_width, Finset.sum_range_add, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm]

/-- Pruning preserves the full sum for any weight, including either cosine endpoint. -/
theorem read_build {P : ℕ → ℕ} (hP : Monotone P) (w : ℕ → ℝ) (k a : ℕ) :
    (build P k a (P a) (P (a + 2 ^ k))).read w = full P w a (2 ^ k) := by
  induction k generalizing a with
  | zero =>
    by_cases h : P a < P (a + 1)
    · simp [build, h, Tree.read, full]
    · simp [build, h, Tree.read, full, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]
  | succ k ih =>
    by_cases h : P a < P (a + 2 ^ (k + 1))
    · rw [build, if_pos h, Tree.read, full_split]
      have he : a + 2 ^ (k + 1) = (a + 2 ^ k) + 2 ^ k := by rw [double_width]; omega
      rw [he, ih a, ih (a + 2 ^ k)]
    · rw [build_empty _ _ _ _ _ (Nat.le_of_not_lt h),
        full_zero_of_empty hP w (Nat.le_of_not_lt h), Tree.read]

/-- At each level the geometrical cell count and the total integer mass both bound
the number of occupied cells. Multiplicity can only reduce the number of occupied cells. -/
theorem occupied_le {P : ℕ → ℕ} (hP : Monotone P) (k a j : ℕ) :
    (build P k a (P a) (P (a + 2 ^ k))).occupied j ≤
      min (2 ^ j) (P (a + 2 ^ k) - P a) := by
  induction k generalizing a j with
  | zero =>
    simp only [pow_zero]
    by_cases h : P a < P (a + 1)
    · cases j <;> simp [build, h, Tree.occupied]
      omega
    · simp [build, h, Tree.occupied]
  | succ k ih =>
    by_cases h : P a < P (a + 2 ^ (k + 1))
    · rw [build, if_pos h]
      cases j with
      | zero => simp [Tree.occupied]; omega
      | succ j =>
        have he : a + 2 ^ (k + 1) = (a + 2 ^ k) + 2 ^ k := by rw [double_width]; omega
        rw [he, Tree.occupied, double_width j]
        have hl := ih a j
        have hr := ih (a + 2 ^ k) j
        have hm := hP (Nat.le_add_right a (2 ^ k))
        have hn := hP (Nat.le_add_right (a + 2 ^ k) (2 ^ k))
        apply le_min
        · exact Nat.add_le_add (hl.trans (min_le_left _ _)) (hr.trans (min_le_left _ _))
        · calc
            _ ≤ (P (a + 2 ^ k) - P a) + (P (a + 2 ^ k + 2 ^ k) - P (a + 2 ^ k)) :=
              Nat.add_le_add (hl.trans (min_le_right _ _)) (hr.trans (min_le_right _ _))
            _ = _ := by omega
    · rw [build_empty _ _ _ _ _ (Nat.le_of_not_lt h)]
      simp [Tree.occupied]

/-- Exactly the occupied internal cells, across all internal levels, query a midpoint. -/
theorem midpoints_eq_sum (P : ℕ → ℕ) (k a lo hi : ℕ) :
    (build P k a lo hi).midpoints =
      ∑ j ∈ Finset.range k, (build P k a lo hi).occupied j := by
  induction k generalizing a lo hi with
  | zero =>
    by_cases h : lo < hi <;> simp [build, h, Tree.midpoints]
  | succ k ih =>
    by_cases h : lo < hi
    · rw [Finset.sum_range_succ']
      simp only [build, if_pos h, Tree.occupied, Tree.midpoints, Finset.sum_add_distrib, ih]
      omega
    · rw [build_empty _ _ _ _ _ (Nat.le_of_not_lt h)]
      simp [Tree.occupied, Tree.midpoints]

/-- Two root readings and one new exact prefix per branch. -/
def Tree.evaluations (t : Tree) : ℕ := 2 + t.midpoints

theorem evaluations_le {P : ℕ → ℕ} (hP : Monotone P) (k a : ℕ) :
    (build P k a (P a) (P (a + 2 ^ k))).evaluations ≤
      2 + ∑ j ∈ Finset.range k, min (2 ^ j) (P (a + 2 ^ k) - P a) := by
  rw [Tree.evaluations, midpoints_eq_sum]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ => occupied_le hP k a j) 2

theorem evaluation_bound_le (k p : ℕ) :
    2 + ∑ j ∈ Finset.range k, min (2 ^ j) p ≤ 2 + k * p := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j ∈ Finset.range k, p := Finset.sum_le_sum fun j _ => min_le_right (2 ^ j) p
    _ = _ := by simp

end RiemannResearch.DyadicPrefix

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


/-! ## Adaptive dyadic endpoint sums -/

/-- The floor extracts the natural number returned by an exact inclusive arithmetic
reading. Its equality with the multiplicity count is a theorem below. -/
def meshPrefixNat (A t : ℝ) : ℕ := ⌊primePrefix A t⌋₊

theorem meshPrefixNat_eq_count {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t : ℝ) :
    meshPrefixNat A t = Ncount 0 t := by
  simp [meshPrefixNat, primePrefix_eq_count hA hb]

private theorem meshPrefixNat_cast {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t : ℝ) :
    (meshPrefixNat A t : ℝ) = primePrefix A t := by
  rw [meshPrefixNat_eq_count hA hb, primePrefix_eq_count hA hb]

def dyadicPrefixOracle (A T : ℝ) (k i : ℕ) : ℕ :=
  meshPrefixNat A ((i : ℝ) / (2 ^ k : ℕ) * T)

private theorem dyadicPrefixOracle_mono {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) (k : ℕ) : Monotone (dyadicPrefixOracle A T k) := by
  intro i j hij
  simp only [dyadicPrefixOracle, meshPrefixNat_eq_count hA hb]
  exact Ncount_mono le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)) hT)

private theorem dyadicPrefixOracle_zero (A T : ℝ) (k : ℕ) :
    dyadicPrefixOracle A T k 0 = meshPrefixNat A 0 := by simp [dyadicPrefixOracle]

private theorem dyadicPrefixOracle_last (A T : ℝ) (k : ℕ) :
    dyadicPrefixOracle A T k (2 ^ k) = meshPrefixNat A T := by
  have h : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [dyadicPrefixOracle, div_self h, one_mul]

/-- One tree supplies both endpoint sums. -/
structure DyadicPrimeMesh where
  depth : ℕ
  tree : RiemannResearch.DyadicPrefix.Tree

private def buildPrimeMesh (A T : ℝ) (k lo hi : ℕ) : DyadicPrimeMesh :=
  ⟨k, RiemannResearch.DyadicPrefix.build (dyadicPrefixOracle A T k) k 0 lo hi⟩

def dyadicPrimeMesh (A T : ℝ) (k : ℕ) : DyadicPrimeMesh :=
  buildPrimeMesh A T k (meshPrefixNat A 0) (meshPrefixNat A T)

def DyadicPrimeMesh.lower (s : DyadicPrimeMesh) : ℝ :=
  s.tree.read (fun i => Real.cos (((i + 1 : ℕ) : ℝ) / (2 ^ s.depth : ℕ)))

def DyadicPrimeMesh.upper (s : DyadicPrimeMesh) : ℝ :=
  s.tree.read (fun i => Real.cos ((i : ℝ) / (2 ^ s.depth : ℕ)))

private theorem dyadicPrimeMesh_tree (A T : ℝ) (k : ℕ) :
    (dyadicPrimeMesh A T k).tree = RiemannResearch.DyadicPrefix.build (dyadicPrefixOracle A T k)
      k 0 (dyadicPrefixOracle A T k 0) (dyadicPrefixOracle A T k (0 + 2 ^ k)) := by
  simp only [Nat.zero_add, dyadicPrefixOracle_zero, dyadicPrefixOracle_last]
  rfl

private theorem dyadicPrimeMesh_read {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) (k : ℕ) (w : ℕ → ℝ) :
    (dyadicPrimeMesh A T k).tree.read w =
      ∑ i ∈ Finset.range (2 ^ k), primeMeshCount A T (2 ^ k) i * w i := by
  have hP := dyadicPrefixOracle_mono hA hb hT k
  rw [dyadicPrimeMesh_tree, RiemannResearch.DyadicPrefix.read_build hP]
  simp only [RiemannResearch.DyadicPrefix.full, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_sub (hP (Nat.le_succ i))]
  simp only [dyadicPrefixOracle, meshPrefixNat_cast hA hb, primeMeshCount]

/-- Both equalities refer to the complete mesh with the same dyadic denominator. -/
theorem dyadicPrimeMesh_endpoints {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) (k : ℕ) :
    (dyadicPrimeMesh A T k).lower = primeMeshLower A T (2 ^ k) ∧
      (dyadicPrimeMesh A T k).upper = primeMeshUpper A T (2 ^ k) :=
  ⟨dyadicPrimeMesh_read hA hb hT k _, dyadicPrimeMesh_read hA hb hT k _⟩

private theorem dyadicPrimeMesh_total {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (k : ℕ) :
    dyadicPrefixOracle A T k (0 + 2 ^ k) - dyadicPrefixOracle A T k 0 = Ncount 0 T := by
  have hzero : meshPrefixNat A 0 = 0 := by simp [meshPrefixNat, primePrefix, hA]
  simp only [Nat.zero_add, dyadicPrefixOracle_last, dyadicPrefixOracle_zero, hzero,
    Nat.sub_zero, meshPrefixNat_eq_count hA hb]

theorem dyadicPrimeMesh_occupied_le {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) (k j : ℕ) :
    (dyadicPrimeMesh A T k).tree.occupied j ≤ min (2 ^ j) (Ncount 0 T) := by
  rw [dyadicPrimeMesh_tree, ← dyadicPrimeMesh_total hA hb k]
  exact RiemannResearch.DyadicPrefix.occupied_le (dyadicPrefixOracle_mono hA hb hT k) k 0 j

theorem dyadicPrimeMesh_evaluations_le {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) (k : ℕ) :
    (dyadicPrimeMesh A T k).tree.evaluations ≤
      2 + ∑ j ∈ Finset.range k, min (2 ^ j) (Ncount 0 T) := by
  rw [dyadicPrimeMesh_tree, ← dyadicPrimeMesh_total hA hb k]
  exact RiemannResearch.DyadicPrefix.evaluations_le (dyadicPrefixOracle_mono hA hb hT k) k 0

theorem dyadicPrimeMesh_enclosure {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 < T) (k : ℕ) :
    (dyadicPrimeMesh A T k).lower ≤ (decodedPhaseSum A T T⁻¹).re ∧
      (decodedPhaseSum A T T⁻¹).re ≤ (dyadicPrimeMesh A T k).upper ∧
      (dyadicPrimeMesh A T k).upper - (dyadicPrimeMesh A T k).lower ≤
        primePrefix A T / (2 ^ k : ℕ) := by
  obtain ⟨hl, hu⟩ := dyadicPrimeMesh_endpoints hA hb hT.le k
  rw [hl, hu]
  exact primeMesh_phase_enclosure hA hb hT (by positivity)

/-- Select the least sufficient dyadic depth. The height-T reading used to size the
mesh is passed directly as the cached right endpoint, even when the root is empty. -/
def reciprocalAdaptiveMesh (A T : ℝ) : DyadicPrimeMesh :=
  let total := meshPrefixNat A T
  let k := Nat.clog 2 ⌈T ^ 3 * (1 + (total : ℝ))⌉₊
  buildPrimeMesh A T k (meshPrefixNat A 0) total

theorem reciprocalAdaptiveMesh_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (T : ℝ) :
    reciprocalAdaptiveMesh A T = dyadicPrimeMesh A T (Nat.clog 2 (reciprocalMeshSize A T)) := by
  simp only [reciprocalAdaptiveMesh, dyadicPrimeMesh, reciprocalMeshSize, meshPrefixNat_cast hA hb]

/-- This explicit logarithmic bound uses the repository's unconditional two-line
count bound. No asymptotic zero-counting input or regularity of T is needed. -/
theorem reciprocalAdaptiveMesh_evaluations_log_le {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 2 ≤ T) :
    (reciprocalAdaptiveMesh A T).tree.evaluations ≤
      2 + (8 * Nat.clog 2 ⌈T⌉₊) * Ncount 0 T := by
  have ht : 0 ≤ T := by linarith
  have ht1 : 1 ≤ T := by linarith
  have h4 : 1 ≤ T ^ 4 := one_le_pow₀ ht1
  have h2 : 1 ≤ T ^ 2 := one_le_pow₀ ht1
  have hcnt := ShiftedXiZeroCount.count_lt_explicit (le_refl T) ht
  have hm : (T ^ 2 + 1) * (T ^ 2 + 100) ≤ (2 * T ^ 2) * (101 * T ^ 2) :=
    mul_le_mul (by linarith only [h2]) (by linarith only [h2]) (by positivity) (by positivity)
  have hp : primePrefix A T ≤ T ^ 4 := by
    rw [primePrefix_eq_count hA hb]
    nlinarith only [hcnt, hm, pow_nonneg ht 4]
  have hpow : T ^ 3 * (1 + primePrefix A T) ≤ T ^ 8 := calc
    _ ≤ T ^ 3 * (2 * T ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hp, h4]) (pow_nonneg ht _)
    _ = 2 * T ^ 7 := by ring
    _ ≤ T * T ^ 7 := mul_le_mul_of_nonneg_right hT (pow_nonneg ht _)
    _ = T ^ 8 := by ring
  let d := Nat.clog 2 ⌈T⌉₊
  have hn : ⌈T⌉₊ ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
  have hreal : T ≤ ((2 ^ d : ℕ) : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hsize : reciprocalMeshSize A T ≤ (2 ^ d : ℕ) ^ 8 := by
    apply Nat.ceil_le.mpr
    push_cast
    have hc := pow_le_pow_left₀ ht hreal 8
    push_cast at hc
    exact hpow.trans hc
  have hk : Nat.clog 2 (reciprocalMeshSize A T) ≤ 8 * d := by
    apply Nat.clog_le_of_le_pow
    simpa only [Nat.mul_comm 8 d, pow_mul] using hsize
  rw [reciprocalAdaptiveMesh_eq hA hb]
  exact (dyadicPrimeMesh_evaluations_le hA hb ht _).trans
    ((RiemannResearch.DyadicPrefix.evaluation_bound_le _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) 2))

/-- Nonnegative excess from using right endpoints for the lower cosine reading. -/
def adaptiveMeshSlack (A T : ℝ) : ℝ :=
  T ^ 2 * ((decodedPhaseSum A T T⁻¹).re - (reciprocalAdaptiveMesh A T).lower)

theorem adaptiveMeshSlack_bounds {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 ≤ T) : 0 ≤ adaptiveMeshSlack A T ∧ adaptiveMeshSlack A T ≤ 1 / T := by
  let k := Nat.clog 2 (reciprocalMeshSize A T)
  have ht := zero_lt_one.trans_le hT
  have hm : 0 < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hsize : T ^ 3 * (1 + primePrefix A T) ≤ ((2 ^ k : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))
  obtain ⟨hl, hu, hw⟩ := dyadicPrimeMesh_enclosure hA hb ht k
  have herr := (sub_le_sub_right hu (dyadicPrimeMesh A T k).lower).trans hw
  have hscale : T ^ 2 * (primePrefix A T / (2 ^ k : ℕ)) ≤ 1 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ hm ht]
    nlinarith only [hsize, pow_nonneg ht.le 3]
  rw [adaptiveMeshSlack, reciprocalAdaptiveMesh_eq hA hb]
  exact ⟨mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hl),
    (mul_le_mul_of_nonneg_left herr (sq_nonneg T)).trans hscale⟩

/-- The inclusive Euler cutoff and tail allowance are the same as for the original mesh. -/
def adaptiveReciprocalPrimeMeshUpper (A T : ℝ) : ℝ :=
  T ^ 2 * ((truncatedPrimeRectangle ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ A T T⁻¹).re -
    (reciprocalAdaptiveMesh A T).lower) + chebyshevTailFactor / Real.sqrt (Real.log T)

theorem adaptiveReciprocalPrimeMeshUpper_eq_score (A T : ℝ) :
    adaptiveReciprocalPrimeMeshUpper A T =
      truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ +
      chebyshevTailFactor / Real.sqrt (Real.log T) + adaptiveMeshSlack A T := by
  simp only [adaptiveReciprocalPrimeMeshUpper, truncatedReciprocalScore, Complex.sub_re,
    adaptiveMeshSlack]
  ring

private theorem primePrefix_monotone {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    Monotone (primePrefix A) := by
  intro x y hxy
  simp only [primePrefix_eq_count hA hb, Nat.cast_le]
  exact Ncount_mono le_rfl hxy

/-- Abel's formula on the actual window. The empty lower cutoff eliminates
the entire contribution over [0,A], even at its right endpoint. -/
private theorem phase_abel_from_base {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hT : 0 < T) :
    (decodedPhaseSum A T T⁻¹).re = primePrefix A T * Real.cos 1 +
      ∫ t in A..T, primePrefix A t * (T⁻¹ * Real.sin (T⁻¹ * t)) := by
  let F (t : ℝ) := primePrefix A t * (T⁻¹ * Real.sin (T⁻¹ * t))
  have hP := primePrefix_monotone hA hb
  have hc : Continuous (fun t : ℝ => T⁻¹ * Real.sin (T⁻¹ * t)) := by fun_prop
  have hi (a b : ℝ) : IntervalIntegrable F volume a b :=
    hP.intervalIntegrable.mul_continuousOn hc.continuousOn
  have hchange := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) F T
  have hscale : (∫ t in (0 : ℝ)..T, F t) =
      ∫ x in (0 : ℝ)..1, primePrefix A (T * x) * Real.sin x := by
    calc
      _ = T * ∫ x in (0 : ℝ)..1, F (T * x) := by
        simpa only [smul_eq_mul, mul_zero, mul_one] using hchange.symm
      _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [F]
        rw [show T⁻¹ * (T * x) = x by rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]]
        field_simp [hT.ne']
  have hbase : primePrefix A A = 0 := by
    rw [primePrefix_eq_count hA hb, count_eq_sum, hb]
    simp
  have hz : (∫ t in (0 : ℝ)..A, F t) = 0 := by
    calc
      _ = ∫ _t in (0 : ℝ)..A, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hA.le] at ht
        have htop := hP ht.2
        have hbot : 0 ≤ primePrefix A t := by rw [primePrefix_eq_count hA hb]; positivity
        have heq : primePrefix A t = 0 := by linarith only [htop, hbot, hbase]
        simp [F, heq]
      _ = 0 := by simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 A) (hi A T)
  rw [hz, zero_add] at hadd
  rw [decodedPhaseSum_re_eq_unit_prefix hA hb hT, ← hscale, ← hadd]

private theorem continuous_zeroEulerReading (A : ℝ) :
    Continuous (fun t : ℝ => (rightLandauLine A t 0).re) := by
  have hc : Continuous ReciprocalMellinSides.rightDensity :=
    (Complex.continuous_re.comp rightLogDerivative_contDiff.continuous).div_const _
  have hr (t : ℝ) : (rightLandauLine A t 0).re =
      ∫ s in A..t, ReciprocalMellinSides.rightDensity s := by
    have h : ReciprocalMellinSides.rightCountCosine A t 0 = (rightLandauLine A t 0).re := by
      rw [ReciprocalMellinSides.rightCountCosine, ReciprocalMellinSides.rightLandauLine_re_eq]
      simp only [neg_zero, mul_zero, zero_div, Real.exp_zero]
      ring
    rw [← h, ReciprocalMellinSides.rightCountCosine_eq_density]
    simp
  simp_rw [hr]
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable A t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

/-- Shared Abel weights pair the exact prefix with the cumulative zero-frequency
Euler edge before estimation. The endpoint term and the integrated signed
discrepancy both survive pruning. The last term is the unscaled mesh slack. -/
theorem adaptiveLower_sub_rightCountCosine {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 0 < T) :
    (reciprocalAdaptiveMesh A T).lower - ReciprocalMellinSides.rightCountCosine A T T⁻¹ =
      (primePrefix A T - (rightLandauLine A T 0).re) * Real.cos 1 +
      (∫ t in A..T, (primePrefix A t - (rightLandauLine A t 0).re) *
        (T⁻¹ * Real.sin (T⁻¹ * t))) -
      ((decodedPhaseSum A T T⁻¹).re - (reciprocalAdaptiveMesh A T).lower) := by
  have hc : Continuous (fun t : ℝ => T⁻¹ * Real.sin (T⁻¹ * t)) := by fun_prop
  have hP : IntervalIntegrable
      (fun t => primePrefix A t * (T⁻¹ * Real.sin (T⁻¹ * t))) volume A T :=
    (primePrefix_monotone hA hb).intervalIntegrable.mul_continuousOn hc.continuousOn
  have hE : IntervalIntegrable
      (fun t => (rightLandauLine A t 0).re * (T⁻¹ * Real.sin (T⁻¹ * t))) volume A T :=
    ((continuous_zeroEulerReading A).mul hc).intervalIntegrable A T
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hP hE, phase_abel_from_base hA hb hT,
    ReciprocalMellinSides.rightCountCosine_eq_abel, inv_mul_cancel₀ hT.ne']
  ring

/-- Uniform in the cutoff and in both heights. For u ≤ (log 2)/2 every
nonzero Euler coefficient has frequency at least (log 2)/2 away from resonance. -/
def reciprocalEulerEdgeBound : ℝ :=
  (Real.exp (3 * Real.log 2 / 4) / (2 * Real.pi)) *
    ((∑' n : ℕ, mangoldtSquareCoeff n) * (4 / Real.log 2))

private theorem abs_cosineTerm_le_logTwo {u : ℝ} (hu : u ≤ Real.log 2 / 2)
    (A T : ℝ) (n : ℕ) :
    |ReciprocalMellinSides.cosineTerm A T u n| ≤ mangoldtSquareCoeff n * (4 / Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hn : 2 ≤ n
  · have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    have hw : u - Real.log n < 0 := by linarith
    rw [ReciprocalMellinSides.cosineTerm, abs_mul, abs_of_nonneg (mangoldtSquareCoeff_nonneg n)]
    apply mul_le_mul_of_nonneg_left _ (mangoldtSquareCoeff_nonneg n)
    refine (Complex.abs_re_le_norm _).trans ((norm_finitePhaseKernel_le hw.ne A T).trans ?_)
    rw [abs_of_neg hw, div_le_div_iff₀ (neg_pos.mpr hw) hl]
    linarith only [hlog, hu]
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> simp [ReciprocalMellinSides.cosineTerm, mangoldtSquareCoeff]

/-- Removing the other three signed sides leaves a finite Euler edge of bounded
size throughout the low-frequency window, including the full prescribed cutoff. -/
theorem truncatedEulerEdge_abs_le {u : ℝ} (hu : u ≤ Real.log 2 / 2) (A T : ℝ) (X : ℕ) :
    |(truncatedPrimeRectangle X A T u).re - ReciprocalMellinSides.threeSides A T u| ≤
      reciprocalEulerEdgeBound := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (truncatedPrimeRectangle X A T u).re - ReciprocalMellinSides.threeSides A T u =
      -(Real.exp (3 * u / 2) / (2 * Real.pi)) *
        ∑ n ∈ Finset.range (X + 1), ReciprocalMellinSides.cosineTerm A T u n := by
    simp only [truncatedPrimeRectangle, ReciprocalMellinSides.threeSides,
      ReciprocalMellinSides.cosineTerm, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      zero_mul, sub_zero, Complex.re_sum]
    ring
  have hs : |∑ n ∈ Finset.range (X + 1), ReciprocalMellinSides.cosineTerm A T u n| ≤
      (∑' n : ℕ, mangoldtSquareCoeff n) * (4 / Real.log 2) := calc
    _ ≤ ∑ n ∈ Finset.range (X + 1), |ReciprocalMellinSides.cosineTerm A T u n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (X + 1), mangoldtSquareCoeff n * (4 / Real.log 2) :=
      Finset.sum_le_sum fun n _ => abs_cosineTerm_le_logTwo hu A T n
    _ = (∑ n ∈ Finset.range (X + 1), mangoldtSquareCoeff n) * (4 / Real.log 2) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (summable_mangoldtSquareCoeff.sum_le_tsum _ fun n _ => mangoldtSquareCoeff_nonneg n)
      (by positivity)
  have ha : Real.exp (3 * u / 2) / (2 * Real.pi) ≤
      Real.exp (3 * Real.log 2 / 4) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hu])) (by positivity)
  rw [he, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ Real.exp (3 * u / 2) / (2 * Real.pi))]
  exact mul_le_mul ha hs (abs_nonneg _) (by positivity)

private theorem count_cos_le_meshLower {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) {M : ℕ} (hM : 0 < M) :
    primePrefix A T * Real.cos 1 ≤ primeMeshLower A T M := by
  let F (i : ℕ) := primePrefix A ((i : ℝ) / M * T)
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hF : Monotone F := fun i j hij => primePrefix_monotone hA hb
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hm.le) hT)
  have hsum : ∑ i ∈ Finset.range M, primeMeshCount A T M i = primePrefix A T := by
    change (∑ i ∈ Finset.range M, (F (i + 1) - F i)) = _
    rw [Finset.sum_range_sub F]
    have hzero : primePrefix A 0 = 0 := by simp [primePrefix, hA]
    simp [F, hm.ne', hzero]
  rw [← hsum, Finset.sum_mul, primeMeshLower]
  apply Finset.sum_le_sum
  intro i hi
  have hindex : ((i + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hm).mpr
    (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  exact mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three]) hindex)
    (sub_nonneg.mpr (hF (Nat.le_succ i)))

/-- The entire finite Euler edge alone cannot absorb the count-sized lower reading.
The comparison is uniform over X. A signed cancellation argument must retain the
other three sides. The nonresonance condition holds for all sufficiently large T. -/
theorem adaptiveLower_sub_truncatedEulerEdge_ge {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) (hu : T⁻¹ ≤ Real.log 2 / 2) (X : ℕ) :
    primePrefix A T * Real.cos 1 - reciprocalEulerEdgeBound ≤
      (reciprocalAdaptiveMesh A T).lower -
        ((truncatedPrimeRectangle X A T T⁻¹).re -
          ReciprocalMellinSides.threeSides A T T⁻¹) := by
  rw [reciprocalAdaptiveMesh_eq hA hb, (dyadicPrimeMesh_endpoints hA hb hT _).1]
  exact sub_le_sub (count_cos_le_meshLower hA hb hT (by positivity))
    (abs_le.mp (truncatedEulerEdge_abs_le hu A T X)).2

/-- Exact signed decomposition at a regular height. Pruning contributes only
the one-sided mesh error. The even Euler series, complementary boundary and
signed real right-edge truncation error are kept intact. -/
theorem adaptiveReciprocalPrimeMeshUpper_signed {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hb : cutoff A = ∅) (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    let X := ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊
    adaptiveReciprocalPrimeMeshUpper A T =
      T ^ 2 * (-(∑' n, ReciprocalMellinSides.evenEulerTerm A T T⁻¹ n) / (4 * Real.pi) +
        ReciprocalMellinSides.boundaryDefect A T T⁻¹) -
      T ^ 2 * (primeRectangleAmplitude A T T⁻¹ - truncatedPrimeRectangle X A T T⁻¹).re +
      chebyshevTailFactor / Real.sqrt (Real.log T) + adaptiveMeshSlack A T := by
  dsimp only
  have h := scaled_sub_truncated_eq_rectangle A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊
  rw [ReciprocalMellinSides.contourResidual_eq_right_add_boundary hA hAT hb hr,
    ReciprocalMellinSides.rightDefect_eq_euler] at h
  rw [adaptiveReciprocalPrimeMeshUpper_eq_score]
  linarith only [h]

theorem adaptiveReciprocalPrimeMeshUpper_error {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hT : 2 ≤ T) :
    0 ≤ adaptiveReciprocalPrimeMeshUpper A T - T ^ 2 * contourResidual A T T⁻¹ ∧
      adaptiveReciprocalPrimeMeshUpper A T - T ^ 2 * contourResidual A T T⁻¹ ≤
        2 * (chebyshevTailFactor / Real.sqrt (Real.log T)) + 1 / T := by
  rw [adaptiveReciprocalPrimeMeshUpper_eq_score]
  have hs := adaptiveMeshSlack_bounds hA hb (by linarith : 1 ≤ T)
  have he := abs_le.mp (reciprocal_error_subquadratic_le hAT hT)
  constructor <;> linarith only [hs.1, hs.2, he.1, he.2]

/-- Open arithmetic obligation. Prove cofinal smallness of the signed reading,
including its complementary boundary, without using the right-hand side. -/
theorem cofinal_adaptiveReciprocalPrimeMeshUpper_iff_RH {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧ 2 ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧ adaptiveReciprocalPrimeMeshUpper A T < ε) ↔
      RiemannHypothesis := by
  rw [← cofinal_subquadratic_reciprocal_iff_RH hA hb]
  constructor
  · intro h ε he B
    obtain ⟨T, hB, hAT, hT, hr, hu⟩ := h ε he B
    refine ⟨T, hB, hAT, hT, hr, ?_⟩
    rw [adaptiveReciprocalPrimeMeshUpper_eq_score] at hu
    have hs := (adaptiveMeshSlack_bounds hA hb (by linarith : 1 ≤ T)).1
    linarith only [hu, hs]
  · intro h ε he B
    obtain ⟨T, hB, hAT, hT, hr, hu⟩ := h (ε / 2) (by positivity) (max B (2 / ε))
    have hbig := (le_max_right B (2 / ε)).trans hB
    have ht : 0 < T := by linarith
    have hi : 1 / T ≤ ε / 2 := (div_le_iff₀ ht).mpr (by
      have hp := (div_le_iff₀ he).mp hbig
      linarith only [hp])
    have hs := (adaptiveMeshSlack_bounds hA hb (by linarith : 1 ≤ T)).2
    refine ⟨T, (le_max_left B _).trans hB, hAT, hT, hr, ?_⟩
    rw [adaptiveReciprocalPrimeMeshUpper_eq_score]
    linarith only [hu, hs, hi]


/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.dyadicPrimeMesh_endpoints'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadicPrimeMesh_endpoints

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.dyadicPrimeMesh_evaluations_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadicPrimeMesh_evaluations_le

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.reciprocalAdaptiveMesh_evaluations_log_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocalAdaptiveMesh_evaluations_log_le

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.adaptiveLower_sub_rightCountCosine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptiveLower_sub_rightCountCosine

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.adaptiveLower_sub_truncatedEulerEdge_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptiveLower_sub_truncatedEulerEdge_ge

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.adaptiveReciprocalPrimeMeshUpper_signed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptiveReciprocalPrimeMeshUpper_signed

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.adaptiveReciprocalPrimeMeshUpper_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptiveReciprocalPrimeMeshUpper_error

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.cofinal_adaptiveReciprocalPrimeMeshUpper_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_adaptiveReciprocalPrimeMeshUpper_iff_RH

end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
