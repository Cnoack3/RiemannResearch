import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualInverseLogFractPairs
import RiemannResearch.Analysis.ActualZeroCountNormalization

/-!
# Exact rectangle probabilities for the absolute ordinates

Each threshold restricts the same uniform root label to an initial segment.
The size of their intersection is the smallest of the clipped rank bounds.
The signed cutoff uses a strict positive-ordinate count on the negative side
so that ties at either endpoint receive their full multiplicity.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualZeroOrdinate ThreePrimeFirstGap AriasRodgersHeight

private theorem exists_ordinate_ge (u : ℝ) : ∃ n : ℕ, u ≤ ordinate n := by
  refine ⟨Ncount 0 u, (lt_of_not_ge ?_).le⟩
  rw [ordinate_le_iff_count]
  exact lt_irrefl _

private def firstAtLeast (u : ℝ) : ℕ := Nat.find (exists_ordinate_ge u)

private theorem firstAtLeast_le_iff (u : ℝ) (n : ℕ) :
    firstAtLeast u ≤ n ↔ u ≤ ordinate n := by
  constructor
  · intro h
    have hu : u ≤ ordinate (firstAtLeast u) := Nat.find_spec (exists_ordinate_ge u)
    exact hu.trans (signedOrdinate_monotone (Int.ofNat_le.mpr h))
  · exact Nat.find_min' (exists_ordinate_ge u)

/-- First signed index whose ordinate is strictly above the given threshold. -/
def signedCutoff (t : ℝ) : ℤ :=
  if 0 ≤ t then (Ncount 0 t : ℤ) else -(firstAtLeast (-t) : ℤ)

theorem signedOrdinate_le_iff_cutoff (n : ℤ) (t : ℝ) :
    signedOrdinate n ≤ t ↔ n < signedCutoff t := by
  have hpos (j : ℕ) : 0 < ordinate j := by
    obtain ⟨T, hj, he⟩ := exists_cutoff_ordinate j
    rw [he]
    exact (cutoffOrdinate_bounds hj).1
  cases n with
  | ofNat j =>
    change ordinate j ≤ t ↔ (j : ℤ) < _
    by_cases ht : 0 ≤ t
    · rw [signedCutoff, if_pos ht, ordinate_le_iff_count]
      omega
    · rw [signedCutoff, if_neg ht]
      constructor <;> intro h
      · linarith [hpos j]
      · omega
  | negSucc j =>
    change -ordinate j ≤ t ↔ Int.negSucc j < _
    by_cases ht : 0 ≤ t
    · rw [signedCutoff, if_pos ht]
      exact iff_of_true ((neg_nonpos.mpr (hpos j).le).trans ht) (by omega)
    · rw [signedCutoff, if_neg ht]
      have h := firstAtLeast_le_iff (-t) j
      constructor
      · intro hj
        have : firstAtLeast (-t) ≤ j := h.mpr (by linarith)
        omega
      · intro hj
        have hh := h.mp (by omega)
        linarith

/-- Number of admissible labels for a lower rectangle, starting with all M roots. -/
def rectangleSize (b M : ℕ) : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℝ) → ℕ
  | 0, _, _ => M
  | d + 1, r, s => min (signedCutoff (s 0) - b - r 0).toNat
      (rectangleSize b M d (Fin.tail r) (Fin.tail s))

theorem lt_rectangleSize_iff (b M j d : ℕ) (r : Fin d → ℤ) (s : Fin d → ℝ) :
    j < rectangleSize b M d r s ↔ j < M ∧ ∀ i, ordinates (b + j) (r i) ≤ s i := by
  induction d with
  | zero => simp [rectangleSize]
  | succ d ih =>
    have hfirst : j < (signedCutoff (s 0) - b - r 0).toNat ↔ ordinates (b + j) (r 0) ≤ s 0 := by
      rw [ordinates, signedOrdinate_le_iff_cutoff]
      push_cast
      omega
    rw [rectangleSize, lt_min_iff, hfirst, ih, Fin.forall_fin_succ]
    simp only [Fin.tail]
    tauto

/-- Exact CDF of every finite projection of the absolute ordinate law at every real threshold. -/
theorem rectangle_mass {b M : ℕ} (hM : 0 < M) {d : ℕ} (r : Fin d → ℤ) (s : Fin d → ℝ) :
    (law b M : Measure Path).real {x | ∀ i, x (r i) ≤ s i} =
      (rectangleSize b M d r s : ℝ) / (M : ℝ) := by
  classical
  let A : Set Path := {x | ∀ i, x (r i) ≤ s i}
  have hA : MeasurableSet A := by
    change MeasurableSet {x : Path | ∀ i, x (r i) ≤ s i}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have h := UniformLabels.integral_law M hM (fun j => ordinates (b + j))
    (A.indicator (1 : Path → ℝ)) (measurable_const.indicator hA)
  rw [integral_indicator_one hA] at h
  change (UniformLabels.law M (fun j => ordinates (b + j)) : Measure Path).real A = _
  rw [h]
  congr 1
  have he : ((Finset.range M).filter fun j => ordinates (b + j) ∈ A) =
      Finset.range (rectangleSize b M d r s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact (lt_rectangleSize_iff b M j d r s).symm
  calc
    _ = ∑ _j ∈ ((Finset.range M).filter fun j => ordinates (b + j) ∈ A), (1 : ℝ) := by
      simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_filter]
    _ = _ := by rw [he]; simp

/-- The Riemann–von Mangoldt main term gives the distribution of one absolute
height relative to its upper cutoff. -/
theorem count_dilate_ratio (a : ℝ) (ha : 0 < a) :
    Tendsto (fun T : ℝ => (Ncount 0 (a * T) : ℝ) / Ncount 0 T) atTop (𝓝 a) := by
  have hat : Tendsto (fun T : ℝ => a * T) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    exact (eventually_ge_atTop (x / a)).mono fun T h => by
      simpa only [mul_comm T a] using (div_le_iff₀ ha).mp h
  have hlog : Tendsto (fun T : ℝ => Real.log (a * T) / Real.log T) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
      Tendsto (fun T : ℝ => Real.log a / Real.log T) atTop (𝓝 0)).add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    rw [Real.log_mul ha.ne' (by linarith : T ≠ 0), add_div, div_self (Real.log_pos hT).ne']
  have h := (((tendsto_count_div_mainTerm.comp hat).div tendsto_count_div_mainTerm one_ne_zero).mul
    hlog).const_mul a
  simp only [div_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hat.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_count_pos] with T hT haT hN
  have hT' : T ≠ 0 := by linarith
  have hN' : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  change a * (((Ncount 0 (a * T) : ℝ) / (a * T * Real.log (a * T) / (2 * Real.pi))) /
      ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))) *
      (Real.log (a * T) / Real.log T)) = _
  field_simp [ha.ne', hT', (Real.log_pos hT).ne', (Real.log_pos haT).ne', Real.pi_ne_zero, hN']

private theorem tendsto_single_rank_bound (r : ℤ) (a : ℝ) :
    Tendsto (fun T : ℝ => ((signedCutoff (a * T) - r).toNat : ℝ) / Ncount 0 T)
      atTop (𝓝 (max 0 a)) := by
  have hN := (tendsto_natCast_atTop_iff (R := ℝ)).2 prefixCount_atTop
  by_cases ha : 0 < a
  · rw [max_eq_right ha.le]
    have hr : Tendsto (fun T : ℝ => (r : ℝ) / Ncount 0 T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    have h := (count_dilate_ratio a ha).sub hr
    rw [sub_zero] at h
    have hat : Tendsto (fun T : ℝ => a * T) atTop atTop := by
      apply tendsto_atTop.mpr
      intro x
      exact (eventually_ge_atTop (x / a)).mono fun T h => by
        simpa only [mul_comm T a] using (div_le_iff₀ ha).mp h
    have hna := (prefixCount_atTop.comp hat).eventually_ge_atTop r.toNat
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hna] with T hT hTr
    change r.toNat ≤ Ncount 0 (a * T) at hTr
    rw [signedCutoff, if_pos (mul_nonneg ha.le hT.le), ← sub_div]
    congr 1
    have hi : (((Ncount 0 (a * T) : ℤ) - r).toNat : ℤ) = (Ncount 0 (a * T) : ℤ) - r := by
      omega
    exact_mod_cast hi.symm
  · have ha' := le_of_not_gt ha
    rw [max_eq_left ha']
    have hc : Tendsto (fun T : ℝ => ((-r).toNat : ℝ) / Ncount 0 T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    apply squeeze_zero' _ _ hc
    · exact Eventually.of_forall fun T => by positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hcut : signedCutoff (a * T) ≤ 0 := by
        have hp : a * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha' hT.le
        by_contra! hc
        have hz := (signedOrdinate_le_iff_cutoff 0 (a * T)).mpr hc
        change ordinate 0 ≤ a * T at hz
        obtain ⟨R, hR, he⟩ := exists_cutoff_ordinate 0
        rw [he] at hz
        exact (not_le_of_gt (cutoffOrdinate_bounds hR).1) (hz.trans hp)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (show (signedCutoff (a * T) - r).toNat ≤ (-r).toNat by omega)

/-- Finite rectangle CDF of one uniform value repeated in every coordinate. -/
def diagonalCdf : (d : ℕ) → (Fin d → ℝ) → ℝ
  | 0, _ => 1
  | d + 1, u => min (max 0 (u 0)) (diagonalCdf d (Fin.tail u))

/-- Every finite projection of the absolute heights divided by T has the
diagonal uniform rectangle limit under positive-prefix occurrence sampling. -/
theorem prefix_height_rectangle_tendsto (d : ℕ) (r : Fin d → ℤ) (u : Fin d → ℝ) :
    Tendsto (fun T : ℝ => (law 0 (Ncount 0 T) : Measure Path).real
      {x | ∀ i, x (r i) ≤ u i * T}) atTop (𝓝 (diagonalCdf d u)) := by
  have h (n : ℕ) (a : Fin n → ℤ) (v : Fin n → ℝ) :
      Tendsto (fun T : ℝ =>
        (rectangleSize 0 (Ncount 0 T) n a (fun i => v i * T) : ℝ) / Ncount 0 T)
        atTop (𝓝 (diagonalCdf n v)) := by
    induction n with
    | zero =>
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_count_pos] with T hT
      simp [diagonalCdf, rectangleSize, (by exact_mod_cast hT.ne' : (Ncount 0 T : ℝ) ≠ 0)]
    | succ n ih =>
      apply ((tendsto_single_rank_bound (a 0) (v 0)).min (ih (Fin.tail a) (Fin.tail v))).congr
      intro T
      simp only [rectangleSize, Nat.cast_zero, sub_zero, Nat.cast_min, Fin.tail]
      have hm (x y z : ℝ) (hz : 0 ≤ z) : min (x / z) (y / z) = min x y / z := by
        rcases le_total x y with h | h
        · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hz)]
        · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hz)]
      exact hm _ _ _ (Nat.cast_nonneg _)
  apply (h d r u).congr'
  filter_upwards [eventually_count_pos] with T hT
  exact (rectangle_mass hT r (fun i => u i * T)).symm

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.rectangle_mass'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rectangle_mass

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.prefix_height_rectangle_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefix_height_rectangle_tendsto

end RiemannResearch.Analysis.ActualOrdinatePath
