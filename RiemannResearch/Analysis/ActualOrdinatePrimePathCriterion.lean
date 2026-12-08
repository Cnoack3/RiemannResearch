import RiemannResearch.Analysis.ActualOrdinatePrimeTests
import RiemannResearch.Analysis.ActualInfiniteConsecutiveGapPatch
import RiemannResearch.Analysis.AriasRodgersPrimeRanks
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Countable joint ordinate laws from moving prime tests

Lévy's continuity theorem on each finite projection, followed by countable
product convergence, gives tests for any proposed path law. Anchoring pulls
the tests back to absolute ordinates before any prime powers are selected.
The target is a specified probability measure on the real two-sided paths.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualInfinitePrimeTorus ThreePrimeFirstGap AriasRodgersPrimeRanks

private def euclideanProjection {d : ℕ} (r : Fin (d + 1) → ℤ) (x : Path) :
    EuclideanSpace ℝ (Fin (d + 1)) := asEuclidean d (select r x)

private theorem continuous_euclideanProjection {d : ℕ} (r : Fin (d + 1) → ℤ) :
    Continuous (euclideanProjection r) := (asEuclidean d).continuous.comp (continuous_select r)

private theorem projected_charFun (V : ProbabilityMeasure Path) {d : ℕ} (r : Fin (d + 1) → ℤ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    charFun (V.map (continuous_euclideanProjection r).measurable.aemeasurable : Measure _) ξ =
      fourier (V : Measure Path) r (fun i => ξ i) := by
  let f (v : EuclideanSpace ℝ (Fin (d + 1))) := Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  change (∫ v, f v ∂Measure.map (euclideanProjection r) (V : Measure Path)) = _
  rw [integral_map (continuous_euclideanProjection r).measurable.aemeasurable
    hf.aestronglyMeasurable, fourier]
  congr 1
  funext x
  have hi : inner ℝ (euclideanProjection r x) ξ = ∑ i, ξ i * x (r i) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply]
    change x (r i) * ξ i = _
    ring
  simp only [f, hi, cylinder, OrdinateLagPhase.phase, one_mul, mul_comm Complex.I]

private theorem finite_projection_iff (V : ℕ → ProbabilityMeasure Path)
    (Q : ProbabilityMeasure Path)
    {d : ℕ} (r : Fin (d + 1) → ℤ) :
    Tendsto (fun n => (V n).map (measurable_select r).aemeasurable) atTop
      (𝓝 (Q.map (measurable_select r).aemeasurable)) ↔
    ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      Tendsto (fun n => fourier (V n : Measure Path) r (fun i => ξ i)) atTop
        (𝓝 (fourier (Q : Measure Path) r (fun i => ξ i))) := by
  let e := asEuclidean d
  have hto (W : ProbabilityMeasure Path) :
      (W.map (measurable_select r).aemeasurable).map e.continuous.measurable.aemeasurable =
        W.map (continuous_euclideanProjection r).measurable.aemeasurable := by
    apply Subtype.ext
    change Measure.map e (Measure.map (select r) (W : Measure Path)) = _
    rw [Measure.map_map e.continuous.measurable (measurable_select r)]
    rfl
  have hback (W : ProbabilityMeasure Path) :
      (W.map (continuous_euclideanProjection r).measurable.aemeasurable).map
        e.symm.continuous.measurable.aemeasurable = W.map (measurable_select r).aemeasurable := by
    apply Subtype.ext
    change Measure.map e.symm (Measure.map (euclideanProjection r) (W : Measure Path)) = _
    rw [Measure.map_map e.symm.continuous.measurable
      (continuous_euclideanProjection r).measurable]
    have he : e.symm ∘ euclideanProjection r = select (E := ℝ) r := by
      funext x
      exact e.symm_apply_apply (select r x)
    rw [he]
    rfl
  constructor
  · intro h ξ
    have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h e.continuous
    simp only [hto] at hw
    simpa only [projected_charFun] using (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hw) ξ
  · intro h
    have hw : Tendsto
        (fun n => (V n).map (continuous_euclideanProjection r).measurable.aemeasurable)
        atTop (𝓝 (Q.map (continuous_euclideanProjection r).measurable.aemeasurable)) := by
      apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
      intro ξ
      simpa only [projected_charFun] using h ξ
    simpa only [hback] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw e.symm.continuous

/-- Fourier tests of the absolute positions characterize the two-sided path law. -/
theorem path_tendsto_iff_fourier (μ : ℝ → ProbabilityMeasure Path) (Q : ProbabilityMeasure Path) :
    Tendsto μ atTop (𝓝 Q) ↔ ∀ d (r : Fin (d + 1) → ℤ) (ξ : EuclideanSpace ℝ (Fin (d + 1))),
      Tendsto (fun T => fourier (μ T : Measure Path) r (fun i => ξ i)) atTop
        (𝓝 (fourier (Q : Measure Path) r (fun i => ξ i))) := by
  constructor
  · intro h d r ξ
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro t ht
    exact (finite_projection_iff (fun n => μ (t n)) Q r).1
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h.comp ht)
        (continuous_select r)) ξ
  · intro h
    let e := Equiv.intEquivNat
    let enum (W : ProbabilityMeasure Path) := W.map (measurable_select e.symm).aemeasurable
    have he (W : ProbabilityMeasure Path) (d : ℕ) :
        (enum W).map (continuous_projectBlock d).measurable.aemeasurable =
          W.map (measurable_select (fun i : Fin (d + 1) => e.symm i.val)).aemeasurable := by
      apply Subtype.ext
      change Measure.map (projectBlock d) (Measure.map (select e.symm) (W : Measure Path)) = _
      rw [Measure.map_map (continuous_projectBlock d).measurable (measurable_select e.symm)]
      rfl
    have henum : Tendsto (fun T => enum (μ T)) atTop (𝓝 (enum Q)) := by
      apply Filter.tendsto_iff_seq_tendsto.mpr
      intro t ht
      apply ThreePrimeFirstGap.tendsto_of_prefix_laws
      intro d
      simp only [Function.comp_apply, he]
      exact (finite_projection_iff (fun n => μ (t n)) Q _).2 (fun ξ => (h d _ ξ).comp ht)
    have hback (W : ProbabilityMeasure Path) :
        (enum W).map (measurable_select e).aemeasurable = W := by
      apply Subtype.ext
      change Measure.map (select e) (Measure.map (select e.symm) (W : Measure Path)) = _
      rw [Measure.map_map (measurable_select e) (measurable_select e.symm)]
      have hid : select (E := ℝ) e ∘ select e.symm = (id : Path → Path) := by
        funext x k
        simp [select]
      rw [hid, Measure.map_id]
      rfl
    simpa only [hback] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ henum
      (continuous_select (E := ℝ) e)

private def precision (T : ℝ) : ℝ := (max 1 T)⁻¹

private theorem precision_pos (T : ℝ) : 0 < precision T :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private theorem precision_tendsto : Tendsto precision atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).congr'
  exact (eventually_ge_atTop (1 : ℝ)).mono fun T hT => by simp [precision, max_eq_right hT]

/-- A common height bound for all offsets between minus and plus the number of roots. -/
def windowHeightBound (b M : ℕ) : ℝ :=
  |AriasRodgersHeight.signedOrdinate ((b : ℤ) - M)| +
    |AriasRodgersHeight.signedOrdinate ((b : ℤ) + 2 * M)|

private theorem abs_ordinate_le_windowHeightBound {b M j : ℕ} (hj : j < M) {r : ℤ}
    (hr : -(M : ℤ) ≤ r ∧ r ≤ (M : ℤ)) : |ordinates (b + j) r| ≤ windowHeightBound b M := by
  have hj' : (j : ℤ) < M := by exact_mod_cast hj
  have hlo := AriasRodgersHeight.signedOrdinate_monotone
    (show (b : ℤ) - M ≤ ((b + j : ℕ) : ℤ) + r by push_cast; omega)
  have hhi := AriasRodgersHeight.signedOrdinate_monotone
    (show ((b + j : ℕ) : ℤ) + r ≤ (b : ℤ) + 2 * M by push_cast; omega)
  unfold ordinates windowHeightBound
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (AriasRodgersHeight.signedOrdinate ((b : ℤ) - M)),
      abs_nonneg (AriasRodgersHeight.signedOrdinate ((b : ℤ) + 2 * M))]
  · linarith [le_abs_self (AriasRodgersHeight.signedOrdinate ((b : ℤ) + 2 * M)),
      abs_nonneg (AriasRodgersHeight.signedOrdinate ((b : ℤ) - M))]

private theorem heightMass_le_window {b M d : ℕ} (hM : 0 < M) (hd : d ≤ M)
    (r : Fin d → ℤ) (hr : ∀ i, -(M : ℤ) ≤ r i ∧ r i ≤ (M : ℤ)) :
    heightMass b M r ≤ (M : ℝ) * windowHeightBound b M := by
  have he : 0 ≤ windowHeightBound b M := by unfold windowHeightBound; positivity
  unfold heightMass
  apply (div_le_iff₀ (by exact_mod_cast hM : 0 < (M : ℝ))).2
  calc
    _ ≤ ∑ _j ∈ Finset.range M, ∑ _i : Fin d, windowHeightBound b M :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ =>
        abs_ordinate_le_windowHeightBound (Finset.mem_range.mp hj) (hr i)
    _ = (M : ℝ) * ((d : ℝ) * windowHeightBound b M) := by simp
    _ ≤ (M : ℝ) * ((M : ℝ) * windowHeightBound b M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) he)
        (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem window_pos (b M : ℕ) : 0 < (M : ℝ) * windowHeightBound b M + 1 := by
  unfold windowHeightBound
  positivity

/-- One consecutive prime pair for all projections of size at most M with offsets in [-M,M]. -/
def meshIndex (T : ℝ) (b M : ℕ) : ℕ :=
  (exists_small_primeStep (heightPrime T) (div_pos (precision_pos T) (window_pos b M))).choose

theorem meshIndex_spec (T : ℝ) (b M : ℕ) :
    let n := meshIndex T b M
    (heightPrime T : ℕ) < (orderedPrime n : ℕ) ∧
      logPrimeStep (orderedPrime n) (orderedPrime (n + 1)) < (max 1 T)⁻¹ /
        ((M : ℝ) * windowHeightBound b M + 1) :=
  (exists_small_primeStep (heightPrime T)
    (div_pos (precision_pos T) (window_pos b M))).choose_spec

def resolvedFourier (T : ℝ) (b M : ℕ) {d : ℕ} (r : Fin d → ℤ) (ξ : Fin d → ℝ) : ℂ :=
  let n := meshIndex T b M
  primeFourier (law b M : Measure Path) r
    (fun i => calibratedWord (heightPrime T) (orderedPrime n) (orderedPrime (n + 1)) (ξ i))

theorem resolvedFourier_error {b M : ℕ} (hM : 0 < M) (T : ℝ) {d : ℕ} (hd : d ≤ M)
    (r : Fin d → ℤ) (hr : ∀ i, -(M : ℤ) ≤ r i ∧ r i ≤ (M : ℤ)) (ξ : Fin d → ℝ) :
    ‖resolvedFourier T b M r ξ - fourier (law b M : Measure Path) r ξ‖ < (max 1 T)⁻¹ := by
  let n := meshIndex T b M
  let h := logPrimeStep (orderedPrime n) (orderedPrime (n + 1))
  have hp : 0 < h := logPrimeStep_pos (orderedPrime_next n).1
  have hh := (lt_div_iff₀ (window_pos b M)).mp (meshIndex_spec T b M).2
  change h * ((M : ℝ) * windowHeightBound b M + 1) < _ at hh
  have hB : 0 ≤ (M : ℝ) * windowHeightBound b M := by unfold windowHeightBound; positivity
  calc
    _ ≤ h / 2 * heightMass b M r :=
      calibratedFourier_error hM r ξ (heightPrime T) _ _ (orderedPrime_next n).1
    _ ≤ h / 2 * ((M : ℝ) * windowHeightBound b M) :=
      mul_le_mul_of_nonneg_left (heightMass_le_window hM hd r hr) (by positivity)
    _ < _ := by nlinarith [mul_nonneg hp.le hB]

theorem resolvedFourier_tendsto_iff (b M : ℝ → ℕ) (hM : Tendsto M atTop atTop) {d : ℕ}
    (r : Fin d → ℤ) (ξ : ℝ → Fin d → ℝ) (z : ℂ) :
    Tendsto (fun T => resolvedFourier T (b T) (M T) r (ξ T)) atTop (𝓝 z) ↔
      Tendsto (fun T => fourier (law (b T) (M T) : Measure Path) r (ξ T)) atTop (𝓝 z) := by
  have hd : Tendsto (fun T => resolvedFourier T (b T) (M T) r (ξ T) -
      fourier (law (b T) (M T) : Measure Path) r (ξ T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ precision_tendsto
    have hi := (tendsto_natCast_atTop_atTop (R := ℤ)).comp hM
    have hwin : ∀ᶠ T : ℝ in atTop, ∀ i : Fin d, -(M T : ℤ) ≤ r i ∧ r i ≤ (M T : ℤ) := by
      apply Filter.eventually_all.mpr
      intro i
      filter_upwards [hi.eventually_ge_atTop (-(r i)), hi.eventually_ge_atTop (r i)] with T hl hu
      change -(r i) ≤ (M T : ℤ) at hl
      change r i ≤ (M T : ℤ) at hu
      exact ⟨by omega, hu⟩
    filter_upwards [hwin, hM.eventually_ge_atTop d, hM.eventually_gt_atTop 0] with T hw hd hpos
    exact (resolvedFourier_error hpos T hd r hw (ξ T)).le
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [sub_add_cancel, zero_add] using hd.add h

/-- Prime tests of the original heights characterize any proposed real path limit. -/
theorem absolute_path_iff_prime (b M : ℝ → ℕ) (hM : Tendsto M atTop atTop)
    (Q : ProbabilityMeasure Path) :
    Tendsto (fun T => law (b T) (M T)) atTop (𝓝 Q) ↔
      ∀ d (r : Fin (d + 1) → ℤ) (ξ : EuclideanSpace ℝ (Fin (d + 1))),
        Tendsto (fun T => resolvedFourier T (b T) (M T) r (fun i => ξ i)) atTop
          (𝓝 (fourier (Q : Measure Path) r (fun i => ξ i))) := by
  rw [path_tendsto_iff_fourier]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro r
  apply forall_congr'
  intro ξ
  exact (resolvedFourier_tendsto_iff b M hM r (fun _ i => ξ i) _).symm

/-- First build the law of the absolute ordinates, then anchor and scale it.
Its full weak limit is equivalent to calibrated prime tests on the original heights. -/
theorem anchored_path_iff_prime (b M : ℝ → ℕ) (hM : Tendsto M atTop atTop)
    (c : ℝ → ℝ) (Q : ProbabilityMeasure Path) :
    Tendsto (fun T => (law (b T) (M T)).map (continuous_anchor (c T)).measurable.aemeasurable)
      atTop (𝓝 Q) ↔ ∀ d (r : Fin (d + 1) → ℤ) (ξ : EuclideanSpace ℝ (Fin (d + 1))),
        Tendsto (fun T => resolvedFourier T (b T) (M T) (Fin.cons 0 r)
          (Fin.cons (-(c T * ∑ i, ξ i)) (fun i => c T * ξ i))) atTop
          (𝓝 (fourier (Q : Measure Path) r (fun i => ξ i))) := by
  rw [path_tendsto_iff_fourier]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro r
  apply forall_congr'
  intro ξ
  simp only [ProbabilityMeasure.toMeasure_map, fourier_anchor]
  exact (resolvedFourier_tendsto_iff b M hM (Fin.cons 0 r)
    (fun T => Fin.cons (-(c T * ∑ i, ξ i)) (fun i => c T * ξ i)) _).symm

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.resolvedFourier_error'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms resolvedFourier_error

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.absolute_path_iff_prime'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms absolute_path_iff_prime

/-- info: 'RiemannResearch.Analysis.ActualOrdinatePath.anchored_path_iff_prime'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_path_iff_prime

end RiemannResearch.Analysis.ActualOrdinatePath
