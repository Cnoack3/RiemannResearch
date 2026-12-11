import RiemannResearch.Probability.EventProbabilityLimit
import RiemannResearch.RH.ParetoOccupationEventTV
import RiemannResearch.RH.SparseParetoMellin

/-!
# Compatible spatial laws on windows of finite occupation mass

The local event estimate of PARETO_OCCUPATION_LAWS.md, Theorem 4, passes
to a probability on the original space of measures. The cutoffs here
index physical Mellin modes. For the sparse schedule only the modes in
the range of the chosen strictly increasing sequence have weight one.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations MellinSpectralMass PositiveOccupations
open RiemannResearch.Probability.FiniteSelection RiemannResearch.Probability.EventLimit

def localTVBound (p : ℕ → ℝ) (B : Set ℝ) (N : ℕ) : ℝ :=
  Real.exp (2 * ∑' j, p j * localMellinModeMass B j) *
    ∑' j, p (j + N) * localMellinModeMass B (j + N)

theorem localTVBound_tendsto (p : ℕ → ℝ) (B : Set ℝ) :
    Tendsto (localTVBound p B) atTop (𝓝 0) := by
  unfold localTVBound
  simpa only [mul_zero] using
    (tendsto_sum_nat_add (fun j => p j * localMellinModeMass B j)).const_mul
      (Real.exp (2 * ∑' j, p j * localMellinModeMass B j))

def windowCut (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (B : Set ℝ) (N : ℕ) :=
  (truncation p hp N).map (fun c => c.restrict B)

theorem windowCut_error (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1)
    {B : Set ℝ} (hB : MeasurableSet B)
    (hlocal : Summable (fun j => p j * localMellinModeMass B j))
    (N M : ℕ) (hNM : N ≤ M) (A : Set (Measure ℝ)) (hA : MeasurableSet A) :
    |(windowCut p hp B M).real A - (windowCut p hp B N).real A| ≤ localTVBound p B N := by
  let H := A.indicator (fun _ => (1:ℝ))
  have hH : Measurable H := measurable_const.indicator hA
  have h01 (c : Measure ℝ) : H c ∈ Icc (0:ℝ) 1 := by
    by_cases hc : c ∈ A <;> simp [H, hc]
  have he (n : ℕ) : (∫ c, H (c.restrict B) ∂truncation p hp n) = (windowCut p hp B n).real A := by
    let r := fun c : Measure ℝ => c.restrict B
    have hr : Measurable r := measurable_restriction hB
    have eq : (fun c => H (r c)) = (r ⁻¹' A).indicator (fun _ => (1:ℝ)) := by
      funext c
      by_cases hc : r c ∈ A <;> simp [H, hc]
    change (∫ c, H (r c) ∂truncation p hp n) = ((truncation p hp n).map r).real A
    rw [eq, integral_indicator_const _ (hr hA), smul_eq_mul, mul_one]
    simp only [Measure.real, Measure.map_apply hr hA]
  have h := truncation_spatial_tv p hp hB hNM hH h01
  rw [he, he] at h
  refine h.trans ?_
  let a := fun j => p j * localMellinModeMass B j
  have ha (j : ℕ) : 0 ≤ a j := by
    dsimp only [a]
    rw [← restricted_vector_sq]
    exact mul_nonneg (hp j).1 (sq_nonneg _)
  have hM : ∑ j ∈ Finset.range M, a j ≤ ∑' j, a j :=
    hlocal.sum_le_tsum _ (fun j _ => ha j)
  have htail : ∑ j ∈ Finset.Ico N M, a j ≤ ∑' j, a (j + N) := by
    have heq : (∑ j ∈ Finset.range N, a j) + ∑' j, a (j + N) = ∑' j, a j :=
      hlocal.sum_add_tsum_nat_add N
    have hsplit := Finset.sum_range_add_sum_Ico a hNM
    linarith only [hM, heq, hsplit]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM (by norm_num)))
    htail (Finset.sum_nonneg fun j _ => ha j) (Real.exp_pos _).le

/-- The compatible limits are probabilities on the space of measures.
The support statement tests every measurable event containing every
restriction of a finite simple counting measure. -/
structure WindowLaws {ι : Type*} (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1)
    (W : ι → Set ℝ) (P : ι → Measure (Measure ℝ)) : Prop where
  probability : ∀ i, IsProbabilityMeasure (P i)
  tv : ∀ i N, eventTV (P i) (windowCut p hp (W i) N) ≤ ENNReal.ofReal (localTVBound p (W i) N)
  events : ∀ i A, MeasurableSet A → Tendsto
    (fun N => (windowCut p hp (W i) N).real A) atTop (𝓝 ((P i).real A))
  consistent : ∀ i j, W i ⊆ W j → (P j).map (fun c => c.restrict (W i)) = P i
  support : ∀ i A, MeasurableSet A →
    (∀ (n : ℕ) (x : Fin n → ℝ), Function.Injective x → (atoms x).restrict (W i) ∈ A) → P i A = 1

private theorem eventTV_of_real_bound (P Q : Measure (Measure ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (b : ℝ)
    (h : ∀ A, MeasurableSet A → |P.real A - Q.real A| ≤ b) :
    eventTV P Q ≤ ENNReal.ofReal b := by
  apply iSup_le
  intro A
  have h₁ := ENNReal.ofReal_le_ofReal (abs_le.mp (h A.val A.property)).2
  have h₂ := ENNReal.ofReal_le_ofReal (show Q.real A.val - P.real A.val ≤ b by
    linarith only [(abs_le.mp (h A.val A.property)).1])
  rw [ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal] at h₁ h₂
  exact max_le h₁ h₂

theorem exists_window_laws {ι : Type*} (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0:ℝ) 1)
    (W : ι → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    (hs : ∀ i, Summable (fun j => p j * localMellinModeMass (W i) j)) :
    ∃ P, WindowLaws p hp W P := by
  obtain ⟨P, hP, he, hl, hc⟩ := exists_windows (truncation p hp) W hW
    (fun i => localTVBound p (W i)) (fun i => localTVBound_tendsto p (W i))
    (fun i => windowCut_error p hp (hW i) (hs i))
  refine ⟨P, hP, ?_, hl, hc, ?_⟩
  · intro i N
    have := hP i
    have : IsProbabilityMeasure (windowCut p hp (W i) N) :=
      Measure.isProbabilityMeasure_map (μ := truncation p hp N)
        (measurable_restriction (hW i)).aemeasurable
    exact eventTV_of_real_bound _ _ _ (he i N)
  · intro i A hA hgood
    have hi (n : ℕ) : windowCut p hp (W i) n A = 1 := by
      rw [windowCut, Measure.map_apply (measurable_restriction (hW i)) hA,
        truncation_eq_finite_schedule]
      exact continuum_support _ ((measurable_restriction (hW i)) hA) hgood
    have hl' : Tendsto (fun n => (windowCut p hp (W i) n).real A) atTop (𝓝 ((P i).real A)) :=
      hl i A hA
    have h : (P i).real A = 1 := tendsto_nhds_unique hl' (by simp [Measure.real, hi])
    exact (ENNReal.toReal_eq_one_iff (P i A)).mp h

theorem harmonic_window_laws {ι : Type*} (W : ι → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    [∀ i, IsFiniteMeasure (frequencyMeasure.restrict (W i))] :
    ∃ P, WindowLaws harmonicOccupation
      (fun j => ⟨(harmonicOccupation_pos j).le, harmonicOccupation_le_one j⟩) W P :=
  exists_window_laws _ _ W hW (fun i => harmonic_local_mass_summable (W i))

open scoped Classical in
def sparseOccupation (j : ℕ) : ℝ := if j ∈ Set.range SparseMellin.index then 1 else 0

theorem sparseOccupation_bounds (j : ℕ) : sparseOccupation j ∈ Icc (0:ℝ) 1 := by
  unfold sparseOccupation
  split <;> simp

theorem sparse_local_mass {B : Set ℝ} {R : ℕ} (hB : B ⊆ SparseMellin.box R) :
    Summable (fun j => sparseOccupation j * localMellinModeMass B j) := by
  let a := fun j => sparseOccupation j * localMellinModeMass B j
  have hz (j : ℕ) (hj : j ∉ Set.range SparseMellin.index) : a j = 0 := by
    simp [a, sparseOccupation, hj]
  apply (SparseMellin.index_strictMono.injective.summable_iff hz).mp
  have he : a ∘ SparseMellin.index = SparseMellin.mass B := by
    funext k
    simp [a, sparseOccupation, SparseMellin.mass]
  rw [he]
  exact SparseMellin.mass_summable hB

theorem sparse_window_laws {ι : Type*} (W : ι → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    (hb : ∀ i, ∃ R, W i ⊆ SparseMellin.box R) :
    ∃ P, WindowLaws sparseOccupation sparseOccupation_bounds W P := by
  apply exists_window_laws _ _ W hW
  intro i
  obtain ⟨R, hR⟩ := hb i
  exact sparse_local_mass hR

end RiemannResearch.RH.Pareto.OccupationLaw
