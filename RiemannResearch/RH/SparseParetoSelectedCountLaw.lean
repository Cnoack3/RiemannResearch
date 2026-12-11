import RiemannResearch.RH.SparseParetoBinomialTransform
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Total-variation convergence of the counts selected from actual occurrence labels

Integrating the count transform against a character of the unit circle
recovers each atom of the cardinality law. Its limit is the normalized
binomial moment of the global sparse count. Summing the overlap of the
two probability masses gives convergence in total variation.
-/

noncomputable section
open MeasureTheory Filter Set AddCircle
open scoped Topology ENNReal BigOperators

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature

open OccupationLaw
open RiemannResearch.Analysis.ActualZeroOrdinate (Copies)

def selectedCountLaw (N : ℕ) (T : ℝ) : PMF ℕ :=
  (occurrenceSubsetLaw N T).map Finset.card

private theorem real_mass_sum {α : Type*} (p : PMF α) :
    HasSum (fun i => (p i).toReal) 1 := by
  have h := ENNReal.hasSum_toReal p.tsum_coe_ne_top
  rwa [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at h

private theorem selectedCountLaw_mass (N : ℕ) (T : ℝ) (k : ℕ) :
    (selectedCountLaw N T k).toReal = ∑ s : Finset (Copies T),
      if k = s.card then (occurrenceSubsetLaw N T s).toReal else 0 := by
  classical
  rw [selectedCountLaw, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro s _
    split <;> simp_all
  · intro s _
    split <;> simp [PMF.apply_ne_top]

private theorem character_pow (x : AddCircle (1 : ℝ)) (k : ℕ) :
    fourier 1 x ^ k = fourier (k : ℤ) x := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, fourier_zero]
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]

private theorem weighted_character_integral (k n : ℕ) (a : ℝ) :
    (∫ x : AddCircle (1 : ℝ), fourier (-(k : ℤ)) x * (fourier 1 x ^ n * (a : ℂ))
      ∂haarAddCircle) = if k = n then (a : ℂ) else 0 := by
  simp_rw [character_pow, ← mul_assoc]
  rw [integral_mul_const]
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) (n : ℤ)) (k : ℤ)
  change (∫ x : AddCircle (1 : ℝ), fourier (-(k : ℤ)) x * fourier (n : ℤ) x
    ∂haarAddCircle) = _ at h
  rw [h]
  by_cases he : k = n
  · subst n
    simp
  · simp [he]

private theorem finite_coefficient {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (d : ι → ℕ) (k : ℕ) :
    (∫ x : AddCircle (1 : ℝ), fourier (-(k : ℤ)) x *
      (∑ i ∈ S, fourier 1 x ^ d i * (a i : ℂ)) ∂haarAddCircle) =
      ∑ i ∈ S, if k = d i then (a i : ℂ) else 0 := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => weighted_character_integral _ _ _
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport
    · exact (fourier _).continuous.mul (((fourier _).continuous.pow _).mul continuous_const)
    · exact HasCompactSupport.of_compactSpace _

private theorem finite_bound {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (d : ι → ℕ) (k : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖fourier (-(k : ℤ)) x * (∑ i ∈ S, fourier 1 x ^ d i * (a i : ℂ))‖ ≤ ∑ i ∈ S, a i := by
  have hn (m : ℤ) : ‖fourier m x‖ = 1 := Circle.norm_coe _
  rw [norm_mul, hn, one_mul]
  apply (norm_sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul, norm_pow, hn, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg (ha i)]

variable {L : Measure (Measure ℝ)} (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L)

private def normalizedMoment (L : Measure (Measure ℝ)) (z : ℂ) : ℂ :=
  (∫ c, (1 + z) ^ count (Ioc (0 : ℝ) 1) c ∂L) /
  ∫ c, (2 : ℂ) ^ count (Ioc (0 : ℝ) 1) c ∂L

include hL in
private theorem normalizedMoment_coefficient (k : ℕ) :
    (∫ x : AddCircle (1 : ℝ), fourier (-(k : ℤ)) x * normalizedMoment L (fourier 1 x)
      ∂haarAddCircle) = (((globalSelectionCount hL k).toReal : ℝ) : ℂ) := by
  let p := globalSelectionCount hL
  let F (N : ℕ) (x : AddCircle (1 : ℝ)) :=
    fourier (-(k : ℤ)) x * ∑ i ∈ Finset.range N, fourier 1 x ^ i * ((p i).toReal : ℂ)
  have hi : Tendsto (fun N => ∫ x, F N x ∂haarAddCircle) atTop
      (𝓝 (∫ x : AddCircle (1 : ℝ), fourier (-(k : ℤ)) x * normalizedMoment L (fourier 1 x)
        ∂haarAddCircle)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · apply Eventually.of_forall
      intro N
      apply Continuous.aestronglyMeasurable
      exact (fourier _).continuous.mul
        (continuous_finsetSum _ fun i _ => ((fourier _).continuous.pow i).mul continuous_const)
    · refine ⟨1, Eventually.of_forall fun N => ae_of_all _ fun x => ?_⟩
      apply (finite_bound _ _ (fun _ => ENNReal.toReal_nonneg) id k x).trans
      rw [← (real_mass_sum p).tsum_eq]
      exact (real_mass_sum p).summable.sum_le_tsum _ (fun _ _ => ENNReal.toReal_nonneg)
    · exact ae_of_all _ fun x =>
        ((globalSelectionCount_hasSum hL (fourier 1 x)).tendsto_sum_nat).const_mul _
  apply tendsto_nhds_unique hi
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with N hN
  rw [show (∫ x, F N x ∂haarAddCircle) =
      ∑ i ∈ Finset.range N, if k = i then (((p i).toReal : ℝ) : ℂ) else 0 from
        finite_coefficient _ _ id k]
  simp [Finset.mem_range.mpr hN,p]

include hL in
theorem selectedCountLaw_atom_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) (k : ℕ) :
    Tendsto (fun T => (selectedCountLaw (rank T) T k).toReal) atTop
      (𝓝 ((globalSelectionCount hL k).toReal)) := by
  let F (T : ℝ) (x : AddCircle (1 : ℝ)) :=
    fourier (-(k : ℤ)) x * subsetCountPGF (rank T) T (fourier 1 x)
  have hi : Tendsto (fun T => ∫ x, F T x ∂haarAddCircle) atTop
      (𝓝 (∫ x : AddCircle (1 : ℝ), fourier (-(k : ℤ)) x * normalizedMoment L (fourier 1 x)
        ∂haarAddCircle)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · apply Eventually.of_forall
      intro T
      apply Continuous.aestronglyMeasurable
      exact (fourier _).continuous.mul
        (continuous_finsetSum _ fun i _ => ((fourier _).continuous.pow i.card).mul continuous_const)
    · refine ⟨1, Eventually.of_forall fun T => ae_of_all _ fun x => ?_⟩
      apply (finite_bound _ _ (fun _ => ENNReal.toReal_nonneg) _ k x).trans
      exact le_of_eq (by simpa only [tsum_fintype] using
        (real_mass_sum (occurrenceSubsetLaw (rank T) T)).tsum_eq)
    · exact ae_of_all _ fun x =>
        (subsetCountPGF_tendsto_global_ratio hL hr (fourier 1 x)).const_mul _
  have he (T : ℝ) : (∫ x, F T x ∂haarAddCircle) = ((selectedCountLaw (rank T) T k).toReal : ℂ) := by
    rw [selectedCountLaw_mass, Complex.ofReal_sum]
    apply (finite_coefficient Finset.univ (fun s => (occurrenceSubsetLaw (rank T) T s).toReal)
      Finset.card k).trans
    apply Finset.sum_congr rfl
    intro s _
    split <;> simp_all
  simp only [he, normalizedMoment_coefficient hL] at hi
  exact Complex.continuous_re.continuousAt.tendsto.comp hi

/-- Discrete Scheffé convergence in total variation along any filter. -/
theorem pmf_totalVariation_tendsto_of_atoms {ι : Type*} {l : Filter ι}
    (a : ι → PMF ℕ) (b : PMF ℕ)
    (ha : ∀ k, Tendsto (fun T => (a T k).toReal) l (𝓝 (b k).toReal)) :
    Tendsto (fun T => (1 / 2 : ℝ) * ∑' k, |(a T k).toReal - (b k).toReal|) l (𝓝 0) := by
  let p := fun T k => (a T k).toReal
  let q := fun k => (b k).toReal
  have hq := real_mass_sum b
  have ho : Tendsto (fun T => ∑' k, min (p T k) (q k)) l (𝓝 (∑' k, q k)) := by
    apply tendsto_tsum_of_dominated_convergence hq.summable
    · intro k
      simpa only [p, q, min_self] using (ha k).min
        (tendsto_const_nhds (x := q k))
    · exact Eventually.of_forall fun T k => by
        rw [Real.norm_of_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        exact min_le_right _ _
  have eqs (T : ι) :
      (∑' k, |p T k - q k|) = 2 - 2 * ∑' k, min (p T k) (q k) := by
    have hs := hq.summable.of_nonneg_of_le
      (fun k => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun k => min_le_right (p T k) (q k))
    have ha := (real_mass_sum (a T)).add hq
    have hh := ha.sub (hs.hasSum.mul_left 2)
    have he (k : ℕ) : |p T k - q k| = p T k + q k - 2 * min (p T k) (q k) := by
      rcases le_total (p T k) (q k) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
        ring
    simp_rw [he]
    simpa only [p, q, one_add_one_eq_two] using hh.tsum_eq
  change Tendsto (fun T => (1 / 2 : ℝ) * ∑' k, |p T k - q k|) l (𝓝 0)
  simp only [eqs]
  have hqsum : (∑' k, q k) = 1 := hq.tsum_eq
  simpa only [hqsum, mul_one, sub_self, mul_zero] using
    (tendsto_const_nhds (x := (2 : ℝ))).sub (ho.const_mul 2) |>.const_mul (1 / 2 : ℝ)

/-- On discrete counts, twice the total variation is the sum of absolute differences. -/
theorem selectedCountLaw_totalVariation_tendsto {rank : ℝ → ℕ} (hr : Tendsto rank atTop atTop) :
    Tendsto (fun T => (1 / 2 : ℝ) * ∑' k,
      |(selectedCountLaw (rank T) T k).toReal - (globalSelectionCount hL k).toReal|)
      atTop (𝓝 0) :=
  pmf_totalVariation_tendsto_of_atoms _ _ (selectedCountLaw_atom_tendsto hL hr)

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
