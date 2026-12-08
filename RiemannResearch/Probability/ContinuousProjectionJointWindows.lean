import RiemannResearch.Probability.ContinuousProjectionGenerating
import RiemannResearch.Probability.ContinuousProjectionDensity

/-!
# The joint Fredholm determinant of disjoint counting windows

Weighted Andréief for the projection density gives the full multivariate
count generating function. All windows use the same configuration.
For finite projection DPPs see Hough, Krishnapur, Peres and Virág,
<https://arxiv.org/abs/math/0503110>, Section 2.
-/

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate

namespace ProbabilityTheory.ContinuousProjectionDPP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  {n m : ℕ}

/-- Exact multivariate count generating function of the finite projection law. -/
theorem jointWindowCount_generating_det (ψ : Fin n → X → ℂ)
    (hψ : ∀ i, MemLp (ψ i) 2 μ)
    (ho : ∀ i j, (∫ t, conj (ψ i t) * ψ j t ∂μ) = if i = j then 1 else 0)
    (W : Fin m → Set X) (hW : ∀ j, MeasurableSet (W j))
    (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (z : Fin m → ℂ) :
    (∫ x, ∏ j, (z j) ^ windowCount (W j) x ∂law μ ψ) =
      (1 + ∑ j, (z j - 1) • windowCompression μ ψ (W j)).det := by
  classical
  let w (t : X) := ∏ j, if t ∈ W j then z j else 1
  have he (i k : Fin n) :
      (fun t => w t * (conj (ψ i t) * ψ k t)) =
        fun t => conj (ψ i t) * ψ k t + ∑ j,
          (z j - 1) * (W j).indicator (fun a => conj (ψ i a) * ψ k a) t := by
    funext t
    by_cases hex : ∃ i, t ∈ W i
    · obtain ⟨j, hj⟩ := hex
      have hout (l : Fin m) (hl : l ≠ j) : t ∉ W l :=
        fun ht => Set.disjoint_left.mp (hd l j hl) ht hj
      unfold w
      rw [Finset.prod_eq_single j, Finset.sum_eq_single j]
      · simp [hj]; ring
      · intro l _ hl; simp [hout l hl]
      · simp
      · intro l _ hl; simp [hout l hl]
      · simp
    · have hnone : ∀ j, t ∉ W j := fun j hj => hex ⟨j, hj⟩
      simp [w, hnone]
  have hint (i k : Fin n) (j : Fin m) : Integrable
      (fun t => (z j - 1) * (W j).indicator (fun a => conj (ψ i a) * ψ k a) t) μ :=
    ((integrable_cross_of_memLp ψ hψ i k).indicator (hW j)).const_mul _
  have hc (i k : Fin n) : Integrable (fun t => w t * (conj (ψ i t) * ψ k t)) μ := by
    rw [he]
    exact (integrable_cross_of_memLp ψ hψ i k).add (integrable_finsetSum _ fun j _ => hint i k j)
  have hmat : ((fun i k => ∫ t, w t * (conj (ψ i t) * ψ k t) ∂μ) :
      Matrix (Fin n) (Fin n) ℂ) = (1 : Matrix (Fin n) (Fin n) ℂ) +
        ∑ j, (z j - 1) • windowCompression μ ψ (W j) := by
    ext i k
    rw [he, integral_add (integrable_cross_of_memLp ψ hψ i k)
      (integrable_finsetSum _ fun j _ => hint i k j),
      integral_finsetSum _ (fun j _ => hint i k j), ho]
    simp [Matrix.one_apply, Matrix.sum_apply, integral_const_mul, integral_indicator, hW,
      windowCompression]
  have hw := integral_weighted_squaredDet ψ w hc
  rw [hmat] at hw
  rw [law, integral_withDensity_eq_integral_toReal_smul₀
    (integrable_density (integrable_squaredDet ψ hψ)).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg ψ _), Complex.real_smul]
  have hp (x : Fin n → X) : (∏ i, w (x i)) = ∏ j, z j ^ windowCount (W j) x := by
    unfold w
    rw [Finset.prod_comm]
    simp_rw [prod_windowWeight]
  have hf : (fun x : Fin n → X => (density ψ x : ℂ) * ∏ j, z j ^ windowCount (W j) x) =
      fun x => ((∏ i, w (x i)) * (squaredDet ψ x : ℂ)) / (n.factorial : ℂ) := by
    funext x
    rw [hp]
    simp only [density, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [hf, integral_div, hw]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)

end ProbabilityTheory.ContinuousProjectionDPP
