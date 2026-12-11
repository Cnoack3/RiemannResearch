import RiemannResearch.RH.SparseParetoArithmeticCore
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Sampling a fixed Taylor jet on a real interval

The constant coefficient of a polynomial of any fixed degree is a bounded
functional of its values in the ordinary square-integral norm on [1,2].
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore

private def sampleMeasure := (volume : Measure ℝ).restrict (Set.Icc 1 2)

private theorem power_memLp (n : ℕ) :
    MemLp (fun x : ℝ => (x : ℂ)^n) 2 sampleMeasure := by
  have hc := Complex.continuous_ofReal.pow n
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    ((hc.norm.pow 2).integrableOn_Icc)

private def sampleVector (n : ℕ) : Lp ℂ 2 sampleMeasure :=
  (power_memLp n).toLp _

private def sampleMap (d : ℕ) : (Fin (d + 1) → ℂ) →ₗ[ℂ] Lp ℂ 2 sampleMeasure :=
  Fintype.linearCombination ℂ fun j => sampleVector j.val

private theorem sampleMap_ae (d : ℕ) (b : Fin (d + 1) → ℂ) :
    ⇑(sampleMap d b) =ᵐ[sampleMeasure] fun x => ∑ j, b j * (x : ℂ)^j.val := by
  let v := fun j : Fin (d + 1) => b j • sampleVector j.val
  have h (j : Fin (d + 1)) : ⇑(v j) =ᵐ[sampleMeasure] fun x => b j * (x : ℂ)^j.val := by
    filter_upwards [Lp.coeFn_smul (b j) (sampleVector j.val),
      (power_memLp j.val).coeFn_toLp] with x hx hv
    exact hx.trans (congrArg (b j * ·) hv)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, ae_all_iff.2 h] with x hx hv
  exact hx.trans (Finset.sum_congr rfl fun j _ => hv j)

private theorem sampleMap_injective (d : ℕ) : Function.Injective (sampleMap d) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.2
  intro b hb
  let P : Polynomial ℂ := ∑ j, Polynomial.C (b j) * Polynomial.X ^ j.val
  have heval (x : ℝ) : P.eval (Complex.ofReal x) = ∑ j, b j * (x : ℂ) ^ j.val := by
    simp [P, Polynomial.eval_finsetSum]
  have hv := sampleMap_ae d b
  rw [hb] at hv
  have hz : ∀ᵐ x ∂sampleMeasure, P.eval (Complex.ofReal x) = 0 := by
    filter_upwards [hv, Lp.coeFn_zero ℂ 2 sampleMeasure] with x hx h0
    exact (heval x).trans (hx.symm.trans h0)
  have hP : P = 0 := by
    by_contra hn
    have hfin : {x : ℝ | P.eval (Complex.ofReal x) = 0}.Finite :=
      (Polynomial.finite_setOfPred_isRoot hn).preimage Complex.ofReal_injective.injOn
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), P.eval (Complex.ofReal x) ≠ 0 := by
      simpa only [ae_iff, not_not] using hfin.measure_zero volume
    have hfalse : ∀ᵐ _ ∂sampleMeasure, False := by
      filter_upwards [hz, ae_restrict_of_ae hne] with x hx hnx
      exact hnx hx
    have hμ : sampleMeasure Set.univ = 0 := by simpa [ae_iff] using hfalse
    norm_num [sampleMeasure, Measure.restrict_apply_univ, Real.volume_Icc] at hμ
  funext j
  have hj : P.coeff j.val = b j := by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp [Polynomial.coeff_C_mul]
    · intro l _ hlj
      have hval : l.val ≠ j.val := fun h => hlj (Fin.ext h)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hval]
    · simp
  rw [← hj, hP]
  simp

/-- Every Taylor coefficient is bounded by the same degree-dependent sampling constant. -/
theorem fixedDegree_all_coefficients (d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ (b : Fin (d + 1) → ℂ) (j : Fin (d+1)),
    ‖b j‖^2 ≤ K * ∫ x in Set.Icc (1 : ℝ) 2, ‖∑ j, b j * (x : ℂ)^j.val‖^2 := by
  obtain ⟨K, hK, hanti⟩ := (sampleMap d).injective_iff_antilipschitz.mp (sampleMap_injective d)
  refine ⟨(K : ℝ)^2, by positivity, fun b j => ?_⟩
  have hdist := hanti.le_mul_dist b 0
  rw [map_zero, dist_zero_right, dist_zero_right] at hdist
  have hle := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm b j).trans hdist) 2
  rw [mul_pow] at hle
  have he := L2.inner_def (𝕜 := ℂ) (sampleMap d b) (sampleMap d b)
  simp only [inner_self_eq_norm_sq_to_K] at he
  have hnorm : ‖sampleMap d b‖^2 = ∫ x, ‖sampleMap d b x‖^2 ∂sampleMeasure := by exact_mod_cast he
  rw [hnorm] at hle
  exact hle.trans_eq (congrArg (fun a : ℝ => (K : ℝ)^2 * a)
    (integral_congr_ae ((sampleMap_ae d b).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)))

/-- A degree-dependent constant suffices uniformly over all coefficients. -/
theorem fixedDegree_sample_bound (d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ b : Fin (d + 1) → ℂ,
    ‖b 0‖^2 ≤ K * ∫ x in Set.Icc (1 : ℝ) 2, ‖∑ j, b j * (x : ℂ)^j.val‖^2 := by
  obtain ⟨K,hK,h⟩ := fixedDegree_all_coefficients d
  exact ⟨K,hK,fun b => h b 0⟩

end RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
