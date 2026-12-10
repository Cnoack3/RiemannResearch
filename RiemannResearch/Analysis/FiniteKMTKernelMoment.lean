import RiemannResearch.Analysis.PassageKMTTheoremOne
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # The bounded finite KMT kernel on a native row

The finite Gaussian marginal and a polynomial bound for the exponential
moment of the maximum prefix discrepancy suffice. These are the conclusions
of `boundedTreeKernel_marginal_eq_stdGaussPi` and
`boundedTreeKernel_max_exp_moment` in PaperLib at 7308d778. The adapter
converts those statements to the tail convention of the native mesh.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open Cells BrownianFiniteCrossing FiniteRowProductLaws

/-- The native Haar cosine meets the bounded, centered, unit-variance
assumptions of the finite Gaussian tree-kernel theorem at B = √2. -/
theorem rewardLaw_bounded_kmt_inputs :
    1 ≤ Real.sqrt 2 ∧ (∀ᵐ x : ℝ ∂rewardLaw, |x| ≤ Real.sqrt 2) ∧
    (∫ x : ℝ, x ∂rewardLaw) = 0 ∧ (∫ x : ℝ, x^2 ∂rewardLaw) = 1 := by
  let _ : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  refine ⟨by norm_num, ?_, kmtMomentConditions_rewardLaw.1, kmtMomentConditions_rewardLaw.2.1⟩
  change ∀ᵐ x : ℝ ∂(AddCircle.haarAddCircle (T:=1)).map haarReward, |x| ≤ Real.sqrt 2
  rw [ae_map_iff haarReward.continuous.measurable.aemeasurable
    (measurableSet_le measurable_abs measurable_const)]
  exact ae_of_all _ haarReward_abs_le

/-- Markov's inequality with the exact logarithmic shift in a finite KMT grid. -/
theorem prefix_tail_of_polynomial_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Ω → ℝ) (hM : AEMeasurable M μ)
    {N : ℕ} (hN : 0 < N) {rate K : ℝ} (hr : 0 < rate) (hK : 0 ≤ K) (a : ℕ)
    (hmom : (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * M ω)) ∂μ) ≤
      ENNReal.ofReal (K * (N : ℝ) ^ a)) (t : ℝ) :
    μ.real {ω | (a : ℝ)/rate * Real.log N + t < M ω} ≤ K * Real.exp (-rate*t) := by
  let V ω := Real.exp (rate * M ω)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hnon : 0 ≤ᵐ[μ] V := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hi : Integrable V μ := ⟨(Real.continuous_exp.measurable.comp_aemeasurable
    (hM.const_mul _)).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnon).2
      (hmom.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnon] at hmom
  have hI : (∫ ω, V ω ∂μ) ≤ K * (N : ℝ) ^ a :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (pow_nonneg hn.le _))).mp hmom
  let u := (a : ℝ)/rate * Real.log N + t
  have hsub : {ω | u < M ω} ⊆ {ω | Real.exp (rate*u) ≤ V ω} :=
    fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hr.le)
  have hmark := mul_meas_ge_le_integral_of_nonneg hnon hi (Real.exp (rate*u))
  have hscale : rate*u = Real.log N * (a : ℝ) + rate*t := by dsimp [u]; field_simp
  have hpow : Real.exp (Real.log (N : ℝ)*(a : ℝ)) = (N : ℝ) ^ a := by
    rw [← Real.rpow_def_of_pos hn, Real.rpow_natCast]
  apply le_of_mul_le_mul_left (a := Real.exp (rate*u)) _ (Real.exp_pos _)
  calc
    _ ≤ Real.exp (rate*u) * μ.real {ω | Real.exp (rate*u) ≤ V ω} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
    _ ≤ _ := hmark.trans hI
    _ = Real.exp (rate*u) * (K * Real.exp (-rate*t)) := by
      rw [hscale, Real.exp_add, hpow, neg_mul, Real.exp_neg]
      field_simp

/-- From a coupling with the two exact i.i.d. product laws and the finite
prefix exponential moment, construct the scalar row certificate consumed by
the strong coupling. -/
def scalarKMTRow_of_finite_kernel_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (X G : Ω → Fin (3 * m) → ℝ)
    (hX : HasLaw X (Measure.pi fun _ : Fin (3 * m) => rewardLaw) μ)
    (hG : HasLaw G (Measure.pi fun _ : Fin (3 * m) => gaussianReal 0 1) μ)
    {rate K : ℝ} (hr : 0 < rate) (hK : 0 ≤ K) (a : ℕ)
    (hmom : (∫⁻ ω, ENNReal.ofReal (Real.exp (rate *
       maxPartial (fun i z => X z i) (fun i z => G z i) ω)) ∂μ) ≤
       ENNReal.ofReal (K * ((3 * m:ℕ):ℝ) ^ a)) : ScalarKMTRow μ m ((a : ℝ)/rate) K rate := by
  have hcX (i) := (measurePreserving_eval (fun _ : Fin (3 * m) => rewardLaw) i).hasLaw.comp hX
  have hcG (i) := (measurePreserving_eval (fun _ : Fin (3 * m) => gaussianReal 0 1) i).hasLaw.comp hG
  refine {
    reward := fun i z => X z i
    normal := fun i z => G z i
    rewardMeas := fun i => (hcX i).aemeasurable
    normalMeas := fun i => (hcG i).aemeasurable
    rewardMarginal := fun i => (hcX i).map_eq
    normalMarginal := fun i => (hcG i).map_eq
    rewardIndep := ?_
    normalIndep := ?_
    tail := ?_ }
  · apply (iIndepFun_iff_map_fun_eq_pi_map fun i => (hcX i).aemeasurable).2
    simp only [fun i => (hcX i).map_eq]
    rw [show (fun ω i => (Function.eval i ∘ X) ω) = X by funext ω i; rfl]
    exact hX.map_eq
  · apply (iIndepFun_iff_map_fun_eq_pi_map fun i => (hcG i).aemeasurable).2
    simp only [fun i => (hcG i).map_eq]
    rw [show (fun ω i => (Function.eval i ∘ G) ω) = G by funext ω i; rfl]
    exact hG.map_eq
  · intro t _
    have hmeas := maxPartial_measurable (fun i z => X z i) (fun i z => G z i)
      (fun i => (hcX i).aemeasurable) (fun i => (hcG i).aemeasurable)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      prefix_tail_of_polynomial_moment μ _ hmeas (by omega : 0 < 3 * m) hr hK a hmom t

private theorem measurable_pair_maxPartial (q : ℕ) :
    Measurable (maxPartial (fun (i : Fin q) (p : (Fin q → ℝ) × (Fin q → ℝ)) => p.1 i)
      (fun i p => p.2 i)) := by
  have hp (k : ℕ) : Continuous (fun z : Fin q → ℝ => «prefix» z k) := by
    unfold «prefix»
    apply continuous_finsetSum
    intro j _
    by_cases hj : j < q
    · simpa only [extendRow, dif_pos hj] using continuous_apply (⟨j, hj⟩ : Fin q)
    · simp only [extendRow, dif_neg hj]
      exact continuous_const
  exact Measurable.iSup fun k : Fin (q+1) =>
    (((hp k).measurable.comp measurable_fst).sub ((hp k).measurable.comp measurable_snd)).abs

/-- A Gaussian-marginal Markov kernel with the iterated prefix moment in the
bounded KMT theorem supplies the actual coupled probability experiment. -/
def scalarKMTRow_of_markov_kernel {m : ℕ} (hm : 0 < m)
    (κ : Kernel (Fin (3 * m) → ℝ) (Fin (3 * m) → ℝ)) [IsMarkovKernel κ]
    (hG : (Measure.pi fun _ : Fin (3 * m) => rewardLaw).bind κ =
      Measure.pi fun _ : Fin (3 * m) => gaussianReal 0 1)
    {rate A : ℝ} (hr : 0 < rate) (hA : 0 ≤ A) (a : ℕ)
    (hmom : (∫⁻ x, ∫⁻ g, ENNReal.ofReal (Real.exp (rate *
      maxPartial (fun i (p : (Fin (3 * m) → ℝ) × (Fin (3 * m) → ℝ)) => p.1 i)
        (fun i p => p.2 i) (x,g))) ∂(κ x)
        ∂(Measure.pi fun _ : Fin (3 * m) => rewardLaw)) ≤ ENNReal.ofReal (A * ((3 * m : ℕ) : ℝ) ^ a)) :
    ScalarKMTRow ((Measure.pi fun _ : Fin (3 * m) => rewardLaw) ⊗ₘ κ) m ((a : ℝ)/rate) A rate := by
  let R := Measure.pi fun _ : Fin (3 * m) => rewardLaw
  let Q := R ⊗ₘ κ
  have hfst : HasLaw Prod.fst R Q := ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩
  have hsnd : HasLaw Prod.snd (Measure.pi fun _ : Fin (3 * m) => gaussianReal 0 1) Q := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [← hG]
    ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.bind_apply hs κ.measurable.aemeasurable]
    change (R ⊗ₘ κ) (Prod.snd ⁻¹' s) = _
    rw [Measure.compProd_apply (measurable_snd hs)]
    rfl
  apply scalarKMTRow_of_finite_kernel_moment Q hm Prod.fst Prod.snd hfst hsnd hr hA a
  let v (p : (Fin (3 * m) → ℝ) × (Fin (3 * m) → ℝ)) := ENNReal.ofReal
    (Real.exp (rate * maxPartial (fun i z => z.1 i) (fun i z => z.2 i) p))
  have hv : Measurable v := (Real.continuous_exp.measurable.comp
    ((measurable_pair_maxPartial (3 * m)).const_mul rate)).ennreal_ofReal
  change (∫⁻ p, v p ∂(R ⊗ₘ κ)) ≤ _
  exact (Measure.lintegral_compProd (μ := R) (κ := κ) hv).trans_le hmom

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
