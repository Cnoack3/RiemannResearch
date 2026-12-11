import RiemannResearch.RH.SparseParetoMellinFredholm
import RiemannResearch.Probability.BoundedCountLaw
import RiemannResearch.Probability.WindowPrincipalDeterminantComparison
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Transport of sparse Mellin window counts

For two ranks we use a common family of independent uniform variables on
the larger spectrum. The square-root lift orders the two spectra and retains
both count determinants. The coupling is for a single Borel window.
-/

noncomputable section
open Filter MeasureTheory RHLinalg Matrix
open scoped unitInterval BigOperators Topology ComplexOrder ENNReal

namespace RiemannResearch.WindowComparison
open RiemannResearch.Probability

variable {ι : Type*} [Fintype ι]

private def hits (p : ι → I) (x : ι → I) : ℕ :=
  ∑ i, if x i ≤ p i then 1 else 0

private theorem measurable_hits (p : ι → I) : Measurable (hits p) := by
  unfold hits
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

private theorem hits_range (p : ι → I) : (Set.range (hits p)).Finite := by
  apply (Set.finite_Iic (Fintype.card ι)).subset
  rintro _ ⟨x, rfl⟩
  change (∑ i, if x i ≤ p i then (1 : ℕ) else 0) ≤ Fintype.card ι
  calc
    _ ≤ ∑ _ : ι, (1 : ℕ) := Finset.sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

private theorem hits_generating (p : ι → I) (z : ℝ) :
    (∫ x, z ^ hits p x) = ∏ i, (1 - (p i : ℝ) + z * (p i : ℝ)) := by
  let f (i : ι) (u : I) : ℝ := 1 + (Set.Iic (p i)).indicator (fun _ => z - 1) u
  have prod (x : ι → I) : z ^ hits p x = ∏ i, f i (x i) := by
    rw [hits, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : x i ≤ p i <;> simp [f, Set.indicator_apply, h]
  simp_rw [prod]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => I) f]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [f]
  rw [integral_add (integrable_const _)
    ((integrable_const _).indicator measurableSet_Iic), integral_indicator_const _
      measurableSet_Iic, Measure.real, unitInterval.volume_Iic,
      ENNReal.toReal_ofReal (p i).property.1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

variable [DecidableEq ι]

private theorem law_of_count_det {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℕ)
    (hX : Measurable X) (hf : (Set.range X).Finite)
    {A : Mat ι} (hA : A.PosSemidef) (ha : ∀ i, hA.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1)
    (hdet : ∀ z : ℂ, (∫ x, z ^ X x ∂μ) = (1 + (z - 1) • A).det) :
    μ.map X = (volume : Measure (ι → I)).map
        (hits (fun i => ⟨hA.isHermitian.eigenvalues i, ha i⟩)) ∧
      (∫ x, (X x : ℝ) ∂μ) = rtrace A := by
  let a := hA.isHermitian.eigenvalues
  let p : ι → I := fun i => ⟨a i, ha i⟩
  have gen (z : ℝ) : (∫ x, z ^ X x ∂μ) = ∏ i, (1 - a i + z * a i) := by
    have h := hdet (z : ℂ)
    rw [hA.isHermitian.det_one_add_smul_eq_prod_complex] at h
    have he : (∫ x, (z : ℂ) ^ X x ∂μ) = ((∫ x, z ^ X x ∂μ : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_pow]
      exact integral_complex_ofReal
    rw [he] at h
    apply Complex.ofReal_injective
    rw [h, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [a]
    push_cast
    ring
  constructor
  · refine (count_law_eq_bernoulli_of_generating X hX hf a ha gen).trans ?_
    exact (count_law_eq_bernoulli_of_generating (μ := volume) (hits p)
      (measurable_hits p) (hits_range p) a ha (hits_generating p)).symm
  · rw [rtrace_eq_sum_eigenvalues hA.isHermitian]
    exact (count_moments_of_generating X hX hf a ha gen).1

/-- The two count laws are marginals on one probability space and the
first count is pointwise at most the second. Both means are exact. -/
theorem principal_count_coupling {κ Ω Ω' : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Q : Mat κ} (hQ : Q.PosSemidef) (hI : (1 - Q).PosSemidef) (e : ι ↪ κ)
    (X : Ω → ℕ) (Y : Ω' → ℕ) (hX : Measurable X) (hY : Measurable Y)
    (hf : (Set.range X).Finite) (hg : (Set.range Y).Finite)
    (hdet : ∀ z : ℂ, (∫ x, z ^ X x ∂μ) = (1 + (z - 1) • Q.submatrix e e).det)
    (hfull : ∀ z : ℂ, (∫ y, z ^ Y y ∂ν) = (1 + (z - 1) • Q).det) :
    (∫ x, (X x : ℝ) ∂μ) = rtrace (Q.submatrix e e) ∧
    (∫ y, (Y y : ℝ) ∂ν) = rtrace Q ∧
    ∃ U V : (κ → I) → ℕ, Measurable U ∧ Measurable V ∧
      μ.map X = volume.map U ∧ ν.map Y = volume.map V ∧ ∀ x, U x ≤ V x := by
  obtain ⟨C,hC,hgap,htr,he⟩ := principal_lift hQ e
  have hab (i : κ) : hC.isHermitian.eigenvalues i ≤ hQ.isHermitian.eigenvalues i := by
    simpa only [← eigenvalues_eigEquiv, Equiv.apply_symm_apply] using
      hC.isHermitian.eigenvalues₀_le_of_sub_posSemidef hQ.isHermitian hgap
        ((eigEquiv (n := κ)).symm i)
  have hb := hQ.complex_eigenvalues_mem_Icc hI
  have ha (i : κ) : hC.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hC.eigenvalues_nonneg i, (hab i).trans (hb i).2⟩
  obtain ⟨hU,hx⟩ := law_of_count_det (μ := μ) X hX hf hC ha
    (fun z => (hdet z).trans (he _).symm)
  obtain ⟨hV,hy⟩ := law_of_count_det (μ := ν) Y hY hg hQ hb hfull
  let p : κ → I := fun i => ⟨hC.isHermitian.eigenvalues i, ha i⟩
  let q : κ → I := fun i => ⟨hQ.isHermitian.eigenvalues i, hb i⟩
  refine ⟨?_,hy,hits p,hits q,measurable_hits p,measurable_hits q,hU,hV,?_⟩
  · have hh : rtrace (Q - C) = rtrace Q - rtrace C := by
      simp [rtrace, Matrix.trace_sub]
    exact hx.trans (by linarith only [hh,htr])
  · intro x
    unfold hits
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : x i ≤ p i
    · have hq : x i ≤ q i := hi.trans (show p i ≤ q i from hab i)
      rw [if_pos hi, if_pos hq]
    · rw [if_neg hi]
      exact Nat.zero_le _

end RiemannResearch.WindowComparison

namespace RiemannResearch.RH.Pareto.SparseMellin

open MellinFrequency RiemannResearch.WindowComparison
open ProbabilityTheory.ContinuousProjectionDPP (windowCount windowCompression
  measurable_windowCount windowCount_le)

/-- Stochastic monotonicity for the actual sparse window counts. -/
theorem sparse_count_coupling {B : Set ℝ} (hB : MeasurableSet B) {N M : ℕ} (hNM : N ≤ M) :
    (∫ x, (windowCount B x : ℝ) ∂finiteLaw N) = ∑ i ∈ Finset.range N, mass B i ∧
    (∫ x, (windowCount B x : ℝ) ∂finiteLaw M) = ∑ i ∈ Finset.range M, mass B i ∧
    ∃ U V : (Fin M → I) → ℕ, Measurable U ∧ Measurable V ∧
      (finiteLaw N).map (windowCount B) = volume.map U ∧
      (finiteLaw M).map (windowCount B) = volume.map V ∧ ∀ x, U x ≤ V x := by
  let e : Fin N ↪ Fin M := ⟨Fin.castLE hNM, fun i j h =>
    Fin.ext (congrArg (fun k : Fin M => k.val) h)⟩
  have hf (n : ℕ) : (Set.range (windowCount (n := n) B)).Finite := by
    apply (Set.finite_Iic n).subset
    rintro _ ⟨x, rfl⟩
    exact windowCount_le B x
  have hQ := ProbabilityTheory.ContinuousProjectionDPP.windowCompression_posSemidef
    frequencyMeasure (features M) (fun i => modeFeature_memLp (index i.val)) B
  have h := principal_count_coupling (μ := finiteLaw N) (ν := finiteLaw M)
    hQ (windowCompression_prefix_contraction B hB M) e
    (windowCount B) (windowCount B) (measurable_windowCount hB) (measurable_windowCount hB)
    (hf N) (hf M) (finite_count_fredholm N hB) (finite_count_fredholm M hB)
  have he : (windowCompression frequencyMeasure (features M) B).submatrix e e =
      windowCompression frequencyMeasure (features N) B := rfl
  rw [he, windowCompression_rtrace_eq_prefixMass, windowCompression_rtrace_eq_prefixMass] at h
  exact h

end RiemannResearch.RH.Pareto.SparseMellin
