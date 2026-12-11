import RiemannResearch.Analysis.ActualInfinitePrimeTorus

/-! Apply the dense-test transfer to every finitely supported integer prime mode. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.CompactOrbitJointTests
open CompactCharacter CompactGaugeOrbitLaw ActualInfinitePrimeTorus

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩
local instance : MeasurableSpace HilbertSpace := borel HilbertSpace
local instance : BorelSpace HilbertSpace := ⟨rfl⟩

/-- Weak convergence is equivalent to convergence against every joint mode. -/
theorem tendsto_iff_joint_mode_integrals {I : Type*} {l : Filter I}
    (μ : I → ProbabilityMeasure PrimeTorus) (ν : ProbabilityMeasure PrimeTorus) :
    Tendsto μ l (𝓝 ν) ↔ ∀ k : Nat.Primes →₀ ℤ,
      Tendsto (fun i => ∫ z, modeCharacter k z ∂μ i) l
        (𝓝 (∫ z, modeCharacter k z ∂ν)) := by
  constructor
  · intro h k
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
      (ContinuousMap.equivBoundedOfCompact PrimeTorus ℂ (modeCharacter k))
  · exact ProbabilityMeasure.tendsto_of_dense_test_integrals
      modeCharacter modeCharacters_dense μ ν

/-- Moment limits of probabilities give one torus law for every fixed orbit map. -/
theorem existsUnique_joint_mode_limit {I : Type*} {l : Filter I} [NeBot l]
    (μ : I → ProbabilityMeasure PrimeTorus) (c : (Nat.Primes →₀ ℤ) → ℂ)
    (hc : ∀ k, Tendsto (fun i => ∫ z, modeCharacter k z ∂μ i) l (𝓝 (c k))) :
    ∃! ν : ProbabilityMeasure PrimeTorus,
      (∀ k, ∫ z, modeCharacter k z ∂ν = c k) ∧ Tendsto μ l (𝓝 ν) ∧
      ∀ h : HilbertSpace, Tendsto (fun i => orbitLaw h (μ i)) l (𝓝 (orbitLaw h ν)) := by
  obtain ⟨ν, hm, hν⟩ := ProbabilityMeasure.exists_limit_of_dense_test_integrals
    modeCharacter modeCharacters_dense μ c hc
  refine ⟨ν, ⟨hm, hν, fun h => ?_⟩, fun η hη => tendsto_nhds_unique hη.2.1 hν⟩
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hν
    (CompactGaugeOrbit.primeOrbit_continuous h)

private theorem wordExponents_at_prime (s : List (Nat.Primes × ℤ)) (p : Nat.Primes) :
    wordExponents s p = wordMode s (p : ℕ) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨q, k⟩
    by_cases he : p = q
    · subst q
      simp [wordExponents, wordMode, ih]
    · have hv : (p : ℕ) ≠ (q : ℕ) := fun h => he (Subtype.ext h)
      simp [wordExponents, wordMode, Finsupp.single_apply, ih, he, Ne.symm he, hv]

private theorem wordMode_off_support (s : List (Nat.Primes × ℤ)) (n : ℕ)
    (hn : n ∉ wordPrimes s) : wordMode s n = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨p, k⟩
    have hm : n ≠ (p : ℕ) ∧ n ∉ wordPrimes s := by simpa [wordPrimes] using hn
    simp [wordMode, hm.1, ih hm.2]

theorem restricted_wordMode_zero_iff (s : List (Nat.Primes × ℤ)) :
    (fun p : wordPrimes s => wordMode s p) = 0 ↔ wordExponents s = 0 := by
  constructor
  · intro h
    ext p
    change wordExponents s p = 0
    rw [wordExponents_at_prime]
    by_cases hp : (p : ℕ) ∈ wordPrimes s
    · exact congrFun h ⟨p, hp⟩
    · exact wordMode_off_support s p hp
  · intro h
    funext p
    let j : Nat.Primes := ⟨p.1, wordPrimes_prime s _ p.2⟩
    have hj : wordExponents s j = 0 := DFunLike.congr_fun h j
    exact (wordExponents_at_prime s j).symm.trans hj

/-- The actual empirical law has the Haar moment at every net exponent vector. -/
theorem actual_joint_mode_moment (k : Nat.Primes →₀ ℤ) :
    Tendsto (fun T : ℝ => ∫ z, modeCharacter k z ∂empiricalProbability T) atTop
      (𝓝 (if k = 0 then (1 : ℂ) else 0)) := by
  obtain ⟨s, rfl⟩ := exists_wordExponents k
  simpa only [modeCharacter_wordExponents, haarMoment_eq, restricted_wordMode_zero_iff]
    using tendsto_integral_character s

/-- A single limiting probability has all Haar moments and all fixed orbit limits. -/
theorem existsUnique_actual_joint_mode_limit :
    ∃! ν : ProbabilityMeasure PrimeTorus,
      (∀ k : Nat.Primes →₀ ℤ,
        ∫ z, modeCharacter k z ∂ν = if k = 0 then (1 : ℂ) else 0) ∧
      Tendsto empiricalProbability atTop (𝓝 ν) ∧ ∀ h : HilbertSpace,
      Tendsto (fun T => orbitLaw h (empiricalProbability T)) atTop (𝓝 (orbitLaw h ν)) :=
  existsUnique_joint_mode_limit empiricalProbability _ actual_joint_mode_moment

/-- info: 'RiemannResearch.Analysis.CompactOrbitJointTests.tendsto_iff_joint_mode_integrals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_iff_joint_mode_integrals
/-- info: 'RiemannResearch.Analysis.CompactOrbitJointTests.existsUnique_joint_mode_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_joint_mode_limit
/-- info: 'RiemannResearch.Analysis.CompactOrbitJointTests.actual_joint_mode_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_joint_mode_moment
/-- info: 'RiemannResearch.Analysis.CompactOrbitJointTests.existsUnique_actual_joint_mode_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_actual_joint_mode_limit

end RiemannResearch.Analysis.CompactOrbitJointTests
