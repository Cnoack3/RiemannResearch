import RiemannResearch.Analysis.PrimeOrbitSimpleSpectrum
import RiemannResearch.Analysis.PrimeOrbitSplitting
import RiemannResearch.Analysis.FinitePrimeModeArithmetic
import RiemannResearch.Analysis.PrimePowerFMZParseval
import Mathlib.Tactic

/-! # Sparse prime-power profiles and spectral coefficients -/
noncomputable section
open Filter MeasureTheory Zeta23 Module.End
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open CompactWindow

open PrimeTorusHaar PoissonHaar

theorem finite_admissible {h : HilbertSpace} (hf : (Function.support (fun i => h i)).Finite) :
    Summable (weightedEntryMass h) := by
  refine summable_of_ne_finset_zero (s := (hf.prod hf).toFinset) ?_
  rintro ⟨i, j⟩ hij
  have hn : h i = 0 ∨ h j = 0 := by
    by_contra! hh
    apply hij
    rw [Set.Finite.mem_toFinset]
    exact ⟨hh.1, hh.2⟩
  rcases hn with hi | hj
  · simp [weightedEntryMass, hi]
  · simp [weightedEntryMass, hj]

theorem response_norm_sq (h : HilbertSpace) (p : Nat.Primes) (k l : ℕ) (hkl : k ≠ l) :
    ‖((h (p, k) * star (h (p, l))) * blockResponse p p k l)‖ ^ 2 =
      mass h (p, k) * mass h (p, l) * Real.log (p : ℝ) ^ 2 *
        ((p : ℝ)⁻¹) ^ ((k : ℤ) - l).natAbs := by
  have hh : (k : ℤ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkl)
  rw [blockResponse, if_pos rfl, centeredPoissonMultiplier, if_neg hh]
  simp only [norm_mul, norm_star, norm_neg, norm_pow, mul_pow]
  rw [pow_right_comm ‖(primeRadius p : ℂ)‖]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, primeRadius, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold mass
  ring

theorem other_prime (h : HilbertSpace) {i j : Index} (hp : j.1 ≠ i.1) :
    secondTerm h i j = 0 := by
  simp [secondTerm, blockResponse, hp]

theorem singleton_prime (h : HilbertSpace) (i : Index)
    (hs : ∀ j : Index, j.1 = i.1 → j ≠ i → h j = 0) :
    (∑' j, secondTerm h i j) = 0 := by
  suffices h0 : secondTerm h i = fun _ => 0 by simp [h0]
  funext j
  by_cases hp : j.1 = i.1
  · by_cases hj : j = i
    · subst j; simp [secondTerm]
    simp [secondTerm, hs j hp hj]
  exact other_prime h hp

theorem two_powers (h : HilbertSpace) (p : Nat.Primes) (k l : ℕ) (hkl : k ≠ l)
    (hs : ∀ n, n ≠ k → n ≠ l → h (p, n) = 0) :
    (∑' j, secondTerm h (p, l) j) =
      mass h (p, k) * mass h (p, l) * Real.log (p : ℝ) ^ 2 *
        ((p : ℝ)⁻¹) ^ ((k : ℤ) - l).natAbs / (mass h (p, l) - mass h (p, k)) := by
  rw [tsum_eq_single (p, k), secondTerm, response_norm_sq _ _ _ _ hkl]
  rintro ⟨q,n⟩ hn
  by_cases hp : q = p
  · subst q
    by_cases hnl : n = l
    · subst n; simp [secondTerm]
    simp [secondTerm, hs n (by simpa using hn) hnl]
  exact other_prime h hp

/-- A fourth moment in the individual logarithmic heights dominates
the double sum including all collisions. -/
theorem word_bound (i j : Index) :
    wordWeight (entryWord i j) ≤ primePowerHeight i * primePowerHeight j := by
  rcases i with ⟨p,k⟩
  rcases j with ⟨q,l⟩
  let w := entryWord (p, k) (q,l)
  let P := wordPrimes w
  have hp : (p : ℕ) ∈ P := by simp [P,w,wordPrimes,entryWord,primePowerWord]
  have hq : (q : ℕ) ∈ P := by simp [P,w,wordPrimes,entryWord,primePowerWord]
  have H (a : Nat.Primes) : 0 ≤ Real.log (a : ℝ) :=
    Real.log_nonneg (by exact_mod_cast a.property.one_le)
  have h0 : 0 ≤ Real.log (wordNumerator w : ℝ) + Real.log (wordDenominator w : ℝ) :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast wordNumerator_one_le w))
      (Real.log_nonneg (by exact_mod_cast wordDenominator_one_le w))
  change 1 + |Real.log (wordNumerator w : ℝ) + Real.log (wordDenominator w : ℝ)| ≤ _
  rw [abs_of_nonneg h0, primePowerHeight_eq, primePowerHeight_eq, wordNumerator,
    wordDenominator, PrimePhaseTorus.primeNumerator, PrimePhaseTorus.primeDenominator,
    PrimePhaseTorus.primeProduct_log _ _ (wordPrimes_prime w),
    PrimePhaseTorus.primeProduct_log _ _ (wordPrimes_prime w), ← Finset.sum_add_distrib]
  have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (k+1)) (H p))
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (l+1)) (H q))
  refine le_trans (b := 1 + (∑ a ∈ P, ((if a = (p : ℕ) then (k+1 : ℕ) else 0 : ℕ) : ℝ) *
    Real.log a + ∑ a ∈ P, ((if a = (q : ℕ) then (l+1 : ℕ) else 0 : ℕ) : ℝ) * Real.log a)) ?_ ?_
  · rw [← Finset.sum_add_distrib]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro a ha
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg
      (by exact_mod_cast (wordPrimes_prime w a ha).one_le))
    norm_cast
    simp only [w, entryWord, primePowerWord, wordMode,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append, show Int.ofNat (k+1) = (k : ℤ) + 1 from rfl,
      show Int.ofNat (l+1) = (l : ℤ) + 1 from rfl]
    split_ifs <;> omega
  · simp only [apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', hp, hq, if_true]
    linarith

theorem fourth_moment {h : HilbertSpace}
    (hh : Summable (fun j => ‖h j‖ ^ 2 * primePowerHeight j ^ 4)) :
    Summable (weightedEntryMass h) := by
  have hn : 0 ≤ (fun j => ‖h j‖ ^ 2 * primePowerHeight j ^ 4) := fun _ => by positivity
  apply (hh.mul_of_nonneg hh hn hn).of_nonneg_of_le (fun _ => sq_nonneg _)
  rintro ⟨i,j⟩
  have he : 0 ≤ wordWeight (entryWord i j) := by
    unfold wordWeight ActualZeroOrdinate.rationalModeWeight; positivity
  simp only [norm_mul, norm_star]
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (word_bound i j) 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) 2).trans_eq
  ring

theorem response_diagonal (h : HilbertSpace) (i : Index) :
    ((h i * star (h i)) * blockResponse i.1 i.1 i.2 i.2) = 0 := by
  simp [blockResponse,centeredPoissonMultiplier]

theorem pair_slope {h : HilbertSpace} {B : Operator} {i j : Index}
    (hb : ∀ a b, B (unitVec b) a = ((h a * star (h b)) * blockResponse a.1 b.1 a.2 b.2))
    (hB : B.IsSymmetric) (hne : i ≠ j) (he : mass h i = mass h j)
    (hu : ∀ k, mass h i = mass h k → k = i ∨ k = j)
    (μ : ℝ) (hm : μ ^ 2 = ‖((h j * star (h i)) * blockResponse j.1 i.1 j.2 i.2)‖ ^ 2) (hn : μ ≠ 0) :
    HasEigenvalue (compression h (mass h i) B).toLinearMap (μ : ℂ) := by
  let a := ((h j * star (h i)) * blockResponse j.1 i.1 j.2 i.2)
  have hs : ((h i * star (h j)) * blockResponse i.1 j.1 i.2 j.2) = conj a := by
    have h' : ⟪B (unitVec i),unitVec j⟫_ℂ = ⟪unitVec i,B (unitVec j)⟫_ℂ := hB _ _
    rw [← inner_conj_symm, unitVec_inner, unitVec_inner, hb, hb] at h'
    exact h'.symm
  have ha : a * conj a = (μ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, hm]
  let x : level h (mass h i) := ⟨(μ : ℂ) • unitVec i + a • unitVec j,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (unit_mem rfl))
      (Submodule.smul_mem _ _ (unit_mem he))⟩
  refine hasEigenvalue_of_hasEigenvector
    (show HasEigenvector (compression h (mass h i) B).toLinearMap (μ : ℂ) x from ?_)
  constructor
  · apply mem_eigenspace_iff.mpr
    apply Subtype.ext
    change (level h (mass h i)).starProjection (B ((μ : ℂ) • unitVec i + a • unitVec j)) =
      (μ : ℂ) • ((μ : ℂ) • unitVec i + a • unitVec j)
    rw [map_add, map_smul, map_smul]
    ext k
    rw [level_project]
    change (if mass h i = mass h k then (μ : ℂ) * B (unitVec i) k + a * B (unitVec j) k
      else 0) = (μ : ℂ) * ((μ : ℂ) * unitVec i k + a * unitVec j k)
    rw [hb,hb]
    split_ifs with hk
    · rcases hu k hk with hki|hkj
      · subst k
        rw [response_diagonal, hs, mul_zero, zero_add, ha]
        unfold unitVec
        simp [hne, pow_two]
      · subst k
        rw [response_diagonal]
        simp [unitVec, hne.symm, a, mul_comm]
    have hki : k ≠ i := fun e => hk (by rw [e])
    have hkj : k ≠ j := fun e => hk (e.symm ▸ he)
    simp [unitVec,hki,hkj]
  · intro h0
    have hxi := congrArg (fun v : level h (mass h i) => (v : HilbertSpace) i) h0
    change (μ : ℂ) * unitVec i i + a * unitVec j i = 0 at hxi
    simp [unitVec,hne,hn] at hxi

theorem two_slopes {h : HilbertSpace} {B : Operator} {i j : Index}
    (hb : Tendsto (logOp h) atTop (𝓝 B))
    (hne : i ≠ j) (he : mass h i = mass h j)
    (hu : ∀ k, mass h i = mass h k → k = i ∨ k = j)
    (ha : ((h j * star (h i)) * blockResponse j.1 i.1 j.2 i.2) ≠ 0) :
    HasEigenvalue (compression h (mass h i) B).toLinearMap (‖B (unitVec i) j‖ : ℂ) ∧
    HasEigenvalue (compression h (mass h i) B).toLinearMap (-(‖B (unitVec i) j‖ : ℂ)) := by
  rw [response_entry hb]
  have hh := pair_slope (response_entry hb) (response_symm hb) hne he hu
  refine ⟨hh _ rfl (norm_ne_zero_iff.mpr ha),?_⟩
  rw [← Complex.ofReal_neg]
  exact hh _ (neg_sq _) (neg_ne_zero.mpr (norm_ne_zero_iff.mpr ha))

end RiemannResearch.Analysis.PrimeOrbitCovariance
