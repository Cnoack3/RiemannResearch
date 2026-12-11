import RiemannResearch.Analysis.PrimeOrbitCovariance

/-! # The explicit first-order covariance blocks of the compact prime orbit -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus CompactCharacter CompactGaugeOrbitLaw
open Z07EmpiricalFMZ PrimeTorusHaar PoissonHaar

/-- The signed logarithmic response is supported on a single prime block.
Each diagonal vanishes, and each nonzero subdiagonal is geometric. -/
def blockResponse (p q : Nat.Primes) (k l : ℕ) : ℂ :=
  if p = q then -(Real.log (p:ℝ):ℂ) *
    centeredPoissonMultiplier (primeRadius p) ((k:ℤ)-l) else 0

theorem scaled_entry_coefficient (p q : Nat.Primes) (k l : ℕ) :
    (((2*Real.pi:ℝ):ℂ) * fmzCoefficient (entryWord (p,k) (q,l))) =
      blockResponse p q k l := by
  classical
  let w := entryWord (p,k) (q,l)
  let P := wordPrimes w
  have hp : (p:ℕ) ∈ P := by simp [P,w,wordPrimes,entryWord,primePowerWord]
  have hq : (q:ℕ) ∈ P := by simp [P,w,wordPrimes,entryWord,primePowerWord]
  rw [fmzCoefficient_eq_axis]
  by_cases he : p = q
  · subst q
    let i : P := ⟨p,hp⟩
    have hm : (fun r : P => wordMode w r) = Pi.single i ((k:ℤ)-l) := by
      funext r
      by_cases hr : r = i
      · subst r
        simp [i,w,entryWord,primePowerWord,wordMode,sub_eq_add_neg] <;> omega
      · have hn : (r:ℕ) ≠ (p:ℕ) := fun h => hr (Subtype.ext h)
        simp [w,entryWord,primePowerWord,wordMode,hn,Pi.single_eq_of_ne hr]
    change (((2*Real.pi:ℝ):ℂ) * axisMultiplier (ActualPrimeTorusFMZ.primeConstants P)
      (ActualPrimeTorusFMZ.primeRadii P) (fun r : P => wordMode w r)) = _
    rw [hm,axisMultiplier_single]
    simp only [blockResponse,if_pos rfl,ActualPrimeTorusFMZ.primeConstants,
      ActualPrimeTorusFMZ.primeRadii,i,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast]
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp <;> simp <;> ring
  · let i : P := ⟨p,hp⟩
    let j : P := ⟨q,hq⟩
    have hne : (p:ℕ) ≠ (q:ℕ) := fun h => he (Subtype.ext h)
    have hij : i ≠ j := fun h => hne (congrArg (fun x : P => (x:ℕ)) h)
    have hi : wordMode w i ≠ 0 := by simp [i,w,entryWord,primePowerWord,wordMode,hne] <;> omega
    have hj : wordMode w j ≠ 0 := by simp [j,w,entryWord,primePowerWord,wordMode,hne.symm] <;> omega
    change (((2*Real.pi:ℝ):ℂ) * axisMultiplier (ActualPrimeTorusFMZ.primeConstants P)
      (ActualPrimeTorusFMZ.primeRadii P) (fun r : P => wordMode w r)) = _
    rw [axisMultiplier_eq_zero_of_two_nonzero _ _ _ i j hij hi hj]
    simp [blockResponse,he]

/-- Every fixed finite family of matrix entries has the same explicit
first logarithmic correction, with arbitrary complex test coefficients. -/
theorem log_scaled_finite_covariance (h : HilbertSpace) {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (i j : ι → Index) :
    Tendsto (fun T : ℝ => ∑ k ∈ s, a k * ((Real.log T : ℂ) *
      ((covariance h (empiricalProbability T) - covariance h primeHaar)
        (lp.single 2 (j k) 1) (i k)))) atTop
    (𝓝 (∑ k ∈ s, a k * ((h (i k) * star (h (j k))) *
      blockResponse (i k).1 (j k).1 (i k).2 (j k).2))) := by
  apply tendsto_finsetSum
  intro k _
  rw [← scaled_entry_coefficient]
  exact (log_scaled_covariance_entry h (i k) (j k)).const_mul (a k)

end RiemannResearch.Analysis.PrimeOrbitCovariance
