import RiemannResearch.Probability.ContinuousProjectionGenerating
import RiemannResearch.Probability.BoundedCountGenerating
import RiemannResearch.Probability.BoundedCountLaw
import RiemannResearch.Probability.WindowOddsStatistics

/-!
# Window statistics of a separately Gram-normalized feature dictionary

Changing features by the columns of a coefficient matrix conjugates each
window Gram matrix by that matrix. In particular the Gram frame produces
orthonormal features and a genuine finite projection probability law. Its
void probability and count variance are the spectral statistics used in
the complementary-window comparison.
-/

noncomputable section
open MeasureTheory Matrix Finset
open scoped ComplexOrder BigOperators ComplexConjugate
namespace ProbabilityTheory.ContinuousProjectionDPP
open RiemannResearch.WindowComparison RiemannResearch.Probability
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {n : ℕ}

/-- Coefficient vectors are the columns of `J`. -/
def combineFeatures (v : Fin n → X → ℂ) (J : Mat (Fin n)) (j : Fin n) (x : X) : ℂ :=
  ∑ i, J i j * v i x

theorem combineFeatures_memLp (v : Fin n → X → ℂ) (hv : ∀ i, MemLp (v i) 2 μ)
    (J : Mat (Fin n)) (j : Fin n) : MemLp (combineFeatures v J j) 2 μ := by
  change MemLp (fun x => ∑ i, J i j * v i x) 2 μ
  simpa only [Pi.smul_apply, smul_eq_mul] using
    (memLp_finsetSum univ (fun i _ => (hv i).const_smul (J i j)))

theorem windowCompression_combineFeatures (v : Fin n → X → ℂ) (hv : ∀ i, MemLp (v i) 2 μ)
    (J : Mat (Fin n)) (W : Set X) :
    windowCompression μ (combineFeatures v J) W = Jᴴ * windowCompression μ v W * J := by
  ext i j
  let C (k l : Fin n) := conj (J k i) * J l j
  let f (k l : Fin n) (x : X) := C k l * (conj (v k x) * v l x)
  have hi (k l : Fin n) : IntegrableOn (f k l) W μ :=
    ((integrable_cross_of_memLp v hv k l).const_mul (C k l)).integrableOn
  have he (x : X) : conj (combineFeatures v J i x) * combineFeatures v J j x =
      ∑ l, ∑ k, f k l x := by
    simp only [combineFeatures, map_sum, map_mul, mul_sum, sum_mul, f, C]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro k _
    ring
  change (∫ x in W, conj (combineFeatures v J i x) * combineFeatures v J j x ∂μ) = _
  simp_rw [he]
  rw [integral_finsetSum univ (fun l _ => integrable_finsetSum _ fun k _ => hi k l)]
  simp only [Matrix.mul_apply, sum_mul, Matrix.conjTranspose_apply]
  apply sum_congr rfl
  intro l _
  rw [integral_finsetSum univ (fun k _ => hi k l)]
  apply sum_congr rfl
  intro k _
  change (∫ x in W, C k l * (conj (v k x) * v l x) ∂μ) =
    star (J k i) * (∫ x in W, conj (v k x) * v l x ∂μ) * J l j
  rw [integral_const_mul]
  simp only [C, Complex.star_def]
  ring

def normalizedLaw (μ : Measure X) [SigmaFinite μ] (v : Fin n → X → ℂ)
    (g : (windowCompression μ v Set.univ).PosDef) : Measure (Fin n → X) :=
  law μ (combineFeatures v (frame g : Mat (Fin n)))

/-- Equality with the hole probability and variance of the actual continuous law. -/
theorem normalizedLaw_window_statistics (v : Fin n → X → ℂ) (hv : ∀ i, MemLp (v i) 2 μ)
    (g : (windowCompression μ v Set.univ).PosDef) {W : Set X} (hW : MeasurableSet W) :
    let P := normalizedLaw μ v g
    let A := compression g (windowCompression μ v W)
    P.real {x | windowCount W x = 0} = voidDet A ∧
      variance (fun x => (windowCount W x : ℝ)) P = windowVariance A := by
  let ψ := combineFeatures v (frame g : Mat (Fin n))
  have hψ (i) : MemLp (ψ i) 2 μ := combineFeatures_memLp v hv _ i
  have hw (S : Set X) : windowCompression μ ψ S = compression g (windowCompression μ v S) :=
    windowCompression_combineFeatures v hv _ S
  have h1 : windowCompression μ ψ Set.univ = 1 :=
    (hw Set.univ).trans (exists_frame g).choose_spec
  have ho (i j) : (∫ x, conj (ψ i x) * ψ j x ∂μ) = if i = j then 1 else 0 := by
    simpa only [windowCompression, setIntegral_univ, Matrix.one_apply] using
      congrFun (congrFun h1 i) j
  let : IsProbabilityMeasure (law μ ψ) := isProbabilityMeasure_law_of_orthonormal ψ hψ ho
  have pgf := windowCount_generating_spectral ψ hψ ho hW
  have hme := measurable_windowCount (n := n) hW
  have hfin : (Set.range (windowCount (n := n) W)).Finite := by
    apply (Set.finite_Iic n).subset
    rintro k ⟨x, rfl⟩
    exact windowCount_le W x
  have hvv := (count_moments_of_generating _ hme hfin _
    (windowCompression_eigenvalues_mem_Icc μ ψ hψ ho hW) pgf).2
  change (law μ ψ).real _ = voidDet _ ∧ variance _ (law μ ψ) = windowVariance _
  rw [← hw W, voidDet_eq_product (windowCompression_isHermitian μ ψ W),
    windowVariance_eq_sum (windowCompression_isHermitian μ ψ W)]
  exact ⟨count_hole_probability hme pgf, hvv⟩

end ProbabilityTheory.ContinuousProjectionDPP
