import RiemannResearch.Analysis.FZPrimeResonances
import RiemannResearch.Analysis.FZTraceConvolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-!
# Translation average of the exact-resonance diagonal

Within a single key, two terms with the same phase index necessarily have
the same product. Circle orthogonality thus recovers the product diagonal.
-/

noncomputable section
open AddCircle MeasureTheory
open scoped ComplexConjugate Real
namespace RiemannResearch.Analysis.FZInterval

theorem distinct_phase_energy {ι : Type} (D : Finset ι) (j : ι → ℤ) (b : ι → ℂ)
    (hj : Set.InjOn j D) :
    (∫ t : UnitAddCircle, ‖∑ i ∈ D, fourier (j i) t * b i‖ ^ 2 ∂haarAddCircle) =
      ∑ i ∈ D, ‖b i‖ ^ 2 := by
  classical
  let F (i : ι) (t : UnitAddCircle) := b i * fourier (j i) t
  let P := ∑ i ∈ D, F i
  have hf (i : ι) : Continuous (F i) := continuous_const.mul (fourier (j i)).continuous
  have hp : Continuous P := by
    have he : P = fun t => ∑ i ∈ D, F i t := funext (fun _ => Finset.sum_apply ..)
    rw [he]
    exact continuous_finsetSum D (fun i _ => hf i)
  have hc (i : ι) (hi : i ∈ D) : fourierCoeff P (j i) = b i := by
    unfold P
    rw [fourierCoeff.sum D F (fun i _ => wave_haar_integrable (hf i)), Finset.sum_apply,
      Finset.sum_eq_single_of_mem i hi]
    · unfold F
      rw [fourierCoeff.const_mul, fourierCoeff_fourier]
      simp
    · intro k hk hki
      have he : j i ≠ j k := fun he => hki (hj hk hi he.symm)
      unfold F
      rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_eq_of_ne he, mul_zero]
  let G (i : ι) (t : UnitAddCircle) := conj (b i) * (fourier (-(j i)) t * P t)
  have hg (i : ι) : Integrable (G i) haarAddCircle :=
    wave_haar_integrable (continuous_const.mul ((fourier (-(j i))).continuous.mul hp))
  have he (t : UnitAddCircle) : (↑(‖∑ i ∈ D, fourier (j i) t * b i‖ ^ 2) : ℂ) =
      ∑ i ∈ D, G i t := by
    have hP : ∑ i ∈ D, fourier (j i) t * b i = P t := by
      simp only [P,F,Finset.sum_apply, mul_comm]
    rw [hP, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
      ← hP, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP]
    simp only [G, map_mul, fourier_neg]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum D (fun i _ => hg i)]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold G
  rw [integral_const_mul]
  have hci := hc i hi
  simp only [fourierCoeff, smul_eq_mul] at hci
  rw [hci, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def productIndices (X N M : ℕ) := Finset.range M ×ˢ Finset.Icc 1 (4*N*X)

def primeFiber (p a q X N M : ℕ) (z : ℕ × ℕ) :=
  (productIndices X N M).filter (fun i => primeKey p a q i = z)

theorem phase_index_injective (p a : ℕ) {q : ℕ} (hq : 0 < q) (X N M : ℕ) (z : ℕ × ℕ) :
    Set.InjOn (fun i : ℕ × ℕ => (i.1:ℤ)) (primeFiber p a q X N M z) := by
  rintro ⟨j,n⟩ hi ⟨k,m⟩ hk he
  change (j:ℤ) = k at he
  have hj : j = k := by exact_mod_cast he
  subst k
  have h := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm
  simp only [primeKey, Prod.mk.injEq, add_left_inj] at h
  have hf : n.factorization p = m.factorization p := Nat.eq_of_mul_eq_mul_left hq h.2
  refine Prod.ext rfl ?_
  change n = m
  calc
    n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
      (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    _ = p ^ m.factorization p * (m / p ^ m.factorization p) := by rw [h.1,hf]
    _ = m := Nat.ordProj_mul_ordCompl_eq_self m p

def primeWave (p a q X N M : ℕ) (z : ℕ × ℕ) (t : UnitAddCircle) : ℂ :=
  ∑ i ∈ primeFiber p a q X N M z, fourier (i.1:ℤ) t *
    (sectionCoeff X N i.2 * lineAmplitude i.2)

def primeDiagonal (p a q X N M : ℕ) (t : UnitAddCircle) : ℝ :=
  ∑ z ∈ (productIndices X N M).image (primeKey p a q), ‖primeWave p a q X N M z t‖^2

theorem primeDiagonal_eq (α : ℝ) (p a q X N M : ℕ) (v : ℝ) :
    primeDiagonal p a q X N M v = (primeSpectrum α p a q X N v M).rawDiagonal := rfl

theorem primeDiagonal_mean (p a : ℕ) {q : ℕ} (hq : 0 < q) (X N M : ℕ) :
    (∫ t, primeDiagonal p a q X N M t ∂haarAddCircle) =
      (M:ℝ) * ∑ n ∈ Finset.Icc 1 (4*N*X), ‖sectionCoeff X N n‖^2 / n := by
  let D := productIndices X N M
  let k := primeKey p a q
  let b (i : ℕ × ℕ) := sectionCoeff X N i.2 * lineAmplitude i.2
  have hi (z : ℕ × ℕ) : Integrable (fun t => ‖primeWave p a q X N M z t‖^2) haarAddCircle := by
    have hc : Continuous (primeWave p a q X N M z) :=
      continuous_finsetSum _ fun i _ => (fourier (i.1:ℤ)).continuous.mul continuous_const
    exact integrableOn_univ.mp ((hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_univ)
  have hm : ∀ i ∈ D, k i ∈ D.image k := fun i h => Finset.mem_image_of_mem k h
  unfold primeDiagonal
  rw [integral_finsetSum _ (fun z _ => hi z)]
  calc
    _ = ∑ z ∈ D.image k, ∑ i ∈ D with k i = z, ‖b i‖ ^ 2 :=
      Finset.sum_congr rfl fun z _ => distinct_phase_energy _ _ b
        (phase_index_injective p a hq X N M z)
    _ = ∑ i ∈ D, ‖b i‖ ^ 2 := Finset.sum_fiberwise_of_maps_to hm _
    _ = _ := by
      unfold D productIndices
      rw [Finset.sum_product]
      have hb (n : ℕ) (hn : n ∈ Finset.Icc 1 (4*N*X)) (i : ℕ) :
          ‖b (i,n)‖ ^ 2 = ‖sectionCoeff X N n‖ ^ 2 / n := by
        simp only [b,norm_mul,mul_pow,lineAmplitude_sq (Finset.mem_Icc.mp hn).1,div_eq_mul_inv]
      have he (i : ℕ) : (∑ n ∈ Finset.Icc 1 (4*N*X), ‖b (i,n)‖ ^ 2) =
          ∑ n ∈ Finset.Icc 1 (4*N*X), ‖sectionCoeff X N n‖ ^ 2 / n :=
        Finset.sum_congr rfl (fun n hn => hb n hn i)
      simp_rw [he]
      simp

#print axioms primeDiagonal_mean

end RiemannResearch.Analysis.FZInterval
