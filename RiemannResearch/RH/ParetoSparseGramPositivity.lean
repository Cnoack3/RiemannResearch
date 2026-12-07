import RiemannResearch.RH.ParetoSparseContinuumGram
import RiemannResearch.RH.QParetoEquivalence
import RiemannResearch.Analysis.FiniteHilbertGramMatrix
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Strict positivity of the fractional-part Gram
A zero continuum combination has zero common slope on the first half-cell.
The two-fold mesh then identifies it with a combination of independent
physical atoms of conductors `2*d`. This covers the conductor one as well.
-/
noncomputable section
open MeasureTheory Set Matrix
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.SparseComposite
open ArithmeticCumulative
open RiemannResearch.Analysis.FiniteHilbertGram
variable {ι : Type*} [Fintype ι]

theorem physical_independent (d : ι → ℕ) (hd : ∀ i, 1 < d i) (hi : Function.Injective d) :
    LinearIndependent ℝ (fun i => actualPrimeGenerator (d i)) := by
  exact (QCovarianceInvertibility.qResidue_linearIndependent d hd hi).map'
    QParetoEquivalence.paretoEquiv.toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr QParetoEquivalence.paretoEquiv.injective)

def continuumGram (d : ι → ℕ) : Matrix ι ι ℝ := fun i j => continuumGramEntry (d i) (d j)

private theorem gram_integral_expand (a : ι → ℝ) (v : ι → ℝ → ℝ)
    (h : ∀ i j, IntegrableOn (fun x => v i x * v j x) (Ioi (0:ℝ))) :
    IntegrableOn (fun x => (∑ i, a i * v i x)^2) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), (∑ i, a i * v i x)^2) =
        ∑ i, a i * ∑ j, (∫ x in Ioi (0:ℝ), v i x * v j x) * a j := by
  let g (i j : ι) (x : ℝ) := (a i * a j) * (v i x * v j x)
  have hg (i j : ι) : IntegrableOn (g i j) (Ioi (0:ℝ)) := (h i j).const_mul _
  have eqf (x : ℝ) : (∑ i, a i*v i x)^2 = ∑ i, ∑ j, g i j x := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [g]; ring
  simp_rw [eqf]
  have hg' (i : ι) : IntegrableOn (fun x => ∑ j, g i j x) (Ioi (0:ℝ)) :=
    integrable_finsetSum _ fun j _ => hg i j
  refine ⟨integrable_finsetSum _ fun i _ => hg' i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hg' i]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finsetSum _ fun j _ => hg i j,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp only [g,integral_const_mul]
  ring

/-- Positive definite for every finite injective list of positive integers. -/
theorem continuumGram_posDef (d : ι → ℕ) (hd : ∀ i, 0 < d i) (hi : Function.Injective d) :
    (continuumGram d).PosDef := by
  classical
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,continuumGram,continuumGramEntry]
    simp_rw [mul_comm (continuumRow (d j) _) (continuumRow (d i) _)]
  · intro a ha
    let F (x : ℝ) := ∑ i, a i * continuumRow (d i) x
    let B := ∑ i, a i / (d i:ℝ)
    have hquad := gram_integral_expand a (fun i => continuumRow (d i))
      (fun i j => continuum_product_integrable (hd i) (hd j))
    have hform : (star a) ⬝ᵥ ((continuumGram d) *ᵥ a) = ∫ x in Ioi (0:ℝ), F x ^ 2 := by
      simpa only [F,star_trivial,dotProduct,Matrix.mulVec,continuumGram,continuumGramEntry]
        using hquad.2.symm
    rw [hform]
    by_contra hn
    have hz : (∫ x in Ioi (0:ℝ), F x^2) = 0 :=
      le_antisymm (le_of_not_gt hn) (integral_nonneg fun _ => sq_nonneg _)
    have hzero : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), F x = 0 := by
      have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (F x)) hquad.1).mp hz
      filter_upwards [h] with x hx
      exact sq_eq_zero_iff.mp hx
    have hv : volume (Ioo (0:ℝ) (1/2)) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
    obtain ⟨y, hy, hy0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv
      (ae_restrict_of_ae_restrict_of_subset (fun _ h => h.1) hzero)
    have hB : B = 0 := by
      convert hy0 using 1
      dsimp [B,F,continuumRow]
      apply Finset.sum_congr rfl; intro i _
      have hd' : (1:ℝ) ≤ d i := by exact_mod_cast hd i
      rw [Int.fract_eq_self.mpr ⟨div_nonneg hy.1.le (Nat.cast_nonneg _),
        (div_lt_iff₀ (by positivity : 0 < (d i:ℝ))).mpr (by linarith [hy.2])⟩]
      field_simp [hy.1.ne', (by positivity : (d i:ℝ) ≠ 0)]
    let f := ∑ i, a i • actualPrimeGenerator (2*d i)
    have hm (x : ℝ) (hx : 0 < x) :
        F x = hilbertSequence f ⌊(2:ℝ)*x⌋₊ / x := by
      have hc (i : ι) : a i * continuumRow (d i) x =
          a i * residueFraction (2*d i) ⌊(2:ℝ)*x⌋₊ / x +
            (a i/(d i:ℝ)) * (Int.fract (2*x)/(2*x)) := by
        rw [continuumRow,mesh_residue_exact (p:=2) (by decide) (hd i) hx.le]
        push_cast
        ring
      have hseq (k : ℕ) : hilbertSequence f k = ∑ i, a i * residueFraction (2*d i) k := by
        change (hilbertSequenceLinear f) k = _
        simp only [f,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        simp only [show ∀ i, hilbertSequenceLinear (actualPrimeGenerator (2*d i)) =
            residueFraction (2*d i) from fun i => actualPrimeGenerator_sequence _]
      simp only [F,hc,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,hseq]
      change _ + B * _ = _
      rw [hB,zero_mul,add_zero]
    have hfz : (∫ x in Ioi (0:ℝ), (hilbertSequence f ⌊(2:ℝ)*x⌋₊ / x)^2) = 0 := by
      calc
        _ = ∫ x in Ioi (0:ℝ), F x^2 :=
          setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [hm x hx])
        _ = 0 := hz
    have htwo : (∫ x in Ioi (0:ℝ), (hilbertSequence f ⌊(2:ℝ)*x⌋₊ / x)^2) = 2*‖f‖^2 := by
      simpa only [Nat.cast_ofNat] using mesh_energy_eq (p:=2) (by decide) f
    have hnorm : ‖f‖^2 = 0 := by linarith only [htwo.symm.trans hfz]
    have hf0 : f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hit : Function.Injective (fun i => 2*d i) := fun i j hij =>
      hi (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (show 2*d i = 2*d j from hij))
    have hind := physical_independent (fun i => 2*d i) (fun i => by have := hd i; omega) hit
    have hall := Fintype.linearIndependent_iff.mp hind a hf0
    exact ha (funext hall)

end RiemannResearch.RH.Pareto.SparseComposite
