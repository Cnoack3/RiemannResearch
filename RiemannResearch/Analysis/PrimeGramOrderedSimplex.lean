import RiemannResearch.Analysis.PrimeGramAndreief
import Mathlib.Data.Fin.Tuple.Sort

/-! # Ordered simplex normalization, including the rank-zero case -/
noncomputable section
open MeasureTheory Matrix Set Finset
open scoped BigOperators Classical
namespace RiemannResearch.Analysis.PrimeGramCurvature

def orderChamber (n : ℕ) : Set (Fin n → ℝ) := {x | Monotone x}
theorem measurable_orderChamber (n : ℕ) : MeasurableSet (orderChamber n) := by
  have he : orderChamber n = ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j} := by
    ext x
    simp only [orderChamber,Set.mem_setOf_eq,Set.mem_iInter]
    rfl
  rw [he]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

theorem symmetric_order_chamber {n : ℕ} (w : (Fin n → ℝ) → ℝ)
    (hint : Integrable w (cubeVolume n))
    (hs : ∀ x (σ : Equiv.Perm (Fin n)), w (x ∘ σ) = w x)
    (hz : ∀ x, ¬ Function.Injective x → w x = 0) :
    (∫ x in orderChamber n,w x ∂cubeVolume n) =
      (∫ x,w x ∂cubeVolume n)/(n.factorial:ℝ) := by
  let C := orderChamber n
  let f := C.indicator w
  let p := fun (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) ↦ x ∘ σ
  have ep (σ : Equiv.Perm (Fin n)) : p σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm : _ → _) := by
    funext x i
    obtain ⟨j,rfl⟩ := σ.symm.surjective i
    change x (σ (σ.symm j)) = (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm) x (σ.symm j)
    rw [Equiv.piCongrLeft_apply_apply,Equiv.apply_symm_apply]
  have hm (σ : Equiv.Perm (Fin n)) : MeasurePreserving (p σ) (cubeVolume n) (cubeVolume n) := by
    rw [ep]; exact measurePreserving_piCongrLeft (fun _ : Fin n ↦ volume.restrict (Ioc (0:ℝ) 1)) σ.symm
  have hin : Integrable f (cubeVolume n) := hint.indicator (measurable_orderChamber n)
  have he (x : Fin n → ℝ) : (∑ σ : Equiv.Perm (Fin n), f (p σ x)) = w x := by
    by_cases hx : Function.Injective x
    · rw [Finset.sum_eq_single (Tuple.sort x)]
      · exact (Set.indicator_of_mem (Tuple.monotone_sort x) w).trans (hs _ _)
      · intro σ _ hσ
        apply Set.indicator_of_notMem
        intro hm
        have he' := Tuple.unique_monotone (show Monotone (x ∘ σ) from hm) (Tuple.monotone_sort x)
        exact hσ (Equiv.ext fun i ↦ hx (congrFun he' i))
      · simp
    · have z := hz x hx
      have h (σ : Equiv.Perm (Fin n)) : w (p σ x) = 0 := (hs x σ).trans z
      simp [f,Set.indicator,h,z]
  have hi (σ : Equiv.Perm (Fin n)) : (∫ x, f (p σ x) ∂cubeVolume n) = ∫ x, f x ∂cubeVolume n := by
    apply (hm σ).integral_comp _ f
    rw [ep]; exact (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm).measurableEmbedding
  have hsum : (∫ x,w x ∂cubeVolume n) = n.factorial*(∫ x in C,w x ∂cubeVolume n) := by
    conv_lhs => enter [2,x]; rw [← he x]
    have hintσ (σ : Equiv.Perm (Fin n)) : Integrable (fun x ↦ f (p σ x)) (cubeVolume n) :=
      (hm σ).integrable_comp_of_integrable hin
    rw [integral_finsetSum Finset.univ (fun σ _ ↦ hintσ σ)]
    simp_rw [hi]
    simp [f,integral_indicator (measurable_orderChamber n),Fintype.card_perm,C]
  rw [hsum]
  change _ = (n.factorial:ℝ)*_/n.factorial
  field_simp <;> rfl

theorem all_rank_anchored_simplex (n : ℕ) :
    (∫ x in orderChamber n, ((∏ j,x j)*(Matrix.vandermonde x).det)^2 ∂cubeVolume n) =
      (hilbertMoment 3 n).det := by
  let W := fun x : Fin n → ℝ ↦ ((∏ j,x j)*(Matrix.vandermonde x).det)^2
  have hpos := hilbert_det_pos n (by norm_num : 0 < (3:ℝ))
  have hi : Integrable W (cubeVolume n) := by
    by_contra h
    have he := integral_undef h
    change (∫ x : Fin n → ℝ,((∏ j,x j)*(Matrix.vandermonde x).det)^2 ∂cubeVolume n)=0 at he
    rw [anchored_vandermonde_cube] at he
    exact (mul_pos (by positivity) hpos).ne' he
  have hs (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : W (x ∘ σ) = W x := by
    have he : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by ext; rfl
    have hprod : (∏ i,x (σ i)) = ∏ i,x i := Equiv.prod_comp σ x
    dsimp only [W,Function.comp_apply]
    rw [he,Matrix.det_permute,hprod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  have hz (x : Fin n → ℝ) (h : ¬Function.Injective x) : W x = 0 := by
    have hh := (not_congr Matrix.det_vandermonde_ne_zero_iff).mpr h
    simp [W,not_ne_iff.mp hh]
  exact (symmetric_order_chamber W hi hs hz).trans (symmetrized_simplex_coefficient n)

end RiemannResearch.Analysis.PrimeGramCurvature
