import RiemannResearch.Analysis.WeilConvolutionTensor

/-!
# The occurrence operator in the Hilbert sequence model

The unbounded diagonal is specified by its graph. Both components belong
to ℓ², so this includes the maximal domain condition. The adjoint graph
is proved to coincide with it, by testing individual basis vectors. This
constructs a spectral consequence of RH with the prescribed multiplicities.
-/

noncomputable section
open scoped InnerProductSpace
namespace RiemannResearch.Analysis.WeilTensor

variable {ι : Type}

def graph (a : ι → ℝ) (x y : H ι) : Prop := ∀ i, y i = (a i : ℂ) * x i

theorem graph_unique (a : ι → ℝ) {x y z : H ι}
    (h : graph a x y) (k : graph a x z) : y = z :=
  lp.ext (funext fun i => (h i).trans (k i).symm)

theorem graph_selfadjoint (a : ι → ℝ) (u v : H ι) :
    graph a u v ↔
      ∀ x y : H ι, graph a x y → ⟪y, u⟫_ℂ = ⟪x, v⟫_ℂ := by
  classical
  constructor
  · intro h x y hxy
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [hxy i, h i]
    simp [RCLike.inner_apply, mul_left_comm, mul_assoc, mul_comm]
  · intro h i
    have hg : graph a (lp.single 2 i 1) (lp.single 2 i (a i : ℂ)) := by
      intro j
      by_cases hij : j = i
      · subst j
        simp
      · rw [lp.single_apply_ne _ _ _ hij, lp.single_apply_ne _ _ _ hij, mul_zero]
    have he := h _ _ hg
    rw [lp.inner_single_left, lp.inner_single_left] at he
    simpa [RCLike.inner_apply, mul_comm] using he.symm

abbrev Occ (m : ι → ℕ) := (i : ι) × Fin (m i)

def lifted (m : ι → ℕ) (a : ι → ℝ) (j : Occ m) := a j.1

def fiber (m : ι → ℕ) (i : ι) : Submodule ℂ (H (Occ m)) where
  carrier := {x | ∀ j : Occ m, j.1 ≠ i → x j = 0}
  zero_mem' := by intro j _; rfl
  add_mem' := by
    intro x y hx hy j hj
    change x j + y j = 0
    rw [hx j hj, hy j hj, add_zero]
  smul_mem' := by
    intro c x hx j hj
    change c * x j = 0
    rw [hx j hj, mul_zero]

theorem fiber_is_eigenspace (m : ι → ℕ) (a : ι → ℝ) (ha : Function.Injective a)
    (i : ι) (x : H (Occ m)) :
    x ∈ fiber m i ↔ graph (lifted m a) x ((a i : ℂ) • x) := by
  constructor
  · intro hx j
    change (a i : ℂ) * x j = (a j.1 : ℂ) * x j
    by_cases h : j.1 = i
    · rw [h]
    · rw [hx j h, mul_zero, mul_zero]
  · intro h j hj
    have he : (a i : ℂ) * x j = (a j.1 : ℂ) * x j := h j
    by_contra hn
    exact hj (ha (Complex.ofReal_injective (mul_right_cancel₀ hn he.symm)))

def restrictFiber (m : ι → ℕ) (i : ι) : fiber m i →ₗ[ℂ] (Fin (m i) → ℂ) where
  toFun x k := x.val ⟨i,k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fiber_rank (m : ι → ℕ) (i : ι) :
    Module.finrank ℂ (fiber m i) = m i := by
  classical
  have hb : Function.Bijective (restrictFiber m i) := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply lp.ext
      funext j
      obtain ⟨j,k⟩ := j
      by_cases hj : j = i
      · subst j
        exact congrFun h k
      · exact (x.property ⟨j,k⟩ hj).trans (y.property ⟨j,k⟩ hj).symm
    · intro v
      let x : H (Occ m) := ∑ k : Fin (m i), lp.single 2 ⟨i,k⟩ (v k)
      have hx : x ∈ fiber m i := by
        intro j hj
        unfold x
        rw [lp.coeFn_sum, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro k _
        exact lp.single_apply_ne _ _ _ (fun h => hj (congrArg Sigma.fst h))
      refine ⟨⟨x,hx⟩, ?_⟩
      funext k
      change x ⟨i,k⟩ = v k
      unfold x
      rw [lp.coeFn_sum, Finset.sum_apply, Fintype.sum_eq_single k]
      · simp
      · intro l hl
        exact lp.single_apply_ne _ _ _ (by simpa using Ne.symm hl)
  simpa using (LinearEquiv.ofBijective (restrictFiber m i) hb).finrank_eq

open SelbergSharp

def ordinate (z : ZeroPoint) : ℝ := z.val.im

theorem zeta_lift (rh : RiemannHypothesis) (z : ZeroPoint) :
    Module.finrank ℂ (fiber mult z) = mult z ∧
    ∀ x : H (Occ mult), x ∈ fiber mult z ↔
      graph (lifted mult ordinate) x ((ordinate z : ℂ) • x) := by
  have hi : Function.Injective ordinate := by
    intro u v huv
    exact Subtype.ext (Complex.ext ((location rh u).trans (location rh v).symm) huv)
  exact ⟨fiber_rank _ _, fiber_is_eigenspace mult ordinate hi z⟩

end RiemannResearch.Analysis.WeilTensor
