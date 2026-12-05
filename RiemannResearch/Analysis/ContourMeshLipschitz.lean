import RiemannResearch.Analysis.ContourLeftMesh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quantitative complex left-mesh quadrature

A Lipschitz integrand costs half the squared cell width in each left cell.
An independent error at each left endpoint costs one full cell width.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ContourLeftMesh

private theorem mesh_edges {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    point a b n 0 = a ∧ point a b n n = b ∧ Monotone (point a b n) ∧
    ∀ k : ℕ, point a b n (k+1) - point a b n k = (b-a)/(n:ℝ) := by
  have hnp : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hw : 0 ≤ (b-a)/(n:ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  refine ⟨by simp [point], ?_, ?_, ?_⟩
  · rw [point, div_mul_cancel₀ _ hnp]
    ring
  · intro i j hij
    unfold point
    gcongr
  · intro k
    simp only [point,Nat.cast_add,Nat.cast_one]
    ring

/-- Every point of the closed segment is within one cell to the right of
a sampled left endpoint. This includes the unsampled right endpoint. -/
theorem exists_leftMesh_cell {a b x : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    (hx : x ∈ Icc a b) :
    ∃ k < n, point a b n k ≤ x ∧ x - point a b n k ≤ (b-a)/(n:ℝ) := by
  obtain ⟨h0,he,_,hs⟩ := mesh_edges hab hn
  by_contra h
  have step (k : ℕ) (hk : k < n) (hl : point a b n k ≤ x) : point a b n (k+1) < x := by
    by_contra! hup
    exact h ⟨k,hk,hl,by linarith only [hup, hs k]⟩
  have ladder (k : ℕ) (hk : k ≤ n) : point a b n k ≤ x := by
    induction k with
    | zero => simpa only [h0] using hx.1
    | succ k ih => exact (step k (by omega) (ih (by omega))).le
  have hz := step (n-1) (by omega) (ladder (n-1) (by omega))
  rw [show n-1+1 = n by omega, he] at hz
  exact (not_lt_of_ge hx.2) hz

/-- Fully quantitative left sums. The Lipschitz seminorm and the sampling
error can be bounded independently. -/
theorem leftMesh_sample_error {f g : ℝ → ℂ} {a b E L : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {n : ℕ} (hn : 0 < n)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x - f y‖ ≤ L * |x-y|)
    (hE : ∀ k < n, ‖f (point a b n k) - g (point a b n k)‖ ≤ E) :
    ‖leftMesh g a b n - ∫ x in a..b, f x‖ ≤ (b-a) * (E + L * ((b-a)/(n:ℝ)) / 2) := by
  let p := point a b n
  let w := (b-a)/(n:ℝ)
  obtain ⟨h0,he,hmo,hs⟩ := mesh_edges hab hn
  have h0' : p 0 = a := h0
  have he' : p n = b := he
  have hstep (k : ℕ) : p (k+1)-p k = w := hs k
  have hp (k : ℕ) : p k ≤ p (k+1) := hmo (Nat.le_succ k)
  have hmem (k : ℕ) (hk : k ≤ n) : p k ∈ Icc a b :=
    ⟨h0' ▸ hmo (Nat.zero_le k), he' ▸ hmo hk⟩
  have hsub (k : ℕ) (hk : k < n) : Icc (p k) (p (k+1)) ⊆ Icc a b :=
    fun x hx => ⟨(hmem k hk.le).1.trans hx.1, hx.2.trans (hmem (k+1) hk).2⟩
  have hint (k : ℕ) (hk : k < n) : IntervalIntegrable f volume (p k) (p (k+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (hp k) (hf.mono (hsub k hk))
  let term (k : ℕ) := (∫ x in p k..p (k+1), f x) - (w:ℂ)*g (p k)
  have hterm (k : ℕ) (hk : k < n) : ‖term k‖ ≤ w * (E + L*w/2) := by
    have hi : term k = ∫ x in p k..p (k+1), f x - g (p k) := by
      rw [intervalIntegral.integral_sub (hint k hk) intervalIntegrable_const,
        intervalIntegral.integral_const, hstep k, Complex.real_smul]
    rw [hi]
    have hli : IntervalIntegrable (fun x : ℝ => L*(x-p k)+E) volume (p k) (p (k+1)) :=
      (show Continuous (fun x : ℝ => L*(x-p k)+E) by fun_prop).intervalIntegrable _ _
    have hm : (∫ x in p k..p (k+1), ‖f x - g (p k)‖) ≤
        ∫ x in p k..p (k+1), L*(x-p k)+E := by
      apply intervalIntegral.integral_mono_on (hp k) ((hint k hk).sub intervalIntegrable_const).norm hli
      intro x hx
      have hxy := hL x (hsub k hk hx) (p k) (hmem k hk.le)
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hxy
      calc
        ‖f x - g (p k)‖ ≤ ‖f x - f (p k)‖ + ‖f (p k) - g (p k)‖ :=
          by
            calc
              _ = ‖(f x - f (p k)) + (f (p k) - g (p k))‖ := by congr 1 <;> abel
              _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add hxy (hE k hk)
    apply (intervalIntegral.norm_integral_le_integral_norm (hp k)).trans (hm.trans ?_)
    have hlin : IntervalIntegrable (fun x : ℝ => L*(x-p k)) volume (p k) (p (k+1)) :=
      (show Continuous (fun x : ℝ => L*(x-p k)) by fun_prop).intervalIntegrable _ _
    have hsubI : (∫ x in p k..p (k+1), x-p k) =
        (∫ x in p k..p (k+1), x) - ∫ _ in p k..p (k+1), p k :=
      intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => p k)
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const
    rw [intervalIntegral.integral_add hlin intervalIntegrable_const,
      intervalIntegral.integral_const_mul,hsubI,
      integral_id, intervalIntegral.integral_const,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    rw [← hstep k]
    exact le_of_eq (by ring)
  have hsum : ∑ k ∈ Finset.range n, term k = (∫ x in a..b, f x) - leftMesh g a b n := by
    simp only [term, Finset.sum_sub_distrib]
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, h0', he']
    rfl
  rw [norm_sub_rev, ← hsum]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖term k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, w*(E + L*w/2) :=
      Finset.sum_le_sum fun k hk => hterm k (Finset.mem_range.mp hk)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hnp : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      dsimp [w]
      field_simp
      <;> ring

end RiemannResearch.Analysis.ContourLeftMesh
