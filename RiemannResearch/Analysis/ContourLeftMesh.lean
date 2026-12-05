import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Left endpoint sums for a contour segment

The mesh has n intervals of width (b − a)/n. Each summand depends on a
single complex value at an explicit real mesh point. Uniform continuity
on the segment controls the quadrature error. At a fixed mesh, pointwise
convergence at the finitely many sample points suffices. This order
permits the use of finite Dirichlet approximations to the integrand.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology Interval
namespace RiemannResearch.Analysis.ContourLeftMesh

def point (a b : ℝ) (n k : ℕ) : ℝ := a + ((b-a) / (n:ℝ)) * (k:ℝ)

def leftMesh (f : ℝ → ℂ) (a b : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, (((b-a)/(n:ℝ) : ℝ) : ℂ) * f (point a b n k)

private theorem point_start (a b : ℝ) (n : ℕ) : point a b n 0 = a := by simp [point]

private theorem point_end (a b : ℝ) {n : ℕ} (hn : 0 < n) : point a b n n = b := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold point
  rw [div_mul_cancel₀ _ hn']
  ring

private theorem point_step (a b : ℝ) (n k : ℕ) :
    point a b n (k+1) - point a b n k = (b-a)/(n:ℝ) := by
  simp only [point,Nat.cast_add,Nat.cast_one]
  ring

private theorem point_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) : Monotone (point a b n) := by
  intro i j hij
  unfold point
  have hw : 0 ≤ (b-a) / (n:ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  gcongr

private theorem point_mem_of_le {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    point a b n k ∈ Icc a b := by
  constructor
  · simpa only [point_start] using point_mono hab n (Nat.zero_le k)
  · simpa only [point_end _ _ hn] using point_mono hab n hk

theorem point_mem {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k < n) :
    point a b n k ∈ Icc a b :=
  point_mem_of_le hab (Nat.zero_lt_of_lt hk) hk.le

/-- A bound on the oscillation in each mesh interval bounds the quadrature
error by the same constant times the length of the segment. -/
theorem leftMesh_error {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {n : ℕ} (hn : 0 < n) {η : ℝ}
    (hosc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ (b-a)/(n:ℝ) → ‖f x - f y‖ ≤ η) :
    ‖(∫ x in a..b, f x) - leftMesh f a b n‖ ≤ η*(b-a) := by
  let p := point a b n
  let w := (b-a)/(n:ℝ)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hstep (k : ℕ) : p (k+1)-p k = w := point_step a b n k
  have hp (k : ℕ) : p k ≤ p (k+1) := point_mono hab n (Nat.le_succ k)
  have hpI (k : ℕ) (hk : k ≤ n) : p k ∈ Icc a b := point_mem_of_le hab hn hk
  have hsub (k : ℕ) (hk : k < n) : Icc (p k) (p (k+1)) ⊆ Icc a b := by
    intro x hx
    exact ⟨(hpI k hk.le).1.trans hx.1, hx.2.trans (hpI (k+1) hk).2⟩
  have hint (k : ℕ) (hk : k < n) : IntervalIntegrable f volume (p k) (p (k+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (hp k) (hf.mono (hsub k hk))
  let term : ℕ → ℂ := fun k => (∫ x in p k..p (k+1), f x) - (w:ℂ)*f (p k)
  have hterm (k : ℕ) (hk : k < n) : ‖term k‖ ≤ η*w := by
    have heq : (∫ x in p k..p (k+1), f x - f (p k)) = term k := by
      rw [intervalIntegral.integral_sub (hint k hk) intervalIntegrable_const,
        intervalIntegral.integral_const, hstep k, Complex.real_smul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := p k) (b := p (k+1)) (C := η) (f := fun x => f x - f (p k)) (by
        intro x hx
        rw [uIoc_of_le (hp k)] at hx
        have hx' : x ∈ Icc (p k) (p (k+1)) := ⟨hx.1.le,hx.2⟩
        apply hosc x (hsub k hk hx') (p k) (hpI k hk.le)
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        change x - p k ≤ w
        rw [← hstep k]
        exact sub_le_sub_right hx.2 _)
    rwa [heq, hstep k, abs_of_nonneg hw] at h
  have hsum : ∑ k ∈ Finset.range n, term k = (∫ x in a..b, f x) - leftMesh f a b n := by
    simp only [term,Finset.sum_sub_distrib]
    rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    rw [show p 0 = a from point_start _ _ _, show p n = b from point_end _ _ hn]
    rfl
  rw [← hsum]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖term k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, η*w := Finset.sum_le_sum (fun k hk => hterm k (Finset.mem_range.mp hk))
    _ = η*(b-a) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      dsimp only [w]
      field_simp

theorem leftMesh_tendsto {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (leftMesh f a b) atTop (𝓝 (∫ x in a..b, f x)) := by
  have hpos : 0 < b-a+1 := by linarith
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε/(b-a+1)
  have hη : 0 < η := div_pos he hpos
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/δ)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hw : (b-a)/(n:ℝ) < δ := by
    apply (div_lt_iff₀ hn').mpr
    have hh := (div_lt_iff₀ hd).mp (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
    linarith
  rw [dist_comm,dist_eq_norm]
  refine (leftMesh_error hab hf hn0 (η := η) ?_).trans_lt ?_
  · intro x hx y hy hxy
    have h := hu x hx y hy (show dist x y < δ by simpa only [Real.dist_eq] using hxy.trans_lt hw)
    simpa only [dist_eq_norm] using h.le
  · have heq : η * (b-a+1) = ε := div_mul_cancel₀ _ hpos.ne'
    nlinarith only [heq,hη]

/-- Only finitely many sample evaluations are needed before refining a mesh. -/
theorem leftMesh_tendsto_of_pointwise {α : Type*} {l : Filter α} {fs : α → ℝ → ℂ}
    {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, Tendsto (fun i => fs i x) l (𝓝 (f x))) (n : ℕ) :
    Tendsto (fun i => leftMesh (fs i) a b n) l (𝓝 (leftMesh f a b n)) := by
  unfold leftMesh
  apply tendsto_finsetSum
  intro k hk
  exact tendsto_const_nhds.mul (hf _ (point_mem hab (Finset.mem_range.mp hk)))

#print axioms leftMesh_tendsto
#print axioms leftMesh_tendsto_of_pointwise
end RiemannResearch.Analysis.ContourLeftMesh
