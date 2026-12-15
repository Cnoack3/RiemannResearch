import RiemannResearch.Analysis.FZCommonShift
import RiemannResearch.Analysis.FZSmoothedEndpoints
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# From vertical samples to all sharp arcs

Li and Radziwiłł, IMRN 2015, Theorem 3 (arXiv:1208.2684), motivates
the critical-line bound. It is a separate input here, as is control on the
outer edges. The maximum principle and the passage from common arguments
to individually chosen disks are proved. For the paper derivation see
RH/FZCommonShift.md. The target O(1/log T) improves the estimate of Fujii
reported in Ford–Soundararajan–Zaharescu, arXiv:0805.2745, p. 3.
-/

noncomputable section
open Set Filter MeasureTheory Metric Real Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FZInterval

def damp (L b q : ℝ) (z : ℂ) := (q:ℂ)*z + ((b/L:ℝ):ℂ)*(z*z)

theorem damp_re (L b q : ℝ) (z : ℂ) :
    (damp L b q z).re = q*z.re + b/L*(z.re*z.re-z.im*z.im) := by
  simp [damp]

def Edge (J : Finset ℤ) (f : ℤ → ℂ → ℂ) (L b q H M : ℝ) (D : Set ℂ) : Prop :=
  ∃ S : Set ℂ, Bornology.IsBounded S ∧ D ⊆ closure S ∧
    (∀ j ∈ J, AnalyticOnNhd ℂ (f j) (closure S)) ∧
    (∀ z ∈ frontier S, |z.im| ≤ H*L) ∧
    ∀ z ∈ frontier S, z.re ≠ 0 →
      (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M * Real.exp (-2*(damp L b q z).re)

theorem damp_identity {ι : Type*} (J : Finset ι) (f : ι → ℂ → ℂ) (u z : ℂ) :
    ∑ j ∈ J, ‖Complex.exp u * f j z‖ ^ 2 =
    Real.exp (2*u.re) * ∑ j ∈ J, ‖f j z‖ ^ 2 := by
  simp only [norm_mul, mul_pow, Complex.norm_exp, ← Finset.mul_sum]
  rw [two_mul,Real.exp_add,sq]

def Axis (J : Finset ℤ) (f : ℤ → ℂ → ℂ) (L H M : ℝ) : Prop :=
  ∀ z : ℂ, z.re = 0 → |z.im| ≤ H*L → (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M

theorem edge_inside {J : Finset ℤ} {f : ℤ → ℂ → ℂ} {L b q H M : ℝ} {D : Set ℂ}
    (hl : 0 < L) (hb : 0 < b) (hm : 0 ≤ M) (ha : Axis J f L H M)
    (he : Edge J f L b q H M D) {w : ℂ} (hw : w ∈ D) :
    (∑ j ∈ J, ‖f j w‖ ^ 2) ≤ M * Real.exp (-2*(damp L b q w).re) := by
  obtain ⟨S,hs,hd,hf,hi,ho⟩ := he
  let g (j : ℤ) (z : ℂ) := Complex.exp (damp L b q z) * f j z
  have hg (j) (hj : j ∈ J) : AnalyticOnNhd ℂ (g j) (closure S) := by
    intro z hz
    have ha' : AnalyticAt ℂ (damp L b q) z := by
      unfold damp
      exact (analyticAt_const.mul analyticAt_id).add
        (analyticAt_const.mul (analyticAt_id.mul analyticAt_id))
    exact ha'.cexp.mul (hf j hj z hz)
  have key (z : ℂ) :
      (∑ j ∈ J, ‖g j z‖ ^ 2) ≤ M ↔
      (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M * Real.exp (-2*(damp L b q z).re) := by
    unfold g
    rw [damp_identity,neg_mul,Real.exp_neg,← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine (key w).mp (square_maximum J g hs hg (fun z hz => (key z).mpr ?_) (hd hw))
  by_cases h : z.re = 0
  · refine (ha z h (hi z hz)).trans (le_mul_of_one_le_right hm
      (Real.one_le_exp_iff.mpr ?_))
    rw [damp_re,h]
    nlinarith [mul_nonneg (show 0 ≤ b/L by positivity) (sq_nonneg z.im)]
  exact ho z hz h

def rightHalf (L : ℝ) := {z : ℂ | ‖z‖ ≤ L/4 ∧ 0 ≤ z.re}
def leftHalf (L : ℝ) := {z : ℂ | ‖z‖ ≤ L/4 ∧ z.re ≤ 0}

theorem mean_of_edges {J : Finset ℤ} {f : ℤ → ℂ → ℂ} {L b A H M : ℝ}
    (hl : 0 < L) (hb : 0 < b) (hA : 2 * b ≤ A) (hm : 0 ≤ M)
    (ha : Axis J f L H M)
    (hr : Edge J f L b (2 * b) H M (rightHalf L))
    (he : Edge J f L b A H M (leftHalf L)) :
    CommonShift J f L (2*A) b M := by
  have hcov (z : ℂ) (hz : ‖z‖ ≤ L/4) : z ∈ rightHalf L ∨ z ∈ leftHalf L :=
    (le_total 0 z.re).imp (fun ht => ⟨hz,ht⟩) (fun ht => ⟨hz,ht⟩)
  constructor
  · intro j hj z hz
    rw [mem_closedBall_iff_norm,sub_zero] at hz
    rcases hcov z hz with h|h
    · obtain ⟨_,_,hd,hf,_⟩ := hr
      exact hf j hj z (hd h)
    · obtain ⟨_,_,hd,hf,_⟩ := he
      exact hf j hj z (hd h)
  intro z hz
  have him : |z.im| ≤ L := (Complex.abs_im_le_norm z).trans (by linarith)
  have ht : b/L*(z.im*z.im) ≤ b*|z.im| := by
    rw [← sq, ← sq_abs,div_mul_eq_mul_div,div_le_iff₀ hl]
    nlinarith only [mul_le_mul_of_nonneg_left him (mul_nonneg hb.le (abs_nonneg z.im))]
  have hx : 0 ≤ b/L*(z.re*z.re) := mul_nonneg (by positivity) (mul_self_nonneg _)
  have hi := mul_le_mul_of_nonneg_right hA (abs_nonneg z.im)
  rcases hcov z hz with h|h
  · refine (edge_inside hl hb hm ha hr h).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hm)
    rw [damp_re,growth,max_eq_right (neg_nonpos.mpr h.2)]
    nlinarith [mul_nonneg hb.le (abs_nonneg z.im)]
  · refine (edge_inside hl hb hm ha he h).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hm)
    rw [damp_re,growth,max_eq_left (neg_nonneg.mpr h.2)]
    nlinarith [mul_nonneg hb.le (abs_nonneg z.im),mul_nonpos_of_nonneg_of_nonpos hb.le h.2]

/-- The outer edge bounds and axis bound are logically separate. -/
def VerticalSamples (α κ A H : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0:ℝ) 1,
    ∃ f : ℤ → ℂ → ℂ,
      (∀ j ∈ nodes α T z, Represents (Real.log T) (node α z j) (f j)) ∧
      Axis (nodes α T z) f (Real.log T) H (B*T) ∧
      Edge (nodes α T z) f (Real.log T) (1/κ) (2 * (1 / κ)) H (B*T) (rightHalf (Real.log T)) ∧
      Edge (nodes α T z) f (Real.log T) (1/κ) A H (B*T) (leftHalf (Real.log T))

theorem sampledMean_of_vertical {α κ A H : ℝ} (hk : 1 ≤ κ) (hA : 2 * (1 / κ) ≤ A)
    (h : VerticalSamples α κ A H) : SampledMean α (2*A) κ := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T ht hT
  intro z hz
  obtain ⟨f,hm,ha,hr,he⟩ := ht z hz
  have hk' : 0 < κ := by linarith
  have ht' : 0 < T := by linarith
  exact ⟨f,hm,mean_of_edges (Real.log_pos hT) (by positivity) hA (by positivity) ha hr he⟩

/-- Difference of anchored counts is the centered count on the oriented
half-open arc, also when the arc crosses zero. -/
def sharp (α T x y : ℝ) := M α T y - M α T x

theorem sharp_count (α T x y : ℝ) :
    sharp α T x y =
      ((starCount α T y - starCount α T x) - (Ncount 0 T:ℝ) * (y-x)) / T := by
  unfold sharp M
  ring

theorem sharp_of_vertical {α κ A H : ℝ} (ha : 0 < α) (hk : 1 ≤ κ)
    (hw : 1 ≤ 2 * α * κ) (hA : 2 * (1 / κ) ≤ A) (h : VerticalSamples α κ A H) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |sharp α T x y| ≤ B ∧ T / (Ncount 0 T:ℝ) * |sharp α T x y| ≤ B / Real.log T := by
  have hs := sampledMean_of_vertical hk hA h
  have hk' : 0 < κ := by linarith
  have hc : 0 ≤ 2*A := by linarith [show 0 < 1/κ by positivity]
  have hp : 0 < 1/κ/2 := by positivity
  obtain ⟨U,hu⟩ := mass_of_sampledMean ha hc hk hw hs hp.le (by field_simp; linarith)
  obtain ⟨D,K,_,hK,hS⟩ := smoothMajorant_unconditional ha hp
  have hbs := bounded_of_endpoints hK hu hS
  obtain ⟨C,hC,hd⟩ := log_of_bounded hbs
  obtain ⟨B,hB,hb⟩ := hbs
  refine ⟨2*(B+C),by positivity,?_⟩
  filter_upwards [hb,hd,eventually_gt_atTop (1:ℝ)] with T ht hD hT
  intro x hx y hy
  have hle : |sharp α T x y| ≤ 2*starSize α T :=
    (abs_sub _ _).trans (by linarith [le_star α T hx,le_star α T hy])
  refine ⟨by linarith, ?_⟩
  have hT' : 0 < T := by linarith
  have hL := Real.log_pos hT
  refine (mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ T / (Ncount 0 T:ℝ))).trans ?_
  rw [le_div_iff₀ hL] at hD ⊢
  unfold starD at hD
  linarith

#print axioms sharp_of_vertical

end RiemannResearch.Analysis.FZInterval
