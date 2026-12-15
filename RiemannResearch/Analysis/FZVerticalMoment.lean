import RiemannResearch.Analysis.FZStripTransfer
import RiemannResearch.Analysis.FZSharpInterval
import RiemannResearch.Analysis.FZActualSmoothing
import Mathlib.Tactic

/-!
# A three-line input for an improvement of Fujii's discrepancy estimate

See RH/FZCommonShift.md for a paper derivation from Li–Radziwiłł,
IMRN 2015 (arXiv:1208.2684, Theorem 3, Lemma 3), and Tikhonov–Yuditskii,
arXiv:1809.09726, Theorem 1.1. The analytic input is a hypothesis here.
The right-hand line is absolutely convergent. The growth estimate can
lose any fixed power of T, with a corresponding choice of rectangle height.
-/

noncomputable section
open Set Filter MeasureTheory Metric Real Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FZInterval

def slab (a b Y : ℝ) := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ Y}

theorem slab_closed (a b Y : ℝ) : IsClosed (slab a b Y) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))

theorem slab_bounded (a b Y : ℝ) : Bornology.IsBounded (slab a b Y) := by
  refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0:ℂ) (|a|+|b|+Y))).subset ?_
  intro z hz
  obtain ⟨hl,hr,hi⟩ := hz
  rw [mem_closedBall_iff_norm,sub_zero]
  have h : |z.re| ≤ |a|+|b| := abs_le.mpr ⟨by
    linarith [neg_le_abs a,abs_nonneg b],by linarith [le_abs_self b,abs_nonneg a]⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h hi)

theorem slab_edge {a b Y : ℝ} {z : ℂ} (hz : z ∈ frontier (slab a b Y)) :
    z.re = a ∨ z.re = b ∨ |z.im| = Y := by
  have hc := (slab_closed a b Y).closure_eq
  have hs := frontier_subset_closure hz
  rw [hc] at hs
  obtain ⟨hl,hr,hi⟩ := hs
  by_contra! h
  have h₁ := lt_of_le_of_ne hl (Ne.symm h.1)
  have h₂ := lt_of_le_of_ne hr h.2.1
  have h₃ := lt_of_le_of_ne hi h.2.2
  apply hz.2
  rw [mem_interior_iff_mem_nhds]
  have r : Tendsto Complex.re (𝓝 z) (𝓝 z.re) := Complex.continuous_re.continuousAt
  have i : Tendsto (fun w : ℂ => |w.im|) (𝓝 z) (𝓝 |z.im|) :=
    Complex.continuous_im.abs.continuousAt
  filter_upwards [r.eventually (lt_mem_nhds h₁), r.eventually (gt_mem_nhds h₂),
    i.eventually (gt_mem_nhds h₃)] with w hw₁ hw₂ hw₃
  exact ⟨le_of_lt hw₁, le_of_lt hw₂, le_of_lt hw₃⟩

/-- Scaled displacement w means actual displacement w/L. No individual
complex maximum, spacing or zero distribution is assumed. -/
structure ThreeBounds (J : Finset ℤ) (f : ℤ → ℂ → ℂ) (L b P H M : ℝ) : Prop where
  analytic : ∀ j ∈ J, AnalyticOnNhd ℂ (f j) (slab (-L) L (H * L))
  axis : Axis J f L H M
  growth : ∀ z ∈ slab (-L) L (H * L), (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M * Real.exp (P*L)
  gap : ∀ z : ℂ, z.re = L → |z.im| ≤ H * L →
    (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M * Real.exp (-6*b*L)

theorem damp_top {L b P H q : ℝ} (hl : 0 < L) (hb : 0 < b) (hb' : b ≤ 1)
    (hh : P + 6 ≤ 2 * b * H ^ 2)
    {z : ℂ} (hz : z ∈ slab (-L) L (H * L)) (h : |z.im| = H * L)
    (hs : q * z.re ≤ 2 * L) : P*L ≤ -2*(damp L b q z).re := by
  have hr : z.re*z.re ≤ L*L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2.1) (sub_nonneg.mpr hz.1)]
  have hi : z.im*z.im = H^2 * L^2 := by rw [← sq,← sq_abs,h,mul_pow]
  rw [damp_re,hi]
  have hr' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ b/L)
  have hj := mul_le_mul_of_nonneg_right hh hl.le
  have he : b/L*(L*L) = b*L := by field_simp
  have he' : b/L*(H^2*L^2) = b*H^2*L := by field_simp
  linarith only [hr',hj,he,he',hs,mul_le_mul_of_nonneg_right hb' hl.le]

theorem edges_of_three {J : Finset ℤ} {f : ℤ → ℂ → ℂ} {L b P H M : ℝ}
    (hl : 0 < L) (hb : 0 < b) (hb' : b ≤ 1) (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hH : 1 ≤ H) (hh : P + 6 ≤ 2 * b * H ^ 2) (hf : ThreeBounds J f L b P H M) :
    Edge J f L b (2*b) H M (rightHalf L) ∧ Edge J f L b (P+2) H M (leftHalf L) := by
  have hy := le_mul_of_one_le_left hl.le hH
  have hd (z : ℂ) (hz : ‖z‖ ≤ L/4) : |z.im| ≤ H * L :=
    (Complex.abs_im_le_norm z).trans (by linarith)
  have hcr := slab_closed 0 L (H * L)
  have hcl := slab_closed (-L) 0 (H * L)
  have hgr {z : ℂ} (hz : z ∈ slab 0 L (H * L)) : z ∈ slab (-L) L (H * L) :=
    ⟨by linarith [hz.1],hz.2⟩
  have hgl {z : ℂ} (hz : z ∈ slab (-L) 0 (H * L)) : z ∈ slab (-L) L (H * L) :=
    ⟨hz.1,by linarith [hz.2.1],hz.2.2⟩
  have hsq (z : ℂ) : b/L*(L*L-z.im*z.im) ≤ b*L := by
    have he : b/L*(L*L) = b*L := by field_simp
    linarith [mul_nonneg (by positivity : 0 ≤ b/L) (mul_self_nonneg z.im)]
  constructor
  · refine ⟨slab 0 L (H * L),slab_bounded _ _ _,?_,?_,?_,?_⟩
    · rw [hcr.closure_eq]
      intro z hz
      exact ⟨hz.2, (Complex.re_le_norm z).trans (by linarith [hz.1]),hd z hz.1⟩
    · rw [hcr.closure_eq]
      exact fun j hj => (hf.analytic j hj).mono (fun _ hz => hgr hz)
    · exact fun z hz => (hcr.frontier_subset hz).2.2
    intro z hz hne
    have h := hgr (hcr.frontier_subset hz)
    rcases slab_edge hz with h0|hr|hi
    · exact (hne h0).elim
    · refine (hf.gap z hr h.2.2).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) hm)
      rw [damp_re,hr]
      linarith [hsq z]
    · refine (hf.growth z h).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (damp_top hl hb hb' hh h hi ?_)) hm)
      nlinarith [mul_le_mul_of_nonneg_left h.2.1 hb.le]
  · refine ⟨slab (-L) 0 (H * L),slab_bounded _ _ _,?_,?_,?_,?_⟩
    · rw [hcl.closure_eq]
      intro z hz
      exact ⟨by linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz.1)).1],
        hz.2,hd z hz.1⟩
    · rw [hcl.closure_eq]
      exact fun j hj => (hf.analytic j hj).mono (fun _ hz => hgl hz)
    · exact fun z hz => (hcl.frontier_subset hz).2.2
    intro z hz hne
    have h := hgl (hcl.frontier_subset hz)
    refine (hf.growth z h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm)
    rcases slab_edge hz with hl'|h0|hi
    · rw [damp_re,hl',neg_mul_neg]
      nlinarith [hsq z]
    · exact (hne h0).elim
    · exact damp_top hl hb hb' hh h hi
        ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (hcl.frontier_subset hz).2.1).trans
          (by positivity))

def VerticalMoment (α κ P H : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
    ∃ f : ℤ → ℂ → ℂ,
      (∀ j ∈ nodes α T z, Represents (Real.log T) (node α z j) (f j)) ∧
      ThreeBounds (nodes α T z) f (Real.log T) (1/κ) P H (B*T)

theorem samples_of_moment {α κ P H : ℝ} (hk : 1 ≤ κ) (hp : 0 ≤ P)
    (hH : 1 ≤ H) (hh : P + 6 ≤ 2 * (1 / κ) * H ^ 2) (h : VerticalMoment α κ P H) :
    VerticalSamples α κ (P+2) H := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T ht hT
  intro z hz
  obtain ⟨f,hf,hm⟩ := ht z hz
  have hk' : 0 < κ := by linarith
  have ht' : 0 < T := by linarith
  exact ⟨f,hf,hm.axis,edges_of_three (Real.log_pos hT) (by positivity)
    ((div_le_one hk').mpr hk) hp (by positivity) hH hh hm⟩

/-- Both signs of the scale and arbitrary moving half-open arcs. -/
theorem fujii_improvement_of_moment {α κ P H : ℝ} (ha : α ≠ 0) (hk : 1 ≤ κ)
    (hw : 1 ≤ 2 * |α| * κ) (hp : 0 ≤ P) (hH : 1 ≤ H) (hh : P + 6 ≤ 2 * (1 / κ) * H ^ 2)
    (h : VerticalMoment |α| κ P H) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |sharp α T x y| ≤ B ∧ T / (Ncount 0 T:ℝ) * |sharp α T x y| ≤ B / Real.log T := by
  have hk' : 0 < κ := by linarith
  have hA : 2*(1/κ) ≤ P+2 := by linarith [(div_le_one hk').mpr hk]
  have hs := sharp_of_vertical (abs_pos.mpr ha) hk hw hA (samples_of_moment hk hp hH hh h)
  rcases lt_or_gt_of_ne ha with hα|hα
  · obtain ⟨B,hB,hb⟩ := hs
    refine ⟨2*B,by positivity,?_⟩
    filter_upwards [hb,eventually_gt_atTop (1:ℝ)] with T ht hT
    intro x hx y hy
    have ht0 : 0 < T := by linarith
    have haux (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        |M α T u| ≤ B ∧ T / (Ncount 0 T:ℝ) * |M α T u| ≤ B / Real.log T := by
      obtain ⟨a,ha,b,hb,he⟩ := raw_reflect |α| T hu
      rw [abs_of_neg hα,neg_neg] at he
      have hme : M α T u = sharp |α| T a b := by
        rw [sharp_raw,abs_of_neg hα,← he,M,raw,mul_comm u]
      rw [hme]
      exact ht a ha b hb
    have hle := abs_sub (M α T y) (M α T x)
    unfold sharp
    refine ⟨by linarith [(haux x hx).1,(haux y hy).1],?_⟩
    rw [mul_div_assoc]
    linarith [(haux x hx).2,(haux y hy).2,
      mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ T / (Ncount 0 T:ℝ))]
  · rwa [abs_of_pos hα] at hs

#print axioms fujii_improvement_of_moment

end RiemannResearch.Analysis.FZInterval
