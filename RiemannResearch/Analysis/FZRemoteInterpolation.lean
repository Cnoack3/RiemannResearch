import RiemannResearch.Analysis.FZVerticalMoment
import Mathlib.Tactic

/-!
# Interpolation from a remote right face

Use two finite rectangles to retain any square decay exponent below
twice the exponent of the initial coefficient gap. See Section 4 of
RH / FZPhaseSelberg.md. The smaller left face stays at real part 1 / 4.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- R and H are physical distances. The Gaussian parameter d is
independent of the desired exponent a. -/
structure FaceParameters (p a R d H : ℝ) : Prop where
  ha : 0 < a
  ha' : a ≤ 1
  hR : 2 ≤ R
  hd : 0 < d
  hd' : d ≤ 1
  hH : 1 ≤ H
  gap : a * R + 2 * d * R ^ 2 ≤ 2 * p * (R - 1 / 2)
  top : 4 + a * R + 2 * d * R ^ 2 ≤ 2 * d * H ^ 2

theorem choose_faces {p a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hp : a < 2 * p) :
    ∃ R d H : ℝ, FaceParameters p a R d H := by
  let R := max 2 ((p + 1) / (2 * p - a))
  have hR : 2 ≤ R := le_max_left _ _
  have hR' : 0 < R := by linarith
  have hu : p + 1 ≤ R * (2 * p - a) := (div_le_iff₀ (by linarith : 0 < 2 * p - a)).mp
    (le_max_right _ _)
  let d := 1 / (2 * R ^ 2)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity : 0 < 2 * R ^ 2)).mpr (by nlinarith)
  have he : 2 * d * R ^ 2 = 1 := by unfold d; field_simp
  let H := max 1 ((4 + a * R + 2 * d * R ^ 2) / (2 * d))
  have hh : 1 ≤ H := le_max_left _ _
  refine ⟨R, d, H, ha, ha', hR, hd, hd', hh, by linarith, ?_⟩
  have h := (div_le_iff₀ (by positivity : 0 < 2 * d)).mp
    (show (4 + a * R + 2 * d * R ^ 2) / (2 * d) ≤ H from le_max_right _ _)
  have hv := mul_le_mul_of_nonneg_left (by nlinarith : H ≤ H ^ 2) hd.le
  exact h.trans (by linarith)

theorem face_top {L p a R d H q : ℝ} (hl : 0 < L) (hp : FaceParameters p a R d H)
    {z : ℂ} (hz : z ∈ slab (-L / 4) (R * L) (H * L)) (hi : |z.im| = H * L)
    (hq : 2 * q * z.re ≤ a * R * L) : 4 * L ≤ -2 * (damp L d q z).re := by
  have hr : 0 < R := by linarith [hp.hR]
  have hR : - (R * L) ≤ z.re := by nlinarith [hz.1, hp.hR]
  have hx : z.re * z.re ≤ R ^ 2 * L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2.1) (sub_nonneg.mpr hR)]
  have hy : z.im * z.im = H ^ 2 * L ^ 2 := by rw [← sq, ← sq_abs, hi, mul_pow]
  have ht := mul_le_mul_of_nonneg_left hx (div_nonneg hp.hd.le hl.le)
  have he (x : ℝ) : d / L * (x ^ 2 * L ^ 2) = d * x ^ 2 * L := by field_simp
  rw [he] at ht
  rw [damp_re, hy, mul_sub, he]
  linarith only [ht, hq, mul_le_mul_of_nonneg_right hp.top hl.le]

theorem remote_edges {J : Finset ℤ} {f : ℤ → ℂ → ℂ} {L p a R d H M : ℝ}
    (hl : 0 < L) (hp : FaceParameters p a R d H) (hm : 0 ≤ M)
    (hf : ∀ j ∈ J, AnalyticOnNhd ℂ (f j) (slab (-L / 4) (R * L) (H * L)))
    (hg : ∀ z ∈ slab (-L / 4) (R * L) (H * L), (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M * Real.exp (4 * L))
    (hr : ∀ z : ℂ, z.re = R * L → |z.im| ≤ H * L →
      (∑ j ∈ J, ‖f j z‖ ^ 2) ≤ M * Real.exp (-(2 * p * (R - 1 / 2)) * L)) :
    Edge J f L d (a / 2) H M (rightHalf L) ∧ Edge J f L d 12 H M (leftHalf L) := by
  have hd := hp.hd
  have ha := hp.ha
  have hrl : L ≤ R * L := le_mul_of_one_le_left hl.le (by linarith [hp.hR])
  have him (w : ℂ) (hw : ‖w‖ ≤ L / 4) : |w.im| ≤ H * L :=
    (Complex.abs_im_le_norm w).trans (hw.trans (by nlinarith [hp.hH]))
  have he (x : ℝ) : d / L * ((x * L) * (x * L)) = d * x ^ 2 * L := by field_simp
  have hu (z : ℂ) : 0 ≤ d / L * (z.im * z.im) :=
    mul_nonneg (by positivity) (mul_self_nonneg _)
  constructor
  · have h := slab_closed 0 (R * L) (H * L)
    have hs : slab 0 (R * L) (H * L) ⊆ slab (-L / 4) (R * L) (H * L) :=
      fun z hz => ⟨by linarith [hz.1], hz.2⟩
    refine ⟨_, slab_bounded 0 (R * L) (H * L), ?_, ?_, ?_, ?_⟩
    · rw [h.closure_eq]
      exact fun z hz => ⟨hz.2, (Complex.re_le_norm z).trans (by linarith [hz.1]), him z hz.1⟩
    · rw [h.closure_eq]
      exact fun j hj => (hf j hj).mono hs
    · exact fun z hz => (h.frontier_subset hz).2.2
    intro z hz hn
    have h' := hs (h.frontier_subset hz)
    rcases slab_edge hz with heq|heq|heq
    · exact (hn heq).elim
    · refine (hr z heq h'.2.2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm)
      rw [damp_re, mul_sub (d / L), heq, he]
      linarith only [hu z, mul_le_mul_of_nonneg_right hp.gap hl.le]
    · refine (hg z h').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm)
      apply face_top hl hp h' heq
      linarith only [mul_le_mul_of_nonneg_left h'.2.1 ha.le]
  · have h := slab_closed (-L / 4) 0 (H * L)
    have hs : slab (-L / 4) 0 (H * L) ⊆ slab (-L / 4) (R * L) (H * L) :=
      fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
    refine ⟨_, slab_bounded (-L / 4) 0 (H * L), ?_, ?_, ?_, ?_⟩
    · rw [h.closure_eq]
      intro z hz
      exact ⟨by linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz.1)).1], hz.2, him z hz.1⟩
    · rw [h.closure_eq]
      exact fun j hj => (hf j hj).mono hs
    · exact fun z hz => (h.frontier_subset hz).2.2
    intro z hz hn
    have h' := hs (h.frontier_subset hz)
    refine (hg z h').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm)
    rcases slab_edge hz with heq|heq|heq
    · rw [damp_re, mul_sub (d / L), heq, show -L / 4 = (-1 / 4) * L by ring, he]
      nlinarith only [hu z, hl, mul_le_mul_of_nonneg_right hp.hd' hl.le]
    · exact (hn heq).elim
    · apply face_top hl hp h' heq
      have h0 : z.re ≤ 0 := (h.frontier_subset hz).2.1
      have hr' : 0 < R := by linarith [hp.hR]
      exact le_trans (by linarith : 2 * 12 * z.re ≤ 0) (by positivity)

theorem common_of_remote {J : Finset ℤ} {f : ℤ → ℂ → ℂ} {L p a R d H M : ℝ}
    (hl : 0 < L) (hp : FaceParameters p a R d H) (hm : 0 ≤ M)
    (ha : Axis J f L H M)
    (hr : Edge J f L d (a / 2) H M (rightHalf L))
    (he : Edge J f L d 12 H M (leftHalf L)) :
    CommonShift J f L 24 (a / 4) M := by
  have hcov (z : ℂ) (hz : ‖z‖ ≤ L / 4) : z ∈ rightHalf L ∨ z ∈ leftHalf L :=
    (le_total 0 z.re).imp (fun ht => ⟨hz, ht⟩) (fun ht => ⟨hz, ht⟩)
  constructor
  · intro j hj z hz
    rw [mem_closedBall_iff_norm, sub_zero] at hz
    rcases hcov z hz with h|h
    · obtain ⟨_, _, hd, hf, _⟩ := hr
      exact hf j hj z (hd h)
    · obtain ⟨_, _, hd, hf, _⟩ := he
      exact hf j hj z (hd h)
  intro z hz
  have hd := hp.hd
  have him : |z.im| ≤ L := (Complex.abs_im_le_norm z).trans (by linarith)
  have ht : d / L * (z.im * z.im) ≤ |z.im| := by
    rw [← sq, ← sq_abs, div_mul_eq_mul_div, div_le_iff₀ hl]
    nlinarith only [mul_le_mul_of_nonneg_left him (abs_nonneg z.im),
      mul_le_mul_of_nonneg_right hp.hd' (sq_nonneg |z.im|)]
  have hx : 0 ≤ d / L * (z.re * z.re) := mul_nonneg (by positivity) (mul_self_nonneg _)
  rcases hcov z hz with h|h
  · refine (edge_inside hl hd hm ha hr h).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hm)
    rw [damp_re, growth, max_eq_right (neg_nonpos.mpr h.2)]
    linarith only [hx, ht, abs_nonneg z.im]
  · refine (edge_inside hl hd hm ha he h).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hm)
    rw [damp_re, growth, max_eq_left (neg_nonneg.mpr h.2)]
    linarith only [hx, ht, abs_nonneg z.im, mul_nonpos_of_nonneg_of_nonpos hp.ha.le h.2]

#print axioms common_of_remote

end RiemannResearch.Analysis.FZInterval
