import RiemannResearch.RH.CenteredMeanSquarefreeConverse
import RiemannResearch.RH.ResidueClosureDensity
import RiemannResearch.RH.ParetoMellinDilation
import RiemannResearch.RH.ParetoAtomMellinSignature
import Mathlib.Tactic

/-! # Boundary growth of the modulo Gram evaluation

Source: the user's question about proving the adjacent grid test under RH.
The evaluation below uses only the arithmetic symbols and the physical
finite Pareto Gram forms. The lower estimate uses the orthogonality of
the first site to the dyadic dilation, after transport by RH density.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.Pareto.ModuloGram
open CoefficientStabilization RiemannResearch.Analysis.ExhaustiveWalk
open RiemannResearch.RH.ParetoAtomMellinSignature

def synthesis {n : ℕ} (a : Fin n → ℝ) : ThresholdHilbert :=
  ∑ j, a j • residueAtom j.val

def symbol {n : ℕ} (a : Fin n → ℝ) (s : ℂ) : ℂ :=
  ∑ j, (a j : ℂ) * (1 / ((j.val + 2 : ℕ) : ℂ) - ((j.val + 2 : ℕ) : ℂ) ^ (-s))

/-- A bound simultaneously over all finite principal Gram sections.
There is no zeta value or zero location in the test. -/
def Bound (s : ℂ) (B : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), ‖symbol a s‖ ^ 2 ≤ B * ‖synthesis a‖ ^ 2

theorem gram_exact {n : ℕ} (a : Fin n → ℝ) :
    ‖synthesis a‖ ^ 2 = ∑ i, ∑ j, a i * a j *
      inner ℝ (residueAtom i.val) (residueAtom j.val) := by
  rw [← real_inner_self_eq_norm_sq, synthesis, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

theorem evaluate {n : ℕ} (a : Fin n → ℝ) {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    paretoMellin (synthesis a) s = riemannZeta s / s * symbol a s := by
  change paretoMellinContinuous s hs (∑ j, a j • residueAtom j.val) = _
  rw [map_sum, symbol, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Complex.real_smul]
  change (a j : ℂ) * paretoMellin (normalizedResidueHilbert (j.val + 2) _) s = _
  rw [paretoMellin_normalizedResidue_zeta _ _ _ (by linarith) h1]
  ring

theorem upper {s : ℂ} {B : ℝ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1)
    (hb : 1 ≤ (2 * s.re - 1) * ‖riemannZeta s / s‖ ^ 2 * B) : Bound s B := by
  intro n a
  have hd : 0 < 2 * s.re - 1 := by linarith
  have h := (le_div_iff₀ hd).mp (paretoMellin_norm_sq_le (synthesis a) s hs)
  rw [evaluate a hs h1, norm_mul, mul_pow] at h
  calc
    _ ≤ ((2 * s.re - 1) * ‖riemannZeta s / s‖ ^ 2 * B) * ‖symbol a s‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hb
    _ = B * (‖riemannZeta s / s‖ ^ 2 * ‖symbol a s‖ ^ 2 * (2 * s.re - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hd.le (sq_nonneg ‖riemannZeta s / s‖)) hn.le
      linarith)

theorem transport (rh : RiemannHypothesis) {s : ℂ} {B : ℝ}
    (hs : 1 / 2 < s.re) (h1 : s ≠ 1) (hb : Bound s B) (f : ThresholdHilbert) :
    ‖paretoMellin f s‖ ^ 2 ≤ ‖riemannZeta s / s‖ ^ 2 * B * ‖f‖ ^ 2 := by
  have htop := closedSpace_eq_top_iff_one_mem.mpr
    (BaezDuarte.naturalApproximation_iff_one_mem.mp
      (PrimePowerSchur.CenteredMeanSnake.riemannHypothesis_iff_naturalApproximation.mp rh))
  let v := fun n => (finiteSpace n).starProjection f
  have hv : Tendsto v atTop (𝓝 f) := by
    have ht : Tendsto v atTop (𝓝 (closedSpace.starProjection f)) :=
      walkProjection_tendsto residueAtom id Function.surjective_id f
    rwa [Submodule.starProjection_eq_self_iff.mpr (show f ∈ closedSpace by
      rw [htop]; trivial)] at ht
  have hM := ((paretoMellinContinuous s hs).continuous.tendsto f).comp hv
  apply le_of_tendsto_of_tendsto (hM.norm.pow 2)
    ((hv.norm.pow 2).const_mul (‖riemannZeta s / s‖ ^ 2 * B))
  filter_upwards with n
  obtain ⟨a,ha⟩ := finiteSpace_expansion n (v n) ((finiteSpace n).orthogonalProjectionOnto f).property
  change ‖paretoMellin (v n) s‖ ^ 2 ≤ _ * ‖v n‖ ^ 2
  rw [ha, show (∑ j, a j • residueAtom j.val) = synthesis a from rfl, evaluate a hs h1,
    norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb n a) (sq_nonneg _)

def first := paretoPointHilbert 0
def double (f : ThresholdHilbert) := hilbertDilation 2 (by decide) f

theorem split_norm (f : ThresholdHilbert) (x : ℝ) :
    ‖double f + x • first‖ ^ 2 = 2 * ‖f‖ ^ 2 + x ^ 2 / 2 := by
  have he : inner ℝ (double f) first = 0 := by
    rw [first, inner_paretoPoint, hilbertGibbsPhysical_eq, double, hilbertDilation_sequence]
    norm_num [dilation, hilbertSequence_zero]
  have hu : ‖first‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, first, inner_paretoPoint]
    norm_num [paretoWeight]
  rw [norm_add_sq_real, real_inner_smul_right, he, norm_smul, mul_pow, hu,
    Real.norm_eq_abs, sq_abs, double, hilbertDilation_norm_sq]
  push_cast
  ring

/-- Separate the two real components so that all trial coefficients stay real. -/
def gain (s : ℂ) (f g : ThresholdHilbert) :=
  2 * (paretoMellin f s).re + 2 * (paretoMellin g s).im - (‖f‖ ^ 2 + ‖g‖ ^ 2)

theorem gain_le {s : ℂ} {C : ℝ}
    (h : ∀ f, ‖paretoMellin f s‖ ^ 2 ≤ C * ‖f‖ ^ 2) (f g : ThresholdHilbert) :
    gain s f g ≤ 2 * C := by
  have one (v : ThresholdHilbert) : 2 * ‖paretoMellin v s‖ ≤ C + ‖v‖ ^ 2 := by
    by_cases hv : ‖v‖ = 0
    · have hc : 0 ≤ C := by
        have hu : ‖first‖ ^ 2 = 1 / 2 := by
          rw [← real_inner_self_eq_norm_sq, first, inner_paretoPoint]
          norm_num [paretoWeight]
        have hh := h first
        rw [hu] at hh
        nlinarith [sq_nonneg ‖paretoMellin first s‖]
      have hh := h v
      rw [hv] at hh ⊢
      nlinarith
    · have hp : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [h v, sq_nonneg (‖paretoMellin v s‖ - ‖v‖ ^ 2)]
  unfold gain
  linarith [one f, one g, Complex.re_le_norm (paretoMellin f s),
    Complex.im_le_norm (paretoMellin g s)]

def ratio (s : ℂ) : ℝ := ‖(2 : ℂ) ^ (1 - s)‖ ^ 2 / 2

theorem lift_gain {s : ℂ} (hs : 1 / 2 < s.re) (f g : ThresholdHilbert) :
    ∃ u v, gain s u v = ratio s * gain s f g + 2 * ‖paretoMellin first s‖ ^ 2 := by
  let p := (2 : ℂ) ^ (1 - s)
  let w := paretoMellin first s
  let x := (p.re / 2) • f - (p.im / 2) • g
  let y := (p.im / 2) • f + (p.re / 2) • g
  refine ⟨double x + (2 * w.re) • first, double y + (2 * w.im) • first, ?_⟩
  have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = (p.re ^ 2 + p.im ^ 2) / 4 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
    simp only [x, y, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hD (z : ThresholdHilbert) (r : ℝ) :
      paretoMellin (double z + r • first) s =
        p * paretoMellinContinuous s hs z + r * w := by
    rw [paretoMellin_add _ _ _ hs, double, paretoMellin_dilation, paretoMellin_smul,
      Complex.real_smul]
    norm_num [p,w]
    <;> rfl
  unfold gain
  rw [hD, hD, split_norm, split_norm, ratio]
  change 2 * (p * paretoMellinContinuous s hs x + (↑(2 * w.re) : ℂ) * w).re +
    2 * (p * paretoMellinContinuous s hs y + (↑(2 * w.im) : ℂ) * w).im - _ =
    ‖p‖ ^ 2 / 2 * (2 * (paretoMellinContinuous s hs f).re +
      2 * (paretoMellinContinuous s hs g).im - _) + 2 * ‖w‖ ^ 2
  rw [show paretoMellinContinuous s hs x = _ from
    map_sub (paretoMellinContinuous s hs) ((p.re / 2) • f) ((p.im / 2) • g),
    show paretoMellinContinuous s hs y = _ from
    map_add (paretoMellinContinuous s hs) ((p.im / 2) • f) ((p.re / 2) • g)]
  simp only [map_smul, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linarith only [hxy]

/-- Every proposed upper bound must pay the dyadic recurrence at all depths. -/
theorem lower (rh : RiemannHypothesis) {s : ℂ} {B : ℝ}
    (hs : 1 / 2 < s.re) (h1 : s ≠ 1) (hb : Bound s B) :
    ‖paretoMellin first s‖ ^ 2 ≤ (1 - ratio s) * (‖riemannZeta s / s‖ ^ 2 * B) := by
  let C := ‖riemannZeta s / s‖ ^ 2 * B
  have hu (f g : ThresholdHilbert) : gain s f g ≤ 2 * C :=
    gain_le (transport rh hs h1 hb) f g
  have hr : ratio s ≤ 1 := by
    unfold ratio
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2), Complex.sub_re,
      Complex.one_re, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (1 - s.re) * (↑(2:ℕ):ℝ) ≤ 1 by push_cast; linarith))
  by_contra! h
  let d := 2 * (‖paretoMellin first s‖ ^ 2 - (1 - ratio s) * C)
  have hd : 0 < d := by unfold d C; linarith
  have grow (n : ℕ) : ∃ f g, gain s 0 0 + n * d ≤ gain s f g := by
    induction n with
    | zero => exact ⟨0,0,by simp⟩
    | succ n ih =>
      obtain ⟨f,g,hg⟩ := ih
      obtain ⟨u,v,hv⟩ := lift_gain hs f g
      refine ⟨u,v,?_⟩
      push_cast
      have hstep : gain s f g + d ≤ gain s u v := by
        unfold d
        linarith only [hv, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (hu f g))]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((2 * C - gain s 0 0) / d)
  obtain ⟨f,g,hg⟩ := grow n
  linarith [(div_lt_iff₀ hd).mp hn, hu f g]

end RiemannResearch.RH.Pareto.ModuloGram
