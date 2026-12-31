import RiemannResearch.Analysis.MellinSampleEntire

/-!
# A real entire projection on the half-period grid

For each base point, subtract the carrier in the Mellin phase and retain
the carrier angle at the base point. The projected transform has type
at most the half-width of the log band. On each half-period grid the
original transform is its alternating multiple.
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open OrdinateRigidity

def bandPhase : C(unitInterval, ℝ) := ⟨fun y => logShift y - carrier,
  logShift.continuous.sub continuous_const⟩

theorem bandPhase_bound (y : unitInterval) : |bandPhase y| ≤ bandHalf := by
  have hl := Real.log_le_log (Real.exp_pos (4*Real.pi))
    (le_add_of_nonneg_right y.property.1)
  rw [Real.log_exp] at hl
  have hu := Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos (4*Real.pi))
    y.property.1) (add_le_add_right y.property.2 (Real.exp (4*Real.pi)))
  have hh : Real.log (Real.exp (4*Real.pi)+1) = 4*Real.pi + 2*bandHalf := by
    rw [show Real.exp (4*Real.pi)+1 =
      Real.exp (4*Real.pi) * (1 + Real.exp (-(4*Real.pi))) by
        rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one],
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, bandHalf]
    ring
  rw [hh] at hu
  change |Real.log (Real.exp (4*Real.pi)+(y:ℝ)) - carrier| ≤ bandHalf
  rw [carrier, abs_le]
  constructor <;> linarith

private def sidePhase (x : ℝ) (z : ℂ) : C(unitInterval, ℂ) :=
  Complex.exp (-Complex.I * (x:ℂ) * carrier) • mellinPhase bandPhase z

private theorem sidePhase_diff (x : ℝ) : Differentiable ℂ (sidePhase x) :=
  (mellinPhase_differentiable bandPhase).const_smul
    (Complex.exp (-Complex.I * (x:ℂ) * carrier))

private theorem sidePhase_bound (x : ℝ) (z : ℂ) :
    ‖sidePhase x z‖ ≤ Real.exp (bandHalf * |z.im|) := by
  rw [sidePhase, norm_smul, Complex.norm_exp, show
    (-Complex.I * (x:ℂ) * carrier).re = 0 by simp, Real.exp_zero, one_mul]
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun y => ?_
  rw [mellinPhase_apply, Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  exact le_trans (le_abs_self _) (by
    rw [abs_mul]
    first | exact mul_le_mul_of_nonneg_right (bandPhase_bound y) (abs_nonneg _)
          | rw [mul_comm]; exact mul_le_mul_of_nonneg_right (bandPhase_bound y) (abs_nonneg _))

private def bandPair (x : ℝ) (z : ℂ) : C(unitInterval, ℂ) :=
  (2:ℂ)⁻¹ • (sidePhase x z + sidePhase (-x) (-z))

private theorem bandPair_diff (x : ℝ) : Differentiable ℂ (bandPair x) :=
  ((sidePhase_diff x).add ((sidePhase_diff (-x)).comp differentiable_id.neg)).const_smul ((2:ℂ)⁻¹)

private theorem bandPair_bound (x : ℝ) (z : ℂ) :
    ‖bandPair x z‖ ≤ Real.exp (bandHalf * |z.im|) := by
  have hb := sidePhase_bound (-x) (-z)
  rw [Complex.neg_im, abs_neg] at hb
  rw [bandPair, norm_smul, norm_inv, Complex.norm_ofNat]
  have h := (norm_add_le _ _).trans (add_le_add (sidePhase_bound x z) hb)
  linarith

private def bandCos (x t : ℝ) (y : unitInterval) := Real.cos (x*carrier + t*bandPhase y)

private theorem bandPair_real (x t : ℝ) (y : unitInterval) :
    bandPair x t y = (bandCos x t y : ℂ) := by
  simp only [bandPair, sidePhase, ContinuousMap.smul_apply, ContinuousMap.add_apply,
    smul_eq_mul, mellinPhase_apply, bandCos, Complex.ofReal_neg, Complex.ofReal_cos,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.cos, ← Complex.exp_add]
  rw [show -Complex.I * (x:ℂ) * carrier + -Complex.I * t * bandPhase y =
    -((x:ℂ)*carrier + t * bandPhase y) * Complex.I by ring,
    show -Complex.I * -(x:ℂ) * carrier + -Complex.I * -(t:ℂ) * bandPhase y =
    ((x:ℂ)*carrier + t * bandPhase y) * Complex.I by ring]
  ring

private def bandGap (P Q : Law) (x t : ℝ) :=
  (∫ y, bandCos x t y ∂(P : Measure unitInterval)) -
  (∫ y, bandCos x t y ∂(Q : Measure unitInterval))

private theorem bandGap_eq (P Q : Law) (x t : ℝ) :
    (liftMean P - liftMean Q) (bandPair x t) = (bandGap P Q x t : ℂ) := by
  change (∫ y, bandPair x t y ∂(P : Measure unitInterval)) -
    (∫ y, bandPair x t y ∂(Q : Measure unitInterval)) = _
  simp only [bandPair_real, integral_complex_ofReal, bandGap, Complex.ofReal_sub]

private theorem grid_probe (x : ℝ) (k : ℤ) (y : unitInterval) :
    probe (x + k*(Real.pi/carrier)) y =
      (-1:ℝ)^k * bandCos x (x + k*(Real.pi/carrier)) y := by
  have hB : 0 < bandHalf := half_pos (Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _)))
  have hc : 0 < carrier := add_pos (by positivity) hB
  change Real.cos ((x + (k:ℝ)*(Real.pi/carrier)) * logShift y) =
    (-1:ℝ)^k * Real.cos (x*carrier + (x + (k:ℝ)*(Real.pi/carrier)) * (logShift y - carrier))
  rw [← Real.cos_add_int_mul_pi]
  congr 1
  field_simp
  ring

theorem projection (P Q : Law) (x : ℝ) :
    ∃ (f : ℂ → ℂ) (C : ℝ), Differentiable ℂ f ∧ 1 ≤ C ∧
      (∀ z, ‖f z‖ ≤ C * Real.exp (bandHalf * |z.im|)) ∧
      (∀ t : ℝ, (f t).im = 0) ∧
      ∀ k : ℤ, gap P Q (x + k*(Real.pi/carrier)) =
        (-1:ℝ)^k * (f ((x + k*(Real.pi/carrier)):ℝ)).re := by
  refine ⟨fun z => (liftMean P - liftMean Q) (bandPair x z),
    max 1 ‖liftMean P - liftMean Q‖,
    (liftMean P - liftMean Q).differentiable.comp (bandPair_diff x), le_max_left _ _,
    ?_, ?_, ?_⟩
  · intro z
    exact ((liftMean P - liftMean Q).le_opNorm _).trans
      (mul_le_mul (le_max_right _ _) (bandPair_bound x z) (norm_nonneg _) (by positivity))
  · intro t
    simp only [bandGap_eq, Complex.ofReal_im]
  · intro k
    simp only [bandGap_eq, Complex.ofReal_re]
    simp only [gap, sample, grid_probe, integral_const_mul, bandGap, mul_sub]

end RiemannResearch.Analysis.UnitProbe.MellinSampling
