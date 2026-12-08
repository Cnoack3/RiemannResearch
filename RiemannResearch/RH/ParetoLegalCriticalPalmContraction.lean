import RiemannResearch.RH.ParetoClassFeaturePlancherel
import RiemannResearch.RH.ParetoLegalCriticalPalmWindow

/-! Global orthonormality in the actual unfolded chart and contraction
of every measurable class window, including the legal and Palm representatives. -/
noncomputable section
open MeasureTheory
open scoped ComplexOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin
open ProbabilityTheory.ContinuousProjectionDPP

def unfoldedClassFeature (N : ℕ) (c : ℝ) (r : Fin N) (x : ℝ) : ℂ :=
  star (chartClassVector N c x r)

theorem unfoldedClassFeature_eq (N : ℕ) (c : ℝ) (r : Fin N) (x : ℝ) :
    unfoldedClassFeature N c r x =
      (Real.sqrt (Real.log ((N : ℝ)+1)) : ℂ)⁻¹ *
        classFrequencyFeature N r (c + 2*Real.pi*x / Real.log ((N : ℝ)+1)) := by
  change star ((_ : ℂ)⁻¹ * star (classFrequencyFeature N r _)) = _
  simp only [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj]

theorem unfoldedClassFeature_continuous (N : ℕ) (c : ℝ) (r : Fin N) :
    Continuous (unfoldedClassFeature N c r) := by
  rw [funext (unfoldedClassFeature_eq N c r)]
  let L := Real.log ((N : ℝ) + 1)
  have hs : Continuous (fun x : ℝ => 2 * Real.pi * x) :=
    (continuous_const (y := (2 * Real.pi : ℝ))).mul continuous_id
  have ht : Continuous (fun x : ℝ => c + 2 * Real.pi * x / L) :=
    (continuous_const (y := c)).add (hs.div_const L)
  have hf : Continuous (fun x : ℝ => classFrequencyFeature N r (c + 2 * Real.pi * x / L)) := by
    simpa only [Function.comp_def] using (continuous_classFrequencyFeature N r).comp ht
  exact (continuous_const (y := (Real.sqrt L : ℂ)⁻¹)).mul hf

theorem unfoldedClassFeature_gram (N : ℕ) (c : ℝ) (i j : Fin N) :
    (∫ x : ℝ, star (unfoldedClassFeature N c i x) * unfoldedClassFeature N c j x) =
      if i = j then (1 : ℂ) else 0 := by
  let L := Real.log ((N : ℝ)+1)
  let d := c/(2*Real.pi)
  let g (ξ : ℝ) := star (classFrequencyFeature N i (2*Real.pi*ξ)) *
    classFrequencyFeature N j (2*Real.pi*ξ)
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hL : 0 < L := Real.log_pos (by linarith)
  have hangle (x : ℝ) : 2*Real.pi*(d+L⁻¹*x) = c+2*Real.pi*x/L := by
    dsimp only [d]
    field_simp [Real.pi_ne_zero,hL.ne'] <;> ring
  have hchange : (∫ x : ℝ, g (d+L⁻¹*x)) = (L : ℂ) * ∫ ξ : ℝ, g ξ := by
    have he := Measure.integral_comp_inv_mul_left (fun y => g (d+y)) L
    simpa only [abs_of_pos hL, integral_add_left_eq_self, Complex.real_smul] using he
  have hs : (Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ = (L : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hL.le]
  have he : (fun x => star (unfoldedClassFeature N c i x) * unfoldedClassFeature N c j x) =
      fun x => (L : ℂ)⁻¹ * g (d+L⁻¹*x) := by
    funext x
    simp only [unfoldedClassFeature_eq, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
    change ((Real.sqrt L : ℂ)⁻¹ * starRingEnd ℂ (classFrequencyFeature N i (c+2*Real.pi*x/L))) *
      ((Real.sqrt L : ℂ)⁻¹ * classFrequencyFeature N j (c+2*Real.pi*x/L)) = _
    rw [← hs]
    dsimp only [g]
    rw [hangle]
    simp only [Complex.star_def]
    ring
  rw [he, integral_const_mul, hchange, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'),
    one_mul]
  exact classFrequencyFeature_fourier_gram i j

theorem unfoldedClassFeature_memLp (N : ℕ) (c : ℝ) (r : Fin N) :
    MemLp (unfoldedClassFeature N c r) 2 volume := by
  have hi : Integrable (fun x => star (unfoldedClassFeature N c r x) *
      unfoldedClassFeature N c r x) := by
    by_contra hn
    have h := unfoldedClassFeature_gram N c r r
    rw [integral_undef hn] at h
    simp at h
  apply (memLp_two_iff_integrable_sq_norm
    (unfoldedClassFeature_continuous N c r).measurable.aestronglyMeasurable).mpr
  apply hi.re.congr (Filter.Eventually.of_forall fun x => ?_)
  change (star (unfoldedClassFeature N c r x) * unfoldedClassFeature N c r x).re =
    ‖unfoldedClassFeature N c r x‖ ^ 2
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re] <;> ring

theorem actualClassWindowGram_posSemidef (N : ℕ) (c : ℝ) (I : Set ℝ) :
    (actualClassWindowGram N c I).PosSemidef :=
  windowCompression_posSemidef volume (unfoldedClassFeature N c) (unfoldedClassFeature_memLp N c) I

theorem one_sub_actualClassWindowGram_posSemidef (N : ℕ) (c : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) : (1 - actualClassWindowGram N c I).PosSemidef :=
  one_sub_windowCompression_posSemidef volume (unfoldedClassFeature N c)
    (unfoldedClassFeature_memLp N c) (unfoldedClassFeature_gram N c) hI

theorem actualClassWindowRepresentative_contraction (N : ℕ) (c : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) (S : Submodule ℂ (ClassFiber N)) :
    (1 - classWindowRepresentative N c I S).PosSemidef :=
  one_sub_classWindowRepresentative_pos N c I S (actualClassWindowGram_posSemidef N c I)
    (one_sub_actualClassWindowGram_posSemidef N c hI)

end RiemannResearch.RH.Pareto.ResidueMellin
