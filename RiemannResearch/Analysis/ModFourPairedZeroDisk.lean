import RiemannResearch.Analysis.ModFourHeightFour
import RiemannResearch.Analysis.ModFourZeroFreeDisk
import RiemannResearch.RH.BurnolNymanHardyRange

/-!
# Two conjugate zero evaluations for the Dirichlet beta function

A finite family of distinct Mellin zeros puts a trial in a Volterra product
range. The exact projection formula bounds its squared distance from one.
For the primitive real character modulo four, a nonreal zero supplies two
distinct evaluations. Applying both to the seventeen-dilation rational
certificate enlarges its disk, without any zero-location hypothesis.
-/

noncomputable section
open scoped Topology ComplexConjugate
open RiemannResearch.RH.Burnol
open RiemannResearch.RH.Burnol.ContinuousNyman
open RiemannResearch.RH.Burnol.Volterra
open RiemannResearch.RH.Burnol.Volterra.NymanRange
namespace RiemannResearch.ImprimitiveEuler.ModFourDilation
open ModFourTrial (chiFour)

/-- Each distinct simultaneous evaluation contributes its factor to the projection energy. -/
theorem finite_mellin_zero_error_lower (l : List RightParameter) (hl : l.Nodup) (g : Hilbert)
    (hg : ∀ a ∈ l, intervalMellin g (a.val + 1 / 2) = 0) :
    1 - ‖productValue l‖ ^ 2 ≤ ‖unitVector - g‖ ^ 2 := by
  let S := productRange l
  have hmem : logImage g ∈ S := (mem_productRange_iff_distinct l hl _).mpr (by
    intro a ha
    rw [← laplaceTransform_eq_eval, logImage_laplace]
    exact hg a ha)
  have hmin : ‖kernel - S.starProjection kernel‖ ≤ ‖kernel - logImage g‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨logImage g, hmem⟩ : S)
  have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection kernel S
  rw [Submodule.starProjection_orthogonal_val, kernel_norm] at hp
  have he : ‖S.starProjection kernel‖ ^ 2 = ‖productValue l‖ ^ 2 := productRange_projection_energy l
  have hn : ‖kernel - logImage g‖ = ‖unitVector - g‖ := by
    simpa only [map_sub, logIsometry_apply, logImage_unitVector] using
      logIsometry.norm_map (unitVector - g)
  rw [hn] at hmin
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmin 2
  linarith only [hp, he, hsq]

/-- One trial bounds the product for every finite list of distinct
right-half-strip zeros of the beta function, with no ordinate cutoff. -/
theorem finite_beta_zero_product_budget (l : List RightParameter) (hl : l.Nodup)
    (hz : ∀ a ∈ l, (a.val + 1 / 2).re < 1 ∧ chiFour.LFunction (a.val + 1 / 2) = 0) :
    1 - (593457 / 16777216 + (94 / 32) ^ 2 / 2049) ≤ ‖productValue l‖ ^ 2 := by
  have hw : ∀ p ∈ diskCoefficients, 0 < p.1 := by decide
  have h := finite_mellin_zero_error_lower l hl (trial diskCoefficients 32) (by
    intro a ha
    apply trial_mellin_zero _ _ hw _ (hz a ha).1 (hz a ha).2
    have hp := a.property
    simp [Complex.add_re] <;> linarith)
  linarith only [h, disk_error_upper]

#print axioms finite_beta_zero_product_budget

private theorem evalFactor_norm_sq_at_shift (s : ℂ) :
    ‖evalFactor (s - 1 / 2)‖ ^ 2 = factorSq s := by
  rw [← factor_sq]
  congr 1
  unfold evalFactor RiemannResearch.RH.Burnol.factor
  simp only [map_sub, map_div₀, map_one, map_ofNat]
  rw [show (1 / 2 : ℂ) - (s - 1 / 2) = 1 - s by ring,
      show (1 / 2 : ℂ) + (conj s - 1 / 2) = conj s by ring]
  simp

theorem conjugate_mellin_zero_error_lower (g : Hilbert) (s : ℂ) (hs : 1 / 2 < s.re)
    (hnr : s.im ≠ 0) (hA : intervalMellin g s = 0) (hB : intervalMellin g (conj s) = 0) :
    1 - (factorSq s) ^ 2 ≤ ‖unitVector - g‖ ^ 2 := by
  let a : RightParameter := ⟨s - 1 / 2, by simp [Complex.sub_re]; linarith⟩
  let b : RightParameter := ⟨conj s - 1 / 2, by simp [Complex.sub_re]; linarith⟩
  have hn : a ≠ b := by
    intro hab
    have hi := congrArg (fun w : RightParameter => w.val.im) hab
    apply hnr
    simp [a, b, Complex.sub_im] at hi
    linarith
  have h := finite_mellin_zero_error_lower [a, b] (by simp [hn]) g (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simpa [a] using hA
    · simpa [b] using hB)
  have hprod : ‖productValue [a, b]‖ ^ 2 = (factorSq s) ^ 2 := by
    simp only [productValue, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, norm_mul, mul_pow]
    change ‖evalFactor (s - 1 / 2)‖ ^ 2 * ‖evalFactor (conj s - 1 / 2)‖ ^ 2 = _
    rw [evalFactor_norm_sq_at_shift, evalFactor_norm_sq_at_shift,
      show factorSq (conj s) = factorSq s from factorSq_conj s]
    ring
  rwa [hprod] at h

private theorem chiFour_inv_eq_self : chiFour⁻¹ = chiFour := by
  ext x
  rw [← MulChar.star_apply']
  change star ((ZMod.χ₄ x : ℤ) : ℂ) = ((ZMod.χ₄ x : ℤ) : ℂ)
  simp

/-- The existing rational trial excludes this closed disk in the open right half-strip. -/
theorem nonzero_on_paired_disk {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1)
    (hd : ‖s‖ ^ 2 ≤ 50 * (2 * s.re - 1)) : chiFour.LFunction s ≠ 0 := by
  intro hz
  have hn : s.im ≠ 0 := fun him => ModFourTrial.nonzero_strip_height_four
    (by linarith) hs' (by rw [him]; norm_num) hz
  have hz' : chiFour.LFunction (conj s) = 0 := by
    rw [Zeta23.ThmE.LFunction_conj
      (Zeta23.ThmE.ne_one_of_primitive (by decide) ModFourTrial.chiFour_isPrimitive) s,
      chiFour_inv_eq_self, hz, map_zero]
  have hw : ∀ p ∈ diskCoefficients, 0 < p.1 := by decide
  have h := conjugate_mellin_zero_error_lower (trial diskCoefficients 32) s hs hn
    (trial_mellin_zero _ _ hw hs hs' hz)
    (trial_mellin_zero _ _ hw (by simpa using hs) (by simpa using hs') hz')
  have he : ‖unitVector - trial diskCoefficients 32‖ ^ 2 < 99 / 2500 :=
    disk_error_upper.trans_lt (by norm_num)
  have hp : 0 < ‖s‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by linarith))) 2
  have hD : (1 : ℝ) / 50 ≤ (2 * s.re - 1) / ‖s‖ ^ 2 := (le_div_iff₀ hp).mpr (by linarith)
  have hf := one_sub_factorSq (Complex.ne_zero_of_re_pos (by linarith : 0 < s.re))
  rw [Complex.normSq_eq_norm_sq] at hf
  have h49 : factorSq s ≤ (49 : ℝ) / 50 := by linarith only [hD, hf]
  have hsq := pow_le_pow_left₀ (factorSq_nonneg s) h49 2
  linarith only [h, he, hsq]

theorem nonzero_on_paired_rectangle {s : ℂ} (hs : 3 / 4 ≤ s.re) (hs' : s.re < 1)
    (ht : s.im ^ 2 ≤ 391 / 16) : chiFour.LFunction s ≠ 0 := by
  apply nonzero_on_paired_disk (by linarith) hs'
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith only [ht, hs, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs'.le)]

/-- The two rectangles are both excluded by the same certificate and reflection. -/
theorem paired_rectangle_central_half {s : ℂ} (hz : chiFour.LFunction s = 0) (hs : 0 < s.re)
    (hs' : s.re < 1) (ht : s.im ^ 2 ≤ 391 / 16) : 1 / 4 < s.re ∧ s.re < 3 / 4 := by
  have hr := Zeta23.ThmE.L_reflect_zero (by decide : 1 < 4) ModFourTrial.chiFour_isPrimitive
    s ⟨hz, hs, hs'⟩
  constructor
  · by_contra! hbad
    apply nonzero_on_paired_rectangle (s := 1 - star s) _ _ _ hr.1
    · simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
      linarith
    · simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
      linarith
    · simpa [Complex.star_def] using ht
  · exact lt_of_not_ge fun hbad => nonzero_on_paired_rectangle hbad hs' ht hz

#print axioms finite_mellin_zero_error_lower
#print axioms nonzero_on_paired_disk
#print axioms paired_rectangle_central_half
end RiemannResearch.ImprimitiveEuler.ModFourDilation
