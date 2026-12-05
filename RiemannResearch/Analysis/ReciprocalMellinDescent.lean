import RiemannResearch.Analysis.ReciprocalMellinEnergyLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Downward comparison of the reciprocal signed Mellin residual

The integral form of each marked contribution is decreasing in the reciprocal
frequency on the positive window. The finite prime certificate supplies the
ordinate bound for every actual off-line zero. Section 2 of the supplied note
*The signed Mellin residual at reciprocal height* gives the single-zero comparison.
-/

noncomputable section
open MeasureTheory Filter Zeta23
open scoped BigOperators Topology

namespace Real

/-- Integrating the second derivative of cosh with its triangular weight. -/
theorem cosh_sub_one_eq_triangle_integral (a : ℝ) :
    cosh a - 1 = a ^ 2 * ∫ v in (0 : ℝ)..1, (1 - v) * cosh (a * v) := by
  let F (v : ℝ) := (1 - v) * a * sinh (a * v) + cosh (a * v)
  have hF (v : ℝ) : HasDerivAt F (a ^ 2 * ((1 - v) * cosh (a * v))) v := by
    have hlin : HasDerivAt (fun y : ℝ => a * y) a v := hasDerivAt_const_mul a
    have hs := (hasDerivAt_sinh (a * v)).comp v hlin
    have hc := (hasDerivAt_cosh (a * v)).comp v hlin
    have htriangle := ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v)).mul_const a
    have h := (htriangle.fun_mul hs).fun_add hc
    exact h.congr_deriv (by simp only [Function.comp_apply]; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun v _ => hF v) ((by fun_prop : Continuous (fun v : ℝ =>
      a ^ 2 * ((1 - v) * cosh (a * v)))).intervalIntegrable _ _)
  simpa [intervalIntegral.integral_const_mul, F] using h.symm

/-- On a positive unit phase window, cosine times cosh decreases from one.
Its second derivative is nonpositive and its first derivative starts at zero. -/
theorem cos_mul_cosh_antitoneOn {g k U : ℝ} (hk : 0 ≤ k) (hkg : k ≤ g)
    (hU : 0 ≤ U) (hgU : g * U ≤ 1) :
    AntitoneOn (fun x => cos (g * x) * cosh (k * x)) (Set.Icc 0 U) := by
  let slope (x : ℝ) := (-g * sin (g * x)) * cosh (k * x) + cos (g * x) * (k * sinh (k * x))
  let curvature (x : ℝ) := (k ^ 2 - g ^ 2) * cos (g * x) * cosh (k * x) -
    2 * g * k * sin (g * x) * sinh (k * x)
  have hg := hk.trans hkg
  have hcos (x : ℝ) : HasDerivAt (fun t : ℝ => cos (g * t)) (-g * sin (g * x)) x := by
    exact ((hasDerivAt_cos (g * x)).comp x (hasDerivAt_const_mul g)).congr_deriv (by ring)
  have hsin (x : ℝ) : HasDerivAt (fun t : ℝ => sin (g * t)) (g * cos (g * x)) x := by
    exact ((hasDerivAt_sin (g * x)).comp x (hasDerivAt_const_mul g)).congr_deriv (by ring)
  have hch (x : ℝ) : HasDerivAt (fun t : ℝ => cosh (k * t)) (k * sinh (k * x)) x := by
    exact ((hasDerivAt_cosh (k * x)).comp x (hasDerivAt_const_mul k)).congr_deriv (by ring)
  have hsh (x : ℝ) : HasDerivAt (fun t : ℝ => sinh (k * t)) (k * cosh (k * x)) x := by
    exact ((hasDerivAt_sinh (k * x)).comp x (hasDerivAt_const_mul k)).congr_deriv (by ring)
  have hfirst (x : ℝ) : HasDerivAt (fun t => cos (g * t) * cosh (k * t)) (slope x) x := by
    exact (hcos x).fun_mul (hch x)
  have hsecond (x : ℝ) : HasDerivAt slope (curvature x) x := by
    apply ((((hsin x).const_mul (-g)).fun_mul (hch x)).fun_add
      ((hcos x).fun_mul ((hsh x).const_mul k))).congr_deriv
    dsimp [curvature]
    ring
  have hslope : AntitoneOn slope (Set.Icc 0 U) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := curvature) (by dsimp [slope]; fun_prop)
      (fun x _ => (hsecond x).hasDerivWithinAt)
    intro x hx
    have hx' : x ∈ Set.Icc 0 U := interior_subset hx
    have hphase : g * x ≤ 1 := (mul_le_mul_of_nonneg_left hx'.2 hg).trans hgU
    have harg := mul_nonneg hg hx'.1
    have hco : 0 ≤ cos (g * x) := cos_nonneg_of_mem_Icc
      ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    have hsi : 0 ≤ sin (g * x) := sin_nonneg_of_nonneg_of_le_pi harg (by linarith [pi_gt_three])
    have hhy : 0 ≤ sinh (k * x) := sinh_nonneg_iff.mpr (mul_nonneg hk hx'.1)
    have hsquares : k ^ 2 - g ^ 2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hk hkg 2)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hsquares hco) (cosh_pos _).le).trans
      (by positivity))
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (f' := slope) (by fun_prop) (fun x _ => (hfirst x).hasDerivWithinAt)
  intro x hx
  have hx' : x ∈ Set.Icc 0 U := interior_subset hx
  simpa [slope] using hslope (show (0 : ℝ) ∈ Set.Icc 0 U from ⟨le_rfl, hU⟩) hx' hx'.1

end Real

namespace RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open ActualZeroOrdinate PrimeCountingWindow

/-- Continuously extended single-zero kernel at reciprocal frequency. -/
def reciprocalMarkKernel (g d u : ℝ) : ℝ :=
  d ^ 2 * ∫ v in (0 : ℝ)..1, (1 - v) * (Real.cos (g * u) * Real.cosh ((v * |d|) * u))

theorem reciprocalMarkKernel_eq {u : ℝ} (hu : u ≠ 0) (g d : ℝ) :
    reciprocalMarkKernel g d u = Real.cos (u * g) * (Real.cosh (u * d) - 1) / u ^ 2 := by
  have he (v : ℝ) : Real.cosh ((v * |d|) * u) = Real.cosh ((u * d) * v) := by
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd, show v * d * u = u * d * v by ring]
    · rw [abs_of_neg (lt_of_not_ge hd), show v * (-d) * u = -(u * d * v) by ring, Real.cosh_neg]
  unfold reciprocalMarkKernel
  simp_rw [he, show ∀ v : ℝ, (1 - v) * (Real.cos (g * u) * Real.cosh ((u * d) * v)) =
    Real.cos (g * u) * ((1 - v) * Real.cosh ((u * d) * v)) from fun v => by ring]
  rw [intervalIntegral.integral_const_mul, Real.cosh_sub_one_eq_triangle_integral (u * d),
    mul_comm u g]
  field_simp [hu]

@[simp] theorem reciprocalMarkKernel_zero (g d : ℝ) :
    reciprocalMarkKernel g d 0 = d ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := fun v : ℝ => v - v ^ 2 / 2) (f' := fun v : ℝ => 1 - v) (fun v _ => by
      apply ((hasDerivAt_id' v).fun_sub (((hasDerivAt_id' v).pow 2).div_const 2)).congr_deriv
      ring) ((by fun_prop : Continuous (fun v : ℝ => 1 - v)).intervalIntegrable _ _)
  simp [reciprocalMarkKernel, h]
  ring

theorem reciprocalMarkKernel_antitoneOn {g d U : ℝ} (hd : |d| ≤ g)
    (hU : 0 ≤ U) (hgU : g * U ≤ 1) :
    AntitoneOn (reciprocalMarkKernel g d) (Set.Icc 0 U) := by
  intro u hu w hw huw
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
  apply intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous (fun v : ℝ =>
      (1 - v) * (Real.cos (g * w) * Real.cosh ((v * |d|) * w)))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun v : ℝ =>
      (1 - v) * (Real.cos (g * u) * Real.cosh ((v * |d|) * u)))).intervalIntegrable _ _)
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hv.2)
  have hvd : v * |d| ≤ g :=
    (mul_le_mul_of_nonneg_right hv.2 (abs_nonneg d)).trans (by simpa using hd)
  exact Real.cos_mul_cosh_antitoneOn (mul_nonneg hv.1 (abs_nonneg d)) hvd hU hgU hu hw huw

private theorem displacement_le_ordinate {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T) :
    |ρ.re - 1 / 2| ≤ ρ.im := by
  by_cases hlow : ρ.im ≤ 451 / 25
  · obtain ⟨hz, hi, _⟩ := mem_cutoff.mp hρ
    have hfirst : 0 < Ncount 0 15 := by
      rw [XiFirstOrdinateCertificate.count_through_fifteen_eq_one]
      decide
    have hline := (SplitXiPrimeHeightBudget.simple_on_line_through_451_div_25_of_count_pos
      hfirst (mem_cutoff.mpr ⟨hz, hi, hlow⟩)).2
    simpa [hline] using hi.le
  · linarith [displacement_lt_half hρ]

private theorem scaled_eq_mark_sum {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hb : cutoff A = ∅) (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    T ^ 2 * contourResidual A T T⁻¹ =
      realSum T (fun ρ => reciprocalMarkKernel ρ.im (ρ.re - 1 / 2) T⁻¹) := by
  have hT := hA.trans_le hAT
  rw [contourResidual_eq hA hAT hb hreg, mul_comm (T ^ 2), ← realSum_mul_const]
  unfold realSum
  apply Finset.sum_congr rfl
  intro ρ _
  change (zeroMult ρ : ℝ) * (Real.cos (T⁻¹ * ρ.im) * (Real.cosh (T⁻¹ * (ρ.re - 1 / 2)) - 1) *
    T ^ 2) = (zeroMult ρ : ℝ) * reciprocalMarkKernel ρ.im (ρ.re - 1 / 2) T⁻¹
  rw [reciprocalMarkKernel_eq (inv_ne_zero hT.ne')]
  simp [div_eq_mul_inv]

private theorem mark_nonneg {T : ℝ} (hT : 0 < T) {ρ : ℂ} (hρ : ρ ∈ cutoff T) :
    0 ≤ reciprocalMarkKernel ρ.im (ρ.re - 1 / 2) T⁻¹ := by
  obtain ⟨_, hi, ht⟩ := mem_cutoff.mp hρ
  have ha : 0 ≤ T⁻¹ * ρ.im := mul_nonneg (inv_pos.mpr hT).le hi.le
  have hb : T⁻¹ * ρ.im ≤ 1 := by
    simpa [hT.ne'] using mul_le_mul_of_nonneg_left ht (inv_pos.mpr hT).le
  rw [reciprocalMarkKernel_eq (inv_ne_zero hT.ne')]
  exact div_nonneg (mul_nonneg (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩)
    (sub_nonneg.mpr (Real.one_le_cosh _))) (sq_nonneg _)

/-- Any two regular cutoffs satisfy the direct downward comparison. The
upper endpoint has the exact uniform coefficient one half. -/
theorem scaled_contourResidual_descent {A S T : ℝ} (hA : 0 < A) (hAS : A ≤ S)
    (hST : S ≤ T) (hb : cutoff A = ∅)
    (hSreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ S)
    (hTreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    0 ≤ S ^ 2 * contourResidual A S S⁻¹ ∧
    S ^ 2 * contourResidual A S S⁻¹ ≤ T ^ 2 * contourResidual A T T⁻¹ ∧
    T ^ 2 * contourResidual A T T⁻¹ ≤ horizontalEnergy T / 2 := by
  classical
  have hS := hA.trans_le hAS
  have hT := hS.trans_le hST
  have hinv : T⁻¹ ≤ S⁻¹ := (inv_le_inv₀ hT hS).mpr hST
  have hwin {H : ℝ} (hH : 0 < H) {ρ : ℂ} (hρ : ρ ∈ cutoff H) : ρ.im * H⁻¹ ≤ 1 :=
    by simpa only [div_eq_mul_inv] using (div_le_one hH).mpr (mem_cutoff.mp hρ).2.2
  rw [scaled_eq_mark_sum hA hAS hb hSreg, scaled_eq_mark_sum hA (hAS.trans hST) hb hTreg]
  refine ⟨realSum_nonneg S _ (fun _ h => mark_nonneg hS h), ?_, ?_⟩
  · calc
      _ ≤ realSum S (fun ρ => reciprocalMarkKernel ρ.im (ρ.re - 1 / 2) T⁻¹) := by
        apply realSum_mono
        intro ρ hρ
        exact reciprocalMarkKernel_antitoneOn (displacement_le_ordinate hρ)
          (inv_pos.mpr hS).le (hwin hS hρ) ⟨(inv_pos.mpr hT).le, hinv⟩
          ⟨(inv_pos.mpr hS).le, le_rfl⟩ hinv
      _ ≤ _ := by
        unfold realSum
        apply Finset.sum_le_sum_of_subset_of_nonneg (ActualZeroCoshMass.cutoff_subset_of_le hST)
        intro ρ hρ _
        exact mul_nonneg (Nat.cast_nonneg _) (mark_nonneg hT hρ)
  · rw [div_eq_mul_inv (horizontalEnergy T) 2, horizontalEnergy, ← realSum_mul_const]
    apply realSum_mono
    intro ρ hρ
    have hi := (inv_pos.mpr hT).le
    have h := reciprocalMarkKernel_antitoneOn (displacement_le_ordinate hρ) hi (hwin hT hρ)
      (show (0:ℝ) ∈ Set.Icc 0 T⁻¹ from ⟨le_rfl, hi⟩) ⟨hi, le_rfl⟩ hi
    simpa [div_eq_mul_inv] using h

/-- A vanishing cofinal upper bound forces exact equality at a prescribed
earlier regular height. -/
theorem scaled_contourResidual_zero_of_cofinal_upper {A S : ℝ} (hA : 0 < A)
    (hAS : A ≤ S) (hb : cutoff A = ∅) (hs : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ S)
    {t ε : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ᶠ j in atTop, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t j)
    (hu : ∀ᶠ j in atTop, (t j) ^ 2 * contourResidual A (t j) (t j)⁻¹ ≤ ε j) :
    S ^ 2 * contourResidual A S S⁻¹ = 0 := by
  have hn := (scaled_contourResidual_descent hA hAS le_rfl hb hs hs).1
  apply le_antisymm _ hn
  apply ge_of_tendsto he
  filter_upwards [ht.eventually_ge_atTop S, hr, hu] with j hj hreg hbound
  exact (scaled_contourResidual_descent hA hAS hj hb hs hreg).2.1.trans hbound

/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.scaled_contourResidual_descent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scaled_contourResidual_descent
/--
info: 'RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector.scaled_contourResidual_zero_of_cofinal_upper'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scaled_contourResidual_zero_of_cofinal_upper

end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
