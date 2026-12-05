import RiemannResearch.Analysis.ReciprocalMellinEulerEndpoint
import RiemannResearch.Analysis.ReciprocalMellinDescent
import RiemannResearch.Analysis.ReciprocalMellinBottomEdge
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.CoshTaylorRemainder
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Reciprocal Euler cancellation and the surviving horizontal energy

The signed rectangle identity and the unconditional horizontal energy rate
determine the first-order boundary correction. At quadratic scale the signed
sum equals half the cosine-weighted horizontal energy divided by height
squared, up to an explicit fourth-order error. Every fixed prefix persists.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ReciprocalMellinSides
open ActualZeroOrdinate LowFrequencyMellinPrimeDetector

/-- At a regular upper height the boundary cancels the explicit leading Euler
endpoint to within the unnormalized horizontal energy and the Euler remainder. -/
theorem boundaryDefect_scaled_endpoint_bound {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hAT : A ≤ T) (hT : 4 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    |T * boundaryDefect A T T⁻¹ + eulerEndpointCoefficient T| ≤
      (horizontalEnergy T / T) / 2 + eulerEndpointErrorConstant A * T⁻¹ := by
  have ht : 0 < T := by linarith
  have hs := contourResidual_eq_right_add_boundary hA hAT hb hr T⁻¹
  have hd := scaled_contourResidual_descent hA hAT (le_refl T) hb hr hr
  have hn : 0 ≤ contourResidual A T T⁻¹ :=
    (mul_nonneg_iff_of_pos_left (sq_pos_of_pos ht)).mp hd.1
  have hu : T * contourResidual A T T⁻¹ ≤ (horizontalEnergy T / T) / 2 := by
    apply (mul_le_mul_iff_of_pos_left ht).mp
    calc
      T * (T * contourResidual A T T⁻¹) = T ^ 2 * contourResidual A T T⁻¹ := by ring
      _ ≤ horizontalEnergy T / 2 := hd.2.2
      _ = T * ((horizontalEnergy T / T) / 2) := by field_simp [ht.ne']
  have he : T * boundaryDefect A T T⁻¹ + eulerEndpointCoefficient T =
      T * contourResidual A T T⁻¹ -
        T * (rightDefect A T T⁻¹ - T⁻¹ * eulerEndpointCoefficient T) := by
    rw [hs]
    field_simp [ht.ne'] <;> ring
  rw [he]
  calc
    _ ≤ |T * contourResidual A T T⁻¹| +
        |T * (rightDefect A T T⁻¹ - T⁻¹ * eulerEndpointCoefficient T)| :=
      abs_sub _ _
    _ ≤ (horizontalEnergy T / T) / 2 + T * (eulerEndpointErrorConstant A * (T⁻¹) ^ 2) := by
      rw [abs_of_nonneg (mul_nonneg ht.le hn), abs_mul, abs_of_pos ht]
      exact add_le_add hu (mul_le_mul_of_nonneg_left (rightDefect_reciprocal_bound A hT) ht.le)
    _ = _ := by field_simp [ht.ne'] <;> ring

/-- Unconditional first-order cancellation, along every family of eventually
regular heights tending to infinity. -/
theorem tendsto_boundaryDefect_scaled_endpoint {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (hr : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => t i * boundaryDefect A (t i) (t i)⁻¹ + eulerEndpointCoefficient (t i))
      l (𝓝 0) := by
  have hE := (horizontalEnergy_div_height_isBigO_loglog_sq_div_log.trans_tendsto
    horizontalLogRate_tendsto_zero).comp ht
  have hi := (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).comp ht
  apply squeeze_zero_norm' (a := fun i => (horizontalEnergy (t i) / t i) / 2 +
    eulerEndpointErrorConstant A * (t i)⁻¹)
  · filter_upwards [ht.eventually_ge_atTop A, ht.eventually_ge_atTop 4, hr] with i hAT hT hreg
    simpa only [Real.norm_eq_abs] using boundaryDefect_scaled_endpoint_bound hA hb hAT hT hreg
  · simpa [Function.comp_def] using
      (hE.div_const 2).add (hi.const_mul (eulerEndpointErrorConstant A))

/-- The actual signed sum along regular heights has the unconditional
error bound `O((log log T)^2 / (T log T))`. -/
theorem signed_reciprocal_cancellation_rate {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (hr : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Asymptotics.IsBigO l
      (fun i => rightDefect A (t i) (t i)⁻¹ + boundaryDefect A (t i) (t i)⁻¹)
      (fun i => horizontalLogRate (t i) / t i) := by
  obtain ⟨c, _, hc⟩ := horizontalEnergy_div_height_isBigO_loglog_sq_div_log.exists_pos
  refine Asymptotics.IsBigO.of_bound (c / 2) ?_
  filter_upwards [ht.eventually_ge_atTop A, hr, ht.eventually hc.bound] with i hAT hreg hE
  have hp := hA.trans_le hAT
  have hd := scaled_contourResidual_descent hA hAT (le_refl (t i)) hb hreg hreg
  have hn := (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hp)).mp hd.1
  change ‖horizontalEnergy (t i) / t i‖ ≤ c * ‖horizontalLogRate (t i)‖ at hE
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (horizontalEnergy_nonneg _) hp.le),
    Real.norm_eq_abs] at hE
  rw [← contourResidual_eq_right_add_boundary hA hAT hb hreg (t i)⁻¹,
    Real.norm_eq_abs, abs_of_nonneg hn, Real.norm_eq_abs, abs_div, abs_of_pos hp]
  calc
    _ ≤ horizontalEnergy (t i) / (2 * (t i) ^ 2) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hp))).mpr
      linarith only [hd.2.2]
    _ = (horizontalEnergy (t i) / t i) / (2 * t i) := by field_simp [hp.ne']
    _ ≤ (c * |horizontalLogRate (t i)|) / (2 * t i) :=
      div_le_div_of_nonneg_right hE (mul_nonneg (by norm_num) hp.le)
    _ = _ := by ring

/-- The signed remaining three sides with the explicit quadratic Euler
reading, in the absolute units of horizontal energy. -/
def quadraticBoundaryScore (A T : ℝ) : ℝ :=
  T ^ 2 * (boundaryDefect A T T⁻¹ + quadraticEulerReading A T T⁻¹)

/-- Replacing the Euler edge by its explicit quadratic reading changes the
scaled full rectangle by at most a universal constant divided by height. -/
theorem quadraticBoundaryScore_error {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hT : 4 ≤ T) (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    |quadraticBoundaryScore A T - T ^ 2 * contourResidual A T T⁻¹| ≤
      ((144 / (4 * Real.pi)) * (∑' n, ZeroOrdinate.mangoldtSquareCoeff n)) * T⁻¹ := by
  have ht : 0 < T := by linarith
  have hi := inv_pos.mpr ht
  have hv : |T⁻¹| ≤ 1 / 4 := by
    rw [abs_of_pos hi, ← one_div, div_le_div_iff₀ ht (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h := rightDefect_quadraticEulerReading_bound A T hv
  rw [abs_of_pos hi] at h
  rw [quadraticBoundaryScore, contourResidual_eq_right_add_boundary hA hAT hb hr T⁻¹]
  rw [show T ^ 2 * (boundaryDefect A T T⁻¹ + quadraticEulerReading A T T⁻¹) -
      T ^ 2 * (rightDefect A T T⁻¹ + boundaryDefect A T T⁻¹) =
      -(T ^ 2 * (rightDefect A T T⁻¹ - quadraticEulerReading A T T⁻¹)) by ring,
    abs_neg, abs_mul, abs_of_nonneg (sq_nonneg T)]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg T)).trans_eq
  field_simp [ht.ne'] <;> ring

/-- In absolute count units the corrected signed boundary detects a fixed
positive fraction of the energy of the entire prefix. -/
theorem quadraticBoundaryScore_energy_bounds {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hT : 4 ≤ T) (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    let e := (144 / (4 * Real.pi)) * (∑' n, ZeroOrdinate.mangoldtSquareCoeff n) * T⁻¹
    Real.cos 1 * horizontalEnergy T / 2 - e ≤ quadraticBoundaryScore A T ∧
      quadraticBoundaryScore A T ≤ horizontalEnergy T / 2 + e := by
  have hp := hA.trans_le hAT
  have hlo := fixedPrefix_le_scaled_contourResidual hA hAT hb hr (le_refl T)
  rw [inv_mul_cancel₀ hp.ne'] at hlo
  have hhi := (scaled_contourResidual_descent hA hAT (le_refl T) hb hr hr).2.2
  have herr := abs_le.mp (quadraticBoundaryScore_error hA hb hAT hT hr)
  dsimp only
  constructor <;> linarith only [hlo, hhi, herr.1, herr.2]

/-- Every positive horizontal prefix gives a strict lower witness for the
corrected boundary along all sufficiently large regular heights. -/
theorem eventually_quadraticBoundaryScore_gt_prefix {A H b : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hw : b < horizontalEnergy H / 2) :
    ∀ᶠ T : ℝ in atTop, (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) → b < quadraticBoundaryScore A T := by
  let c := (144 / (4 * Real.pi)) * (∑' n, ZeroOrdinate.mangoldtSquareCoeff n)
  have he : Tendsto (fun T : ℝ => c * T⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).const_mul c
  let b' := (b + horizontalEnergy H / 2) / 2
  have hb' : b' < horizontalEnergy H / 2 := by dsimp [b']; linarith
  have hd : 0 < b' - b := by dsimp [b']; linarith
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (4 : ℝ),
    eventually_prefixWitness_lt_scaled_contourResidual hA hb hb', he.eventually_lt_const hd]
    with T hAT hT hbound hsmall hr
  have h := (abs_le.mp (quadraticBoundaryScore_error hA hb hAT hT hr)).1
  change c * T⁻¹ < b' - b at hsmall
  change -(c * T⁻¹) ≤ quadraticBoundaryScore A T - T ^ 2 * contourResidual A T T⁻¹ at h
  linarith only [h, hbound hr, hsmall]

/-- The outstanding one-sided estimate can now be stated solely for the
remaining signed boundary and explicitly known Euler coefficients. -/
theorem cofinal_quadraticBoundaryScore_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ A ≤ T ∧ 4 ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧ quadraticBoundaryScore A T < ε) ↔
      RiemannHypothesis := by
  rw [← cofinal_reciprocal_residual_iff_RH hA hb]
  let c := (144 / (4 * Real.pi)) * (∑' n, ZeroOrdinate.mangoldtSquareCoeff n)
  have he : Tendsto (fun T : ℝ => c * T⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).const_mul c
  constructor
  · intro h ε hε H
    have hpos : 0 < ε / 2 := by linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp (he.eventually_lt_const hpos)
    obtain ⟨T, hHT, hAT, hT, hr, hs⟩ := h (ε / 2) hpos (max H M)
    refine ⟨T, (le_max_left H M).trans hHT, hAT, hr, ?_⟩
    have hd := (abs_le.mp (quadraticBoundaryScore_error hA hb hAT hT hr)).1
    change -(c * T⁻¹) ≤ quadraticBoundaryScore A T - T ^ 2 * contourResidual A T T⁻¹ at hd
    linarith only [hs, hd, hM T ((le_max_right H M).trans hHT)]
  · intro h ε hε H
    have hpos : 0 < ε / 2 := by linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp (he.eventually_lt_const hpos)
    obtain ⟨T, hHT, hAT, hr, hs⟩ := h (ε / 2) hpos (max H (max 4 M))
    have hM4 := (le_max_right H (max 4 M)).trans hHT
    have h4 := (le_max_left 4 M).trans hM4
    refine ⟨T, (le_max_left H _).trans hHT, hAT, h4, hr, ?_⟩
    have hd := (abs_le.mp (quadraticBoundaryScore_error hA hb hAT h4 hr)).2
    change quadraticBoundaryScore A T - T ^ 2 * contourResidual A T T⁻¹ ≤ c * T⁻¹ at hd
    linarith only [hs, hd, hM T ((le_max_right 4 M).trans hM4)]

/-- The actual quadratic horizontal energy at reciprocal frequency, with
the upper-endpoint cosine and the analytic multiplicities retained. -/
def cosineHorizontalEnergy (T : ℝ) : ℝ :=
  realSum T (fun ρ => Real.cos (T⁻¹ * ρ.im) * (ρ.re - 1 / 2) ^ 2)

/-- At a regular height the exact signed sum exceeds its cosine-weighted
quadratic energy by at most a constant times the ordinary energy over T⁴. -/
theorem signed_reciprocal_curvature_error {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) (hT : 4 ≤ T) (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    let e := rightDefect A T T⁻¹ + boundaryDefect A T T⁻¹ -
      cosineHorizontalEnergy T * ((T⁻¹) ^ 2 / 2)
    0 ≤ e ∧ e ≤ horizontalEnergy T * (4 * (Real.cosh (1 / 2) - 1) * (T⁻¹) ^ 4) := by
  classical
  dsimp only
  have ht := hA.trans_le hAT
  have hi := (inv_pos.mpr ht).le
  have hu : T⁻¹ ≤ 1 := by rw [← one_div]; exact (div_le_one ht).mpr (by linarith)
  let k := 4 * (Real.cosh (1 / 2) - 1)
  let rem := fun ρ : ℂ => Real.coshTaylorRemainder 1 (T⁻¹ * (ρ.re - 1 / 2))
  have hd : rightDefect A T T⁻¹ + boundaryDefect A T T⁻¹ -
      cosineHorizontalEnergy T * ((T⁻¹) ^ 2 / 2) =
      realSum T (fun ρ => Real.cos (T⁻¹ * ρ.im) * rem ρ) := by
    rw [← contourResidual_eq_right_add_boundary hA hAT hb hr, contourResidual_eq hA hAT hb hr,
      cosineHorizontalEnergy, ← realSum_mul_const]
    unfold realSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    dsimp [rem]
    rw [Real.coshTaylorRemainder_one]
    ring
  rw [hd]
  constructor
  · apply realSum_nonneg
    intro ρ hρ
    obtain ⟨_, hpos, hle⟩ := mem_cutoff.mp hρ
    have hw : T⁻¹ * ρ.im ≤ 1 := by
      simpa [ht.ne'] using mul_le_mul_of_nonneg_left hle hi
    apply mul_nonneg _ (Real.coshTaylorRemainder_nonneg _ _)
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [mul_nonneg hi hpos.le, Real.pi_gt_three]
  · calc
      _ ≤ realSum T (fun ρ => (ρ.re - 1 / 2) ^ 2 * (k * (T⁻¹) ^ 4)) := by
        apply realSum_mono
        intro ρ hρ
        let d := ρ.re - 1 / 2
        have hs : d ^ 2 ≤ 1 / 4 := by
          have h := displacement_lt_half hρ
          dsimp [d]
          nlinarith [sq_abs (ρ.re - 1 / 2), abs_nonneg (ρ.re - 1 / 2)]
        have hk : Real.cosh d - 1 ≤ k * d ^ 2 := by
          simpa only [one_mul, abs_one, k] using Real.cosh_mul_sub_one_le_sharp 1 d hs
        have hrem : rem ρ ≤ (T⁻¹) ^ 4 * Real.coshTaylorRemainder 1 d :=
          Real.coshTaylorRemainder_mul_le 1 T⁻¹ d hi hu
        calc
          _ ≤ rem ρ := mul_le_of_le_one_left (Real.coshTaylorRemainder_nonneg _ _) (Real.cos_le_one _)
          _ ≤ (T⁻¹) ^ 4 * (k * d ^ 2) := hrem.trans (mul_le_mul_of_nonneg_left
            ((Real.coshTaylorRemainder_le_cosh_sub_one 1 d).trans hk) (pow_nonneg hi _))
          _ = _ := by dsimp [d]; ring
      _ = _ := by rw [realSum_mul_const, horizontalEnergy]

/-- Subtracting the cosine-weighted energy leaves an unconditional little-o
error at the quadratic scale along regular heights. -/
theorem signed_reciprocal_minus_curvature_isLittleO {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (hr : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Asymptotics.IsLittleO l
      (fun i => rightDefect A (t i) (t i)⁻¹ + boundaryDefect A (t i) (t i)⁻¹ -
        cosineHorizontalEnergy (t i) * (((t i)⁻¹) ^ 2 / 2))
      (fun i => ((t i)⁻¹) ^ 2) := by
  let k := 4 * (Real.cosh (1 / 2) - 1)
  have hE := (horizontalEnergy_div_height_isBigO_loglog_sq_div_log.trans_tendsto
    horizontalLogRate_tendsto_zero).comp ht
  have hi := (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).comp ht
  have hs : Tendsto (fun i => (horizontalEnergy (t i) / t i) * (t i)⁻¹ * k) l (𝓝 0) := by
    simpa [Function.comp_def] using (hE.mul hi).mul_const k
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually_ge_atTop A, ht.eventually_ge_atTop 4, hr, hs.eventually_lt_const hε]
    with i hAT hT hreg hsmall
  have he := signed_reciprocal_curvature_error hA hb hAT hT hreg
  rw [Real.norm_eq_abs, abs_of_nonneg he.1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ horizontalEnergy (t i) * (k * ((t i)⁻¹) ^ 4) := he.2
    _ = ((horizontalEnergy (t i) / t i) * (t i)⁻¹ * k) * ((t i)⁻¹) ^ 2 := by
      rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)

/-- Combining the Euler expansion with the residue identity gives the signed
three-side approximation at the absolute quadratic scale. -/
theorem boundary_plus_quadraticEuler_minus_curvature_isLittleO {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (hr : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Asymptotics.IsLittleO l
      (fun i => boundaryDefect A (t i) (t i)⁻¹ + quadraticEulerReading A (t i) (t i)⁻¹ -
        cosineHorizontalEnergy (t i) * (((t i)⁻¹) ^ 2 / 2))
      (fun i => ((t i)⁻¹) ^ 2) := by
  have he := (rightDefect_quadratic_reciprocal_isLittleO A).comp_tendsto ht
  apply ((signed_reciprocal_minus_curvature_isLittleO hA hb ht hr).sub he).congr_left
  intro i
  dsimp only [Function.comp_apply]
  ring

open DyadicReciprocalMellin in
/-- At lower height one, removing the evaluated bottom leaves a pointwise
formula for the downward left side and the moving top together. -/
theorem tendsto_leftTop_quadraticEuler_minus_curvature {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (hr : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    Tendsto (fun i => leftTopScore (t i) + (t i) ^ 2 * quadraticEulerReading 1 (t i) (t i)⁻¹ +
      bottomConstant - cosineHorizontalEnergy (t i) / 2) l (𝓝 0) := by
  have he := (boundary_plus_quadraticEuler_minus_curvature_isLittleO (by norm_num : (0 : ℝ) < 1)
    ActualZeroReciprocalConstant.cutoff_one_empty ht hr).tendsto_div_nhds_zero
  have hb : Tendsto (fun i => bottomConstant - bottomScore (t i)) l (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      (tendsto_const_nhds (x := bottomConstant) (f := l)).sub (bottomScore_tendsto.comp ht)
  have h := he.add hb
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [ht.eventually_ge_atTop 1] with i hi
  have hx : t i ≠ 0 := by linarith
  dsimp only [leftTopScore, boundaryScore, Function.comp_apply]
  field_simp [hx] <;> ring

/-- Along any cofinal family of regular heights, the one-sided little-o
bound on the signed sides is equivalent to pointwise RH. -/
theorem oneSided_signed_reciprocal_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} (ht : Tendsto t l atTop)
    (hr : ∀ᶠ i in l, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t i) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      rightDefect A (t i) (t i)⁻¹ + boundaryDefect A (t i) (t i)⁻¹ <
        ε * ((t i)⁻¹) ^ 2) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_reciprocal_residual_iff_RH hA hb).mp
    intro ε hε H
    obtain ⟨i, hH, hAT, hreg, hbound⟩ := ((ht.eventually_ge_atTop H).and
      ((ht.eventually_ge_atTop A).and (hr.and (h ε hε)))).exists
    have hp := hA.trans_le hAT
    refine ⟨t i, hH, hAT, hreg, ?_⟩
    rw [contourResidual_eq_right_add_boundary hA hAT hb hreg]
    apply (mul_lt_mul_of_pos_left hbound (sq_pos_of_pos hp)).trans_le
    apply le_of_eq
    field_simp [hp.ne']
  · intro h ε hε
    have hall : ∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 :=
      (MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
        MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mpr h
    filter_upwards [ht.eventually_ge_atTop A, hr] with i hAT hreg
    have hz : contourResidual A (t i) (t i)⁻¹ = 0 := by
      rw [contourResidual_eq hA hAT hb hreg, realSum]
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [hall (t i) ρ hρ]
    rw [← contourResidual_eq_right_add_boundary hA hAT hb hreg, hz]
    exact mul_pos hε (sq_pos_of_pos (inv_pos.mpr (hA.trans_le hAT)))

/--
info: 'RiemannResearch.Analysis.ReciprocalMellinSides.rightDefect_quadratic_reciprocal_isLittleO'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rightDefect_quadratic_reciprocal_isLittleO

/--
info: 'RiemannResearch.Analysis.ReciprocalMellinSides.oneSided_signed_reciprocal_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oneSided_signed_reciprocal_iff_RH

/--
info: 'RiemannResearch.Analysis.ReciprocalMellinSides.signed_reciprocal_minus_curvature_isLittleO'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_reciprocal_minus_curvature_isLittleO
#print axioms quadraticBoundaryScore_error
#print axioms eventually_quadraticBoundaryScore_gt_prefix
#print axioms cofinal_quadraticBoundaryScore_iff_RH

#print axioms signed_reciprocal_cancellation_rate
#print axioms boundaryDefect_scaled_endpoint_bound
#print axioms tendsto_boundaryDefect_scaled_endpoint

end RiemannResearch.Analysis.ReciprocalMellinSides
