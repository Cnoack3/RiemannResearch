import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.FMZMovingRightLine
import RiemannResearch.Analysis.SmoothEulerTransfer
import RiemannResearch.Analysis.ActualLandauOperatorResidual
import RiemannResearch.Analysis.ActualZetaGoodLandauHorizontals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging actual moving Landau rectangles
Source: user-provided argument, RH/SignedHorizontalTransferSlopeTwo.md, (3)–(5).
The real density g is the negative derivative of the rescaled height test.
Keep the signed left and top terms together. No selection of good top heights.
-/
noncomputable section
open MeasureTheory Set Filter Zeta23 Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

def heightAverage (T : ℝ) (g : ℝ → ℝ) (F : ℝ → ℂ) : ℂ :=
  ∫ t in T..2 * T, (g t : ℂ) * F t

def averagedKernel (T A : ℝ) (g : ℝ → ℝ) (v : ℝ) : ℂ :=
  heightAverage T g (fun t => finitePhaseKernel A t v)

def centeredTop (u t : ℝ) : ℂ :=
  (1 / (2 * Real.pi * I) : ℂ) *
    ∫ σ in (-1:ℝ)..(1+1/u), Complex.exp ((u:ℂ)*((σ:ℂ)+t*I-1/2)) *
      logDeriv riemannZeta ((σ:ℂ)+t*I)

theorem ae_good_top (T : ℝ) :
    ∀ᵐ t : ℝ, t ∈ Ioc T (2*T) → 0 < t → ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ t := by
  have hs := (positive_zeros_countable.image Complex.im).measure_zero (μ := volume)
  have hn : ∀ᵐ t : ℝ, t ∉ Complex.im '' {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im} := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hs
  filter_upwards [hn] with t ht
  intro _ hp ρ hz he
  exact ht ⟨ρ, ⟨hz.1, he.symm ▸ hp⟩, he⟩

private theorem kernel_cont (A v : ℝ) :
    Continuous (fun t => finitePhaseKernel A t v) := by
  by_cases hv : v = 0
  · simp only [finitePhaseKernel, if_pos hv]; fun_prop
  · simp only [finitePhaseKernel, if_neg hv]; fun_prop

theorem kernel_length {A t : ℝ} (ht : A ≤ t) (v : ℝ) :
    ‖finitePhaseKernel A t v‖ ≤ t-A := by
  rw [← integral_phase_eq_finitePhaseKernel]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := t) (C := 1)
    (f := fun x : ℝ => Complex.exp (((v : ℂ) * I) * (x : ℂ)))
    (fun x _ => by rw [Complex.norm_exp]; simp)
  simpa [abs_of_nonneg (sub_nonneg.mpr ht)] using h

def heightWeight (T : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ t in T..2*T, (Ici y).indicator (fun z => (g z : ℂ)) t

theorem heightWeight_eq {T y : ℝ} (hT : 0 < T) (hy : y ≤ 2 * T) (g : ℝ → ℝ) :
    heightWeight T g y = ∫ t in max T y..2*T, (g t : ℂ) := by
  have h : Icc T (2*T) ∩ Ici y = Icc (max T y) (2*T) := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]; tauto
  rw [heightWeight,intervalIntegral.integral_of_le (by linarith : T ≤ 2*T),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Ici, h,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (max_le (by linarith) hy)]

theorem average_cutoff {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g) (F : ℂ → ℂ) :
    heightAverage T g (fun t => sum t F) =
      sum (2*T) (fun ρ => heightWeight T g ρ.im * F ρ) ∧
    IntervalIntegrable (fun t => (g t : ℂ)*sum t F) volume T (2*T) := by
  classical
  let f := fun (ρ : ℂ) (t : ℝ) =>
    (Ici ρ.im).indicator (fun z => (g z : ℂ)) t * ((zeroMult ρ : ℂ)*F ρ)
  have hle : T ≤ 2*T := by linarith
  have hi (ρ : ℂ) (_ : ρ ∈ cutoff (2*T)) : IntervalIntegrable (f ρ) volume T (2*T) := by
    apply IntervalIntegrable.mul_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact ((Complex.continuous_ofReal.comp hg).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Ici
  have he (t : ℝ) (ht : t ∈ Icc T (2*T)) :
      (g t : ℂ) * sum t F = ∑ ρ ∈ cutoff (2*T), f ρ t := by
    have hr : cutoff t = (cutoff (2*T)).filter (fun ρ => ρ.im ≤ t) := by
      ext ρ
      simp only [mem_cutoff, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans ht.2⟩,h.2.2⟩,
        fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
    rw [sum,hr,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases hy : ρ.im ≤ t <;> simp [f,indicator,hy]
  constructor
  · unfold heightAverage
    calc
      _ = ∫ t in T..2*T, ∑ ρ ∈ cutoff (2*T), f ρ t :=
        intervalIntegral.integral_congr (by rw [uIcc_of_le hle]; exact he)
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum hi,sum]
        apply Finset.sum_congr rfl
        intro ρ _
        dsimp [f,heightWeight]
        rw [intervalIntegral.integral_mul_const]
        ring
  · apply (IntervalIntegrable.sum _ hi).congr_ae
    rw [uIoc_of_le hle]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Finset.sum_apply,he t ⟨ht.1.le,ht.2⟩]

theorem average_movingRight {T A M u : ℝ} {g : ℝ → ℝ} (hT : 0 < T) (hA : 0 < A)
    (hAT : A ≤ T) (hu : 0 < u) (hg : Continuous g) (hM : 0 < M)
    (hb : ∀ t ∈ Icc T (2 * T), |g t| ≤ M / T) :
    heightAverage T g (fun t => movingRightLine (1+1/u) A t u) =
      smoothEulerSide u (averagedKernel T A g) ∧
    IntervalIntegrable (fun t => (g t : ℂ)*movingRightLine (1+1/u) A t u) volume T (2*T) := by
  let c := 1+1/u
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  let f := fun (k : ℕ) (t : ℝ) => (edgeCoeff c k : ℂ) * finitePhaseKernel A t (u-Real.log k)
  have hcont (k) : Continuous (f k) := continuous_const.mul (kernel_cont _ _)
  have hn (k) (t : ℝ) (ht : t ∈ Icc T (2*T)) : ‖f k t‖ ≤ edgeCoeff c k * (2*T) := by
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (edgeCoeff_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left ((kernel_length (hAT.trans ht.1) _).trans
      (by linarith [ht.2])) (edgeCoeff_nonneg _ _)
  let d := -((Real.exp (u*(c-1/2))/(2*Real.pi) : ℝ) : ℂ)
  have hsum := (summable_edgeCoeff hc).mul_right (2*T)
  have hr (t : ℝ) : movingRightLine (1+1/u) A t u = d * ∑' k, f k t :=
    movingRightLine_eq_series hc A t u
  constructor
  · let F := fun (k : ℕ) (t : ℝ) => (g t : ℂ) * f k t
    have hm := hsum.mul_left (M/T)
    have hbound (t : ℝ) (ht : t ∈ Icc T (2*T)) (k : ℕ) :
        ‖F k t‖ ≤ M/T*(edgeCoeff c k*(2*T)) := by
      dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hb t ht) (hn k t ht) (norm_nonneg _) (by positivity)
    have hs : HasSum (fun k => ∫ t in T..2*T, F k t) (∫ t in T..2*T, ∑' k, F k t) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k (_ : ℝ) => M/T*(edgeCoeff c k*(2*T)))
        (fun k => ((Complex.continuous_ofReal.comp hg).mul (hcont k)).aestronglyMeasurable)
      · intro k
        apply Eventually.of_forall
        intro t ht
        rw [uIoc_of_le (by linarith : T ≤ 2*T)] at ht
        exact hbound t ⟨ht.1.le,ht.2⟩ k
      · exact Eventually.of_forall fun _ _ => hm
      · exact intervalIntegrable_const
      · apply Eventually.of_forall
        intro t ht
        rw [uIoc_of_le (by linarith : T ≤ 2*T)] at ht
        exact (hm.of_norm_bounded (hbound t ⟨ht.1.le,ht.2⟩)).hasSum
    have he (k) : (∫ t in T..2*T, F k t) =
        (edgeCoeff c k : ℂ) * averagedKernel T A g (u-Real.log k) := by
      unfold averagedKernel heightAverage
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [F,f]
      ring
    simp_rw [he] at hs
    unfold heightAverage smoothEulerSide
    rw [hs.tsum_eq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hr]
    simp only [F,tsum_mul_left]
    change _ = d * _
    ring
  · simp_rw [hr]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : T ≤ 2*T)]
    exact (Complex.continuous_ofReal.comp hg).continuousOn.mul (continuousOn_const.mul
      (continuousOn_tsum (fun k => (hcont k).continuousOn) hsum hn))

/-- Keep the bottom terms when averaging with arbitrary total mass. -/
theorem averaged_rectangle_mass {T A M u : ℝ} {g : ℝ → ℝ} (hT : 0 < T) (hA : 0 < A)
    (hAT : A ≤ T) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hu : 0 < u) (hg : Continuous g) (hM : 0 < M)
    (hb : ∀ t ∈ Icc T (2 * T), |g t| ≤ M / T) :
    heightAverage T g (fun t => landauSum t u) =
      smoothEulerSide u (averagedKernel T A g) +
      (∫ t in T..2*T, (g t:ℂ)) * (landauSum A u + centeredTop u A) -
      heightAverage T g (fun t => leftLandauLine A t u + centeredTop u t) := by
  obtain ⟨hr,hi⟩ := average_movingRight hT hA hAT hu hg hM hb
  have hj := (average_cutoff hT hg (fun ρ => Complex.exp ((u:ℂ)*(ρ-1/2)))).2
  change IntervalIntegrable (fun t => (g t : ℂ)*landauSum t u) volume T (2*T) at hj
  let d := landauSum A u + centeredTop u A
  have hc : 1 < 1+1/u := lt_add_of_pos_right _ (by positivity)
  have hd : IntervalIntegrable (fun t => (g t:ℂ)*d) volume T (2*T) :=
    ((Complex.continuous_ofReal.comp hg).mul (continuous_const (y := d))).intervalIntegrable
    (μ := volume) T (2*T)
  have he : heightAverage T g (fun t => leftLandauLine A t u + centeredTop u t) =
      heightAverage T g (fun t => movingRightLine (1+1/u) A t u) +
        (∫ t in T..2 * T, (g t : ℂ))*d - heightAverage T g (fun t => landauSum t u) := by
    unfold heightAverage
    dsimp only
    rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_add hi hd,
      ← intervalIntegral.integral_sub (f := fun t => (g t:ℂ)*movingRightLine (1+1/u) A t u +
        (g t:ℂ)*d)
        (hi.add hd) hj]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_good_top T] with t ht ht'
    rw [uIoc_of_le (by linarith : T ≤ 2*T)] at ht'
    have h := landauSum_sub_eq_moving_sides hc A t u hA (hAT.trans ht'.1.le)
      hgood (ht ht' (hT.trans ht'.1))
    have hcorr : movingHorizontalCorrection (1+1/u) A t u =
        centeredTop u A - centeredTop u t := by
      unfold movingHorizontalCorrection centeredTop
      rw [mul_sub]
    rw [hcorr] at h
    dsimp only [d]
    rw [show landauSum t u = _ from (sub_eq_iff_eq_add.mp h)]
    ring
  rw [he,hr]
  unfold d
  ring

/-- Exact contour identity. The two terms in the averaged correction have
positive signs before the outer subtraction. The lower horizontal and all
residues at or below the fixed bottom height disappear by zero mass. -/
theorem averaged_rectangle {T A M u : ℝ} {g : ℝ → ℝ} (hT : 0 < T) (hA : 0 < A)
    (hAT : A ≤ T) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hu : 0 < u) (hg : Continuous g) (hM : 0 < M)
    (hb : ∀ t ∈ Icc T (2 * T), |g t| ≤ M / T)
    (hz : (∫ t in T..2 * T, (g t : ℂ)) = 0) :
    heightAverage T g (fun t => landauSum t u) =
      smoothEulerSide u (averagedKernel T A g) -
      heightAverage T g (fun t => leftLandauLine A t u + centeredTop u t) := by
  rw [averaged_rectangle_mass hT hA hAT hgood hu hg hM hb,hz,zero_mul,add_zero]

end RiemannResearch.Analysis.ActualZeroOrdinate
