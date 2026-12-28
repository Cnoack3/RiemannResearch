import RiemannResearch.Analysis.PlanarPoleMajorant
import RiemannResearch.Analysis.LocalLandauPoles
import RiemannResearch.Analysis.AveragedLandauRectangle
import RiemannResearch.Analysis.ActualLandauLeftLine
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-!
# Signed Landau estimate for the open ratio interval (1,2)

The stationary recovery argument uses the separation of all frequencies above two.
The local pole estimate and the integral on the actual left line give
a signed remainder uniform as the frequency tends to zero. For the usual
unsigned bound see Gonek, Theorem 1, equation (3),
https://www.sas.rochester.edu/mth/people/faculty/gonek-steve/assets/pdf/8-landau-form.pdf.
-/
noncomputable section
open MeasureTheory Set Filter Zeta23 Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SignedSharp
open ZeroOrdinate ActualZeroOrdinate

/-- The gamma integral with the bottom fixed independently of the rectangle. -/
def gammaTerm (T u : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t in (8 : ℝ)..T,
    Complex.exp (((u : ℂ) * I) * (t : ℂ)) * ((Real.log t - Real.log (2 * Real.pi) : ℝ) : ℂ)


/-- Three adjacent short windows contain every pole required on the chosen top. -/
private theorem near_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 9 ≤ T →
      (∑ ρ ∈ (zerosIn_finite (T - 3) (T + 3)).toFinset, (zeroMult ρ : ℝ))
        ≤ D * Real.log (T + 3) := by
  obtain ⟨D, hD, hn⟩ := exists_shortWindow_count_bound
  have hD' : 0 < D := by linarith
  refine ⟨12 * D, by positivity, ?_⟩
  intro T hT
  have he : (Ncount (T - 3) (T + 3) : ℝ) =
      ∑ ρ ∈ (zerosIn_finite (T - 3) (T + 3)).toFinset, (zeroMult ρ : ℝ) := by
    rw [Ncount, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite _ _), Nat.cast_sum]
  have hb (a : ℝ) (ha : 0 ≤ a) (hat : a ≤ T + 1) :
      (Ncount a (a + 2) : ℝ) ≤ 2 * D * (2 * Real.log (T + 3)) := by
    refine (hn a (a + 2) ha (by linarith) le_rfl).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hp : 0 < T + 3 := by linarith
    rw [two_mul, ← Real.log_mul hp.ne' hp.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h1 := hb (T - 3) (by linarith) (by linarith)
  have h2 := hb (T - 1) (by linarith) (by linarith)
  have h3 := hb (T + 1) (by linarith) le_rfl
  rw [show T - 3 + 2 = T - 1 by ring] at h1
  rw [show T - 1 + 2 = T + 1 by ring] at h2
  rw [show T + 1 + 2 = T + 3 by ring] at h3
  rw [← he, Ncount_add (a := T - 3) (b := T - 1) (c := T + 3) (by linarith) (by linarith),
    Ncount_add (a := T - 1) (b := T + 1) (c := T + 3) (by linarith) (by linarith),
    Nat.cast_add, Nat.cast_add]
  linarith only [h1, h2, h3]

private theorem sum_poleRoot {a b : ℝ} (hab : a ≤ b) (S : Finset ℂ) (v p : ℂ → ℝ)
    (hv : ∀ ρ, 0 ≤ v ρ) :
    IntervalIntegrable (fun x => ∑ ρ ∈ S, v ρ * poleRoot (p ρ) x) volume a b ∧
    (∫ x in a..b, ∑ ρ ∈ S, v ρ * poleRoot (p ρ) x) ≤ (∑ ρ ∈ S, v ρ) * 8 := by
  let f := fun (ρ : ℂ) (x : ℝ) => v ρ * poleRoot (p ρ) x
  have hi (ρ) (_ : ρ ∈ S) : IntervalIntegrable (f ρ) volume a b :=
    (poleRoot_interval (p ρ) hab).1.const_mul _
  constructor
  · have he : (fun x => ∑ ρ ∈ S, v ρ * poleRoot (p ρ) x) = ∑ ρ ∈ S, f ρ := by
      funext x
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum _ hi
  · rw [intervalIntegral.integral_finsetSum hi, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ρ _
    dsimp [f]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (poleRoot_interval _ hab).2 (hv ρ)

private theorem choose_top :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 9 ≤ T → ∃ B ∈ Ioc T (T + 1),
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) ∧
      (∑ ρ ∈ (zerosIn_finite (T - 3) (T + 3)).toFinset,
         (zeroMult ρ : ℝ) * poleRoot ρ.im B) ≤ D * Real.log (T + 3) := by
  obtain ⟨D, hD, hd⟩ := near_mass
  refine ⟨9 * D, by positivity, ?_⟩
  intro T hT
  let S := (zerosIn_finite (T - 3) (T + 3)).toFinset
  let H := fun t => ∑ ρ ∈ S, (zeroMult ρ : ℝ) * poleRoot ρ.im t
  have hlog := Real.log_pos (show 1 < T + 3 by linarith)
  let K := 9 * D * Real.log (T + 3)
  have hK : 0 < K := by dsimp [K]; positivity
  have hT1 : T ≤ T + 1 := by linarith
  obtain ⟨hi, hb⟩ := sum_poleRoot hT1 S (fun ρ => (zeroMult ρ : ℝ)) Complex.im
    (fun _ => Nat.cast_nonneg _)
  have hhu : (∫ t in T..T + 1, H t) < K := by
    refine hb.trans_lt ?_
    have hw := hd T hT
    change (∑ ρ ∈ S, (zeroMult ρ : ℝ)) ≤ D * Real.log (T + 3) at hw
    dsimp [K]
    linarith only [hw, mul_pos hD hlog]
  by_contra hn
  have hm : ‖∫ _t in T..T + 1, K‖ ≤ ∫ t in T..T + 1, H t := by
    apply intervalIntegral.norm_integral_le_of_norm_le hT1 _ hi
    filter_upwards [ae_good_top T] with t ht ht'
    have hg := ht ⟨ht'.1, by linarith [ht'.2]⟩ (by linarith [ht'.1])
    rw [Real.norm_eq_abs, abs_of_pos hK]
    exact (lt_of_not_ge (fun he => hn ⟨t, ht', hg, he⟩)).le
  rw [intervalIntegral.integral_const, show T + 1 - T = 1 by ring, one_smul,
    Real.norm_eq_abs, abs_of_pos hK] at hm
  exact hhu.not_ge hm


private def horizontal (u t : ℝ) : ℂ :=
  ∫ σ in (-1 : ℝ)..2, Complex.exp ((u : ℂ) * ((σ : ℂ) + t * I - 1 / 2)) *
    logDeriv riemannZeta ((σ : ℂ) + t * I)

set_option maxHeartbeats 800000 in
-- We compare two nested finite pole sums against the integral over the horizontal segment.
private theorem uniform_top :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 9 ≤ T → ∃ B ∈ Ioc T (T + 1),
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) ∧
      ∀ u : ℝ, 0 < u → u ≤ Real.log 2 → ‖horizontal u B‖ ≤ K * Real.log (T + 3) := by
  obtain ⟨C, hC, hc⟩ := local_landau_majorant
  obtain ⟨D, hD, hd⟩ := choose_top
  refine ⟨12 * C + 32 * D, by positivity, ?_⟩
  intro T hT
  obtain ⟨t, ht, hgood, hh⟩ := hd T hT
  refine ⟨t, ht, hgood, ?_⟩
  intro u hu hu'
  let W := (zerosIn_finite (T - 3) (T + 3)).toFinset
  let v := fun ρ : ℂ => 4 * ((zeroMult ρ : ℝ) * poleRoot ρ.im t)
  have hv (ρ) : 0 ≤ v ρ := by
    have hrt := poleRoot_nonneg ρ.im t
    dsimp [v]; positivity
  have hab : (-1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨hI, hB⟩ := sum_poleRoot hab W v Complex.re hv
  let K := 4 * (C * Real.log T)
  have hE : IntervalIntegrable (fun _ : ℝ => K) volume (-1) 2 := intervalIntegrable_const
  unfold horizontal
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hE.add hI)).trans ?_
  · have hnull := (W.finite_toSet.image Complex.re).measure_zero (volume : Measure ℝ)
    have hae : ∀ᵐ σ : ℝ, σ ∉ Complex.re '' (↑W : Set ℂ) := by
      rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hnull
    filter_upwards [hae] with σ hσ hs
    let s := (σ : ℂ) + t * I
    have sre : s.re = σ := by simp [s]
    have sim : s.im = t := by simp [s]
    have hσ1 : -1 ≤ s.re := by rw [sre]; exact hs.1.le
    have hσ2 : s.re ≤ 2 := by rw [sre]; exact hs.2
    have ht0 : 0 < t := by linarith [ht.1]
    have hζ : riemannZeta s ≠ 0 :=
      fun hz => hgood s (positive_zero_in_strip hz (sim.symm ▸ ht0)) sim
    obtain ⟨S, hS, hw, _, hz⟩ := hc T hT s
      (by rw [sim]; exact ⟨ht.1.le, by linarith [ht.2]⟩) hσ1 hσ2 hζ
    have hsub : S ⊆ W := by
      intro ρ hρ
      have h := hw ρ hρ
      rw [sim, abs_le] at h
      exact (zerosIn_finite _ _).mem_toFinset.mpr
        ⟨(mem_cutoff.mp (hS hρ)).1, by linarith [ht.1], by linarith [ht.2]⟩
    have hweight : ‖Complex.exp ((u : ℂ) * (s - 1 / 2))‖ ≤ 4 := by
      rw [Complex.norm_exp, show ((u : ℂ) * (s - 1 / 2)).re = u * (s.re - 1 / 2) by simp]
      refine (Real.exp_le_exp.mpr (show u * (s.re - 1 / 2) ≤ Real.log 2 + Real.log 2 by
        nlinarith [mul_le_mul_of_nonneg_left hσ2 hu.le])).trans ?_
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      norm_num
    change ‖Complex.exp ((u : ℂ) * (s - 1 / 2)) * logDeriv riemannZeta s‖ ≤
      K + ∑ ρ ∈ W, v ρ * poleRoot ρ.re σ
    rw [norm_mul]
    refine (mul_le_mul hweight hz (norm_nonneg _) (by norm_num)).trans ?_
    rw [mul_add, Finset.mul_sum]
    refine add_le_add le_rfl (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ρ _ _ => mul_nonneg (hv ρ) (poleRoot_nonneg _ _))))
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hnt := (mem_cutoff.mp (hS hρ)).1
    have h₁ : s.re ≠ ρ.re := by
      rw [sre]; exact fun he => hσ ⟨ρ, hsub hρ, he.symm⟩
    have h₂ : s.im ≠ ρ.im := by rw [sim]; exact (hgood ρ hnt).symm
    have h := simple_pole_majorant h₁ h₂
      (abs_lt.mpr ⟨by linarith [hnt.2.2], by linarith [hnt.2.1]⟩)
      (by rw [abs_sub_comm]; linarith [hw ρ hρ])
    rw [sre, sim] at h
    dsimp [v]
    convert mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * (zeroMult ρ : ℝ) by positivity)
      using 1 <;> ring
  · rw [intervalIntegral.integral_add hE hI, intervalIntegral.integral_const, smul_eq_mul]
    have hsum : (∑ ρ ∈ W, v ρ) ≤ 4 * (D * Real.log (T + 3)) := by
      dsimp [v]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    have hlog := Real.log_le_log (show 0 < T by linarith) (show T ≤ T + 3 by linarith)
    dsimp [K]
    linarith only [hB, hsum, mul_le_mul_of_nonneg_left hlog hC.le]


private def mass : ℝ := ∑' k, mangoldtSquareCoeff k

private theorem hmass : 0 ≤ mass := tsum_nonneg mangoldtSquareCoeff_nonneg

private theorem right_bound (A B : ℝ) {x : ℝ} (hx : 1 < x) (hx' : x < 2) :
    ‖rightLandauLine A B (Real.log x)‖ ≤ 4 * mass * (1 / (2 - x)) := by
  have hp : 0 < x := by linarith
  have hlog := Real.log_lt_log hp hx'
  have hL := Real.log_pos hx
  have hd := sub_pos.mpr hx'
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  have he : Real.exp (3 * Real.log x / 2) / (2 * Real.pi) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    refine (Real.exp_le_exp.mpr (show 3 * Real.log x / 2 ≤ Real.log 2 + Real.log 2
      by linarith)).trans ?_
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.pi_gt_three]
  rw [rightLandauLine_eq_kernel_tsum, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [one_mul, show 4 * mass * (1 / (2 - x)) = 4 / (2 - x) * mass by ring]
  apply tsum_of_norm_bounded (summable_mangoldtSquareCoeff.hasSum.mul_left (4 / (2 - x)))
  intro k
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
  · simp
  · simp
  have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ k by exact_mod_cast hk)
  have hneg : Real.log x - Real.log k < 0 := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg k),
    mul_comm (4 / (2 - x))]
  refine mul_le_mul_of_nonneg_left ((norm_finitePhaseKernel_le hneg.ne A B).trans ?_)
    (mangoldtSquareCoeff_nonneg k)
  rw [abs_of_neg hneg, div_le_div_iff₀ (neg_pos.mpr hneg) hd]
  linarith

private def reflectedCost : ℝ := (2 / Real.log 2) * mass

private theorem reflected_nonneg : 0 ≤ reflectedCost := by
  exact mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hmass

private theorem reflected_bound (A B u : ℝ) (hu : 0 < u) :
    ‖∫ t in A..B, Complex.exp (((u : ℂ) * I) * (t : ℂ)) *
      logDeriv riemannZeta ((2 : ℂ) - t * I)‖ ≤ reflectedCost := by
  have he := integral_phase_mul_reflected_two_neg_logDeriv_eq A B u
  simp_rw [mul_neg] at he
  rw [intervalIntegral.integral_neg] at he
  rw [← norm_neg, he]
  apply tsum_of_norm_bounded (summable_mangoldtSquareCoeff.hasSum.mul_left (2 / Real.log 2))
  intro k
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
  · simp
  · simp
  have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ k by exact_mod_cast hk)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hfreq : 0 < u + Real.log k := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg k),
    mul_comm (2 / Real.log 2)]
  refine mul_le_mul_of_nonneg_left ((norm_finitePhaseKernel_le hfreq.ne' A B).trans ?_)
    (mangoldtSquareCoeff_nonneg k)
  rw [abs_of_pos hfreq]
  exact div_le_div_of_nonneg_left (by norm_num) hl (by linarith)


private def g (u t : ℝ) : ℂ :=
  Complex.exp (((u : ℂ) * I) * (t : ℂ)) * ((Real.log t - Real.log (2 * Real.pi) : ℝ) : ℂ)

private theorem g_int {A B : ℝ} (u : ℝ) (ha : 8 ≤ A) (hab : A ≤ B) :
    IntervalIntegrable (g u) volume A B := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hc : ContinuousAt (fun r : ℝ =>
      ((Real.log r - Real.log (2 * Real.pi) : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log ht0.ne').sub continuousAt_const)
  exact ((by fun_prop : ContinuousAt
    (fun r : ℝ => Complex.exp (((u : ℂ) * I) * (r : ℂ))) t).mul hc).continuousWithinAt

private theorem g_short {A B : ℝ} (u : ℝ) (ha : 8 ≤ A) (hab : A ≤ B) :
    ‖∫ t in A..B, g u t‖ ≤ (B - A) * Real.log B := by
  have hp : 0 < A := by linarith
  have hb (t : ℝ) (ht : t ∈ Ioc A B) : ‖g u t‖ ≤ Real.log B := by
    have h : 2 * Real.pi ≤ t := by linarith [Real.pi_lt_four, ht.1]
    have hlog := Real.log_le_log (by positivity : 0 < 2 * Real.pi) h
    have h0 := Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    have he : ((u : ℂ) * I * (t : ℂ)).re = 0 := by simp
    rw [g, norm_mul, Complex.norm_exp, he, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlog)]
    exact (sub_le_self _ h0).trans (Real.log_le_log (hp.trans ht.1) ht.2)
  have hw : ‖∫ t in A..B, g u t‖ ≤ ∫ _t in A..B, Real.log B :=
    intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hb)
      intervalIntegrable_const
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hw

set_option maxHeartbeats 650000 in
-- The exact chi split introduces several complex integrals before the norm comparison.
private theorem left_bound {A B u : ℝ} (hA : 8 ≤ A) (hAB : A ≤ B) (hu : 0 < u) :
    ‖leftLandauLine A B u + (1 / (2 * Real.pi) : ℂ) * (∫ t in A..B, g u t)‖ ≤
      11 * Real.log B + reflectedCost := by
  let E := Real.exp (-3 * u / 2)
  let G := ∫ t in A..B, g u t
  let F := ∫ t in A..B, Complex.exp (((u : ℂ) * I) * (t : ℂ)) *
    XiPrime.Hardy.chiNegOneRemainder t
  let Z := ∫ t in A..B, Complex.exp (((u : ℂ) * I) * (t : ℂ)) *
    logDeriv riemannZeta ((2 : ℂ) - t * I)
  have hG : ‖G‖ ≤ 3 * Real.log B / u :=
    Complex.norm_integral_exp_mul_log_sub_le A B u (2 * Real.pi) hAB
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four]) hu
  have hF : ‖F‖ ≤ 6 * Real.log (B / A) :=
    XiPrime.Hardy.norm_integral_phase_chiNegOneRemainder_le A B u hA hAB
  have hZ : ‖Z‖ ≤ reflectedCost := reflected_bound A B u hu
  have hE : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hP : 0 ≤ E := (Real.exp_pos _).le
  have h1 : 1 - E ≤ 3 * u / 2 := by
    dsimp [E]
    linarith [Real.add_one_le_exp (-3 * u / 2)]
  have hlog := Real.log_nonneg (show 1 ≤ B by linarith)
  have hL : Real.log (B / A) ≤ Real.log B := by
    rw [Real.log_div (by linarith) (by linarith)]
    exact sub_le_self _ (Real.log_nonneg (by linarith))
  have he : leftLandauLine A B u + (1 / (2 * Real.pi) : ℂ) * G =
      (1 / (2 * Real.pi) : ℂ) *
        ((((1 - E : ℝ) : ℂ) * G + (E : ℂ) * F) - (E : ℂ) * Z) := by
    rw [leftLandauLine, integral_centered_left_logDeriv_split A B u (by linarith) hAB,
      XiPrime.Hardy.integral_phase_chi_neg_one_split A B u hA hAB]
    dsimp [E, G, F, Z, g]
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he, norm_mul]
  refine (mul_le_mul_of_nonneg_right norm_landau_normalizer_le_one (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hE), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP]
  have hgg := mul_le_mul h1 hG (norm_nonneg _) (by positivity)
  rw [show 3 * u / 2 * (3 * Real.log B / u) = 9 / 2 * Real.log B by field_simp; ring] at hgg
  linarith only [hgg, mul_le_of_le_one_left (norm_nonneg F) hE,
    mul_le_of_le_one_left (norm_nonneg Z) hE, hF, hZ, hL, hlog]

theorem gamma_bound {T u : ℝ} (hT : 8 ≤ T) (hu : 0 < u) :
    ‖gammaTerm T u‖ ≤ 3 * Real.log T / u := by
  rw [gammaTerm, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_landau_normalizer_le_one).trans
    (Complex.norm_integral_exp_mul_log_sub_le 8 T u (2 * Real.pi) hT
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four]) hu)

private theorem gamma_diff {A B : ℝ} (u : ℝ) (hA : 8 ≤ A) (hAB : A ≤ B) :
    gammaTerm B u - gammaTerm A u = (1 / (2 * Real.pi) : ℂ) * (∫ t in A..B, g u t) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (g_int u (le_refl 8) hA) (g_int u hA hAB)
  change (1 / (2 * Real.pi) : ℂ) * (∫ t in (8 : ℝ)..B, g u t) -
    (1 / (2 * Real.pi) : ℂ) * (∫ t in (8 : ℝ)..A, g u t) = _
  rw [← h]
  ring

private theorem gamma_short {A B : ℝ} (u : ℝ) (hA : 8 ≤ A) (hAB : A ≤ B) :
    ‖gammaTerm B u - gammaTerm A u‖ ≤ (B - A) * Real.log B := by
  rw [gamma_diff u hA hAB, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_landau_normalizer_le_one).trans
    (g_short u hA hAB)

/-- The exact signed identity retains the two terminal increments. -/
theorem signed_identity {A B T u : ℝ} (hA : 8 ≤ A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B) :
    landauSum T u - gammaTerm T u =
      (landauSum A u - gammaTerm A u) + rightLandauLine A B u -
      (leftLandauLine A B u + (gammaTerm B u - gammaTerm A u)) +
      horizontalLandauCorrection A B u - (landauSum B u - landauSum T u) +
      (gammaTerm B u - gammaTerm T u) := by
  linear_combination landauSum_sub_eq_four_sides A B u (by linarith) hAB hgoodA hgoodB

private theorem log_ge_one {T : ℝ} (hT : 9 ≤ T) : 1 ≤ Real.log (T + 3) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

private theorem signed_bound {A B T x : ℝ} (hA : 8 ≤ A) (hAB : A ≤ B)
    (hgoodA : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ A)
    (hgoodB : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ B)
    (hx : 1 < x) (hx' : x < 2) :
    ‖landauSum T (Real.log x) - gammaTerm T (Real.log x)‖ ≤
      ‖landauSum A (Real.log x) - gammaTerm A (Real.log x)‖ + 4 * mass * (1 / (2 - x)) +
      (11 * Real.log B + reflectedCost) +
      (‖horizontal (Real.log x) A‖ + ‖horizontal (Real.log x) B‖) +
      ‖landauSum B (Real.log x) - landauSum T (Real.log x)‖ +
      ‖gammaTerm B (Real.log x) - gammaTerm T (Real.log x)‖ := by
  rw [signed_identity hA hAB hgoodA hgoodB]
  refine (Complex.norm_add_sub_add_sub_add_le _ _ _ _ _ _).trans ?_
  rw [gamma_diff _ hA hAB]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (right_bound _ _ hx hx'))
    (left_bound hA hAB (Real.log_pos hx)))
    (norm_horizontalLandauCorrection_le _ _ _)) le_rfl) le_rfl


set_option maxHeartbeats 900000 in
-- Combine the two endpoint increments and four signed contour contributions in one bound.
/-- For every height, the sole unbounded term away from the small-frequency
gamma integral and the logarithmic error is the separated right kernel. -/
theorem signed_landau :
    ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ, 10 ≤ T → 1 < x → x < 2 →
      ‖landauSum T (Real.log x) - gammaTerm T (Real.log x)‖ ≤
        C * (Real.log (T + 3) + 1 / (2 - x)) := by
  obtain ⟨K, hK, hk⟩ := uniform_top
  obtain ⟨D, hD, hd⟩ := exists_landauSum_short_height_bound
  obtain ⟨A, ha, hgA, htA⟩ := hk 9 le_rfl
  have ha8 : 8 ≤ A := by linarith [ha.1]
  have hD0 : 0 < D := by linarith
  let N : ℝ := Ncount 0 A
  let C : ℝ := 2 * N + 14 + reflectedCost + 2 * K + 8 * D
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hR := reflected_nonneg
  have hM := hmass
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C + 4 * mass, by positivity, ?_⟩
  intro T x hT hx hx'
  obtain ⟨B, hb, hgB, htB⟩ := hk T (by linarith)
  let u := Real.log x
  let L := Real.log (T + 3)
  have hu : 0 < u := Real.log_pos hx
  have hu' : u ≤ Real.log 2 := Real.log_le_log (by linarith) hx'.le
  have hL : 1 ≤ L := log_ge_one (by linarith)
  have hL0 : 0 ≤ L := by linarith
  have hLA : Real.log A ≤ L :=
    Real.log_le_log (by linarith) (by linarith [ha.2])
  have hLB : Real.log B ≤ L :=
    Real.log_le_log (by linarith [hb.1]) (by linarith [hb.2])
  have he : Real.exp (|u| / 2) ≤ 2 := by
    rw [abs_of_pos hu]
    exact (Real.exp_le_exp.mpr (show u / 2 ≤ Real.log 2 by linarith)).trans_eq
      (Real.exp_log (by norm_num))
  have hlow : ‖landauSum A u - gammaTerm A u‖ ≤ 2 * N + 2 * L := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_landauSum_le_count A u).trans
        ((mul_le_mul_of_nonneg_left he hN).trans_eq (mul_comm _ _))
    · have h := gamma_short u (le_refl 8) ha8
      have hz : gammaTerm 8 u = 0 := by simp [gammaTerm]
      rw [hz, sub_zero] at h
      exact h.trans (mul_le_mul (by linarith [ha.2]) hLA
        (Real.log_nonneg (by linarith)) (by norm_num))
  have hshort : ‖landauSum B u - landauSum T u‖ ≤ 8 * D * L := by
    refine (hd T B u (by linarith) hb.1.le (by linarith [hb.2])).trans ?_
    have hm : Real.log (T + 4) ≤ 2 * L := Real.log_add_four_le_two_log_add_three (by linarith)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * D))
      he (Real.exp_pos _).le (by positivity)).trans_eq ?_
    ring
  have hshortG : ‖gammaTerm B u - gammaTerm T u‖ ≤ L := by
    refine (gamma_short u (by linarith) hb.1.le).trans ?_
    exact (mul_le_of_le_one_left (Real.log_nonneg (by linarith [hb.1]))
      (by linarith [hb.2])).trans hLB
  have hlogA : Real.log (9 + 3) ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hhor : ‖horizontal u A‖ + ‖horizontal u B‖ ≤ K * L + K * L := by
    exact add_le_add ((htA u hu hu').trans
      (mul_le_mul_of_nonneg_left hlogA hK.le))
      (htB u hu hu')
  refine (signed_bound ha8 (by linarith [ha.2, hb.1]) hgA hgB hx hx').trans ?_
  calc
    _ ≤ C * L + 4 * mass * (1 / (2 - x)) := by
      dsimp [C]
      change ‖landauSum A u - gammaTerm A u‖ + _ + _ +
        (‖horizontal u A‖ + ‖horizontal u B‖) +
        ‖landauSum B u - landauSum T u‖ + ‖gammaTerm B u - gammaTerm T u‖ ≤ _
      linarith only [hlow, hshort, hshortG, hhor, hLB,
        mul_le_mul_of_nonneg_left hL hN, mul_le_mul_of_nonneg_left hL hR]
    _ ≤ _ := by
      rw [mul_add (C + 4 * mass)]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hL0)
        (mul_le_mul_of_nonneg_right (by linarith) (one_div_nonneg.mpr (sub_nonneg.mpr hx'.le)))

/-- info: 'RiemannResearch.Analysis.SignedSharp.signed_landau' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_landau


end RiemannResearch.Analysis.SignedSharp
