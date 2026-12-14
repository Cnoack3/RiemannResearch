import RiemannResearch.Analysis.RunPositiveIntegral
import RiemannResearch.Analysis.RunVerifiedHeight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangular small-value probabilities for finite prime readings

Source: user-provided argument, Prime Windows and Fixed Zeros, §§2–3.
Integration against the triangular density uses the two-uniform law
directly. Centers are real, and slope and time limits are kept separate.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def tent (x t : ℝ) : ℝ := max 0 (1 - |t - (x+1)|)

theorem tent_bounds (x t : ℝ) : 0 ≤ tent x t ∧ tent x t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

theorem tent_integrable (x : ℝ) {s : Set ℝ} (hs : volume s ≠ ⊤) :
    IntegrableOn (tent x) s := by
  refine (integrableOn_const (C:=(1:ℝ)) hs).mono' ?_ ?_
  · exact (show Continuous (tent x) by unfold tent; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (tent_bounds x t).1]
      exact (tent_bounds x t).2

theorem tent_unit (x : ℝ) : (∫ t in Icc x (x+2), tent x t) = 1 := by
  have hc : Continuous (tent x) := by unfold tent; fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : x ≤ x+2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable x (x+1)) (hc.intervalIntegrable (x+1) (x+2))]
  have h₁ : (∫ t in x..x+1, tent x t) = ∫ t in x..x+1, t-x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : x ≤ x+1)]
    intro t ht
    rw [tent,abs_of_nonpos (sub_nonpos.mpr ht.2),max_eq_right (by linarith [ht.1])]
    ring
  have h₂ : (∫ t in x+1..x+2, tent x t) = ∫ t in x+1..x+2, (x+2)-t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : x+1 ≤ x+2)]
    intro t ht
    rw [tent,abs_of_nonneg (sub_nonneg.mpr ht.1),max_eq_right (by linarith [ht.2])]
    ring
  have hid : Continuous (fun t : ℝ => t) := continuous_id
  rw [h₁,h₂,intervalIntegral.integral_sub (hid.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_sub intervalIntegrable_const
    (hid.intervalIntegrable _ _),integral_id,integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

def smallProbability (j n : ℕ) : ℝ := ∫ t in smallSet j (1/j) n, tent n t

theorem smallProbability_nonneg (j n : ℕ) : 0 ≤ smallProbability j n :=
  integral_nonneg (fun t => (tent_bounds n t).1)

theorem smallProbability_le (j n : ℕ) :
    smallProbability j n ≤ volume.real (smallSet j (1/j) n) := by
  have hs : volume (smallSet j (1/j) n) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top :
      volume (Icc (n:ℝ) (n+2)) ≠ ⊤)
      (measure_mono (fun _ h => h.1))
  simpa only [smallProbability,setIntegral_const,smul_eq_mul,mul_one] using
    (setIntegral_mono_on (μ:=volume) (tent_integrable n hs) (integrableOn_const (C:=(1:ℝ)) hs)
      (measurableSet_smallSet j (1/j) n) (fun t _ => (tent_bounds n t).2))

theorem smallProbability_decay {j : ℕ} (hj : 4 ≤ j) (hd : 1 / (j : ℝ) < slopeRate j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, smallProbability j n ≤
      C * Real.exp (-(n*((slopeRate j-1/j)/(jetOrder j:ℝ)))) := by
  obtain ⟨C,hC,h⟩ := prime_smallSet_decay hj (by positivity) hd
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  apply (smallProbability_le j n).trans
  simpa only [Measure.real,ENNReal.toReal_ofReal (by positivity :
    0 ≤ C * Real.exp (-((n:ℝ)*((slopeRate j-1/j)/(jetOrder j:ℝ)))))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn

theorem prime_limit_of_RH (h : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) :
    Tendsto (runReading j) atTop (𝓝 (1/2)) := by
  apply prime_limit_of_neg_rates hj
  intro z hz
  have hh := (displacement_le_maximal hz).trans_eq (maximalDisplacement_eq_zero_iff_RH.mpr h)
  exact (rate_lt hj hz).trans_le ((le_abs_self _).trans hh)

theorem smallProbability_of_RH (h : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) :
    ∀ᶠ n : ℕ in atTop, smallProbability j n = 1 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((prime_limit_of_RH h hj).eventually
    (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn
  have hs : smallSet j (1/j) n = Icc (n:ℝ) (n+2) := by
    apply Set.Subset.antisymm (fun _ hx => hx.1)
    intro t ht
    have hp := hT t (hn.trans ht.1)
    refine ⟨ht,?_⟩
    rw [abs_of_pos hp.1]
    exact hp.2.le.trans (Real.one_le_exp_iff.mpr
      (mul_nonneg ((Nat.cast_nonneg _).trans ht.1) (by positivity)))
  rw [smallProbability,hs,tent_unit]

theorem above_threshold (h : ¬RiemannHypothesis) :
    ∀ᶠ j : ℕ in atTop, 1 / (j : ℝ) < slopeRate j := by
  have hp := lt_of_le_of_ne maximalDisplacement_nonneg
    (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp h))
  exact ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop).eventually_lt slopeRate_tendsto hp

def rootProbability (j n : ℕ) := smallProbability j n ^ (1/(n:ℝ))

theorem rootProbability_gap {j : ℕ} (hj : 4 ≤ j) (hd : 1 / (j : ℝ) < slopeRate j) :
    limsup (rootProbability j) atTop < 1 := by
  let a := (slopeRate j-1/j)/(jetOrder j:ℝ)
  have ha : 0 < a := div_pos (sub_pos.mpr hd)
    (Nat.cast_pos.mpr (jetOrder_pos ((by positivity : (0:ℝ) < 1/j).trans hd)))
  obtain ⟨C,hC,h⟩ := smallProbability_decay hj hd
  have hl := ((exp_decay (show 0 < a/2 by positivity)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at hl
  have hco := isCoboundedUnder_le_of_le (f:=rootProbability j) atTop
    (x:=(0:ℝ)) (fun n => Real.rpow_nonneg (smallProbability_nonneg j n) _)
  refine lt_of_le_of_lt (limsup_le_of_le hco ?_) (Real.exp_lt_one_iff.mpr
    (show -(a/2) < 0 by linarith))
  filter_upwards [h,hl.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with n hn h₁ hn'
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hh : smallProbability j n ≤ Real.exp (-(n*(a/2))) := by
    apply hn.trans
    calc
      C * Real.exp (-(n*a)) = C * Real.exp (-(n*(a/2))) * Real.exp (-(n*(a/2))) := by
        rw [mul_assoc,← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le h₁
  apply (Real.rpow_le_rpow (smallProbability_nonneg _ _) hh (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq
  rw [← Real.exp_mul]
  congr 1
  field_simp

theorem smallProbability_iff_RH :
    (∃ᶠ j : ℕ in atTop, limsup (rootProbability j) atTop = 1) ↔ RiemannHypothesis := by
  constructor
  · intro hf
    by_contra h
    obtain ⟨j,he,hj,hd⟩ := (hf.and_eventually
      ((eventually_ge_atTop 4).and (above_threshold h))).exists
    exact (rootProbability_gap hj hd).ne he
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 4] with j hj
    apply Tendsto.limsup_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [smallProbability_of_RH h hj] with n hn
    simp only [rootProbability,hn,Real.one_rpow]

end RiemannResearch.Analysis.PrimeRuns
