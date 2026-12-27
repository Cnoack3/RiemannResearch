import RiemannResearch.Analysis.TwinJointVariation
import RiemannResearch.Analysis.TwinJointTail
import RiemannResearch.Analysis.TwinJointNeighbours
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.Analysis.OrdinateTailInterpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Cost of a Mellin synthesis with positive weighted joint surplus

Source: user-provided joint Gram and inverse Mellin problem.
The frequency cost includes absolute coefficient weights.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.TwinJointGram
open OrdinateRigidity

variable {H : ℝ}

def frequencyCost (s : Finset (TailIndex H)) (c : TailIndex H → ℝ) :=
  ∑ y ∈ s, |c y| * y.1.1.im

theorem component_lipschitz (y : TailIndex H) (u v : ℝ) :
    |component y u - component y v| ≤ y.1.1.im * |u-v| := by
  have hp := y.1.2.2.1
  have h (x : ℝ) : phase x y.1.1 = Complex.exp (↑(-x * y.1.1.im) * Complex.I) := by
    unfold phase
    congr 1
    push_cast
    ring
  have he : |-u * y.1.1.im - -v * y.1.1.im| = y.1.1.im * |u-v| := by
    rw [show -u * y.1.1.im - -v * y.1.1.im = -(y.1.1.im * (u-v)) by ring,
      abs_neg, abs_mul, abs_of_pos hp]
  rw [← he,component,component,h,h]
  split
  · simp only [Complex.exp_ofReal_mul_I_re]
    exact Real.abs_cos_sub_cos_le _ _
  · simp only [Complex.exp_ofReal_mul_I_im]
    exact Real.abs_sin_sub_sin_le _ _

theorem synth_lipschitz (s : Finset (TailIndex H)) (c : TailIndex H → ℝ) (n m : ℕ) :
    |synth s c n - synth s c m| ≤ frequencyCost s c * |Real.log n - Real.log m| := by
  rw [synth,synth,← sum_sub_distrib,frequencyCost,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (component_lipschitz y _ _) (abs_nonneg _)

theorem log_step {X n m k : ℕ} (hx : 0 < X) (hn : X < n) (hm : X < m)
    (ha : n ≤ m + k) (hb : m ≤ n + k) :
    |Real.log n - Real.log m| ≤ (k : ℝ)/X := by
  have aux {a b : ℕ} (ha' : X < a) (hb' : X < b) (h : a ≤ b+k) :
      Real.log a - Real.log b ≤ (k : ℝ)/X := by
    have hp : (0:ℝ) < a := by exact_mod_cast hx.trans ha'
    have hq : (0:ℝ) < b := by exact_mod_cast hx.trans hb'
    have ht : (a:ℝ) ≤ b + (k:ℝ) := by exact_mod_cast h
    rw [← Real.log_div hp.ne' hq.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg k)
      (by positivity : (0:ℝ) < X) (show (X : ℝ) ≤ b by exact_mod_cast hb'.le))
    field_simp
    linarith only [ht]
  exact abs_sub_le_iff.mpr ⟨aux hn hm ha, aux hm hn hb⟩

theorem slow_synthesis {X : ℕ} (hx : 6 ≤ X)
    (s : Finset (TailIndex H)) (c : TailIndex H → ℝ)
    (hc : frequencyCost s c ≤ (X : ℝ) * Real.log X / 7) :
    surplus X (logMask 0) (logMask 2) (synth s c) ≤ -imbalance X := by
  have hx' : 0 < X := by omega
  have hp : (0 : ℝ) < X := by exact_mod_cast hx'
  have hb : 0 ≤ frequencyCost s c :=
    sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) y.1.2.2.1.le
  have step {n m k : ℕ} (hn : X < n) (hm : X < m) (ha : n ≤ m+k) (he : m ≤ n+k) :
      synth s c n - synth s c m ≤ (k:ℝ) * Real.log X / 7 := by
    refine (le_abs_self _).trans ((synth_lipschitz s c n m).trans ?_)
    refine (mul_le_mul_of_nonneg_left (log_step hx' hn hm ha he) hb).trans ?_
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (k:ℝ)/X)).trans ?_
    exact le_of_eq (by field_simp)
  apply slow_loss hx
  intro n hn
  have h := (twin_site_data hx hn).1
  obtain ⟨hm,_,hk,_⟩ := mate_data hx hn
  constructor
  · simpa using step (k := 1) h (mem_Ioc.mp hm).1
      (by unfold nextEven; omega) (by unfold nextEven; omega)
  · have hh := otherEven_cases X n
    simpa using step (k := 3) h (mem_Ioc.mp hk).1 (by omega) (by omega)

/-- Any successful witness must pay for fine variation. -/
theorem positive_cost {X : ℕ} (hx : 6 ≤ X)
    {s : Finset (TailIndex H)} {c : TailIndex H → ℝ}
    (hz : 0 < surplus X (logMask 0) (logMask 2) (synth s c)) :
    (X : ℝ) * Real.log X / 7 < frequencyCost s c := by
  by_contra! hc
  exact hz.not_ge ((slow_synthesis hx s c hc).trans (neg_nonpos.mpr (imbalance_nonneg X)))

end RiemannResearch.Analysis.TwinJointGram
