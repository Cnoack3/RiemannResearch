import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Rigidity of exponentially accurate odd approximations

An approximation in every sufficiently late exponential window
leaves no room for a change of rational value between successive
windows. The witnesses need not be reduced or monotone.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

theorem odd_approx_cos (x : ℝ) :
    ∃ m : ℤ, Odd m ∧ |x - (m : ℝ)| ≤ |Real.cos (x * Real.pi / 2)| := by
  let k : ℤ := ⌊x / 2⌋
  let t := x * Real.pi / 2 - (k : ℝ) * Real.pi - Real.pi / 2
  have hp := Real.pi_pos
  have ht : |t| ≤ Real.pi / 2 := by
    have ha : (k : ℝ) ≤ x / 2 := Int.floor_le _
    have hb : x / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    unfold t
    exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_right ha hp.le],
      by linarith only [mul_lt_mul_of_pos_right hb hp]⟩
  have hu : 2 / Real.pi * |t| ≤ |Real.sin t| := by
    have h := Real.mul_le_sin (abs_nonneg t) ht
    rcases le_total 0 t with h₀ | h₀
    · rw [abs_of_nonneg h₀] at h ⊢
      exact h.trans (le_abs_self _)
    · rw [abs_of_nonpos h₀, Real.sin_neg] at h
      rw [abs_of_nonpos h₀]
      exact h.trans (neg_le_abs _)
  refine ⟨2*k+1, ⟨k,rfl⟩, ?_⟩
  have he : x - ((2*k+1 : ℤ) : ℝ) = 2 / Real.pi * t := by
    unfold t
    push_cast
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  refine hu.trans_eq ?_
  unfold t
  rw [Real.sin_sub_pi_div_two, abs_neg, Real.cos_sub_int_mul_pi, abs_mul, abs_zpow]
  simp

private theorem same_approx {x : ℝ} {a b m n : ℤ}
    (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ))
    (hm : |a * x - (m : ℝ)| * b < 1 / 4)
    (hn : |b * x - (n : ℝ)| * a < 1 / 4) :
    (m : ℝ) / a = (n : ℝ) / b := by
  rw [← abs_of_pos hb, ← abs_mul] at hm
  rw [← abs_of_pos ha, ← abs_mul] at hn
  have hz : |((m*b-n*a : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [abs_lt] at hm hn ⊢
    constructor <;> linarith
  have h : |m*b-n*a| < (1 : ℤ) := by exact_mod_cast hz
  rw [abs_lt] at h
  rw [div_eq_div_iff ha.ne' hb.ne']
  exact_mod_cast (show m*b = n*a by omega)

/-- Exponentially accurate odd approximations in a complete tail of
windows give an exact odd fraction. -/
theorem odd_ratio_of_windows {x c : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ N : ℕ in atTop, ∃ q m : ℤ, Odd q ∧ Odd m ∧
      (N : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (c*N) ∧
      |q*x - (m : ℝ)| * Real.exp (c*((N : ℝ)+1)) < 1 / 4) :
    ∃ q m : ℤ, Odd q ∧ Odd m ∧ x * q = (m : ℝ) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hw.and (eventually_gt_atTop (0 : ℕ)))
  choose! q m hq hm hl hu he using fun N (h : A ≤ N) => (hA N h).1
  have hp (N : ℕ) (h : A ≤ N) : 0 < (q N : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast (hA N h).2) (hl N h)
  have hstep (N : ℕ) (h : A ≤ N) :
      (m N : ℝ) / q N = (m (N+1) : ℝ) / q (N+1) := by
    have h' : A ≤ N+1 := by omega
    apply same_approx (x := x) (hp N h) (hp _ h')
    · have hb := hu _ h'
      rw [Nat.cast_succ] at hb
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_lt (he N h)
    · have hb := (hu N h).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (N : ℝ) ≤ ((N+1 : ℕ) : ℝ)+1 by push_cast; linarith) hc.le))
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_lt (he _ h')
  let y := (m A : ℝ) / q A
  have hconst (N : ℕ) (h : A ≤ N) : (m N : ℝ) / q N = y := by
    induction N, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hstep n hn).symm.trans ih
  have hxy : x = y := by
    by_contra hne
    have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N,hN,hb⟩ := ((eventually_ge_atTop A).and
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ((1 / 4 : ℝ) / |x-y|)))).exists
    have hlt := (div_lt_iff₀ hd).mp hb
    have hmul := hlt.trans_le (mul_le_mul_of_nonneg_right (hl N hN) hd.le)
    have hid : (q N : ℝ) * y = m N := by
      exact (mul_comm _ _).trans ((div_eq_iff (hp N hN).ne').mp (hconst N hN)).symm
    have hu' := he N hN
    rw [← hid, ← mul_sub, abs_mul, abs_of_pos (hp N hN)] at hu'
    exact hu'.not_ge (hmul.le.trans (le_mul_of_one_le_right (mul_nonneg (hp N hN).le hd.le)
      (Real.one_le_exp_iff.mpr (by positivity))))
  refine ⟨q A, m A, hq A le_rfl, hm A le_rfl, ?_⟩
  exact ((div_eq_iff (hp A le_rfl).ne').mp hxy.symm).symm

#print axioms odd_approx_cos
#print axioms odd_ratio_of_windows
end RiemannResearch.Analysis.PrimeRuns
