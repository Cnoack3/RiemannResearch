import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The truncated dyadic logarithm in (22) of *Page12_Positive_Samples*, p. 5

Small losses cost a geometric series. An eventual bound of
exp(-2^j / (j log j)) suffices by telescoping the increments of log log j.
-/

noncomputable section

open Filter
open scoped Topology

namespace RiemannResearch.Analysis.UnitProbe.TwoPrime

/-- The truncated logarithm in (22). -/
def loss (b R : ℝ) : ℝ := max (Real.log ((b + Real.exp (-R))⁻¹)) 0

theorem loss_nonneg (b R : ℝ) : 0 ≤ loss b R := le_max_right _ _

theorem loss_le {b R : ℝ} (hb : 0 ≤ b) (hR : 0 ≤ R) : loss b R ≤ R := by
  have h := Real.log_le_log (Real.exp_pos (-R)) (le_add_of_nonneg_left hb)
  rw [Real.log_exp] at h
  rw [loss, Real.log_inv]
  exact max_le (by linarith) hR

theorem le_exp_loss {b R : ℝ} (hb : 0 ≤ b) (h : 0 < loss b R) :
    b ≤ Real.exp (-loss b R) := by
  rw [loss, Real.log_inv] at h ⊢
  by_cases hpos : 0 ≤ -Real.log (b + Real.exp (-R))
  · rw [max_eq_left hpos, neg_neg, Real.exp_log (by positivity)]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [max_eq_right (le_of_not_ge hpos)] at h
    exact (lt_irrefl _ h).elim

/-- On blocks of small loss we use the square root to keep the threshold
tending to zero. The resulting error is summable on the dyadic scale. -/
def threshold (d : ℝ) (p : ℝ → ℝ) (R : ℝ) : ℝ :=
  Real.exp (-(d / 2) * max (Real.sqrt R) (loss (p R) R))

theorem threshold_limit {d : ℝ} (hd : 0 < d) (p : ℝ → ℝ) :
    Tendsto (threshold d p) atTop (𝓝 0) := by
  have hm : Tendsto (fun R : ℝ => max (Real.sqrt R) (loss (p R) R)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) Real.tendsto_sqrt_atTop
  have ha := hm.const_mul_atTop (show 0 < d / 2 by positivity)
  unfold threshold
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ha

def logTerm (p : ℝ → ℝ) (j : ℕ) : ℝ := loss (p (2 ^ j)) (2 ^ j) / 2 ^ j

theorem sum_logTerm {p : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (h : Summable (fun j : ℕ =>
      if Real.sqrt (2 ^ j) ≤ loss (p (2 ^ j)) (2 ^ j)
      then -Real.log (threshold d p (2 ^ j)) / 2 ^ j else 0)) :
    Summable (logTerm p) := by
  have hlt : Real.sqrt 2 / 2 < 1 := by
    rw [div_lt_iff₀ (by norm_num), one_mul, Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hg := summable_geometric_of_lt_one (by positivity) hlt
  have hn (j : ℕ) : 0 ≤ logTerm p j := by
    unfold logTerm
    exact div_nonneg (loss_nonneg _ _) (by positivity)
  refine Summable.of_nonneg_of_le hn (fun j => ?_) ((h.mul_left (2 / d)).add hg)
  change loss (p (2 ^ j)) (2 ^ j) / 2 ^ j ≤
    (2 / d) * (if Real.sqrt (2 ^ j) ≤ loss (p (2 ^ j)) (2 ^ j)
      then -Real.log (threshold d p (2 ^ j)) / 2 ^ j else 0) + (Real.sqrt 2 / 2) ^ j
  by_cases hj : Real.sqrt (2 ^ j) ≤ loss (p (2 ^ j)) (2 ^ j)
  · rw [if_pos hj, threshold, Real.log_exp, max_eq_right hj]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_of_eq
    field_simp
  · have hs : Real.sqrt (2 ^ j) = (Real.sqrt 2) ^ j := by
      have hz : (Real.sqrt 2 ^ j)^2 = (2:ℝ)^j := by
        rw [← pow_mul, Nat.mul_comm j, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [← hz, Real.sqrt_sq (by positivity)]
    rw [if_neg hj, mul_zero, zero_add, div_pow, ← hs]
    exact div_le_div_of_nonneg_right (le_of_not_ge hj) (by positivity)

/-- Exponentially small blocks give a uniform positive lower bound for
the summands in (22) on the dyadic tail. -/
theorem not_sum_logTerm {p : ℝ → ℝ} (hp : ∀ R, 0 ≤ p R)
    (h : ∀ᶠ R : ℝ in atTop, p R ≤ Real.exp (-1 * R)) : ¬ Summable (logTerm p) := by
  intro hsum
  have ht : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz := hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨j, hj, hR, hlt⟩ := ((ht.eventually h).and
    ((ht.eventually (eventually_ge_atTop (2 * Real.log 2))).and hz)).exists
  let R := (2 : ℝ) ^ j
  change p R ≤ Real.exp (-1 * R) at hj
  change 2 * Real.log 2 ≤ R at hR
  change loss (p R) R / R < 1 / 2 at hlt
  rw [neg_one_mul] at hj
  have hh := Real.log_le_log (add_pos_of_nonneg_of_pos (hp R) (Real.exp_pos (-R)))
    (show p R + Real.exp (-R) ≤ 2 * Real.exp (-R) by linarith only [hj])
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hh
  have h1 : R / 2 ≤ loss (p R) R := by
    rw [loss, Real.log_inv]
    exact le_max_of_le_left (by linarith only [hh, hR])
  rw [div_lt_iff₀ (show 0 < R by unfold R; positivity)] at hlt
  linarith only [h1, hlt]

private theorem loglog_step {x : ℝ} (hx : 1 < x) :
    Real.log (Real.log (x + 1)) - Real.log (Real.log x) ≤ 1 / (x * Real.log x) := by
  have hx' : 0 < x := by linarith
  have h₁ := Real.log_pos hx
  have h₂ := Real.log_pos (show 1 < x + 1 by linarith)
  have ha := Real.log_le_sub_one_of_pos (div_pos (show 0 < x + 1 by linarith) hx')
  rw [Real.log_div (by positivity) hx'.ne'] at ha
  rw [← Real.log_div h₂.ne' h₁.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h₂ h₁)).trans ?_
  rw [← div_div (1:ℝ), sub_le_iff_le_add, div_le_iff₀ h₁, add_mul, div_mul_cancel₀ _ h₁.ne']
  rw [add_div, div_self hx'.ne'] at ha
  linarith

/-- A sufficient rate in (22). The exponent divided by the radius tends to
zero. No positive uniform exponential rate is needed. -/
theorem not_sum_of_log_rate {p : ℝ → ℝ} (hp : ∀ R, 0 ≤ p R)
    (h : ∀ᶠ j : ℕ in atTop,
      p (2 ^ j) ≤ Real.exp (-(2 ^ j) / (j * Real.log j))) :
    ¬ Summable (logTerm p) := by
  intro hs
  let g := fun j : ℕ => logTerm p j + Real.log 2 * (1 / 2 : ℝ)^j
  have hg : Summable g := hs.add
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1:ℝ) / 2 < 1)).mul_left
      (Real.log 2))
  let H := fun j : ℕ => Real.log (Real.log j)
  have ht : Tendsto H atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hx : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : ∀ᶠ j : ℕ in atTop, H (j + 1) - H j ≤ g j := by
    filter_upwards [h, hx.eventually (eventually_gt_atTop 1),
      (Real.tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop 1)] with j hj h₁ h₂
    change 1 < (j:ℝ) at h₁
    change 1 ≤ Real.log (j:ℝ) at h₂
    let R := (2:ℝ)^j
    have hr : 0 < R := by unfold R; positivity
    have hv : 1 ≤ (j:ℝ) * Real.log j := one_le_mul_of_one_le_of_one_le h₁.le h₂
    have hc : Real.exp (-R) ≤ Real.exp (-R / (j * Real.log j)) := by
      rw [Real.exp_le_exp, neg_div]
      exact neg_le_neg (div_le_self hr.le hv)
    have hb := Real.log_le_log (add_pos_of_nonneg_of_pos (hp R) (Real.exp_pos (-R)))
      (show p R + Real.exp (-R) ≤ 2 * Real.exp (-R / (j * Real.log j)) by
        change p R ≤ Real.exp (-R / (j * Real.log j)) at hj
        linarith only [hj, hc])
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, neg_div] at hb
    have hL : R / (j * Real.log j) ≤ loss (p R) R + Real.log 2 := by
      rw [loss, Real.log_inv]
      linarith only [hb, le_max_left (-Real.log (p R + Real.exp (-R))) 0]
    unfold H g logTerm
    rw [Nat.cast_add, Nat.cast_one, div_pow, one_pow, ← mul_div_assoc, mul_one, ← add_div]
    refine (loglog_step h₁).trans ((le_div_iff₀ hr).mpr ?_)
    rw [div_mul_eq_mul_div, one_mul]
    exact hL
  obtain ⟨m, hm⟩ := eventually_atTop.1 he
  have hn (i : ℕ) : 0 ≤ g i := by
    unfold g logTerm
    have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    exact add_nonneg (div_nonneg (loss_nonneg _ _) (by positivity)) (mul_nonneg hl (by positivity))
  have hu (n : ℕ) (hmn : m ≤ n) : H n ≤ H m + ∑ j ∈ Finset.range n, g j := by
    induction n, hmn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hn i))
    | succ i hi ih =>
      rw [Finset.sum_range_succ]
      linarith only [hm i hi, ih]
  obtain ⟨n, hmn, hbig⟩ := ((eventually_ge_atTop m).and
    (ht.eventually (eventually_gt_atTop (H m + ∑' i, g i)))).exists
  exact (not_le_of_gt hbig) ((hu n hmn).trans (add_le_add le_rfl
    (hg.sum_le_tsum _ (fun i _ => hn i))))

end RiemannResearch.Analysis.UnitProbe.TwoPrime
