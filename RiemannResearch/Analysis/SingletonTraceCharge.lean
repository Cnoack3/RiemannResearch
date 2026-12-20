import RiemannResearch.Analysis.SingletonProfile
import RiemannResearch.Analysis.HardyZPackedScore

/-! # An alternative route via the dyadic zero matrix

This does not call a pair correlation theorem. The arithmetic lower bound
is for the actual finite zero matrix before any multiplicity estimate.
A second, finite inequality budgets the truncation loss at the two ends of
each consecutive gap. Identifying these edge charges with the arithmetic
matrix is a separate step, discussed in SINGLETON_WINDOWS_20261220.md.
-/
noncomputable section
open Filter Zeta23 Zeta23.ThmD Zeta23.Assembly Real
namespace RiemannResearch.Analysis.SingletonOverlap

theorem seven_eighths : (569339/1000000 : ℝ) < HD (7/8) := by
  let x := theta (7/8)
  have hx : 0 < x := theta_pos (by norm_num)
  have h2 : x^2 = 49/128 := by
    unfold x theta
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hb : Real.sqrt 2 * x = 7/8 := by
    unfold x theta
    field_simp
  have he : x = (7/16) * Real.sqrt 2 := by
    unfold x theta
    field_simp
    <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hl : x*(1-49/128/6+(49/128)^2/120-(49/128)^3/5040) ≤ Real.sin x := by
    rw [← h2]
    linarith only [lower7 x hx.le]
  have hu : Real.cos x ≤ 1-49/128/2+(49/128)^2/24-(49/128)^3/720+(49/128)^4/40320 := by
    rw [← h2]
    linarith only [lower8 x hx.le]
  have hl' := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg 2)
  rw [← mul_assoc, hb] at hl'
  have hs : 0 < Real.sqrt 2 * Real.sin x := by linarith only [hl']
  unfold HD cStar
  rw [one_div, inv_div]
  apply (lt_sub_comm).mpr
  rw [div_lt_iff₀ hs]
  change Real.cos x + x * Real.sin x < (2 - 569339 / 1000000) * (Real.sqrt 2 * Real.sin x)
  have hid : x * Real.sin x = 7/16 * (Real.sqrt 2 * Real.sin x) := by
    rw [← mul_assoc, ← he]
  rw [hid]
  linarith only [hl',hu]

def score (T : ℝ) := zeroScore zetaZeroConfig ((paramsOf stdProfile (7/8)).atD T) T

/-- This estimate concerns actual zeros and needs no external limit assumption. -/
theorem actual_score_lower :
    ∀ᶠ T : ℝ in atTop, (569339/1000000) * (Ncount T (2*T) : ℝ) ≤ score T := by
  let P := paramsOf stdProfile (7/8)
  have hP : P.Valid := paramsOf_valid taperProfile_stdProfile (by norm_num) (by norm_num)
  obtain ⟨U,hU⟩ := CriticalSignDetector.arithmetic_score zetaZeroConfig paperInputs_zeta
    P hP (show (7/8:ℝ) < 1 by norm_num) (HD (7/8) - 569339/1000000)
    (sub_pos.mpr seven_eighths)
  filter_upwards [eventually_ge_atTop U] with T ht
  have H : (HD (7/8) - (HD (7/8) - 569339/1000000)) * (Ncount T (2*T) : ℝ) ≤ score T := hU T ht
  rwa [sub_sub_cancel] at H

/-- A real inner product u after truncating two unit vectors is at least
their full inner product z minus half their combined squared norm deficit.
The available charge is quadratic up to 1/2 and linear beyond. -/
def charge (z : ℝ) := if z ≤ 1/2 then z^2 else z - 1/4

theorem truncated_charge {u z d : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (h : z ≤ u + d) : charge z ≤ u^2 + d := by
  unfold charge
  split
  · rename_i h₁
    nlinarith only [sq_nonneg (u-z), mul_le_mul_of_nonneg_left h hz,
      mul_le_mul_of_nonneg_right h₁ hd]
  · nlinarith only [h, sq_nonneg (u-1/2)]

/-- Place the labels in cyclic order and give the last edge zero weight.
Each vertex can pay a half deficit to each incident edge, in each orientation.
Here D is the squared norm deficit, u the retained inner product, z any
nonnegative lower bound on the full inner product and w the overlap. -/
theorem cycle_charge {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (D u z w : ι → ℝ) (hd : ∀ i, 0 ≤ D i) (hz : ∀ i, 0 ≤ z i)
    (hf : ∀ i, z i ≤ u i + (D i + D (σ i))/2)
    (hw : ∀ i, 3/4 * w i ≤ charge (z i)) :
    (∑ i, (4 * (1-D i) - (1-D i)^2 - 2 - 2 * u i^2)) + 3/2 * ∑ i, w i ≤
      (Fintype.card ι : ℝ) := by
  have hs : (∑ i, D (σ i)) = ∑ i, D i := Equiv.sum_comp σ D
  have hb : (∑ i, ((4 * (1-D i) - (1-D i)^2 - 2 - 2 * u i^2) + 3/2 * w i)) ≤
      ∑ i, (1 + D (σ i) - D i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have ht := truncated_charge (hz i) (div_nonneg (add_nonneg (hd i) (hd (σ i)))
      (by norm_num : (0:ℝ) ≤ 2)) (hf i)
    linarith only [sq_nonneg (D i), hw i,ht]
  have he : (∑ i, (1 + D (σ i) - D i)) = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, add_sub_cancel_right]
    simp
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  exact hb

/-- A finite comparison target. The extra error is kept explicit. -/
theorem transfer_score {T S E : ℝ}
    (ha : 569339/1000000 * (Ncount T (2*T) : ℝ) ≤ score T)
    (hb : score T + 3/4 * ((Ncount T (2*T) : ℝ) - S) ≤ (Ncount T (2*T) : ℝ) + E) :
    319339/750000 * (Ncount T (2*T) : ℝ) - 4/3 * E ≤ S := by
  linarith

end RiemannResearch.Analysis.SingletonOverlap
