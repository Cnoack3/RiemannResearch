import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted collision energy

A dyadic test for repeated ordinates, motivated by pp. 6, 11 and 31 of
*Prime powers, zeta ordinates and the twin-prime surplus* (27 December 2026).
Indices represent occurrences, so distinct indices can have the same height.
The argument needs only summable positive weights. It does not assume or prove
a zero limit for the particular sequence of zeta ordinates.
-/

open Filter
open scoped Topology

noncomputable section
namespace RiemannResearch.Analysis.WeightedCollision

/-- Squared sinc at dyadic bandwidth, with value one at zero. -/
def kernel (r : ℕ) (x : ℝ) : ℝ := Real.sinc ((2 : ℝ) ^ r * x) ^ 2

@[simp] theorem kernel_zero (r : ℕ) : kernel r 0 = 1 := by
  simp [kernel]

theorem kernel_nonneg (r : ℕ) (x : ℝ) : 0 ≤ kernel r x := sq_nonneg _

theorem kernel_le_one (r : ℕ) (x : ℝ) : kernel r x ≤ 1 := by
  unfold kernel
  simpa only [sq_abs, one_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one ((2 : ℝ) ^ r * x)) 2

private theorem sinc_double (x : ℝ) : Real.sinc (2 * x) = Real.sinc x * Real.cos x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hx), Real.sin_two_mul,
    Real.sinc_of_ne_zero hx, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem kernel_step (r : ℕ) (x : ℝ) :
    kernel (r + 1) x = kernel r x * Real.cos ((2 : ℝ) ^ r * x) ^ 2 := by
  unfold kernel
  rw [pow_succ' (2 : ℝ) r, mul_assoc, sinc_double, mul_pow]

theorem kernel_antitone (x : ℝ) : Antitone (fun r => kernel r x) := by
  apply antitone_nat_of_succ_le
  intro r
  rw [kernel_step]
  apply mul_le_of_le_one_right (kernel_nonneg _ _)
  linarith [Real.sin_sq_add_cos_sq ((2 : ℝ) ^ r * x), sq_nonneg (Real.sin ((2 : ℝ) ^ r * x))]

theorem kernel_tendsto {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun r => kernel r x) atTop (𝓝 0) := by
  have hp : Tendsto (fun r : ℕ => (2 : ℝ) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hu : Tendsto (fun r : ℕ => (((2 : ℝ) ^ r)⁻¹ * |x|⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_inv_atTop_zero.comp hp).mul_const |x|⁻¹).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun r => kernel_nonneg r x) ?_
  intro r
  have hpos : 0 < (2 : ℝ) ^ r := pow_pos (by norm_num) _
  change Real.sinc ((2 : ℝ) ^ r * x) ^ 2 ≤ (((2 : ℝ) ^ r)⁻¹ * |x|⁻¹) ^ 2
  rw [Real.sinc_of_ne_zero (mul_ne_zero hpos.ne' hx), ← sq_abs, abs_div,
    abs_mul, abs_of_pos hpos, div_eq_mul_inv, mul_inv_rev]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_comm (((2 : ℝ) ^ r)⁻¹) |x|⁻¹]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)

variable {ι : Type*}

open Classical in
/-- A single ordered pair. Only the index diagonal is deleted. -/
def term (γ w : ι → ℝ) (r : ℕ) (p : ι × ι) : ℝ :=
  if p.1 = p.2 then 0 else w p.1 * w p.2 * kernel r (γ p.1 - γ p.2)

/-- The total energy at bandwidth 2^r. -/
def energy (γ w : ι → ℝ) (r : ℕ) : ℝ := ∑' p, term γ w r p

open Classical in
/-- The mass from coincident distinct occurrences. -/
def collisions (γ w : ι → ℝ) : ℝ :=
  ∑' p : ι × ι, if p.1 ≠ p.2 ∧ γ p.1 = γ p.2 then w p.1 * w p.2 else 0

variable {γ w : ι → ℝ}

theorem term_nonneg (γ : ι → ℝ) (hw : ∀ i, 0 < w i) (r : ℕ) (p : ι × ι) :
    0 ≤ term γ w r p := by
  unfold term
  split
  · exact le_rfl
  · exact mul_nonneg (mul_pos (hw _) (hw _)).le (kernel_nonneg _ _)

theorem term_bound (γ : ι → ℝ) (hw : ∀ i, 0 < w i) (r : ℕ) (p : ι × ι) :
    ‖term γ w r p‖ ≤ w p.1 * w p.2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg γ hw r p)]
  unfold term
  split
  · exact (mul_pos (hw _) (hw _)).le
  · exact mul_le_of_le_one_right (mul_pos (hw _) (hw _)).le (kernel_le_one _ _)

theorem summable_term (γ : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : Summable w) (r : ℕ) :
    Summable (term γ w r) := by
  have hn : 0 ≤ w := fun i => (hw i).le
  exact (hs.mul_of_nonneg hs hn hn).of_norm_bounded (term_bound γ hw r)

theorem energy_nonneg (γ : ι → ℝ) (hw : ∀ i, 0 < w i) (r : ℕ) :
    0 ≤ energy γ w r :=
  tsum_nonneg (term_nonneg γ hw r)

theorem energy_antitone (γ : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : Summable w) :
    Antitone (energy γ w) := by
  intro a b hab
  refine (summable_term γ hw hs b).tsum_le_tsum ?_ (summable_term γ hw hs a)
  intro p
  unfold term
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (kernel_antitone _ hab) (mul_pos (hw _) (hw _)).le

theorem energy_limit (γ : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : Summable w) :
    Tendsto (energy γ w) atTop (𝓝 (collisions γ w)) := by
  have hn : 0 ≤ w := fun i => (hw i).le
  unfold energy collisions
  refine tendsto_tsum_of_dominated_convergence (hs.mul_of_nonneg hs hn hn) ?_
    (Eventually.of_forall (term_bound γ hw))
  intro p
  by_cases he : p.1 = p.2
  · simp [term, he]
  by_cases hg : γ p.1 = γ p.2
  · simp [term, he, hg]
  simpa [term, he, hg] using
    (kernel_tendsto (sub_ne_zero.mpr hg)).const_mul (w p.1 * w p.2)

/-- Both orders of a coincident pair give a scale-independent obstruction. -/
theorem repeated_lower (hw : ∀ i, 0 < w i) (hs : Summable w)
    {i j : ι} (hij : i ≠ j) (he : γ i = γ j) (r : ℕ) :
    2 * (w i * w j) ≤ energy γ w r := by
  classical
  have hp : (i, j) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
  have hb := (summable_term γ hw hs r).sum_le_tsum {(i, j), (j, i)}
    (fun p _ => term_nonneg γ hw r p)
  rw [Finset.sum_insert (by simpa using hp : (i, j) ∉ ({(j, i)} : Finset (ι × ι))),
    Finset.sum_singleton] at hb
  rw [two_mul]
  simpa [term, hij, Ne.symm hij, he, mul_comm, energy] using hb

/-- All occurrences have different heights iff this one weighted energy goes to zero. -/
theorem simple_iff (γ : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : Summable w) :
    Function.Injective γ ↔ Tendsto (energy γ w) atTop (𝓝 0) := by
  constructor
  · intro h
    have hc : collisions γ w = 0 := by
      unfold collisions
      trans ∑' _p : ι × ι, (0 : ℝ)
      · apply tsum_congr
        intro p
        exact if_neg (fun hp => hp.1 (h hp.2))
      · simp
    rw [← hc]
    exact energy_limit γ hw hs
  · intro ht i j he
    by_contra hij
    have hle := ge_of_tendsto ht (Eventually.of_forall (repeated_lower hw hs hij he))
    exact (not_lt_of_ge hle) (mul_pos (by norm_num) (mul_pos (hw i) (hw j)))

end RiemannResearch.Analysis.WeightedCollision
/-! A positive, band-limited weight for the collision test on the whole line. -/


namespace RiemannResearch.Analysis.WeightedCollision

open Real

/-- Two translated squared sinc functions with no common zero. -/
def weight (t : ℝ) : ℝ := sinc t ^ 2 + sinc (t - π / 2) ^ 2

private theorem sinc_sin (t : ℝ) : t ^ 2 * sinc t ^ 2 = sin t ^ 2 := by
  rw [← mul_pow]
  by_cases ht : t = 0
  · simp [ht]
  rw [sinc_of_ne_zero ht, mul_comm t, div_mul_cancel₀ _ ht]

private theorem scaled_sinc_lower {t R : ℝ} (ht : |t| ≤ R) :
    sin t ^ 2 ≤ R ^ 2 * sinc t ^ 2 := by
  rw [← sinc_sin]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2) (sq_nonneg _)

/-- An explicit lower bound valid even at zeros of either sinc factor. -/
theorem weight_lower {t R : ℝ} (ht : |t| ≤ R) :
    1 / (R + π / 2) ^ 2 ≤ weight t := by
  have hr : 0 ≤ R := (abs_nonneg _).trans ht
  have ha : 0 < π / 2 := by positivity
  have h1 := scaled_sinc_lower (ht.trans (le_add_of_nonneg_right ha.le))
  have hd : |t - π / 2| ≤ |t| + |π / 2| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le t 0 (π / 2)
  have h2 := scaled_sinc_lower (hd.trans (add_le_add ht (abs_of_pos ha).le))
  rw [sin_sub_pi_div_two, neg_sq] at h2
  rw [div_le_iff₀ (by positivity), mul_comm, weight, mul_add]
  exact (sin_sq_add_cos_sq t).symm.le.trans (add_le_add h1 h2)

theorem weight_pos (t : ℝ) : 0 < weight t := by
  exact lt_of_lt_of_le (by positivity) (weight_lower (le_refl |t|))

private theorem scaled_sinc_upper (t : ℝ) : (1 + t ^ 2) * sinc t ^ 2 ≤ 2 := by
  rw [add_mul, one_mul, sinc_sin]
  have h1 : sinc t ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one t) 2
  linarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]

private theorem scaled_shift_upper (t b : ℝ) :
    (1 + t ^ 2) * sinc (t - b) ^ 2 ≤ 4 * (1 + b ^ 2) := by
  have hd : 1 + t ^ 2 ≤ 2 * (1 + b ^ 2) * (1 + (t - b) ^ 2) := by
    linarith only [sq_nonneg (t - 2 * b), sq_nonneg (b * (t - b))]
  calc
    _ ≤ 2 * (1 + b ^ 2) * (1 + (t - b) ^ 2) * sinc (t - b) ^ 2 :=
      mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = 2 * (1 + b ^ 2) * ((1 + (t - b) ^ 2) * sinc (t - b) ^ 2) := mul_assoc _ _ _
    _ ≤ 2 * (1 + b ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left (scaled_sinc_upper _) (by positivity)
    _ = _ := by ring

theorem weight_upper (t : ℝ) :
    weight t ≤ (2 + 4 * (1 + (π / 2) ^ 2)) * (1 + t ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, weight, mul_add]
  exact add_le_add (scaled_sinc_upper _) (scaled_shift_upper _ _)

/-- Only the usual order-one summability condition on zero ordinates is needed. -/
theorem weight_summable {ι : Type*} {γ : ι → ℝ}
    (hs : Summable (fun i => (1 + γ i ^ 2)⁻¹)) :
    Summable (fun i => weight (γ i)) := by
  refine (hs.mul_left (2 + 4 * (1 + (π / 2) ^ 2))).of_norm_bounded ?_
  intro i
  rw [Real.norm_eq_abs, abs_of_pos (weight_pos _)]
  exact weight_upper _

end RiemannResearch.Analysis.WeightedCollision

namespace RiemannResearch.Analysis.WeightedCollision

theorem interval_injective {ι : Type*} {γ : ι → ℝ}
    (hs : Summable (fun i => (1 + γ i ^ 2)⁻¹)) {R : ℝ} {r : ℕ}
    (hb : energy γ (fun i => weight (γ i)) r < 2 * (1 / (R + Real.pi / 2) ^ 2) ^ 2) :
    Set.InjOn γ {i | |γ i| ≤ R} := by
  intro i hi j hj he
  by_contra hij
  have hl := repeated_lower (fun n => weight_pos (γ n)) (weight_summable hs) hij he r
  apply (not_le_of_gt hb)
  rw [sq (1 / (R + Real.pi / 2) ^ 2)]
  have hi' : |γ i| ≤ R := hi
  have hj' : |γ j| ≤ R := hj
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (weight_lower hi') (weight_lower hj')
    (by positivity) (weight_pos _).le) (by norm_num)) hl

end RiemannResearch.Analysis.WeightedCollision
