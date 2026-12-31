import RiemannResearch.Analysis.MellinSamplePoles
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp

/-!
# Clearing the double poles of the Poisson derivative

Source: *Mellin sampling at zeta ordinates*, p. 3. The multiplicity of
a nearby point is retained, removing only the factor corresponding to
the individual summand before taking the locally uniform series.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleOscillation
open MellinSampleDecay

variable {ι : Type*} {A : ι → ℝ} {S : Finset ι}

def denom (a : ℝ) (z : ℂ) : ℂ := 1 + (z - a)^2

def clearing (A : ι → ℝ) (S : Finset ι) (z : ℂ) :=
  ∏ i ∈ S, (denom (A i) z)^2 / (64:ℂ)^4

theorem clearing_diff (A : ι → ℝ) (S : Finset ι) : Differentiable ℂ (clearing A S) := by
  unfold clearing denom
  fun_prop

theorem clearing_bound (hs : ∀ i ∈ S, |A i| ≤ 32) {z : ℂ} (hz : ‖z‖ ≤ 17) :
    ‖clearing A S z‖ ≤ 1 := by
  rw [clearing, norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i hi
  have ht := norm_sub_le z (A i : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at ht
  have h : ‖denom (A i) z‖ ≤ 2500 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    nlinarith [norm_nonneg (z - A i), hs i hi]
  rw [norm_div, norm_pow, norm_pow, Complex.norm_ofNat]
  exact (div_le_one (by positivity)).mpr
    ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num))


variable [DecidableEq ι]

def factor (A : ι → ℝ) (S : Finset ι) (i : ι) (z : ℂ) :=
  if i ∈ S then (64:ℂ)^2 else denom (A i) z

def term (A : ι → ℝ) (S : Finset ι) (i : ι) (z : ℂ) :=
  clearing A (S.erase i) z * (-(2*(z - A i)) / (Real.pi * (factor A S i z)^2))

theorem factor_lower (hs : ∀ i, i ∈ S ↔ |A i| ≤ 32) (i : ι) {z : ℂ} (hz : ‖z‖ ≤ 17) :
    ‖z - A i‖ ≤ ‖factor A S i z‖ ∧ 1 + (A i)^2 ≤ 20 * ‖factor A S i z‖ := by
  have ht := norm_sub_le z (A i : ℂ)
  have hu := norm_sub_norm_le (A i : ℂ) z
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at hu
  rw [Complex.norm_real, Real.norm_eq_abs] at ht
  unfold factor
  split
  next hi =>
    have hn := (hs i).mp hi
    have h' := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs] at h'
    rw [norm_pow, Complex.norm_ofNat]
    constructor <;> linarith
  next hi =>
    have hn := not_le.mp (mt (hs i).mpr hi)
    have hm := norm_sub_norm_le ((z - A i)^2) (-1)
    rw [sub_neg_eq_add, add_comm, norm_pow, norm_neg, norm_one] at hm
    have he := pow_le_pow_left₀ (abs_nonneg (A i))
      (show |A i| ≤ 3 * ‖z - A i‖ by linarith) 2
    rw [sq_abs] at he
    unfold denom
    constructor <;> nlinarith [show 15 ≤ ‖z - A i‖ by linarith]

theorem term_bound (hs : ∀ i, i ∈ S ↔ |A i| ≤ 32) (i : ι) {z : ℂ} (hz : ‖z‖ ≤ 17) :
    ‖term A S i z‖ ≤ 40 * atom (A i) 0 := by
  have hq := clearing_bound (S := S.erase i)
    (A := A) (fun j hj => (hs j).mp (Finset.mem_of_mem_erase hj)) hz
  obtain ⟨h₁,h₂⟩ := factor_lower hs i hz
  have hp : 0 < ‖factor A S i z‖ := by nlinarith [sq_nonneg (A i)]
  rw [term, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hq).trans
  rw [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_pow, atom, zero_sub, neg_sq]
  have h := mul_le_mul h₁ h₂ (by positivity) (norm_nonneg _)
  field_simp
  linarith

def cleared (A : ι → ℝ) (S : Finset ι) (z : ℂ) := ∑' i, term A S i z


theorem cleared_diff (hs : ∀ i, i ∈ S ↔ |A i| ≤ 32)
    (ha : Summable (fun i => atom (A i) 0)) :
    DifferentiableOn ℂ (cleared A S) (closedBall 0 16) := by
  have hb : closedBall (0:ℂ) 16 ⊆ ball 0 17 := closedBall_subset_ball (by norm_num)
  refine DifferentiableOn.mono ?_ hb
  refine Complex.differentiableOn_tsum_of_summable_norm (F := term A S)
    (ha.mul_left 40) ?_ isOpen_ball ?_
  · intro i
    have hd : Differentiable ℂ (factor A S i) := by
      unfold factor denom
      by_cases h : i ∈ S <;> simp only [h, if_true, if_false] <;> fun_prop
    unfold term
    apply (clearing_diff A (S.erase i)).differentiableOn.mul
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) ?_
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hp : 0 < ‖factor A S i z‖ := by
      nlinarith [(factor_lower hs i hz.le).2, sq_nonneg (A i)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      (pow_ne_zero _ (norm_pos_iff.mp hp))
  · intro i w hw
    rw [mem_ball, dist_zero_right] at hw
    exact term_bound hs i hw.le

theorem cleared_real (A : ι → ℝ) (S : Finset ι) (x : ℝ) :
    cleared A S x = clearing A S x * (gradient A x : ℂ) := by
  rw [cleared, gradient, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have h : denom (A i) x ≠ 0 := by
    have h' : (1 + (x - A i)^2) ≠ 0 := by positivity
    simpa [denom] using Complex.ofReal_ne_zero.mpr h'
  rw [term, factor, first]
  push_cast
  by_cases hi : i ∈ S
  · rw [if_pos hi, clearing, clearing, ← Finset.mul_prod_erase S _ hi]
    unfold denom at *
    field_simp
    <;> ring
  · rw [if_neg hi, Finset.erase_eq_of_notMem hi]
    rfl


/-- Remaining deterministic lower bound on the pole-cleared function. -/
def PoleLower (C : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) [DecidableEq ι] (A : ι → ℝ) (S : Finset ι),
    Summable (fun i => atom (A i) 0) → potential A 0 ≤ cutoff L →
    (∀ i, i ∈ S ↔ |A i| ≤ 32) → (S.card : ℝ) ≤ 4100 * cutoff L →
    (∃ i, |A i| ≤ 2) → ∃ z : ℂ, ‖z‖ ≤ 5 ∧ Real.exp (-C * cutoff L) ≤ ‖cleared A S z‖

theorem PoleLower.witness {C : ℝ} (hl : PoleLower C) (hc : 40 ≤ C) : PoleWitness C := by
  classical
  filter_upwards [hl] with L hL ι A S ha hk hs hcard hn
  obtain ⟨z,hz,hlo⟩ := hL ι A S ha hk hs hcard hn
  refine ⟨cleared A S, z, cleared_diff hs ha, ?_, hz, hlo, ?_⟩
  · intro w hw
    have h (i : ι) : ‖term A S i w‖ ≤ 40 * atom (A i) 0 := term_bound hs i (by linarith)
    have hs' := ha.mul_left (40 : ℝ)
    have hi : Summable (fun i => term A S i w) := .of_norm_bounded hs' h
    refine (norm_tsum_le_tsum_norm hi.norm).trans ((hi.norm.tsum_le_tsum h hs').trans ?_)
    rw [tsum_mul_left]
    exact mul_le_mul hc hk
      (tsum_nonneg (fun i => by unfold atom; positivity)) (by linarith)
  · intro x hx
    rw [cleared_real, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (clearing_bound
      (fun i hi => (hs i).mp hi) ?_)).trans hx.2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1]
    linarith [hx.1.2]

end RiemannResearch.Analysis.MellinSampleOscillation
