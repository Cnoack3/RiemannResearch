import RiemannResearch.Analysis.RunProgressions
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a progression without resonant leading frequencies

A nonzero frequency can resonate at most once in the stride family.
Apply this to each frequency and to the nonzero pairwise differences.
This selection is finite for each fixed slope and requires no lower
bound on the gaps between the frequencies.
-/

noncomputable section
open Filter

namespace RiemannResearch.Analysis.PrimeRuns

def phaseStep (v : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((stride v * x : ℝ) : ℂ) * Complex.I)

private theorem sqrt_two_independent (A B : ℚ)
    (h : (A : ℝ) + (B : ℝ) * Real.sqrt 2 = 0) : A = 0 ∧ B = 0 := by
  have hb : B = 0 := by
    by_contra hne
    have hb' : (B : ℝ) ≠ 0 := by exact_mod_cast hne
    apply irrational_sqrt_two
    refine ⟨-A / B, ?_⟩
    push_cast
    apply (div_eq_iff hb').mpr
    linarith only [h]
  rw [hb, Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨by exact_mod_cast h, hb⟩

/-- Distinct strides have irrational ratios. -/
theorem stride_int_unique {v w : ℕ} {a b : ℤ} (ha : a ≠ 0)
    (h : (a : ℝ) * stride v = (b : ℝ) * stride w) : v = w := by
  let A : ℚ := (a : ℚ) * 2 ^ (v + 1)
  let B : ℚ := (b : ℚ) * 2 ^ (w + 1)
  let V : ℚ := (v : ℚ) + 2
  let W : ℚ := (w : ℚ) + 2
  have hA : A ≠ 0 := mul_ne_zero (show (a : ℚ) ≠ 0 by exact_mod_cast ha)
    (pow_ne_zero _ (by norm_num))
  have hV : 0 < V := by unfold V; positivity
  have hW : 0 < W := by unfold W; positivity
  have he : ((A - B : ℚ) : ℝ) + ((A / V - B / W : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    unfold stride at h
    dsimp only [A,B,V,W]
    push_cast
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  obtain ⟨h₁,h₂⟩ := sqrt_two_independent _ _ he
  rw [sub_eq_zero] at h₁ h₂
  rw [← h₁] at h₂
  have hWV : W = V := mul_left_cancel₀ hA ((div_eq_div_iff hV.ne' hW.ne').mp h₂)
  have hwv : (w : ℚ) = (v : ℚ) := add_right_cancel hWV
  exact_mod_cast hwv.symm

private theorem phaseStep_one_integer {v : ℕ} {x : ℝ} (h : phaseStep v x = 1) :
    ∃ m : ℤ, stride v * x = (m : ℝ) * (2 * Real.pi) := by
  rw [phaseStep, Complex.exp_eq_one_iff] at h
  obtain ⟨m,hm⟩ := h
  refine ⟨m,?_⟩
  have him := congrArg Complex.im hm
  simp [Complex.mul_im,Complex.mul_re] at him
  linarith only [him]

/-- One nonzero frequency excludes at most one valuation. -/
theorem phaseStep_one_unique {x : ℝ} (hx : x ≠ 0) {v w : ℕ}
    (hv : phaseStep v x = 1) (hw : phaseStep w x = 1) : v = w := by
  obtain ⟨m,hm⟩ := phaseStep_one_integer hv
  obtain ⟨n,hn⟩ := phaseStep_one_integer hw
  have hn' : n ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, zero_mul] at hn
    exact (mul_ne_zero (stride_pos w).ne' hx) hn
  apply stride_int_unique (b := m) hn'
  apply mul_right_cancel₀ hx
  rw [mul_assoc,hm,mul_assoc,hn]
  ring

theorem eventually_phaseStep_ne_one {x : ℝ} (hx : x ≠ 0) :
    ∀ᶠ v : ℕ in atTop, phaseStep v x ≠ 1 := by
  by_cases h : ∃ w : ℕ, phaseStep w x = 1
  · obtain ⟨w,hw⟩ := h
    filter_upwards [eventually_gt_atTop w] with v hv
    exact fun he => hv.ne (phaseStep_one_unique hx hw he)
  · exact Filter.Eventually.of_forall fun v hv => h ⟨v,hv⟩

theorem phaseStep_sub (v : ℕ) (x y : ℝ) :
    phaseStep v (x-y) = phaseStep v x / phaseStep v y := by
  unfold phaseStep
  rw [mul_sub,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem phaseStep_add (v : ℕ) (x y : ℝ) :
    phaseStep v (x+y) = phaseStep v x * phaseStep v y := by
  unfold phaseStep
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- For positive frequencies the pairwise sums also exclude only finitely
many strides, including the sums on the diagonal. -/
theorem eventually_no_inverse {ι : Type*} [Finite ι] (ω : ι → ℝ) (hp : ∀ i, 0 < ω i) :
    ∀ᶠ v : ℕ in atTop, ∀ i j, phaseStep v (ω i) * phaseStep v (ω j) ≠ 1 := by
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  filter_upwards [eventually_phaseStep_ne_one (add_pos (hp i) (hp j)).ne'] with v hv
  rwa [phaseStep_add] at hv

/-- Every sufficiently large valuation separates the given phases and
keeps every phase distinct from the constant term. -/
theorem eventually_nonresonant {ι : Type*} [Finite ι] (ω : ι → ℝ)
    (hω : Function.Injective ω) (hn : ∀ i, ω i ≠ 0) :
    ∀ᶠ v : ℕ in atTop, (∀ i, phaseStep v (ω i) ≠ 1) ∧
      Function.Injective (fun i => phaseStep v (ω i)) := by
  have hz : ∀ᶠ v : ℕ in atTop, ∀ i, phaseStep v (ω i) ≠ 1 :=
    Filter.eventually_all.mpr (fun i => eventually_phaseStep_ne_one (hn i))
  have hp : ∀ᶠ v : ℕ in atTop, ∀ i j, phaseStep v (ω i) = phaseStep v (ω j) → i = j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    have hne : ω i - ω j ≠ 0 := sub_ne_zero.mpr (fun he => hij (hω he))
    filter_upwards [eventually_phaseStep_ne_one hne] with v hv he
    apply False.elim
    apply hv
    rw [phaseStep_sub,he]
    exact div_self (Complex.exp_ne_zero _)
  filter_upwards [hz,hp] with v hv hh
  exact ⟨hv,fun i j he => hh i j he⟩

#print axioms stride_int_unique
#print axioms eventually_nonresonant
#print axioms eventually_no_inverse

end RiemannResearch.Analysis.PrimeRuns
