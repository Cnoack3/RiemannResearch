import RiemannResearch.RH.NymanClippedPairTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Estimating the omitted Nyman tail from a finite dyadic shell

Apply the aligned period bounds at two cutoffs of the same trial. Eliminating
the unknown period mean gives two finite-prefix certificates for the full error.
-/
noncomputable section
open Set MeasureTheory
open RiemannResearch.RH.Pareto.PrimePowerSchur
namespace RiemannResearch.RH.Burnol.ContinuousNyman.PairTail

private def lowerFactor (n : ℝ) := 1 - 1 / (2*n+1)^2
private def upperFactor (n : ℝ) := 1 + 1 / (2*n*(n+1))

private theorem factor_bounds {n : ℝ} (hn : 1 ≤ n) :
    8/9 ≤ lowerFactor n ∧ lowerFactor n ≤ 1 ∧
    1 ≤ upperFactor n ∧ upperFactor n ≤ 5/4 := by
  have hn' : 0 < n := by linarith
  unfold lowerFactor upperFactor
  have h₁ : 1 / (2*n+1)^2 ≤ (1 : ℝ)/9 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith [mul_nonneg (by linarith : 0 ≤ n-1) (by linarith : 0 ≤ n+1)]
  have h₂ : 1 / (2*n*(n+1)) ≤ (1 : ℝ)/4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith [mul_nonneg (by linarith : 0 ≤ n-1) (by linarith : 0 ≤ n+1)]
  have h₃ : 0 ≤ 1 / (2*n+1)^2 := by positivity
  have h₄ : 0 ≤ 1 / (2*n*(n+1)) := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)

private theorem scaled_tail {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1) (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z)
    (hb : reflectionSum S a c = 0) :
    let T := (n : ℝ)*Q
    let m := ((∫ x in (0 : ℝ)..Q, reciprocalTrialLoss S a c x) / Q) / T
    lowerFactor n * m ≤ energy S a c - headLoss S a c T ∧
    energy S a c - headLoss S a c T ≤ upperFactor n * m := by
  have h := aligned_period_error S a c hQ hn ha hp hb
  have hq : (0 : ℝ) < Q := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  dsimp only at h ⊢
  have e₁ : 1 - (Q : ℝ)^2/(2*((n : ℝ)*Q)+Q)^2 = lowerFactor n := by
    unfold lowerFactor
    field_simp (disch := positivity) <;> ring
  have e₂ : 1 + (Q : ℝ)^2/(2*((n : ℝ)*Q)*((n : ℝ)*Q+Q)) = upperFactor n := by
    unfold upperFactor
    field_simp (disch := positivity) <;> ring
  rwa [e₁, e₂] at h

/-- Given just the observed losses through T and 2T, bound the remaining
tail by explicit multiples of their difference. T is any positive integer
multiple of the period and the coefficients satisfy reflection balance. -/
theorem dyadic_shell_tail_bounds {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n)
    (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1) (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z)
    (hb : reflectionSum S a c = 0) :
    let t := (n : ℝ)*Q
    let shell := headLoss S a c (2*t) - headLoss S a c t
    let l := 1 - 1/(4*(n : ℝ)+1)^2
    let u := 1 + 1/(4*(n : ℝ)*(2*n+1))
    l*shell / (2*(1+1/(2*(n : ℝ)*(n+1)))-l) ≤ energy S a c - headLoss S a c (2*t) ∧
    energy S a c - headLoss S a c (2*t) ≤ u*shell / (2*(1-1/(2*(n : ℝ)+1)^2)-u) := by
  let t := (n : ℝ)*Q
  let m := ((∫ x in (0 : ℝ)..Q, reciprocalTrialLoss S a c x) / Q) / t
  let x := energy S a c - headLoss S a c t
  let y := energy S a c - headLoss S a c (2*t)
  have h₁ : lowerFactor n*m ≤ x ∧ x ≤ upperFactor n*m :=
    scaled_tail S a c hQ hn ha hp hb
  have h₂ := scaled_tail S a c hQ (n := 2*n) (by omega) ha hp hb
  dsimp only at h₂
  push_cast at h₂
  rw [show 2*(n : ℝ)*Q = 2*t by dsimp [t]; ring] at h₂
  have hm (v : ℝ) : v/(2*t) = (v/t)/2 := by ring
  rw [hm] at h₂
  change lowerFactor (2*(n : ℝ))*(m/2) ≤ y ∧ y ≤ upperFactor (2*(n : ℝ))*(m/2) at h₂
  have n₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have b₁ := factor_bounds n₁
  have b₂ := factor_bounds (n := 2*(n : ℝ)) (by linarith)
  have d₁ : 0 < 2*upperFactor n - lowerFactor (2*(n : ℝ)) := by linarith only [b₁.2.2.1,b₂.2.1]
  have d₂ : 0 < 2*lowerFactor n - upperFactor (2*(n : ℝ)) := by linarith only [b₁.1,b₂.2.2.2]
  have hx : headLoss S a c (2*t) - headLoss S a c t = x-y := by dsimp [x,y]; ring
  have lo : lowerFactor (2*(n : ℝ))*(x-y)/(2*upperFactor n-lowerFactor (2*(n : ℝ))) ≤ y := by
    apply (div_le_iff₀ d₁).2
    have h₃ := mul_le_mul_of_nonneg_left h₁.2 (by linarith only [b₂.1] : 0 ≤ lowerFactor (2*(n : ℝ)))
    have h₄ := mul_le_mul_of_nonneg_left h₂.1 (by linarith only [b₁.2.2.1] : 0 ≤ 2*upperFactor n)
    linarith only [h₃,h₄]
  have hi : y ≤ upperFactor (2*(n : ℝ))*(x-y)/(2*lowerFactor n-upperFactor (2*(n : ℝ))) := by
    apply (le_div_iff₀ d₂).2
    have h₃ := mul_le_mul_of_nonneg_left h₁.1 (by linarith only [b₂.2.2.1] : 0 ≤ upperFactor (2*(n : ℝ)))
    have h₄ := mul_le_mul_of_nonneg_left h₂.2 (by linarith only [b₁.1] : 0 ≤ 2*lowerFactor n)
    linarith only [h₃,h₄]
  rw [← hx] at lo hi
  dsimp only [lowerFactor,upperFactor] at lo hi
  simpa only [show (2 : ℝ)*(2*n)=4*n by ring] using And.intro lo hi

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.PairTail.dyadic_shell_tail_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_shell_tail_bounds

end RiemannResearch.RH.Burnol.ContinuousNyman.PairTail
