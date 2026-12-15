import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# A one-sided comparison allowing two consecutive dilation errors to cancel

The hypotheses control different sides at the two ends. Neither a
uniform height threshold nor an a priori bound on the opposite sides
is used. All iteration lengths are fixed before taking the height limit.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

def TwoScaleUpper (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    2*F T q ≤ F T (2*q) + F T (4*q) + ε

def ScaleEnds (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 0 < r → r ≤ b →
    ∀ᶠ T : ℝ in atTop, -ε ≤ F T r) ∧
  (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ r : ℝ, 0 < r → B ≤ r →
    ∀ᶠ T : ℝ in atTop, F T r ≤ ε)

variable {F : ℝ → ℝ → ℝ}

/-- Stop once two consecutive values are bounded above. -/
theorem TwoScaleUpper.back (h : TwoScaleUpper F) (n : ℕ) (q : ℚ) (hq : 0 < q)
    (B ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, F T (2^n*(q:ℝ)) ≤ B → F T (2*(2^n*(q:ℝ))) ≤ B →
      F T q ≤ B + ε ∧ F T (2*q) ≤ B + ε := by
  induction n generalizing q ε with
  | zero =>
    simp only [pow_zero,one_mul]
    exact Eventually.of_forall fun _ h₁ h₂ => ⟨by linarith,by linarith⟩
  | succ n ih =>
    have hi := ih (2*q) (by positivity) _ (half_pos he)
    push_cast at hi
    filter_upwards [hi,h q hq ε he] with T hu ht
    rw [pow_succ,mul_assoc]
    intro hx hy
    obtain ⟨h1,h2⟩ := hu hx hy
    rw [show 2*(2*(q:ℝ)) = 4*q by ring] at h2
    exact ⟨by linarith,by linarith⟩

theorem TwoScaleUpper.upper (h : TwoScaleUpper F) (e : ScaleEnds F)
    (q : ℚ) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, F T q ≤ ε := by
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨B,hB⟩ := e.2 _ (half_pos he)
  have hw : Tendsto (fun n : ℕ => (2:ℝ)^n*q) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hr
  obtain ⟨n,hn⟩ := (hw.eventually_ge_atTop B).exists
  have hp : 0 < (2:ℝ)^n*q := by positivity
  filter_upwards [h.back n q hq (ε/2) _ (half_pos he),hB _ hp hn,
    hB (2*(2^n*(q:ℝ))) (by positivity) (by linarith)] with T hu hx hy
  linarith only [(hu hx hy).1]

/-- The two-term combination has an ordinary one-step lower propagation. -/
theorem TwoScaleUpper.forward (h : TwoScaleUpper F) (n : ℕ) (q : ℚ)
    (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 2*F T q + F T (2*q) ≤
      2*F T (2^n*(q:ℝ)) + F T (2*(2^n*(q:ℝ))) + ε := by
  induction n generalizing q ε with
  | zero =>
    simp only [pow_zero,one_mul]
    exact Eventually.of_forall fun _ => by linarith
  | succ n ih =>
    have hi := ih (2*q) (by positivity) _ (half_pos he)
    push_cast at hi
    filter_upwards [hi,h q hq _ (half_pos he)] with T hu ht
    rw [pow_succ,mul_assoc]
    rw [show 2*(2*(q:ℝ)) = 4*q by ring] at hu
    linarith only [hu,ht]

theorem TwoScaleUpper.limit (h : TwoScaleUpper F) (e : ScaleEnds F)
    (q : ℚ) (hq : 0 < q) : Tendsto (fun T => F T q) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨b,hb,hs⟩ := e.1 (ε/4) (by positivity)
  have hz : Tendsto (fun n : ℕ => (q:ℝ)/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,hn⟩ := (hz.eventually_le_const (half_pos hb)).exists
  have hi := h.forward n (q/2^n) (by positivity) _ (half_pos he)
  have hu := h.upper e (2*q) (by positivity) _ (half_pos he)
  push_cast at hi hu
  have hp : 0 < (q:ℝ)/2^n := by positivity
  filter_upwards [hi,hu,h.upper e q hq _ (half_pos he),hs _ hp (by linarith),
    hs (2*((q:ℝ)/2^n)) (by positivity) (by linarith)] with T ht hx hy hl hl'
  rw [show (2:ℝ)^n*((q:ℝ)/2^n) = q by field_simp] at ht
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [ht,hx,hy,hl,hl',he]

theorem twoScaleUpper_of_limit
    (h : ∀ q : ℚ, 0 < q → Tendsto (fun T => F T q) atTop (𝓝 0)) :
    TwoScaleUpper F := by
  intro q hq ε he
  have hu := ((h q hq).const_mul 2).sub ((h (2*q) (by positivity)).add
    (h (4*q) (by positivity)))
  push_cast at hu
  simp only [mul_zero,add_zero,sub_zero] at hu
  filter_upwards [hu.eventually_le_const he] with T ht
  linarith only [ht]

end RiemannResearch.Analysis.MontgomeryPositiveGap
