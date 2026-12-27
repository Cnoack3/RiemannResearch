import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover all Poisson pair shifts from variances at widths accumulating at one

For a pair difference d put x = d/2 and s = 1/(1+x²). The centered
comparison of two weighted gap measures acts on continuous probes on [0,1].
Its resolvent readings are same-center comparisons at width √(1+a).
This is a conditional reduction. No convergence for actual zero pairs is assumed
in deriving the finite identities. Source: the user's Poisson/GUE question.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.PoissonPair

def cauchy (x : ℝ) := 1 / (1+x^2)
def shifted (r s : ℝ) := (1+r^2*s) / ((1-r^2*s)^2 + 4*r^2*s^2)
def moment (k : ℕ) (a s : ℝ) := s^k / (1+a*s)

theorem cauchy_range (x : ℝ) : cauchy x ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold cauchy; positivity,
    (div_le_one (by positivity : 0 < 1 + x^2)).mpr (by nlinarith)⟩

private theorem denom_pos (r s : ℝ) : 0 < (1-r^2*s)^2 + 4*r^2*s^2 := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  positivity

theorem shift_identity (x r : ℝ) :
    (cauchy (x+r) + cauchy (x-r))/2 = cauchy x * shifted r (cauchy x) := by
  have he : (1-r^2*cauchy x)^2 + 4*r^2*cauchy x^2 =
      ((1+(x+r)^2)*(1+(x-r)^2))/(1+x^2)^2 := by
    unfold cauchy
    field_simp
    ring
  rw [shifted, he]
  unfold cauchy
  field_simp
  ring

theorem width_identity (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    cauchy x * moment 0 a (cauchy x) = 1 / (1+a+x^2) := by
  simp only [moment, cauchy, pow_zero]
  field_simp
  ring

abbrev UnitTest (f : ℝ → ℝ) := ContinuousOn f (Icc 0 1)

/-- A signed comparison. The uniform bound is needed only for large T.
For positive gap sums it follows from a bound on the constant test. -/
structure Scan where
  read : ℝ → (ℝ → ℝ) → ℝ
  add : ∀ T f g, UnitTest f → UnitTest g →
    read T (fun s => f s + g s) = read T f + read T g
  mul : ∀ T c f, UnitTest f → read T (fun s => c*f s) = c*read T f
  bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ f g : ℝ → ℝ, UnitTest f → UnitTest g →
    ∀ δ : ℝ, 0 < δ → (∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ δ) →
      |read T f - read T g| ≤ C * δ

namespace Scan
variable (D : Scan)

def Pass (f : ℝ → ℝ) := Tendsto (fun T => D.read T f) atTop (𝓝 0)

theorem close {f : ℝ → ℝ} (hf : UnitTest f)
    (h : ∀ δ : ℝ, 0 < δ → ∃ g, UnitTest g ∧ D.Pass g ∧
      ∀ x ∈ Icc (0:ℝ) 1, |g x-f x| ≤ δ) : D.Pass f := by
  obtain ⟨C,hC,hB⟩ := D.bound
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd : 0 < ε / (2*C) := by positivity
  obtain ⟨g,hg,hp,hu⟩ := h _ hd
  filter_upwards [hB, Metric.tendsto_nhds.mp hp (ε/2) (by positivity)] with T hb ht
  have hn := hb g f hg hf _ hd hu
  rw [show C * (ε/(2*C)) = ε/2 by field_simp] at hn
  rw [Real.dist_eq, sub_zero] at ht ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hn).2,(abs_lt.mp ht).1],
    by linarith [(abs_le.mp hn).1,(abs_lt.mp ht).2]⟩

private theorem mom_cont (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : UnitTest (moment k a) := by
  unfold UnitTest moment
  refine (by fun_prop : ContinuousOn (fun s : ℝ => s^k) (Icc 0 1)).div
    (by fun_prop) ?_
  intro x hx
  change 1 + a*x ≠ 0
  have hx0 : 0 ≤ x := hx.1
  positivity

/-- The readings at positive parameters may use *any* set accumulating at zero. -/
theorem all_moments (A : Set ℝ) (ha : ∀ δ : ℝ, 0 < δ → ∃ a ∈ A, 0 < a ∧ a ≤ δ)
    (h0 : D.Pass (moment 0 0)) (hr : ∀ a ∈ A, 0 < a → D.Pass (moment 0 a))
    (k : ℕ) : D.Pass (moment k 0) ∧ ∀ a ∈ A, 0 < a → D.Pass (moment k a) := by
  induction k with
  | zero => exact ⟨h0,hr⟩
  | succ k ih =>
    have hk (a : ℝ) (hm : a ∈ A) (hp : 0 < a) : D.Pass (moment (k+1) a) := by
      let f := moment k 0
      let g := moment k a
      have hf : UnitTest f := mom_cont _ le_rfl
      have hg : UnitTest g := mom_cont _ hp.le
      have hi : D.Pass (fun s => f s + (-1)*g s) := by
        unfold Pass
        have hn : UnitTest (fun s => -1*g s) := continuousOn_const.mul hg
        simp_rw [D.add _ _ _ hf hn, D.mul _ (-1) _ hg]
        simpa [f,g] using (show Tendsto (fun T => D.read T f) atTop (𝓝 0) from ih.1).add
          ((show Tendsto (fun T => D.read T g) atTop (𝓝 0) from ih.2 a hm hp).const_mul (-1))
      have hv : D.Pass (fun s => a⁻¹ * (f s + (-1)*g s)) := by
        unfold Pass
        have hu : UnitTest (fun s => f s + (-1)*g s) := hf.add (continuousOn_const.mul hg)
        simp_rw [D.mul _ a⁻¹ _ hu]
        simpa using (show Tendsto _ atTop (𝓝 (0:ℝ)) from hi).const_mul a⁻¹
      apply D.close (mom_cont _ hp.le)
      intro δ hδ
      refine ⟨fun s => a⁻¹ * (f s + (-1)*g s), continuousOn_const.mul (hf.add (continuousOn_const.mul hg)), hv, ?_⟩
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have heq : a⁻¹ * (f x + (-1)*g x) = moment (k+1) a x := by
        simp only [f,g,moment,zero_mul,add_zero,div_one,pow_succ]
        field_simp
        <;> ring
      change |a⁻¹ * (f x + (-1)*g x) - moment (k+1) a x| ≤ δ
      rw [heq, sub_self, abs_zero]
      exact hδ.le
    refine ⟨D.close (mom_cont _ le_rfl) ?_,hk⟩
    intro δ hd
    obtain ⟨a,hm,hp,hle⟩ := ha _ hd
    refine ⟨_,mom_cont _ hp.le,hk a hm hp,?_⟩
    intro x hx
    have hx0 := hx.1
    have heq : moment (k+1) a x - moment (k+1) 0 x =
        -(a*x^(k+2)/(1+a*x)) := by
      simp only [moment,zero_mul,add_zero,div_one,pow_succ]
      field_simp
      <;> ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    apply le_trans _ hle
    rw [div_le_iff₀ (by positivity : 0 < 1+a*x)]
    have hpow : x^(k+2) ≤ 1 := pow_le_one₀ hx0 hx.2
    nlinarith [mul_le_mul_of_nonneg_left hpow hp.le, mul_nonneg (sq_nonneg a) hx0]

theorem shifts_of_widths (A : Set ℝ) (ha : ∀ δ : ℝ, 0 < δ → ∃ a ∈ A, 0 < a ∧ a ≤ δ)
    (h0 : D.Pass (moment 0 0)) (hr : ∀ a ∈ A, 0 < a → D.Pass (moment 0 a))
    (r : ℝ) : D.Pass (shifted r) := by
  have hc : UnitTest (shifted r) := by
    unfold UnitTest shifted
    exact (by fun_prop : ContinuousOn (fun s : ℝ => 1+r^2*s) (Icc 0 1)).div
      (by fun_prop) (fun s _ => (denom_pos r s).ne')
  apply D.close hc
  intro δ hd
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (shifted r) hc δ hd
  refine ⟨(fun x => p.eval x),p.continuous.continuousOn,?_,fun x hx => (hp x hx).le⟩
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    unfold Pass
    simp only [Polynomial.eval_add]
    simp_rw [D.add _ _ _ p.continuous.continuousOn q.continuous.continuousOn]
    simpa using (show Tendsto _ atTop (𝓝 (0:ℝ)) from ih).add
      (show Tendsto _ atTop (𝓝 (0:ℝ)) from jh)
  | monomial k c =>
    have ht := (D.all_moments A ha h0 hr k).1
    unfold Pass at ht ⊢
    simp only [Polynomial.eval_monomial]
    have hpow : UnitTest (fun x : ℝ => x^k) := continuousOn_id.pow k
    simp_rw [D.mul _ c _ hpow]
    have hid : moment k 0 = fun x => x ^ k := by funext x; simp [moment]
    rw [hid] at ht
    simpa using ht.const_mul c

end Scan
end RiemannResearch.Analysis.PoissonPair
