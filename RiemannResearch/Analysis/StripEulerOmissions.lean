import RiemannResearch.Analysis.CriticalLineFamilies
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Strip regularity, factorization and Euler omissions

The property below uses the off-line regularity criterion of openai/math,
lean/ComparatorChallenges/HeckeArtin.lean. See J. Cogdell, On Artin L-functions,
§ on factorization of Dedekind zeta functions. The product identity,
holomorphy and field theorem remain separate inputs in the application.
-/
noncomputable section
namespace RiemannResearch.Analysis.ArithmeticKPZ

/-- Holomorphy everywhere in the open strip and no off-line zeros. -/
def HolomorphicLine (L : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, 0 < z.re → z.re < 1 → AnalyticAt ℂ L z) ∧ StripLine L

theorem HolomorphicLine.off_line {L : ℂ → ℂ} (h : HolomorphicLine L)
    {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1) (hne : z.re ≠ 1/2) :
    AnalyticAt ℂ L z ∧ L z ≠ 0 :=
  ⟨h.1 z h₀ h₁, fun hz => hne (h.2 z h₀ h₁ hz)⟩

/-- Finite factors may be removed or restored without changing zero locations. -/
theorem strip_omit_iff (L D : ℂ → ℂ) (hu : ∀ z : ℂ, 0 < z.re → D z ≠ 0) :
    StripLine (fun z => L z * D z) ↔ StripLine L := by
  constructor
  · intro h z h₀ h₁ hz
    exact h z h₀ h₁ (by simp [hz])
  · intro h z h₀ h₁ hz
    exact h z h₀ h₁ ((mul_eq_zero.mp hz).resolve_right (hu z h₀))

/-- A local Frobenius eigenvalue of norm at most one and norm of ideal N>1. -/
def localLinear (N : ℝ) (u z : ℂ) : ℂ :=
  1 - u * Complex.exp (-(Real.log N : ℂ) * z)

theorem localLinear_unit {N : ℝ} (hN : 1 < N) {u : ℂ} (hu : ‖u‖ ≤ 1)
    {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (localLinear N u) z ∧ localLinear N u z ≠ 0 := by
  constructor
  · unfold localLinear
    have h : Differentiable ℂ (fun w : ℂ => 1 - u * Complex.exp (-(Real.log N : ℂ) * w)) := by
      fun_prop
    exact h.analyticAt z
  · have he : ‖Complex.exp (-(Real.log N : ℂ) * z)‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos hN)) hz
    have h : ‖u * Complex.exp (-(Real.log N : ℂ) * z)‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu) he
    intro hh
    rw [← sub_eq_zero.mp hh, norm_one] at h
    exact lt_irrefl _ h

theorem omit_finitely_many {L : ℂ → ℂ} (h : HolomorphicLine L)
    {ι : Type*} (S : Finset ι) (N : ι → ℝ) (u : ι → ℂ)
    (hN : ∀ i ∈ S, 1 < N i) (hu : ∀ i ∈ S, ‖u i‖ ≤ 1) :
    HolomorphicLine (fun z => L z * ∏ i ∈ S, localLinear (N i) (u i) z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    have hS := ih (fun k hk => hN k (Finset.mem_insert_of_mem hk))
      (fun k hk => hu k (Finset.mem_insert_of_mem hk))
    have hloc := fun {z : ℂ} (hz : 0 < z.re) =>
      localLinear_unit (hN i (Finset.mem_insert_self _ _)) (hu i (Finset.mem_insert_self _ _)) hz
    have eq : (fun z => L z * ∏ k ∈ insert i S, localLinear (N k) (u k) z) =
        (fun z => (L z * ∏ k ∈ S, localLinear (N k) (u k) z) *
          localLinear (N i) (u i) z) := by
      funext z
      rw [Finset.prod_insert hi, mul_comm (localLinear (N i) (u i) z), mul_assoc]
    rw [eq]
    exact ⟨fun z h₀ h₁ => (hS.1 z h₀ h₁).mul (hloc h₀).1,
      (strip_omit_iff _ _ (fun _ hz => (hloc hz).2)).mpr hS.2⟩

/-- Analytic factors cannot cancel a zero of a positive-degree constituent.
Apply with Z the continued Dedekind zeta and m the regular multiplicities. -/
theorem line_of_regular_product {ι : Type*} (S : Finset ι) (L : ι → ℂ → ℂ)
    (m : ι → ℕ) {Z : ℂ → ℂ} (hz : StripLine Z)
    (he : ∀ z : ℂ, 0 < z.re → z.re < 1 → Z z = ∏ k ∈ S, L k z ^ m k)
    (ha : ∀ i ∈ S, ∀ z : ℂ, 0 < z.re → z.re < 1 → AnalyticAt ℂ (L i) z)
    {i : ι} (hi : i ∈ S) (hm : m i ≠ 0) : HolomorphicLine (L i) := by
  refine ⟨ha i hi, fun z h₀ h₁ h => hz z h₀ h₁ ?_⟩
  rw [he z h₀ h₁]
  exact Finset.prod_eq_zero hi (by rw [h, zero_pow hm])

/-- Direct sums preserve strip holomorphy and the line assertion. -/
theorem holomorphic_product {ι : Type*} (S : Finset ι) (L : ι → ℂ → ℂ)
    (h : ∀ i ∈ S, HolomorphicLine (L i)) :
    HolomorphicLine (fun z => ∏ k ∈ S, L k z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨fun _ _ _ => analyticAt_const, fun _ _ _ h0 => (one_ne_zero h0).elim⟩
  | @insert i S hi ih =>
    have hi' := h i (Finset.mem_insert_self _ _)
    have hS := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hi]
    refine ⟨fun z h₀ h₁ => (hi'.1 z h₀ h₁).mul (hS.1 z h₀ h₁), ?_⟩
    intro z h₀ h₁ hz
    exact (mul_eq_zero.mp hz).elim (hi'.2 z h₀ h₁) (hS.2 z h₀ h₁)


/-- After separating off the Dedekind theorem, exactly the regular product
identity and strip holomorphy are needed. Repeated labels in J implement
multiplicity in a direct sum. S indexes the omitted eigenfactors. -/
theorem regular_family_with_omissions (hf : FieldLines)
    (K : Type) [Field K] [NumberField K] {Z : ℂ → ℂ} (hZ : ContinuedZeta K Z)
    {ι α β : Type*} (I : Finset ι) (L : ι → ℂ → ℂ) (m : ι → ℕ)
    (he : ∀ z : ℂ, 0 < z.re → z.re < 1 → Z z = ∏ k ∈ I, L k z ^ m k)
    (ha : ∀ i ∈ I, ∀ z : ℂ, 0 < z.re → z.re < 1 → AnalyticAt ℂ (L i) z)
    (J : Finset α) (r : α → ι) (hr : ∀ j ∈ J, r j ∈ I ∧ m (r j) ≠ 0)
    (S : Finset β) (N : β → ℝ) (u : β → ℂ)
    (hN : ∀ i ∈ S, 1 < N i) (hu : ∀ i ∈ S, ‖u i‖ ≤ 1) :
    HolomorphicLine (fun z => (∏ j ∈ J, L (r j) z) *
      ∏ i ∈ S, localLinear (N i) (u i) z) := by
  refine omit_finitely_many (L := fun z => ∏ j ∈ J, L (r j) z) ?_ S N u hN hu
  exact holomorphic_product J (fun j => L (r j)) fun j hj =>
    line_of_regular_product I L m (hf K Z hZ) he ha (hr j hj).1 (hr j hj).2

/-- For a Brauer quotient this gives simultaneous exclusion of poles and
zeros away from the line. It makes no assertion about a zero of the denominator
on the line. -/
theorem brauer_off_line {L M : ℂ → ℂ} (hL : HolomorphicLine L)
    (hM : HolomorphicLine M) {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1)
    (hne : z.re ≠ 1 / 2) :
    AnalyticAt ℂ (fun s => L s / M s) z ∧ L z / M z ≠ 0 := by
  obtain ⟨a,b⟩ := hL.off_line h₀ h₁ hne
  obtain ⟨c,d⟩ := hM.off_line h₀ h₁ hne
  exact ⟨a.div c d, div_ne_zero b d⟩

#print axioms regular_family_with_omissions
#print axioms brauer_off_line
end RiemannResearch.Analysis.ArithmeticKPZ
