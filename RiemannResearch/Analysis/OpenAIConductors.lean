import RiemannResearch.Analysis.AllConductorPrimorial
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.Analysis.ExternalFamilyGrowth
import RiemannResearch.Analysis.ImprimitiveCharacterSums
import RiemannResearch.Analysis.TwinSignTensor
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.NormNum

/-!
# From the OpenAI statements to all Dirichlet conductors

Source for the input types: openai/math at 0364b3e06d1c3b91010358658966a9ae79491f15,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/{FormalConjectures,Main}.lean.
The public primitive theorem takes GRH.trivialZeros as the excluded integers.
The proofs below work for any such set. The external proofs are parameters.

The separate ERH route only needs the cyclotomic product on Re(s) > 1.
The product of primitive L-functions itself supplies a continuation off 1.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.AllConductorPrimorial
open RiemannResearch.NumberTheory.GRHProgressions ArithmeticKPZ

/-- The inducing character has precisely the same zeros inside the strip. -/
theorem conductor_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0 := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hne : s ≠ 1 := by rintro rfl; simp at h1
  have h := ImprimitiveEuler.zero_changeLevel_iff χ.conductor_dvd_level
    χ.primitiveCharacter h0 (Or.inr hne)
  rwa [DirichletCharacter.changeLevel_primitiveCharacter] at h

/-- Includes conductor one, prime powers and imprimitive presentations. -/
theorem all_of_primitive (hp : PrimitiveLines) : Goldbach.GRH := by
  intro q inst χ s h0 h1 hz
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact hp _ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s h0 h1
    ((conductor_zero χ h0 h1).mp hz)

/-- Specialize T to OAI.NumberTheory.GRH.trivialZeros. The proof only
needs the primitive theorem, with no assumption on imprimitive characters. -/
theorem of_openAI_grh
    (T : ∀ {q : ℕ}, DirichletCharacter ℂ q → Set ℤ)
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, χ.LFunction s = 0 → s ∉ Int.cast '' T χ → s.re = 1 / 2) :
    Goldbach.GRH := by
  apply all_of_primitive
  intro q inst χ hp s h0 h1 hz
  exact h q χ hp s hz (strip_avoids_integers h0 h1 _)

/-- Remove the pole factor in the conclusion of dedekindZeta_criticalLine.
The existential conclusion includes a continuation for each field. -/
theorem continued_of_openAI
    (main : ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
        (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)) :
    TwinSignTensor.DedekindGRH := by
  intro K inst nf
  obtain ⟨g, hg, _, he, hz⟩ := main K
  refine ⟨fun s => g s / (s - 1), ?_, ?_, ?_⟩
  · intro s hs
    exact ((hg s).div (differentiableAt_id.sub_const (1 : ℂ))
      (sub_ne_zero.mpr (show s ≠ 1 from hs))).differentiableWithinAt
  · intro s hs
    have hne : s ≠ 1 := by rintro rfl; simp at hs
    change g s / (s - 1) = _
    rw [he s hs, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  · intro s h0 h1 h
    have hne : s ≠ 1 := by rintro rfl; simp at h1
    exact hz s h0 h1 ((div_eq_zero_iff.mp h).resolve_right (sub_ne_zero.mpr hne))

/-- A continuation with the line property suffices for any other
continuation, by uniqueness on the punctured plane. -/
theorem fieldLines_of_dedekind (h : TwinSignTensor.DedekindGRH) : FieldLines := by
  intro K inst nf Z hZ s h0 h1 hz
  obtain ⟨D, hd, he, hl⟩ := h K
  have hd' : DifferentiableOn ℂ D {1}ᶜ := hd
  have heq : Set.EqOn Z D {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hZ.1.analyticOnNhd isOpen_compl_singleton) (hd'.analyticOnNhd isOpen_compl_singleton)
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
    have ht : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      (Complex.continuous_re.tendsto 2).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [ht] with z hzt
    exact (hZ.2 z hzt).trans (he z hzt).symm
  have hne : s ≠ 1 := by rintro rfl; simp at h1
  exact hl s h0 h1 ((heq hne).symm.trans hz)

/-- Include each primitive factor with its multiplicity at level q. -/
def primitiveProduct (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ q,
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction s

theorem product_regular (q : ℕ) [NeZero q] :
    DifferentiableOn ℂ (primitiveProduct q) {1}ᶜ := by
  classical
  intro s hs
  have hne : s ≠ 1 := hs
  let f (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction
  have aux (S : Finset (DirichletCharacter ℂ q)) :
      DifferentiableAt ℂ (fun z => ∏ χ ∈ S, f χ z) s := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (differentiableAt_const (𝕜 := ℂ) (x := s) (c := (1 : ℂ)))
    | @insert χ S hχ ih =>
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      simp only [Finset.prod_insert hχ]
      exact (DirichletCharacter.differentiableAt_LFunction χ.primitiveCharacter s
        (Or.inl hne)).mul ih
  exact (aux Finset.univ).differentiableWithinAt

/-- This independent Dedekind route requires the arithmetic identity
only in the half-plane of absolute convergence, at powered primorials. -/
def CyclotomicEuler : Prop :=
  ∀ N : ℕ,
    let q := primorial N ^ N
    letI : NeZero q := ⟨(pow_pos (primorial_pos N) N).ne'⟩
    ∀ s : ℂ, 1 < s.re →
      primitiveProduct q s = NumberField.dedekindZeta (CyclotomicField q ℚ) s

theorem of_openAI_erh (erh : FieldLines) (he : CyclotomicEuler) :
    Goldbach.GRH := by
  classical
  intro q inst χ s h0 h1 hz
  let m := primorial q ^ q
  letI : NeZero m := ⟨(pow_pos (primorial_pos q) q).ne'⟩
  have hd : q ∣ m := covers (NeZero.pos q) le_rfl
  let ψ := DirichletCharacter.changeLevel hd χ
  have hne : s ≠ 1 := by rintro rfl; simp at h1
  have hψ : ψ.LFunction s = 0 :=
    (ImprimitiveEuler.zero_changeLevel_iff hd χ h0 (Or.inr hne)).mpr hz
  apply erh (CyclotomicField m ℚ) (primitiveProduct m) ⟨product_regular m, he q⟩ s h0 h1
  unfold primitiveProduct
  exact Finset.prod_eq_zero (Finset.mem_univ ψ) ((conductor_zero ψ h0 h1).mp hψ)

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.conductor_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conductor_zero

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.all_of_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_of_primitive

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.of_openAI_grh' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_openAI_grh

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.continued_of_openAI' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continued_of_openAI

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.fieldLines_of_dedekind' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fieldLines_of_dedekind

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.product_regular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_regular

/-- info: 'RiemannResearch.Analysis.AllConductorPrimorial.of_openAI_erh' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_openAI_erh

end RiemannResearch.Analysis.AllConductorPrimorial
