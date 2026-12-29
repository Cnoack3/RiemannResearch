import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.CyclotomicEuler
import RiemannResearch.Analysis.CharacterConductorUnfolding
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.NormNum

/-!
# Analytic orders of cyclotomic zeta functions

Source: user-provided conductor inversion argument and RiemannResearch
073ed9bbe15407a40e15ff4e9482842e6a0a4e2a for the primitive product and
uniqueness of continuation. We work at a point of positive real part away
from 1. No hypothesis about the location or separation of zeros is needed.
-/

noncomputable section
open Filter Finset Zeta23 Zeta23.ThmE
open scoped Topology ENat
namespace RiemannResearch.Analysis.AllConductorPrimorial
open ArithmeticKPZ

variable {q d : ℕ} [NeZero q] [NeZero d] {ρ : ℂ}

theorem L_order (χ : DirichletCharacter ℂ q) (h1 : ρ ≠ 1) :
    AnalyticAt ℂ χ.LFunction ρ ∧
    analyticOrderAt χ.LFunction ρ = ↑(zeroMultL χ ρ) := by
  have h : DifferentiableOn ℂ χ.LFunction {1}ᶜ :=
    fun z hz => (χ.differentiableAt_LFunction z (Or.inl hz)).differentiableWithinAt
  have a := h.analyticOnNhd isOpen_compl_singleton
  refine ⟨a ρ h1, ?_⟩
  have hz := (a 2 (by norm_num)).analyticOrderAt_eq_zero.mpr
    (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by norm_num)) (by norm_num))
  have hf := a.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      (1 : ℂ)).isPreconnected (x := 2) (y := ρ) (by norm_num) h1 (by rw [hz]; simp)
  exact (Nat.cast_analyticOrderNatAt hf).symm

/-- The lift from the inducing conductor preserves the order, including at nonzeros. -/
theorem primitive_order (χ : DirichletCharacter ℂ q) (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    zeroMultL χ.primitiveCharacter ρ = zeroMultL χ ρ := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have e := ImprimitiveEuler.zeroMultL_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter h0 h1
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at e
  exact e.symm

private theorem order_prod {ι : Type} (f : ι → ℂ → ℂ) (m : ι → ℕ)
    (ha : ∀ i, AnalyticAt ℂ (f i) ρ) (hm : ∀ i, analyticOrderAt (f i) ρ = ↑(m i))
    (s : Finset ι) :
    AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) ρ ∧
    analyticOrderAt (fun z => ∏ i ∈ s, f i z) ρ = ↑(∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, Nat.cast_zero]
    exact ⟨analyticAt_const, analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact ⟨(ha i).mul ih.1,
      (analyticOrderAt_mul (ha i) ih.1).trans (by rw [hm i, ih.2, Nat.cast_add])⟩

/-- Any continuation has the same finite analytic order as the primitive product. -/
theorem continued_order {Z : ℂ → ℂ} (hZ : ContinuedZeta (CyclotomicField q ℚ) Z)
    (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderAt Z ρ = ↑(∑ χ : DirichletCharacter ℂ q, zeroMultL χ ρ) := by
  have hp : ContinuedZeta (CyclotomicField q ℚ) (primitiveProduct q) :=
    ⟨product_regular q, fun _ hs => primitiveProduct_eq_dedekindZeta q hs⟩
  have he : Z =ᶠ[𝓝 ρ] primitiveProduct q := by
    filter_upwards [eventually_ne_nhds h1] with z hz
    exact continuedZeta_unique hZ hp hz
  rw [analyticOrderAt_congr he]
  let f (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    χ.primitiveCharacter.LFunction
  refine (order_prod f (fun χ => zeroMultL χ ρ) ?_ ?_ univ).2
  · intro χ
    let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact (L_order χ.primitiveCharacter h1).1
  · intro χ
    let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact (L_order χ.primitiveCharacter h1).2.trans
      (congrArg (fun n : ℕ => (n : ℕ∞)) (primitive_order χ h0 h1))

/-- Exact conductor d. The value at zero merely totalizes the arithmetic function. -/
def A (ρ : ℂ) (d : ℕ) : ℕ :=
  if hd : d = 0 then 0 else
    letI : NeZero d := ⟨hd⟩
    ∑ χ : DirichletCharacter ℂ d with χ.conductor = d, zeroMultL χ ρ

/-- Order of the canonical continuation of the field zeta function. -/
def M (ρ : ℂ) (q : ℕ) : ℕ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    analyticOrderNatAt (primitiveProduct q) ρ

theorem M_eq_sum (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    M ρ q = ∑ χ : DirichletCharacter ℂ q, zeroMultL χ ρ := by
  have hp : ContinuedZeta (CyclotomicField q ℚ) (primitiveProduct q) :=
    ⟨product_regular q, fun _ hs => primitiveProduct_eq_dedekindZeta q hs⟩
  rw [M, dif_neg (NeZero.ne q)]
  simp only [analyticOrderNatAt, continued_order hp h0 h1, ENat.toNat_natCast]

theorem conductor_fiber (hd : d ∣ q) (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    A ρ d = ∑ χ : DirichletCharacter ℂ q with χ.conductor = d, zeroMultL χ ρ := by
  classical
  rw [A, dif_neg (NeZero.ne d)]
  let L := DirichletCharacter.changeLevel (R := ℂ) hd
  refine sum_bij (fun χ _ => L χ) ?_ ?_ ?_ ?_
  · intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _, (χ.conductor_changeLevel hd).trans (mem_filter.mp hχ).2⟩
  · intro χ _ ψ _ he
    exact DirichletCharacter.changeLevel_injective hd he
  · intro ψ hψ
    have hc := (mem_filter.mp hψ).2
    obtain ⟨_, χ, e⟩ := (ψ.mem_conductorSet_iff_conductor_dvd hd).mpr (dvd_of_eq hc)
    refine ⟨χ, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.symm⟩
    rw [e, χ.conductor_changeLevel] at hc
    exact hc
  · intro χ _
    exact (ImprimitiveEuler.zeroMultL_changeLevel hd χ h0 h1).symm

theorem conductor_sum (q : ℕ) [NeZero q] (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    M ρ q = ∑ d ∈ q.divisors, A ρ d := by
  classical
  rw [M_eq_sum h0 h1]
  symm
  refine Eq.trans (sum_congr rfl (g := fun d =>
    ∑ χ : DirichletCharacter ℂ q with χ.conductor = d, zeroMultL χ ρ) ?_) ?_
  · intro d hd
    let : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
    exact conductor_fiber (Nat.dvd_of_mem_divisors hd) h0 h1
  · exact sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ q => χ.conductor)
      (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩)
      (fun χ => zeroMultL χ ρ)

theorem conductor_inversion (q : ℕ) [NeZero q] (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    (A ρ q : ℤ) = ∑ d ∈ q.divisors, ArithmeticFunction.moebius (q / d) * (M ρ d : ℤ) := by
  have h : ∀ n > 0, ∑ d ∈ n.divisors, (A ρ d : ℤ) = (M ρ n : ℤ) := by
    intro n hn
    let : NeZero n := ⟨hn.ne'⟩
    rw [conductor_sum n h0 h1, Nat.cast_sum]
  have e := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := fun n => (A ρ n : ℤ))
    (g := fun n => (M ρ n : ℤ)) |>.mp h q (NeZero.pos q)
  simp only [Int.cast_id] at e
  exact e.symm.trans (Nat.sum_divisorsAntidiagonal'
    (fun a b => ArithmeticFunction.moebius a * (M ρ b : ℤ)))

end RiemannResearch.Analysis.AllConductorPrimorial
