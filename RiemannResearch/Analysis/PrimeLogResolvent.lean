import RiemannResearch.RH.ChebyshevEnergyCriterion
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The prime logarithmic Dirichlet series on the half-plane Re s > 1 / 2
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, equation (7).
The higher powers are dominated by the absolutely convergent Mangoldt
series at twice the real part times a geometric series. Reindexing uses
the prime-power equivalence of Mathlib.NumberTheory.LSeries.PrimesInAP.
-/
noncomputable section
open ArithmeticFunction Nat.Primes LSeries
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeRuns

def higherPowerLog (n : ℕ) : ℂ := if n.Prime then 0 else (Λ n : ℂ)

def primeLog (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

def primeLogResolvent (s : ℂ) :=
  -deriv riemannZeta s / riemannZeta s - LSeries higherPowerLog s

private theorem higherPower_log_majorant {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun pk : Nat.Primes × ℕ =>
      ‖term higherPowerLog s ((pk.1:ℕ)^(pk.2+2))‖) := by
  let F := fun p : Nat.Primes => ‖term (fun n => (Λ n : ℂ)) (2*s) (p:ℕ)‖
  have hF : Summable F := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := 2*s) (by simp; linarith)
    exact (show Summable (fun n => ‖term (fun k => (Λ k : ℂ)) (2*s) n‖) from Summable.norm h).comp_injective
      (show Function.Injective (fun p : Nat.Primes => (p:ℕ)) from Subtype.val_injective)
  have hs' : 0 < s.re := by linarith
  have ht : 1 < (2:ℝ)^s.re := Real.one_lt_rpow (by norm_num) hs'
  have hg := summable_geometric_of_lt_one
    (by positivity : 0 ≤ ((2:ℝ)^s.re)⁻¹) (inv_lt_one_of_one_lt₀ ht)
  refine (hF.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => by positivity)).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  rintro ⟨p,k⟩
  have hp : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hn : (p:ℕ)^(k+2) ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  have hh : ‖higherPowerLog ((p:ℕ)^(k+2))‖ ≤ ‖(Λ (p:ℕ) : ℂ)‖ := by
    unfold higherPowerLog
    split
    · rw [norm_zero]; exact norm_nonneg _
    · rw [vonMangoldt_apply_pow (by omega : k+2 ≠ 0)]
  simp only [F,norm_term_eq,if_neg hn,if_neg p.prop.ne_zero,
    show (2*s).re = 2*s.re by simp,Nat.cast_pow]
  have he : ((p:ℝ)^(k+2))^s.re = (p:ℝ)^(2*s.re) * ((p:ℝ)^s.re)^k := by
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    push_cast
    ring_nf
  rw [he,div_mul_eq_div_div,inv_pow,← div_eq_mul_inv]
  have hle : (2:ℝ)^s.re ≤ (p:ℝ)^s.re := Real.rpow_le_rpow (by norm_num) h2 hs'.le
  apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by positivity) hle k)
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem higherPowerLog_summable {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable higherPowerLog s := by
  rw [LSeriesSummable,← summable_norm_iff]
  let f := fun n => ‖term higherPowerLog s n‖
  let g := fun pk : Nat.Primes × ℕ => f (pk.1.val ^ (pk.2+1))
  have h : Summable g := by
    have h' : Summable (g ∘ (Prod.map _root_.id (· + 1))) :=
      higherPower_log_majorant hs
    refine (Function.Injective.summable_iff ?_ fun u hu => ?_).mp h'
    · exact Function.Injective.prodMap (fun ⦃a b⦄ h => h) (add_left_injective 1)
    · simp only [Set.range_prodMap, Set.range_id, Set.mem_prod, Set.mem_univ, Set.mem_range,
        Nat.exists_add_one_eq, true_and, not_lt, nonpos_iff_eq_zero] at hu
      simp [g,hu,f,norm_term_eq,higherPowerLog,u.1.prop]
  have hpp : Summable (f ∘ Subtype.val (p := fun n => n ∈ {n | IsPrimePow n})) := by
    rw [show f ∘ Subtype.val (p := fun n => n ∈ {n | IsPrimePow n}) = g ∘ ⇑prodNatEquiv.symm by
      refine (Equiv.eq_comp_symm prodNatEquiv _ g).mpr ?_
      ext1 pk
      rfl]
    exact (prodNatEquiv.symm.summable_iff (f := g)).mpr h
  refine ((summable_subtype_iff_indicator (s := {n | IsPrimePow n})).mp hpp).congr
    fun n => Set.indicator_apply_eq_self.mpr fun (hn : ¬IsPrimePow n) => ?_
  simp [f,norm_term_eq,higherPowerLog,vonMangoldt_eq_zero_iff.mpr hn]

theorem higherPowerLog_analytic {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (LSeries higherPowerLog) s := by
  have h : abscissaOfAbsConv higherPowerLog ≤ ((1 / 2:ℝ):EReal) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      higherPowerLog_summable (by simpa using hy)
  exact LSeries_analyticOnNhd _ _ (lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr hs))

theorem primeLogResolvent_meromorphic {s : ℂ} (hs : 1 / 2 < s.re) :
    MeromorphicAt primeLogResolvent s := by
  have hz := RH.ChebyshevMellin.riemannZeta_meromorphicAt_everywhere s
  exact (hz.deriv.neg.div hz).sub (higherPowerLog_analytic hs).meromorphicAt

theorem primeLogResolvent_eq {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable primeLog s ∧ LSeries primeLog s = primeLogResolvent s := by
  have he : primeLog = (fun n => (Λ n : ℂ)) - higherPowerLog := by
    funext n
    simp only [Pi.sub_apply,primeLog,higherPowerLog]
    split
    · rename_i hp
      rw [vonMangoldt_apply_prime hp,sub_zero]
    · rw [sub_self]
  have h := LSeriesSummable_vonMangoldt hs
  have hg := higherPowerLog_summable (s := s) (by linarith)
  rw [he, LSeries_sub h hg, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact ⟨h.sub hg,rfl⟩

#print axioms primeLogResolvent_eq
#print axioms primeLogResolvent_meromorphic
end RiemannResearch.Analysis.PrimeRuns
