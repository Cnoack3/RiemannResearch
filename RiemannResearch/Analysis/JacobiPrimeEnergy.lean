import RiemannResearch.Analysis.JacobiMellinArcs
import RiemannResearch.Analysis.JacobiPrimeWaves
import RiemannResearch.Analysis.JacobiArcGeometry
import RiemannResearch.RH.RamanujanOrdinatePhases
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Circle Parseval for the padded Mellin prime wave
-/
noncomputable section
open Finset MeasureTheory AddCircle
open RiemannResearch.RH.Pareto
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.JacobiGap
local notation "ν₁" => (@AddCircle.haarAddCircle 1 inferInstance)
local notation "𝕋₁" => AddCircle (1 : ℝ)

theorem primeMinus_cont (X : ℕ) (t : ℝ) :
    Continuous (primeMinus X (mellinTest X t)) := by unfold primeMinus; fun_prop

theorem prime_energy (X : ℕ) (t : ℝ) :
    (∫ x, ‖primeMinus X (mellinTest X t) x‖ ^ 2 ∂ν₁) =
      (((spanSites X).filter Nat.Prime).card : ℝ) := by
  let A := (spanSites X).filter Nat.Prime
  let w := mellinTest X t
  let P := primeMinus X w
  have hP : Continuous P := primeMinus_cont X t
  let g := fun n (x : 𝕋₁) => w n * conj (fourier (n:ℤ) x) * conj (P x)
  have hg (n : ℕ) (_ : n ∈ A) : Integrable (g n) ν₁ :=
    (show Continuous (g n) by unfold g; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod (x : 𝕋₁) : ((‖P x‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ A, g n x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    exact Finset.sum_mul _ _ _
  have hdiag (n : ℕ) (hn : n ∈ A) : (∫ x, g n x ∂ν₁) = 1 := by
    let G := fun (m : ℕ) (x : 𝕋₁) =>
      w n * conj (w m) * fourier ((m:ℤ) - (n:ℤ)) x
    have hG (m : ℕ) (_ : m ∈ A) : Integrable (G m) ν₁ :=
      (show Continuous (G m) by unfold G; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum (x : 𝕋₁) : g n x = ∑ m ∈ A, G m x := by
      simp only [g, P, primeMinus, map_sum, map_mul, starRingEnd_self_apply, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      unfold G
      rw [sub_eq_add_neg, fourier_add, fourier_neg]
      ring
    simp_rw [hsum]
    rw [integral_finsetSum A hG, sum_eq_single_of_mem n hn]
    · have hw : ‖w n‖ = 1 := by simp [w,mellinTest,Complex.norm_exp]
      simp [G, fourier_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,
        -fourier_apply]
    · intro m _ hm
      have hz := congrFun (fourierCoeff_fourier (T := (1:ℝ)) ((m:ℤ)-(n:ℤ))) 0
      rw [Pi.single_eq_of_ne (by omega : (0:ℤ) ≠ (m:ℤ)-(n:ℤ))] at hz
      simp only [fourierCoeff,neg_zero,fourier_zero,one_smul] at hz
      unfold G
      rw [integral_const_mul,hz,mul_zero]
  apply Complex.ofReal_injective
  change ((∫ x, ‖P x‖ ^ 2 ∂ν₁ : ℝ) : ℂ) = ((A.card:ℝ) : ℂ)
  rw [← integral_complex_ofReal]
  simp_rw [hprod]
  rw [integral_finsetSum A hg, sum_congr rfl hdiag]
  simp

def arcSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Q : ℕ) (f : ℕ → ℕ → ℝ → E) : E :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ reducedResidues q,
    ∫ v in Set.Icc (-(arcWidth X Q q)) (arcWidth X Q q), f q a v

def onArc (X : ℕ) (t : ℝ) (q a : ℕ) (v : ℝ) :=
  primeMinus X (mellinTest X t) (arcCenter q a + (v : 𝕋₁))

theorem wave_budget {X Q : ℕ} (hx : 2 ≤ X) (h : 2 * Q ^ 2 < X) (t : ℝ) :
    arcSum X Q (fun q a v => ‖onArc X t q a v‖ ^ 2) ≤ 2 * (X:ℝ) := by
  have hc : Continuous (fun x => ‖primeMinus X (mellinTest X t) x‖ ^ 2) :=
    (primeMinus_cont X t).norm.pow 2
  have hi := hc.integrable_of_hasCompactSupport (μ := ν₁) (HasCompactSupport.of_compactSpace _)
  have he := integral_mono_measure (Measure.restrict_le_self (μ := ν₁)
    (s := majorSet X Q)) (ae_of_all _ fun _ => sq_nonneg _) hi
  rw [major_integral h _ hc,prime_energy] at he
  refine he.trans ?_
  have hh := card_filter_le (spanSites X) Nat.Prime
  rw [spanSites,Nat.card_Ioc] at hh
  exact_mod_cast (show ((spanSites X).filter Nat.Prime).card ≤ 2*X by unfold spanSites; omega)

run_cmd do
  for ax in (← Lean.collectAxioms ``wave_budget) do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected transitive axiom {ax}"

end RiemannResearch.Analysis.JacobiGap
end
