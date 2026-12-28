import RiemannResearch.Analysis.TwinDivisorContourJumps
import RiemannResearch.Analysis.TwinDivisorSurvivors
import RiemannResearch.Analysis.TwinDivisorTerminalBound
import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.TwinSurvivorSieve
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.DirichletTernaryTest
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# A signed sum of the actual companion jumps

Source: user's signed correction (6) and request for signed contour jumps.
No comparison, threshold or absolute value is applied to the second jump.
The short-divisor screen makes a square the only possible power bias.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open DirichletTernaryTest ParetoCharacterTrace TwinPowerTransfer CalibratedTwins
open LogarithmicPrimePairs OneOrdinate.MobiusScreen
variable {q : ℕ} [NeZero q]

theorem square_only {X n : ℕ} (hx : 2 * X + 2 < cutoff X ^ 3)
    (hs : n ∈ survivors X) (hn : ¬ (n + 2).Prime) (hw : IsPrimePow (n + 2)) :
    ∃ r : ℕ, r ^ 2 = n + 2 := by
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp hw
  obtain ⟨hb,_,hl⟩ := mem_survivors.mp hs
  have hu : n ≤ 2 * X := (mem_Ioc.mp hb).2
  have hd : p ∣ n + 2 := he ▸ dvd_pow_self p hk.ne'
  have ht := survivor_factor_gt hl hp hd
  have h3 : k < 3 := by
    by_contra! h
    have hq := (Nat.pow_le_pow_left ht.le 3).trans (pow_le_pow_right₀ hp.one_lt.le h)
    rw [he] at hq
    omega
  have h1 : k ≠ 1 := by
    intro h
    rw [h,pow_one] at he
    exact hn (he ▸ hp)
  have h2 : k = 2 := by omega
  rw [h2] at he
  exact ⟨p,he⟩

open scoped Classical in
def nonsquares (s : Finset ℕ) := s.filter fun n => ¬ ∃ r : ℕ, r ^ 2 = n + 2

/-- A signed linear functional of the companion contour after fixing the
start contour. The only exclusions are small prime divisors and squares. -/
def linearJump (g : GRH) (χ : Char q) (X j : ℕ) :=
  ∑ n ∈ nonsquares (jumpCandidates g X j), Real.log n * SignedJumpRigidity.jump g χ (n + 2) j

theorem linearJump_limit (g : GRH) (χ : Char q) {X : ℕ} (hx : 2 ≤ X)
    (hq : q ≤ X) (hd : cutoff X ≤ X) (hc : 2 * X + 2 < cutoff X ^ 3) :
    Tendsto (linearJump g χ X) atTop (𝓝 (correctedSurplus X)) := by
  classical
  have hm : (∑ n ∈ nonsquares (survivors X), Real.log n * siteTarget q (n + 2)) =
      correctedSurplus X := by
    have hsub : nonsquares (survivors X) ⊆ block X :=
      fun _ h => (mem_survivors.mp (mem_filter.mp h).1).1
    rw [correctedSurplus_exact (hd.trans (Nat.le_succ _)), primeOnlyBlock]
    have he : nonsquares (survivors X) =
        ((block X).filter fun n => n ∈ nonsquares (survivors X)) := by
      ext n
      exact ⟨fun h => mem_filter.mpr ⟨hsub h,h⟩,fun h => (mem_filter.mp h).2⟩
    rw [he,sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have hl := (mem_Ioc.mp hn).1
    by_cases hp : n.Prime ∧ (n + 2).Prime
    · have hs := mem_survivors.mpr ⟨hn,hp.1,hits_zero (by omega : cutoff X < n+2) hp.2⟩
      have hn' : n ∈ nonsquares (survivors X) := by
        refine mem_filter.mpr ⟨hs,?_⟩
        rintro ⟨r,hr⟩
        exact keep_prime hp.2 ⟨r,2,le_rfl,hr⟩
      rw [if_pos hn',if_pos hp,siteTarget_prime (by omega : q < n + 2) hp.2,
        vonMangoldt_apply_prime hp.1,vonMangoldt_apply_prime hp.2]
    rw [if_neg hp]
    split
    · next h =>
      obtain ⟨hs,hsq⟩ := mem_filter.mp h
      have hnp : ¬ (n + 2).Prime := fun ht => hp ⟨(mem_survivors.mp hs).2.1,ht⟩
      have h0 : Λ (n + 2) = 0 := vonMangoldt_eq_zero_iff.mpr
        (fun hw => hsq (square_only hc hs hnp hw))
      simp [siteTarget,h0]
    · rfl
  rw [← hm]
  have ht : Tendsto (fun j => ∑ n ∈ nonsquares (survivors X),
      Real.log n * SignedJumpRigidity.jump g χ (n + 2) j) atTop
        (𝓝 (∑ n ∈ nonsquares (survivors X), Real.log n * siteTarget q (n + 2))) := by
    apply tendsto_finsetSum
    intro n hn
    have h := (mem_Ioc.mp (mem_survivors.mp (mem_filter.mp hn).1).1).1
    exact (siteReading_limit g χ (by omega : 3 ≤ n + 2)).const_mul _
  refine ht.congr' ?_
  filter_upwards [contour_partition g χ hx hq hd] with j hj
  rw [linearJump,hj.1]

theorem linearJump_test (g : GRH) (χ : Char q) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      (Real.log X) ^ 2 / 2 < linearJump g χ X j ↔
        signedError X (cutoff X) + leakage X < measured X := by
  filter_upwards [cutoff_le, cutoff_cube, eventually_ge_atTop (2:ℕ),
    eventually_ge_atTop q] with X hd hc hx hq
  have ht := linearJump_limit g χ hx hq hd.1 hc
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast (show 1 < X from hx))
  have ha := pow_pos hl 2
  rcases correctedSurplus_gap hx (hd.1.trans (Nat.le_succ _)) with ⟨_,h⟩ | ⟨_,h⟩
  · have hb : correctedSurplus X < (Real.log X)^2 / 2 := by linarith
    filter_upwards [ht.eventually (gt_mem_nhds hb)] with j hj
    exact iff_of_false (not_lt.mpr (le_of_lt hj)) (by unfold correctedSurplus at h; linarith)
  · have hb : (Real.log X)^2 / 2 < correctedSurplus X := by linarith
    filter_upwards [ht.eventually (lt_mem_nhds hb)] with j hj
    exact iff_of_true hj (by unfold correctedSurplus at hb; linarith)

theorem twins_iff_linearJump (g : GRH) (χ : Char q) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, ∀ᶠ j : ℕ in atTop, (Real.log X) ^ 2 / 2 < linearJump g χ X j := by
  change (∀ B : ℕ, ∃ p > B, p.Prime ∧ (p+2).Prime) ↔ _
  rw [tp06_iff_corrected_positive]
  constructor
  · intro hf
    exact (hf.and_eventually (linearJump_test g χ)).mono fun _ hx =>
      hx.2.mono fun _ he => he.mpr hx.1
  · intro hf
    refine (hf.and_eventually (linearJump_test g χ)).mono ?_
    intro X hx
    obtain ⟨j,hj,hj'⟩ := (hx.1.and hx.2).exists
    exact hj'.mp hj

run_cmd do
  for decl in [``square_only,
      ``linearJump_limit,
      ``linearJump_test,
      ``twins_iff_linearJump] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDivisorProgressions
end
