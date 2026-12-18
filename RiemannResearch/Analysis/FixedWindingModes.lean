import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FiniteOrdinateTests
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Non-resonant winding modes at a fixed denominator

Source: Prime phases and winding classes, RH edition, p. i. For a prime
p the positive harmonics on the q-fold cover outside qℕ have zero
signed limit. An approximability condition isolates the remaining
step from polynomials to a given test. No discrepancy estimate for
a moving denominator is asserted.
-/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate

def winding (p q k : ℕ) : ℝ := k * Real.log p / q

theorem winding_pos {p q k : ℕ} (hp : p.Prime) (hq : 0 < q) (hk : ¬ q ∣ k) :
    0 < winding p q k := by
  have h : 0 < k := Nat.pos_of_ne_zero fun h => hk (by rw [h]; exact dvd_zero q)
  have hl := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  unfold winding
  positivity

theorem winding_nonresonance {p q k : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hk : ¬ q ∣ k) (n : ℕ) : winding p q k ≠ Real.log n := by
  intro he
  have hn : 0 < n := by
    by_contra! h
    have hz := winding_pos hp hq hk
    rw [he, Nat.eq_zero_of_le_zero h] at hz
    simp at hz
  have heq : p ^ k = n ^ q := by
    unfold winding at he
    have h := (div_eq_iff (by positivity : (q : ℝ) ≠ 0)).mp he
    rw [mul_comm (Real.log _)] at h
    have h' := congrArg Real.exp h
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp.pos),
      Real.exp_log (by exact_mod_cast hn)] at h'
    exact_mod_cast h'
  have hval := congrArg (fun a : ℕ => a.factorization p) heq
  change (p ^ k).factorization p = (n ^ q).factorization p at hval
  rw [hp.factorization_pow, Nat.factorization_pow] at hval
  exact hk ⟨n.factorization p, by simpa [Finsupp.smul_apply, smul_eq_mul] using hval⟩

theorem winding_main_zero {p q k : ℕ} (hp : p.Prime) (hq : 0 < q) (hk : ¬ q ∣ k) :
    mainMode (winding p q k) = 0 := by
  have hu := winding_pos hp hq hk
  have he : ¬ ∃ n : ℕ, winding p q k = Real.log n :=
    fun ⟨n, h⟩ => winding_nonresonance hp hq hk n h
  simp [mainMode, orient, hu, hu.ne', abs_of_pos hu, positiveMain, he]

theorem winding_limit {p q k : ℕ} (hp : p.Prime) (hq : 0 < q) (hk : ¬ q ∣ k) :
    Tendsto (fun T : ℝ => ordinateSum T (winding p q k) / (T : ℂ)) atTop (𝓝 0) := by
  simpa only [ordinateMode_eq, if_neg (winding_pos hp hq hk).ne', sub_zero,
    winding_main_zero hp hq hk] using ordinateMode_limit (winding p q k)

theorem winding_test {p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (M : ℝ → ℂ) (ha : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (k : Fin n → ℕ) (a : Fin n → ℂ),
      (∀ i, ¬ q ∣ k i) ∧ ∀ᶠ T : ℝ in atTop,
      ‖M T - ∑ i, a i * ordinateMode T (winding p q (k i))‖ ≤ ε) :
    Tendsto M atTop (𝓝 0) := by
  apply signed_limit_of_approx
  intro ε hε
  obtain ⟨n,k,a,hk,hm⟩ := ha ε hε
  refine ⟨n, fun i => winding p q (k i), a, ?_, hm⟩
  simpa only [fun i => winding_main_zero hp hq (hk i), mul_zero,
    Finset.sum_const_zero, sub_zero, norm_zero] using hε.le

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.winding_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms winding_limit

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.winding_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms winding_test

end RiemannResearch.Analysis.GeneralFrequencyFMZ
