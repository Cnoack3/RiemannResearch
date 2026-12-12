/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunOddSupport
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.HeatPrimeInversion
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# An absolute weight for the prime powers left after squares

The remaining nonzero von Mangoldt terms have exponent at least three.
Writing their indices as p^(k+3) gives a summable factor Λ(p) p^(-6/5)
and the geometric factor (2^(-2/5))^k. Both are independent of the
Gaussian center and width.
-/

noncomputable section
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.PrimeRuns

def oddCost (n : ℕ) : ℝ := by
  classical
  exact if oddSupport n then (Λ n : ℝ) * Real.exp (-(2/5 * Real.log n)) else 0

theorem oddCost_nonneg (n : ℕ) : 0 ≤ oddCost n := by
  unfold oddCost
  split
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  · exact le_rfl

private def oddMajorant (p : ℕ) : ℝ :=
  ‖LSeries.term (fun r => (Λ r : ℂ)) ((6/5 : ℝ) : ℂ) p‖

private theorem summable_oddMajorant : Summable oddMajorant := by
  have hs : LSeriesSummable (fun r => (Λ r : ℂ)) ((6/5 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt
      (by norm_num : 1 < ((6/5 : ℝ) : ℂ).re)
  exact hs.norm

private theorem oddMajorant_prime {p : ℕ} (hp : p.Prime) :
    oddMajorant p = (Λ p : ℝ) * Real.exp (-(6/5 * Real.log p)) := by
  rw [oddMajorant,LSeries.term_of_ne_zero hp.ne_zero,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos hp.pos,Complex.ofReal_re,
    Real.rpow_def_of_pos (by exact_mod_cast hp.pos : 0 < (p : ℝ)),
    Real.exp_neg,div_eq_mul_inv,mul_comm (Real.log (p:ℝ))]

private def oddRatio : ℝ := Real.exp (-(2/5 * Real.log 2))

private theorem oddRatio_pos : 0 < oddRatio := Real.exp_pos _

private theorem summable_oddRatio : Summable (fun k : ℕ => oddRatio ^ k) := by
  apply summable_geometric_of_lt_one oddRatio_pos.le
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn : -(2/5 * Real.log 2) < 0 := neg_lt_zero.mpr (by positivity)
  simpa only [oddRatio,Real.exp_zero] using Real.exp_lt_exp.mpr hn

/-- A nonzero cost admits a representation with exponent k+3.
No uniqueness assertion about the representation is needed. -/
private theorem oddCost_code {n : ℕ} (hn : oddCost n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ n = p^(k+3) := by
  classical
  have hs : oddSupport n := by
    by_contra h
    exact hn (by simp [oddCost,h])
  have hm : (Λ n : ℝ) ≠ 0 := by
    intro h
    exact hn (by simp [oddCost,h])
  obtain ⟨p,a,hprime,ha,he⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm
  have hp : p.Prime := Nat.prime_iff.mpr hprime
  have hn' : n = p^a := he.symm
  have hthree : 3 ≤ a := by
    by_contra h
    rcases (show a = 1 ∨ a = 2 by omega) with h1 | h2
    · exact hs.1 (by rw [hn',h1,pow_one]; exact hp)
    · exact hs.2 ⟨p,by rw [hn',h2,pow_two]⟩
  refine ⟨p,a-3,hp,?_⟩
  rw [Nat.sub_add_cancel hthree,hn']

private theorem oddCost_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    oddCost (p^(k+3)) ≤ oddMajorant p * oddRatio^k := by
  have hlog : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hm : (Λ (p^(k+3)) : ℝ) = Λ p := by
    exact ArithmeticFunction.vonMangoldt_apply_pow (by omega)
  unfold oddCost
  split
  · rw [hm,Nat.cast_pow,Real.log_pow,oddMajorant_prime hp,oddRatio,
      ← Real.exp_nat_mul,mul_assoc (Λ p : ℝ),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)]
  · exact mul_nonneg (norm_nonneg _) (pow_nonneg oddRatio_pos.le _)

/-- Bound each finite partial sum by a rectangle of prime and exponent
coordinates. Two distinct integers cannot use the same coordinate pair. -/
theorem summable_oddCost : Summable oddCost := by
  classical
  have hex (n : ℕ) : ∃ y : ℕ × ℕ, oddCost n ≠ 0 →
      n = y.1 ^ (y.2+3) ∧ oddCost n ≤ oddMajorant y.1 * oddRatio ^ y.2 := by
    by_cases hn : oddCost n = 0
    · exact ⟨(0,0),fun h => (h hn).elim⟩
    obtain ⟨p,k,hp,he⟩ := oddCost_code hn
    refine ⟨(p,k),fun _ => ⟨he,?_⟩⟩
    rw [he]
    exact oddCost_power hp k
  let w := fun n => Classical.choose (hex n)
  let G := fun y : ℕ × ℕ => oddMajorant y.1 * oddRatio ^ y.2
  have hw (n : ℕ) (hn : oddCost n ≠ 0) :
      n = (w n).1 ^ ((w n).2+3) ∧ oddCost n ≤ G (w n) :=
    Classical.choose_spec (hex n) hn
  have ha (p : ℕ) : 0 ≤ oddMajorant p := norm_nonneg _
  have hb (k : ℕ) : 0 ≤ oddRatio ^ k := pow_nonneg oddRatio_pos.le _
  refine summable_of_sum_le (f := oddCost) oddCost_nonneg
    (c := (∑' p, oddMajorant p) * ∑' k : ℕ, oddRatio ^ k) ?_
  intro s
  let U := s.filter (fun n => oddCost n ≠ 0)
  let P := U.image (fun n => (w n).1)
  let K := U.image (fun n => (w n).2)
  have hu (n : ℕ) (hn : n ∈ U) : oddCost n ≠ 0 := (Finset.mem_filter.mp hn).2
  have hinj : Set.InjOn w (↑U : Set ℕ) := by
    intro i hi j hj hij
    exact (hw i (hu i hi)).1.trans
      ((congrArg (fun y : ℕ × ℕ => y.1 ^ (y.2+3)) hij).trans (hw j (hu j hj)).1.symm)
  have hsub : U.image w ⊆ P ×ˢ K := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨n,hn,rfl⟩,
      Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩
  calc
    _ = ∑ n ∈ U, oddCost n := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hno
      by_contra hne
      exact hno (Finset.mem_filter.mpr ⟨hn,hne⟩)
    _ ≤ ∑ n ∈ U, G (w n) := Finset.sum_le_sum fun n hn => (hw n (hu n hn)).2
    _ = ∑ y ∈ U.image w, G y := by rw [Finset.sum_image hinj]
    _ ≤ ∑ y ∈ P ×ˢ K, G y := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun y _ _ => mul_nonneg (ha y.1) (hb y.2))
    _ = (∑ p ∈ P, oddMajorant p) * ∑ k ∈ K, oddRatio^k := by
      simp only [G,Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_mul
      (summable_oddMajorant.sum_le_tsum _ (fun p _ => ha p))
      (summable_oddRatio.sum_le_tsum _ (fun k _ => hb k))
      (Finset.sum_nonneg fun k _ => hb k) (tsum_nonneg ha)

#print axioms oddCost_nonneg
#print axioms summable_oddCost

end RiemannResearch.Analysis.PrimeRuns
