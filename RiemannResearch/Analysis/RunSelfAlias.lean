import RiemannResearch.Analysis.StrideParity
import RiemannResearch.Analysis.RunRiseLogarithmic
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A fixed conjugate pair cannot hide at unbounded slopes
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Section 9.
Two exceptional slopes suffice to fix a common grid after clearing
denominators. Later equalities would force a power of two dividing a
positive integer smaller than that power.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

private theorem grid_smul {u : ℕ} {x : ℝ} (h : strideGrid u x) (m : ℕ) :
    strideGrid u (m*x) := by
  obtain ⟨k,a,b,hk,he⟩ := h
  refine ⟨k,m*a,m*b,hk,?_⟩
  push_cast
  linear_combination (m : ℝ)*he

private theorem grid_even {x : ℝ} {u d m : ℕ}
    (h : strideGrid u (m*x)) (hn : ¬strideGrid (u+d) x) : Even m := by
  by_contra ho
  have hom : Odd (m : ℤ) := by exact_mod_cast Nat.not_even_iff_odd.mp ho
  obtain ⟨k,a,b,hk,he⟩ := h
  apply hn
  apply strideGrid_mono (w := u) _ (Nat.le_add_right _ _)
  refine ⟨k*m,a,b,hk.mul hom,?_⟩
  push_cast
  linear_combination he

private theorem grid_lower {x : ℝ} {u d m : ℕ} (hm : 0 < m)
    (h : strideGrid u (m*x)) (hn : ¬strideGrid (u+d) x) :
    2^(d+1) ≤ m := by
  induction d generalizing m u with
  | zero =>
    obtain ⟨l,rfl⟩ := grid_even h hn
    norm_num
    omega
  | succ d ih =>
    obtain ⟨l,rfl⟩ := grid_even h hn
    have hg : strideGrid (u+1) (l*x) := by
      obtain ⟨k,a,b,hk,he⟩ := h
      refine ⟨k,a,b,hk,?_⟩
      push_cast at he
      rw [pow_succ]
      linear_combination he
    have hi := ih (by omega : 0 < l) hg (by rwa [show u+1+d=u+(d+1) by omega])
    rw [pow_succ]
    omega

private theorem lt_pow_two (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem self_grid_contradiction (A B : ℝ) {a b j ka kb k : ℕ}
    (ha5 : 5 ≤ a) (hab : a < b) (hbj : b < j)
    (hv : max (testValuation a ka + 1) (testValuation b kb + 1) + (b+j) ≤ testValuation j k)
    {ma mb m : ℤ} (hma : Odd ma) (hmb : Odd mb) (hm : Odd m)
    (ha : stride (testValuation a ka) * (A + B / (a:ℝ)) = (ma:ℝ))
    (hb : stride (testValuation b kb) * (A + B / (b:ℝ)) = (mb:ℝ))
    (he : stride (testValuation j k) * (A + B / (j:ℝ)) = (m:ℝ)) : False := by
  let x : ℕ → ℝ := fun j => A + B / (j:ℝ)
  let U := max (testValuation a ka + 1) (testValuation b kb + 1)
  have hA : strideGrid U (x a) :=
    strideGrid_mono (odd_stride_step (testValuation_odd ha5 ka).1 hma ha).1 (le_max_left _ _)
  have hB : strideGrid U (x b) :=
    strideGrid_mono (odd_stride_step (testValuation_odd (by omega : 5 ≤ b) kb).1 hmb hb).1
      (le_max_right _ _)
  have hmul : strideGrid U ((((b-a)*j : ℕ) : ℝ) * x j) := by
    convert strideGrid_sub (grid_smul hB ((j-a)*b)) (grid_smul hA ((j-b)*a)) using 1
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    have hj' : 0 < j := by omega
    unfold x
    simp only [Nat.cast_mul, Nat.cast_sub hab.le, Nat.cast_sub (show a ≤ j by omega),
      Nat.cast_sub (show b ≤ j by omega)]
    field_simp
    <;> ring
  have hn := (odd_stride_step (testValuation_odd (by omega : 5 ≤ j) k).1 hm he).2
  have hlo := grid_lower (Nat.mul_pos (Nat.sub_pos_of_lt hab) (by omega : 0 < j))
    hmul (d := b+j) (fun h' => hn (strideGrid_mono h' hv))
  have hi := Nat.mul_le_mul (show b-a ≤ 2^b by have := lt_pow_two b; omega) (lt_pow_two j).le
  rw [← pow_add] at hi
  rw [pow_succ] at hlo
  have : 0 < (2:ℕ)^(b+j) := by positivity
  omega

/-- For one fixed progression index, no three slopes from 16 onward
can all hide the same conjugate pair. The threshold is independent of A,B. -/
theorem no_three_self (A B : ℝ) (k : ℕ) {a b j : ℕ}
    (ha : 16 ≤ a) (hab : a < b) (hbj : b < j)
    (ha' : ∃ m : ℤ, Odd m ∧ stride (testValuation a k) * (A + B / (a:ℝ)) = (m:ℝ))
    (hb' : ∃ m : ℤ, Odd m ∧ stride (testValuation b k) * (A + B / (b:ℝ)) = (m:ℝ))
    (hj' : ∃ m : ℤ, Odd m ∧ stride (testValuation j k) * (A + B / (j:ℝ)) = (m:ℝ)) :
    False := by
  obtain ⟨ma,hma,ha'⟩ := ha'
  obtain ⟨mb,hmb,hb'⟩ := hb'
  obtain ⟨m,hm,hj'⟩ := hj'
  refine self_grid_contradiction A B (by omega) hab hbj ?_ hma hmb hm ha' hb' hj'
  have hx (i : ℕ) (hi : i < j) : testValuation i k + 1 + (b+j) ≤ testValuation j k := by
    unfold testValuation runIndex
    have hu := Nat.mul_le_mul_right (2*(k+1)+1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show i-4 ≤ j-5 by omega))
    have hl := Nat.mul_le_mul_left (2^(j-5)) (show 3 ≤ 2*(k+1)+1 by omega)
    have hp : 2^(j-4) * (2*(k+1)+1) = 2 * (2^(j-5) * (2*(k+1)+1)) := by
      rw [show j-4 = j-5+1 by omega, pow_succ]
      ring
    have := lt_pow_two (j-5)
    omega
  have ha₁ := hx a (hab.trans hbj)
  have hb₁ := hx b hbj
  omega

/-- Uniform even over an unrestricted choice of the progression index. -/
theorem eventually_no_self (A B : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ¬ ∃ m : ℤ, Odd m ∧
      stride (testValuation j k) * (A + B / (j:ℝ)) = (m:ℝ) := by
  let x : ℕ → ℝ := fun j => A + B / (j:ℝ)
  by_contra h
  have hf : ∃ᶠ j : ℕ in atTop, ∃ k : ℕ, ∃ m : ℤ, Odd m ∧
      stride (testValuation j k) * x j = (m:ℝ) := by
    exact fun he => h (he.mono fun j hj k hk => hj ⟨k,hk⟩)
  obtain ⟨a,⟨ka,ma,hma,ha⟩,ha5⟩ := (hf.and_eventually (eventually_ge_atTop 5)).exists
  obtain ⟨b,⟨kb,mb,hmb,hb⟩,hab⟩ := (hf.and_eventually (eventually_gt_atTop a)).exists
  let U := max (testValuation a ka + 1) (testValuation b kb + 1)
  obtain ⟨j,⟨k,m,hm,he⟩,hj⟩ := (hf.and_eventually (eventually_ge_atTop (U+b+12))).exists
  have hv : U + (b+j) ≤ testValuation j k := by
    unfold testValuation runIndex
    have hl := Nat.mul_le_mul_left (2^(j-4)) (show 3 ≤ 2*(k+1)+1 by omega)
    have := lt_pow_two (j-4)
    omega
  exact self_grid_contradiction A B ha5 hab (by omega : b < j) hv hma hmb hm ha hb he

#print axioms no_three_self
#print axioms eventually_no_self
end RiemannResearch.Analysis.PrimeRuns
