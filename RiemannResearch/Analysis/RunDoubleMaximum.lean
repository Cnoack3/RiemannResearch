import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunRiseBlockLower
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Four observations for a double maximum of the sampled prime spectrum

The three-term recurrence for the second cosine isolates the first
when the step cosines differ. If the step cosines agree, their absolute
half-step observations agree too, and the weight difference survives.
Two overlapping triples therefore detect the first cosine at adjacent
positions. The equal-weight case uses the product formula separately.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

private theorem cos_step_rec (x t : ℝ) :
    Real.cos ((t+2)*x) + Real.cos (t*x) =
      2 * Real.cos x * Real.cos ((t+1)*x) := by
  have hp : Real.cos ((t+2)*x) = Real.cos ((t+1)*x + x) := by congr 1; ring
  have hm : Real.cos (t*x) = Real.cos ((t+1)*x - x) := by congr 1; ring
  rw [hp,hm,Real.cos_add,Real.cos_sub]
  ring

/-- Identical step cosines give identical absolute values at odd half-steps. -/
theorem half_cos_abs_eq {x y : ℝ} (h : Real.cos x = Real.cos y) (r : ℕ) :
    |Real.cos (((r : ℝ) + 1 / 2) * x)| = |Real.cos (((r : ℝ) + 1 / 2) * y)| := by
  have hn (n : ℕ) : Real.cos ((n:ℝ)*x) = Real.cos ((n:ℝ)*y) ∧
      Real.cos (((n:ℝ)+1)*x) = Real.cos (((n:ℝ)+1)*y) := by
    induction n with
    | zero => simp [h]
    | succ n ih =>
      rw [Nat.cast_succ, show (n:ℝ)+1+1 = n+2 by ring]
      refine ⟨ih.2,?_⟩
      have ht := cos_step_rec x n
      rw [ih.1,ih.2,h] at ht
      linarith only [ht,cos_step_rec y n]
  have he := (hn (2*r+1)).1
  push_cast at he
  rw [show (2*(r:ℝ)+1)*x = 2*(((r:ℝ)+1/2)*x) by ring,
      show (2*(r:ℝ)+1)*y = 2*(((r:ℝ)+1/2)*y) by ring,
      Real.cos_two_mul,Real.cos_two_mul] at he
  have hh : Real.cos (((r:ℝ)+1/2)*x)^2 = Real.cos (((r:ℝ)+1/2)*y)^2 := by linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hh]

private def halfCos (x : ℝ) (r : ℕ) := Real.cos (((r : ℝ) + 1 / 2) * x)

private theorem half_rec (x : ℝ) (r : ℕ) :
    halfCos x (r+2) + halfCos x r = 2 * Real.cos x * halfCos x (r+1) := by
  unfold halfCos
  push_cast
  rw [show (r:ℝ)+2+1/2 = r+1/2+2 by ring, show (r:ℝ)+1+1/2 = r+1/2+1 by ring]
  exact cos_step_rec x _

/-- Three small weighted sums force the middle cosine to be small.
When the steps coincide in cosine, the unequal weights separate the waves. -/
private theorem small_middle {x y A B : ℝ} (ha : 0 < A) (hb : 0 < B) (hne : A ≠ B)
    {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℕ,
      (∀ i : ℕ, i < 3 → |A * halfCos x (r + i) + B * halfCos y (r + i)| < ε) →
      |halfCos x (r+1)| < c := by
  let f := fun i => A * halfCos x i + B * halfCos y i
  by_cases h : Real.cos x = Real.cos y
  · have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine ⟨|A-B| * c,by positivity,?_⟩
    intro r hr
    have he : |halfCos y (r+1)| = |halfCos x (r+1)| := (half_cos_abs_eq h _).symm
    have hle : |A-B| * |halfCos x (r+1)| ≤ |f (r+1)| := by
      let u := A * halfCos x (r+1)
      let v := B * halfCos y (r+1)
      have hu : |u| = A * |halfCos x (r+1)| := by
        unfold u
        rw [abs_mul, abs_of_pos ha]
      have hv : |v| = B * |halfCos x (r+1)| := by
        unfold v
        rw [abs_mul,abs_of_pos hb,he]
      rw [← abs_abs (halfCos x (r+1)),← abs_mul,sub_mul,← hu,← hv]
      change abs (|u| - |v|) ≤ |u+v|
      have h₁ := abs_add_le (u+v) (-v)
      have h₂ := abs_add_le (u+v) (-u)
      rw [show u+v + -v = u by ring,abs_neg] at h₁
      rw [show u+v + -u = v by ring,abs_neg] at h₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (mul_lt_mul_iff_right₀ hpos).mp (hle.trans_lt (hr 1 (by decide)))
  · let D := 2 * A * (Real.cos x - Real.cos y)
    have hd : 0 < |D| := abs_pos.mpr
      (mul_ne_zero (by positivity) (sub_ne_zero.mpr h))
    let ε := |D| * c / 4
    refine ⟨ε,by unfold ε; positivity,?_⟩
    intro r hr
    have h₀ : |f r| < ε := hr 0 (by decide)
    have h₁ : |f (r+1)| < ε := hr 1 (by decide)
    have h₂ : |f (r+2)| < ε := hr 2 (by decide)
    have he : D * halfCos x (r+1) =
        f (r+2) + f r + -(2 * Real.cos y * f (r+1)) := by
      unfold D f
      linear_combination -A * half_rec x r - B * half_rec y r
    apply (mul_lt_mul_iff_right₀ hd).mp
    rw [← abs_mul,he]
    have hy : |2 * Real.cos y * f (r+1)| ≤ 2 * |f (r+1)| := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.abs_cos_le_one y]) (abs_nonneg _)
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_neg]
    have hε : 4 * ε = |D| * c := by unfold ε; ring
    linarith only [abs_add_le (f (r+2)) (f r),hy,h₀,h₁,h₂,hε]

/-- One of four consecutive weighted readings is uniformly separated
from zero. Only the first cosine needs to avoid exact half-step zeros. -/
theorem four_weighted_cos_floor {x y A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hne : A ≠ B) (hx : ∀ r : ℕ, Real.cos (((r : ℝ) + 1 / 2) * x) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℕ, ∃ i : ℕ, i < 4 ∧ ε ≤
      |A * Real.cos ((((r+i : ℕ):ℝ)+1/2)*x) + B * Real.cos ((((r+i : ℕ):ℝ)+1/2)*y)| := by
  obtain ⟨c,hc,hpair⟩ := cos_pair_floor x (by decide : 0 < (1:ℕ)) hx
  obtain ⟨ε,he,hsmall⟩ := small_middle (x := x) (y := y) ha hb hne (half_pos hc)
  refine ⟨ε,he,?_⟩
  intro r
  by_contra! h
  have h₁ := hsmall r fun i hi => h i (by omega)
  have h₂ := hsmall (r+1) fun i hi => by
    rw [Nat.add_assoc]
    exact h (1+i) (by omega)
  have hlt := add_lt_add h₁ h₂
  rw [add_halves] at hlt
  exact hlt.not_ge (hpair (r+1))

/-- Four consecutive centers on a surviving progression detect at
least one incident jump when the two leaders have different weights. -/
theorem jumpLog_four_of_unequal {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v + 1).factorization 2 = j) {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d)
    {z w : ℂ} (hne : z ≠ w) (hl : leaders j d = {z,w}) (hm : zeroMult z ≠ zeroMult w)
    (hx : ∀ r : ℕ, Real.cos (((r:ℝ)+1/2)*(stride v * freq j z)) ≠ 0)
    {b : ℝ} (hb : 0 ≤ b) (hp : b < d) :
    ∀ᶠ r : ℕ in atTop, ∃ i : ℕ, i < 4 ∧ b < jumpLog (runIndex v (r + i)) := by
  have hz : z ∈ leaders j d := by rw [hl]; simp
  have hw : w ∈ leaders j d := by rw [hl]; simp
  have ha : 0 < (zeroMult z : ℝ) := Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp hz).1)
  have hc : 0 < (zeroMult w : ℝ) := Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp hw).1)
  have hm' : (zeroMult z : ℝ) ≠ (zeroMult w : ℝ) := by exact_mod_cast hm
  obtain ⟨ε,he,hf⟩ := four_weighted_cos_floor (y := stride v * freq j w)
    (by positivity : 0 < 2 * (zeroMult z : ℝ)) (by positivity : 0 < 2 * (zeroMult w : ℝ))
    (by intro heq; apply hm'; linarith only [heq]) hx
  obtain ⟨R,hR⟩ := eventually_atTop.mp (leadingWave_small_of_jumpLog_le hv hs hmx hb hp he)
  filter_upwards [eventually_ge_atTop R] with r hr
  obtain ⟨i,hi,hfi⟩ := hf r
  refine ⟨i,hi,lt_of_not_ge fun h => ?_⟩
  have hsmall := hR (r + i) (hr.trans (Nat.le_add_right _ _)) h
  rw [leadingWave,hl,Finset.sum_pair hne,wave,wave,runCenter_on,
    mul_comm (stride v),mul_assoc _ (stride v) (freq j z),
    mul_assoc _ (stride v) (freq j w)] at hsmall
  exact hfi.not_gt hsmall

/-- A hit in each group of four centers yields distinct forward jumps for
every fixed number of groups, with only one boundary index. -/
theorem rise_block_of_four {v : ℕ} (hv : 0 < v) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ᶠ r : ℕ in atTop, ∃ i : ℕ, i < 4 ∧ b < jumpLog (runIndex v (r + i))) (K : ℕ) :
    ∀ᶠ a : ℕ in atTop, K ≤
      runCount (fun n => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n)
        a (2^(v+1)*(4*K)+1) := by
  have hmiss : ∀ᶠ r : ℕ in atTop, ((Finset.range (4*K)).filter
      fun i => jumpLog (runIndex v (r + i)) ≤ b).card ≤ 3*K := by
    obtain ⟨R,hR⟩ := eventually_atTop.mp hf
    filter_upwards [eventually_ge_atTop R] with r hr
    let P := fun i => jumpLog (runIndex v (r + i)) ≤ b
    have hh (a : ℕ) : ∃ n, a ≤ n ∧ n < a+4 ∧ ¬P n := by
      obtain ⟨i,hi,hj⟩ := hR (r+a) (hr.trans (Nat.le_add_right _ _))
      rw [Nat.add_assoc] at hj
      exact ⟨a+i,by omega,by omega,not_le.mpr hj⟩
    have hcount := runCount_of_blocks hh 0 (4*K) K (by omega)
    have hn : K ≤ ((Finset.range (4*K)).filter (fun i => ¬P i)).card := by
      simpa [runCount] using hcount
    have ht : ((Finset.range (4*K)).filter P).card +
        ((Finset.range (4*K)).filter fun i => ¬P i).card = 4*K := by
      rw [Finset.card_filter_add_card_filter_not,Finset.card_range]
    change ((Finset.range (4*K)).filter P).card ≤ 3*K
    omega
  filter_upwards [rise_block_of_few_misses hv hb (4*K) (3*K) hmiss] with a ha
  omega

/-- A double maximum of unequal multiplicities needs only one of
the two shortest periods. No separation of the step cosines is assumed. -/
theorem rise_block_lower_of_unequal {j q : ℕ} (hj : 5 ≤ j) (hq : q = 2 ^ (2 ^ (j - 4)))
    {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d) {z w : ℂ} (hne : z ≠ w)
    (hl : leaders j d = {z,w}) (hm : zeroMult z ≠ zeroMult w) :
    ∃ Q : ℕ, (Q = q ∨ Q = q^3) ∧ ∀ b : ℝ, 0 ≤ b → b < d → ∀ K : ℕ,
      ∀ᶠ a : ℕ in atTop, K ≤
        runCount (fun n => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n)
          a (Q*(4*K)+1) := by
  obtain ⟨v,w',hv,hw,hlt,hvo,hwo,hvs,hws⟩ := first_two_valuations hj
  rcases two_stride_cos hvo hwo hlt (freq j z) with h | h
  · refine ⟨2^(v+1),Or.inl (by rw [hv,hq]),?_⟩
    obtain ⟨m,hmv⟩ := hvo
    intro b hb hp K
    have hvp : 0 < v := by omega
    exact rise_block_of_four hvp hb (jumpLog_four_of_unequal hvp hvs hmx hne hl hm h hb hp) K
  · refine ⟨2^(w'+1),Or.inr (by rw [hw, mul_comm 3, pow_mul, hq]),?_⟩
    intro b hb hp K
    have hwp : 0 < w' := by omega
    exact rise_block_of_four hwp hb (jumpLog_four_of_unequal hwp hws hmx hne hl hm h hb hp) K

/-- Uniform four-observation bound for any double maximum. -/
theorem rise_block_lower_of_double {j q : ℕ} (hj : 5 ≤ j) (hq : q = 2 ^ (2 ^ (j - 4)))
    {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d) {z w : ℂ} (hne : z ≠ w)
    (hl : leaders j d = {z,w}) :
    ∃ Q : ℕ, (Q = q ∨ Q = q^3 ∨ Q = q^5) ∧ ∀ b : ℝ, 0 ≤ b → b < d → ∀ K : ℕ,
      ∀ᶠ a : ℕ in atTop, K ≤
        runCount (fun n => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n)
          a (Q*(4*K)+1) := by
  by_cases hm : zeroMult z = zeroMult w
  · obtain ⟨Q,hQ,h⟩ := rise_block_lower_of_pair hj hq hmx hne hl hm
    refine ⟨Q,hQ,?_⟩
    intro b hb hp K
    filter_upwards [h b hb hp (4*K)] with a ha
    omega
  · obtain ⟨Q,hQ,h⟩ := rise_block_lower_of_unequal hj hq hmx hne hl hm
    exact ⟨Q,hQ.imp_right Or.inl,h⟩

#print axioms rise_block_lower_of_double
#print axioms half_cos_abs_eq
#print axioms four_weighted_cos_floor
#print axioms jumpLog_four_of_unequal
#print axioms rise_block_of_four
#print axioms rise_block_lower_of_unequal

end RiemannResearch.Analysis.PrimeRuns
