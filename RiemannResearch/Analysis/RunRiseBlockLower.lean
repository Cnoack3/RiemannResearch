import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunGapLog
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.StrideParity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Distinct upward jumps on the first two valuation progressions

An odd half-step zero on each progression would put one common
frequency both inside and outside the larger stride grid. On a
surviving progression, at most one center in each late fixed block
misses the exponential threshold. Count the resulting distinct edges
in the original sequence, retaining the extra boundary position.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- A zero at an odd half-step gives an odd integral multiple of π. -/
private theorem odd_phase {v r : ℕ} {x : ℝ}
    (h : Real.cos (((r : ℝ) + 1 / 2) * (stride v * x)) = 0) :
    ∃ m : ℤ, Odd m ∧ stride v * (x / Real.pi * (2*(r:ℝ)+1)) = (m:ℝ) := by
  obtain ⟨m,he⟩ := Real.cos_eq_zero_iff.mp h
  refine ⟨2*m+1, ⟨m,rfl⟩, ?_⟩
  rw [show stride v * (x / Real.pi * (2*(r:ℝ)+1)) =
      (stride v*x*(2*(r:ℝ)+1))/Real.pi by ring, div_eq_iff Real.pi_ne_zero]
  push_cast
  linarith only [he]

/-- A common real frequency cannot vanish at odd half-steps on two
different odd valuation progressions. -/
theorem two_stride_cos {v w : ℕ} (hv : Odd v) (hw : Odd w) (hlt : v < w) (x : ℝ) :
    (∀ r : ℕ, Real.cos (((r:ℝ)+1 / 2)*(stride v*x)) ≠ 0) ∨
    (∀ s : ℕ, Real.cos (((s:ℝ)+1 / 2)*(stride w*x)) ≠ 0) := by
  by_contra! h
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := h
  obtain ⟨m,hm,hem⟩ := odd_phase hr
  obtain ⟨n,hn,hen⟩ := odd_phase hs
  let y := x / Real.pi * (2*(r:ℝ)+1) * (2*(s:ℝ)+1)
  have h₁ : stride v * y = ((m * (2 * (s:ℤ)+1) : ℤ) : ℝ) := by
    push_cast
    unfold y
    rw [← mul_assoc, hem]
  have h₂ : stride w * y = ((n * (2 * (r:ℤ)+1) : ℤ) : ℝ) := by
    push_cast
    unfold y
    rw [mul_right_comm (x / Real.pi), ← mul_assoc, hen]
  have hlow := (odd_stride_step hv (hm.mul (show Odd (2*(s:ℤ)+1) from ⟨(s:ℤ),rfl⟩)) h₁).1
  exact (odd_stride_step hw (hn.mul (show Odd (2*(r:ℤ)+1) from ⟨(r:ℤ),rfl⟩)) h₂).2
    (strideGrid_mono hlow hlt)

/-- The shortest valuation and the next one at a fixed slope. -/
theorem first_two_valuations {j : ℕ} (hj : 5 ≤ j) :
    ∃ v w : ℕ, v+1 = 2^(j-4) ∧ w+1 = 3*2^(j-4) ∧ v < w ∧ Odd v ∧ Odd w ∧
      4 + (v+1).factorization 2 = j ∧ 4 + (w+1).factorization 2 = j := by
  have spec (k : ℕ) : Odd (runIndex (j-4) k - 1) ∧
      4 + (runIndex (j-4) k - 1 + 1).factorization 2 = j := by
    rw [Nat.sub_add_cancel (runIndex_pos _ _)]
    have h := runIndex_factorization (j-4) k
    have hd : 2 ∣ runIndex (j-4) k := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at h
      omega
    obtain ⟨m,hm⟩ := hd
    have := runIndex_pos (j-4) k
    exact ⟨⟨m-1,by omega⟩,by omega⟩
  refine ⟨runIndex (j-4) 0 - 1,runIndex (j-4) 1 - 1,?_,?_,?_,
    (spec 0).1,(spec 1).1,(spec 0).2,(spec 1).2⟩
  · rw [Nat.sub_add_cancel (runIndex_pos _ _)]
    simp [runIndex]
  · rw [Nat.sub_add_cancel (runIndex_pos _ _)]
    unfold runIndex
    ring
  · have hp : 0 < (2:ℕ)^(j-4) := by positivity
    norm_num [runIndex]
    omega

/-- Count disjoint incoming or outgoing edges, losing at most one
center in a block of K consecutive observations. -/
theorem rise_block_of_pairs {v : ℕ} (hv : 0 < v) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ h : ℕ, 0 < h → ∀ᶠ r : ℕ in atTop,
      b < jumpLog (runIndex v r) ∨ b < jumpLog (runIndex v (r+h))) (K : ℕ) :
    ∀ᶠ a : ℕ in atTop, K ≤
      runCount (fun n => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n)
        a (2^(v+1)*K+1) + 1 := by
  classical
  let P := fun n : ℕ => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n
  have hf : ∀ᶠ r : ℕ in atTop, ∀ h : ↥(Finset.Icc 1 K),
      b < jumpLog (runIndex v r) ∨ b < jumpLog (runIndex v (r+h.val)) :=
    Filter.eventually_all.mpr fun h => hp h.val (Finset.mem_Icc.mp h.property).1
  obtain ⟨R,hR⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (runIndex v R)] with a ha
  obtain ⟨r,hr⟩ := runIndex_block v (a+1) K
  let c := fun i => runIndex v (r+i)
  have hc (i : ℕ) (hi : i < K) : a+1 ≤ c i ∧ c i < a+1+2^(v+1)*K := hr i hi
  have mono : StrictMono (runIndex v) := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (by omega : 2*i+1 < 2*j+1) (by positivity)
  let S := (Finset.range K).filter fun i => b < jumpLog (c i)
  have unique (i j : ℕ) (hi : i < K) (hj : j < K) (hij : i < j)
      (h₁ : i ∉ S) (h₂ : j ∉ S) : False := by
    have hri : R ≤ r+i := le_of_not_gt fun h =>
      (mono h).not_ge (ha.trans (Nat.le_of_succ_le (hc i hi).1))
    have hx := hR (r+i) hri ⟨j-i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    change b < jumpLog (c i) ∨ b < jumpLog (runIndex v (r+i+(j-i))) at hx
    rw [show r+i+(j-i) = r+j by omega] at hx
    exact hx.elim (fun h => h₁ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩))
      (fun h => h₂ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,h⟩))
  have hcard : K ≤ S.card + 1 := by
    have hd : ((Finset.range K) \ S).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi',h₁⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hj',h₂⟩ := Finset.mem_sdiff.mp hj
      have hu := Finset.mem_range.mp hi'
      have hv' := Finset.mem_range.mp hj'
      exact le_antisymm (le_of_not_gt fun h => unique j i hv' hu h h₂ h₁)
        (le_of_not_gt fun h => unique i j hu hv' h h₁ h₂)
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range] at hd
    change K - S.card ≤ 1 at hd
    omega
  have hit (i : ℕ) (hi : i ∈ S) : ∃ n, n ≤ c i ∧ c i ≤ n+1 ∧ P n := by
    obtain ⟨hi',hlog⟩ := Finset.mem_filter.mp hi
    have hci := (hc i (Finset.mem_range.mp hi')).1
    have hpos : 0 < runCenter (c i) :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < c i by omega)) (le_runCenter _)
    have hj : Real.exp (runCenter (c i)*b) < jumpSize (c i) := by
      have he := (lt_div_iff₀ hpos).mp hlog
      rw [mul_comm] at he
      exact (Real.lt_log_iff_exp_lt (lt_of_lt_of_le one_pos
        (show 1 ≤ jumpSize (c i) from le_max_left _ _))).mp he
    have he (n : ℕ) (hn : n ≤ c i) : Real.exp ((n:ℝ)*b) ≤ Real.exp (runCenter (c i)*b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hn).trans (le_runCenter _)) hb)
    unfold jumpSize at hj
    have hh := (lt_max_iff.mp hj).resolve_left
      (not_lt.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hpos.le hb)))
    rcases lt_max_iff.mp hh with h | h
    · refine ⟨c i-1,by omega,by omega,?_⟩
      change Real.exp (((c i-1 : ℕ):ℝ)*b) <
        sampled runReading (c i-1+1) - sampled runReading (c i-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ c i)]
      exact (he _ (by omega)).trans_lt h
    · exact ⟨c i,le_rfl,by omega,(he _ le_rfl).trans_lt h⟩
  choose! f h₁ h₂ h₃ using hit
  have inc (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (h : i < j) : f i < f j := by
    have hs : c i + 2 ≤ c j := by
      have hp : 4 ≤ (2:ℕ)^(v+1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ v+1)
      have hle := mono.monotone (show r+i+1 ≤ r+j by omega)
      rw [runIndex_add v (r+i) 1, Nat.mul_one] at hle
      unfold c
      omega
    have := h₁ i hi
    have := h₂ j hj
    omega
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h => (inc j i hj hi h).ne he.symm)
      (le_of_not_gt fun h => (inc i j hi hj h).ne he)
  have hsub : S.image f ⊆ (Finset.range (a+(2^(v+1)*K+1))).filter
      (fun n => a ≤ n ∧ P n) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have := hc i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have := h₁ i hi
    have := h₂ i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,h₃ i hi⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hle
  exact hcard.trans (Nat.add_le_add_right hle 1)

/-- With one fastest mode the block length uses either the first
period or its cube. The chosen period works for every block size
and every nonnegative exponent below the leading rate. -/
theorem rise_block_lower_of_unique {j q : ℕ} (hj : 5 ≤ j) (hq : q = 2 ^ (2 ^ (j - 4)))
    {z : ℂ} (hz : FirstLeader j z)
    (hu : ∀ {w}, w ∈ modes j → rate j w = rate j z → w = z) :
    ∃ Q : ℕ, (Q = q ∨ Q = q^3) ∧ ∀ b : ℝ, 0 ≤ b → b < rate j z → ∀ K : ℕ,
      ∀ᶠ a : ℕ in atTop, K ≤
        runCount (fun n => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n)
          a (Q*K+1) + 1 := by
  obtain ⟨v,w,hv,hw,hlt,hvo,hwo,hvs,hws⟩ := first_two_valuations hj
  rcases two_stride_cos hvo hwo hlt (freq j z) with h | h
  · refine ⟨2^(v+1),Or.inl (by rw [hv,hq]),?_⟩
    obtain ⟨m,hm⟩ := hvo
    intro b hb hp K
    exact rise_block_of_pairs (v := v) (by omega) hb
      (fun _ hh => jumpLog_gap_of_cos (by omega) hvs hz hu h hb hp hh) K
  · refine ⟨2^(w+1),Or.inr (by rw [hw, mul_comm 3, pow_mul, hq]),?_⟩
    intro b hb hp K
    exact rise_block_of_pairs (v := w) (by omega) hb
      (fun _ hh => jumpLog_gap_of_cos (by omega) hws hz hu h hb hp hh) K

/-- The fixed-gap theorem also supplies a lower count for every
prescribed progression outside its common exceptional set. -/
theorem rise_block_lower_of_no_gapMiss {j : ℕ} (hj : 4 ≤ j) (hm : ¬ gapMiss j)
    (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (hp : b < slopeRate j) (K : ℕ) :
    ∀ᶠ a : ℕ in atTop, K ≤
      runCount (fun n => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n)
        a (2^(testValuation j k+1)*K+1) + 1 := by
  refine rise_block_of_pairs (testValuation_spec hj k).1 hb ?_ K
  intro h hh
  filter_upwards [(gapLog_tendsto hj hm k hh).eventually_const_lt hp] with r hr
  exact lt_max_iff.mp hr

#print axioms two_stride_cos
#print axioms first_two_valuations
#print axioms rise_block_of_pairs
#print axioms rise_block_lower_of_unique
#print axioms rise_block_lower_of_no_gapMiss

end RiemannResearch.Analysis.PrimeRuns
