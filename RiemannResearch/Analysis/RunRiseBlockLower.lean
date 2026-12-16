import RiemannResearch.Analysis.ActualZeroTailReflection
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
# Distinct upward jumps on the first valuation progressions

An odd half-step zero on each progression would put one common
frequency both inside and outside the larger stride grid. On a
surviving progression, at most one center in each late fixed block
misses the exponential threshold for a unique leader. For two tied
leaders of equal multiplicity the product formula loses at most two centers.
Count the resulting distinct edges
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

/-- If every positive lag eventually excludes simultaneous misses, a
fixed length block eventually contains at most one miss. -/
theorem one_miss_of_lags (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ h : ℕ, 0 < h → ∀ᶠ r : ℕ in atTop, P r → P (r+h) → False) (K : ℕ) :
    ∀ᶠ r : ℕ in atTop, ((Finset.range K).filter fun i => P (r+i)).card ≤ 1 := by
  have hf : ∀ᶠ r : ℕ in atTop, ∀ h : ↥(Finset.Icc 1 K), P r → P (r+h.val) → False :=
    Filter.eventually_all.mpr fun h => hp h.val (Finset.mem_Icc.mp h.property).1
  obtain ⟨R,hR⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop R] with r hr
  have excl (i j : ℕ) (hj : j < K) (hij : i < j) (hi : P (r+i)) (hj' : P (r+j)) :
      False := by
    have hx := hR (r+i) (by omega) ⟨j-i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩ hi
    change P (r+i+(j-i)) → False at hx
    rw [show r+i+(j-i) = r+j by omega] at hx
    exact hx hj'
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi',h₁⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',h₂⟩ := Finset.mem_filter.mp hj
  exact le_antisymm (le_of_not_gt fun h => excl j i (Finset.mem_range.mp hi') h h₂ h₁)
    (le_of_not_gt fun h => excl i j (Finset.mem_range.mp hj') h h₁ h₂)

/-- Count incident edges, with an explicit starting threshold independent
of the block length. The edge predicate may use either endpoint. -/
theorem runCount_of_incident {v : ℕ} (hv : 0 < v) {b : ℝ} (K D R : ℕ)
    (P : ℕ → Prop) (hR : ∀ r : ℕ, R ≤ r → ((Finset.range K).filter
      fun i => jumpLog (runIndex v (r + i)) ≤ b).card ≤ D)
    (hedge : ∀ r : ℕ, R ≤ r → b < jumpLog (runIndex v r) →
      ∃ n, n ≤ runIndex v r ∧ runIndex v r ≤ n+1 ∧ P n)
    (a : ℕ) (ha : runIndex v R ≤ a) :
    K ≤ runCount P a (2 ^ (v + 1) * K + 1) + D := by
  classical
  obtain ⟨r,hr⟩ := runIndex_block v (a+1) K
  let c := fun i => runIndex v (r + i)
  have hc (i : ℕ) (hi : i < K) : a+1 ≤ c i ∧ c i < a+1+2^(v + 1)*K := hr i hi
  have mono : StrictMono (runIndex v) := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (by omega : 2*i+1 < 2*j+1) (by positivity)
  let S := (Finset.range K).filter fun i => b < jumpLog (c i)
  have hcard : K ≤ S.card + D := by
    by_cases hk : K = 0
    · omega
    have hri : R ≤ r := by
      have h0 := (hc 0 (by omega)).1
      change a + 1 ≤ runIndex v (r+0) at h0
      rw [Nat.add_zero] at h0
      exact le_of_not_gt fun h => (mono h).not_ge (ha.trans (Nat.le_of_succ_le h0))
    have hd : ((Finset.range K) \ S).card ≤ D := by
      refine (Finset.card_le_card ?_).trans (hR r hri)
      intro i hi
      obtain ⟨hi',h₁⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_filter.mpr ⟨hi',le_of_not_gt fun h =>
        h₁ (Finset.mem_filter.mpr ⟨hi',h⟩)⟩
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range] at hd
    change K - S.card ≤ D at hd
    omega
  have hit (i : ℕ) (hi : i ∈ S) : ∃ n, n ≤ c i ∧ c i ≤ n+1 ∧ P n := by
    obtain ⟨hi',hlog⟩ := Finset.mem_filter.mp hi
    have hci := (hc i (Finset.mem_range.mp hi')).1
    apply hedge (r + i) _ hlog
    exact le_of_not_gt fun h => (mono h).not_ge (ha.trans (Nat.le_of_succ_le hci))
  choose! f h₁ h₂ h₃ using hit
  have inc (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (h : i < j) : f i < f j := by
    have hs : c i + 2 ≤ c j := by
      have hp : 4 ≤ (2 : ℕ)^(v + 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ v+1)
      have hle := mono.monotone (show r+i+1 ≤ r+j by omega)
      rw [runIndex_add v (r + i) 1, Nat.mul_one] at hle
      unfold c
      omega
    have := h₁ i hi
    have := h₂ j hj
    omega
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h => (inc j i hj hi h).ne he.symm)
      (le_of_not_gt fun h => (inc i j hi hj h).ne he)
  have hsub : S.image f ⊆ (Finset.range (a+(2 ^ (v + 1) * K + 1))).filter
      (fun n => a ≤ n ∧ P n) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have := hc i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have := h₁ i hi
    have := h₂ i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,h₃ i hi⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hle
  exact hcard.trans (Nat.add_le_add_right hle D)

/-- Exact center scale before weakening to an edge-index threshold. -/
theorem incident_of_jumpLog {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 ≤ b)
    (hlog : b < jumpLog m) :
    ∃ n, n ≤ m ∧ m ≤ n+1 ∧
      Real.exp (runCenter m*b) < runDifference 1 (sampled runReading) n := by
  have hpos : 0 < runCenter m := lt_of_lt_of_le (Nat.cast_pos.mpr hm) (le_runCenter _)
  have hj : Real.exp (runCenter m*b) < jumpSize m := by
    have he := (lt_div_iff₀ hpos).mp hlog
    rw [mul_comm] at he
    exact (Real.lt_log_iff_exp_lt (lt_of_lt_of_le one_pos
      (show 1 ≤ jumpSize m from le_max_left _ _))).mp he
  unfold jumpSize at hj
  have hh := (lt_max_iff.mp hj).resolve_left
    (not_lt.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hpos.le hb)))
  rcases lt_max_iff.mp hh with h | h
  · refine ⟨m-1,by omega,by omega,?_⟩
    change Real.exp (runCenter m*b) <
      sampled runReading (m-1+1) - sampled runReading (m-1)
    rwa [Nat.sub_add_cancel hm]
  · exact ⟨m,le_rfl,by omega,h⟩

/-- Turn at most D missed centers into at least K−D distinct upward jumps. -/
theorem rise_block_of_few_misses {v : ℕ} (hv : 0 < v) {b : ℝ} (hb : 0 ≤ b) (K D : ℕ)
    (hf : ∀ᶠ r : ℕ in atTop, ((Finset.range K).filter
      fun i => jumpLog (runIndex v (r + i)) ≤ b).card ≤ D) :
    ∀ᶠ a : ℕ in atTop, K ≤
      runCount (fun n => Real.exp ((n : ℝ)*b) < runDifference 1 (sampled runReading) n)
        a (2 ^ (v + 1) * K + 1) + D := by
  classical
  let P := fun n : ℕ => Real.exp ((n : ℝ)*b) < runDifference 1 (sampled runReading) n
  obtain ⟨R,hR⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (runIndex v R)] with a ha
  refine runCount_of_incident hv K D R P hR ?_ a ha
  intro r _ hl
  obtain ⟨n,hn,hn',he⟩ := incident_of_jumpLog (runIndex_pos v r) hb hl
  refine ⟨n,hn,hn',lt_of_le_of_lt ?_ he⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hn).trans (le_runCenter _)) hb)

/-- Count disjoint incoming or outgoing edges, losing at most one
center in a block of K consecutive observations. -/
theorem rise_block_of_pairs {v : ℕ} (hv : 0 < v) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ h : ℕ, 0 < h → ∀ᶠ r : ℕ in atTop,
      b < jumpLog (runIndex v r) ∨ b < jumpLog (runIndex v (r+h))) (K : ℕ) :
    ∀ᶠ a : ℕ in atTop, K ≤
      runCount (fun n => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n)
        a (2^(v+1)*K+1) + 1 := by
  apply rise_block_of_few_misses hv hb K 1
  refine one_miss_of_lags (fun r => jumpLog (runIndex v r) ≤ b) ?_ K
  intro h hh
  filter_upwards [hp h hh] with r hr
  exact fun h₁ h₂ => hr.elim (not_lt.mpr h₁) (not_lt.mpr h₂)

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

/-- For two prescribed frequencies at least one of the first three
progressions has no half-step zero for either frequency. -/
theorem three_stride_cos {j q : ℕ} (hj : 5 ≤ j) (hq : q = 2 ^ (2 ^ (j - 4))) (x y : ℝ) :
    ∃ v : ℕ, 0 < v ∧ 4 + (v+1).factorization 2 = j ∧
      (2^(v+1) = q ∨ 2^(v+1) = q^3 ∨ 2^(v+1) = q^5) ∧
      (∀ r : ℕ, Real.cos (((r:ℝ)+1/2)*(stride v*x)) ≠ 0) ∧
      (∀ r : ℕ, Real.cos (((r:ℝ)+1/2)*(stride v*y)) ≠ 0) := by
  obtain ⟨v,w,hv,hw,hlt,hvo,hwo,hvs,hws⟩ := first_two_valuations hj
  let u := testValuation j 1
  have hu : u+1 = 5*2^(j-4) := by
    unfold u testValuation
    rw [Nat.sub_add_cancel (runIndex_pos _ _)]
    unfold runIndex
    ring
  have hwu : w < u := by omega
  have huo : Odd u := by
    obtain ⟨m,hm⟩ := hvo
    exact ⟨5*m+4,by omega⟩
  have hvp : 0 < v := by
    obtain ⟨m,hm⟩ := hvo
    omega
  have hwp : 0 < w := by omega
  have eqv : 2^(v+1) = q := by rw [hv,hq]
  have eqw : 2^(w+1) = q^3 := by rw [hw, mul_comm 3, pow_mul, hq]
  have equ : 2^(u+1) = q^5 := by rw [hu, mul_comm 5, pow_mul, hq]
  let good := fun (a : ℕ) (z : ℝ) =>
    ∀ r : ℕ, Real.cos (((r:ℝ)+1/2)*(stride a*z)) ≠ 0
  by_cases h : good v x ∧ good v y
  · exact ⟨v,hvp,hvs,Or.inl eqv,h⟩
  by_cases h' : good w x ∧ good w y
  · exact ⟨w,hwp,hws,Or.inr (Or.inl eqw),h'⟩
  have sel (a b : ℝ) (hvw : good v b ∨ good w b)
      (hnv : good v a → ¬good v b) (hnw : good w a → ¬good w b) : good u a := by
    rcases hvw with hb | hb
    · exact (two_stride_cos hvo huo (hlt.trans hwu) a).resolve_left (fun ha => hnv ha hb)
    · exact (two_stride_cos hwo huo hwu a).resolve_left (fun ha => hnw ha hb)
  refine ⟨u,by omega,(testValuation_spec (by omega : 4 ≤ j) 1).2,
    Or.inr (Or.inr equ),?_,?_⟩
  · exact sel x y (two_stride_cos hvo hwo hlt y)
      (fun hx hy => h ⟨hx,hy⟩) (fun hx hy => h' ⟨hx,hy⟩)
  · exact sel y x (two_stride_cos hvo hwo hlt x)
      (fun hy hx => h ⟨hx,hy⟩) (fun hy hx => h' ⟨hx,hy⟩)

open Zeta23
open ActualZeroOrdinate

/-- Equal multiplicity lets us retain the product of the half-sum
and half-difference phases even for a tie at the top rate. -/
theorem leadingWave_pair {j : ℕ} {d : ℝ} {z w : ℂ} (hne : z ≠ w)
    (hl : leaders j d = {z,w}) (hm : zeroMult z = zeroMult w) (t : ℝ) :
    leadingWave j d t = 4 * (zeroMult z : ℝ) *
      (Real.cos (t * ((freq j z + freq j w)/2)) *
       Real.cos (t * ((freq j z - freq j w)/2))) := by
  rw [leadingWave, hl, Finset.sum_pair hne, wave, wave, ← hm]
  let x := t * ((freq j z + freq j w)/2)
  let y := t * ((freq j z - freq j w)/2)
  have h₁ : Real.cos (t * freq j z) = Real.cos x * Real.cos y - Real.sin x * Real.sin y := by
    rw [← Real.cos_add, show x + y = t * freq j z by unfold x y; ring]
  have h₂ : Real.cos (t * freq j w) = Real.cos x * Real.cos y + Real.sin x * Real.sin y := by
    rw [← Real.cos_sub, show x - y = t * freq j w by unfold x y; ring]
  rw [h₁,h₂]
  unfold x y
  ring

/-- Among K late centers, at most one miss can be charged to a given
nonvanishing cosine factor by bounding its square by the absolute wave. -/
private theorem one_factor_miss {j v : ℕ} (hv : 0 < v)
    (hs : 4 + (v+1).factorization 2 = j) {d : ℝ} (hmx : ∀ w ∈ modes j, rate j w ≤ d)
    {b : ℝ} (hb : 0 ≤ b) (hp : b < d) {x : ℝ}
    (hx : ∀ r : ℕ, Real.cos (((r:ℝ)+1/2)*(stride v*x)) ≠ 0) (K : ℕ) :
    ∀ᶠ r : ℕ in atTop, ((Finset.range K).filter fun i =>
      jumpLog (runIndex v (r+i)) ≤ b ∧
      |Real.cos (runCenter (runIndex v (r+i)) * x)|^2 ≤
        |leadingWave j d (runCenter (runIndex v (r+i)))|).card ≤ 1 := by
  refine one_miss_of_lags (fun r => jumpLog (runIndex v r) ≤ b ∧
    |Real.cos (runCenter (runIndex v r) * x)|^2 ≤
      |leadingWave j d (runCenter (runIndex v r))|) ?_ K
  intro h hh
  obtain ⟨c,hc,hl⟩ := cos_pair_floor _ hh hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (leadingWave_small_of_jumpLog_le hv hs hmx hb hp (by positivity : 0 < (c/2)^2))
  have small (r : ℕ) (hr : N ≤ r) (hj : jumpLog (runIndex v r) ≤ b)
      (hw : |Real.cos (runCenter (runIndex v r) * x)|^2 ≤
        |leadingWave j d (runCenter (runIndex v r))|) :
      |Real.cos (((r:ℝ)+1/2)*(stride v*x))| < c/2 := by
    have ht := hw.trans_lt (hN r hr hj)
    rw [show runCenter (runIndex v r) * x = ((r:ℝ)+1/2)*(stride v*x) by
      rw [runCenter_on]; ring] at ht
    nlinarith
  filter_upwards [eventually_ge_atTop N] with r hr
  rintro ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  have hlt := add_lt_add (small r hr h₁ h₂) (small (r+h) (by omega) h₃ h₄)
  rw [add_halves] at hlt
  exact hlt.not_ge (hl r)

/-- Two distinct leaders of equal multiplicity cost at most two misses.
The same period works for all fixed K and all allowed exponents. -/
theorem rise_block_lower_of_pair {j q : ℕ} (hj : 5 ≤ j) (hq : q = 2 ^ (2 ^ (j - 4)))
    {d : ℝ} (hmx : ∀ u ∈ modes j, rate j u ≤ d) {z w : ℂ} (hne : z ≠ w)
    (hl : leaders j d = {z,w}) (hm : zeroMult z = zeroMult w) :
    ∃ Q : ℕ, (Q = q ∨ Q = q^3 ∨ Q = q^5) ∧ ∀ b : ℝ, 0 ≤ b → b < d → ∀ K : ℕ,
      ∀ᶠ a : ℕ in atTop, K ≤
        runCount (fun n => Real.exp ((n:ℝ)*b) < runDifference 1 (sampled runReading) n)
          a (Q*K+1) + 2 := by
  let x := (freq j z + freq j w)/2
  let y := (freq j z - freq j w)/2
  obtain ⟨v,hv,hs,hq',hx,hy⟩ := three_stride_cos hj hq x y
  refine ⟨2^(v+1),hq',?_⟩
  intro b hb hp K
  apply rise_block_of_few_misses hv hb K 2
  have hz : z ∈ leaders j d := by rw [hl]; simp
  have hm' : (1 : ℝ) ≤ (zeroMult z : ℝ) := by
    exact_mod_cast multiplicity_pos (Finset.mem_filter.mp hz).1
  have bound (t : ℝ) :
      |Real.cos (t*x)| * |Real.cos (t*y)| ≤ |leadingWave j d t| := by
    have hm4 : 1 ≤ |4 * (zeroMult z : ℝ)| :=
      le_trans (by linarith : 1 ≤ 4 * (zeroMult z : ℝ)) (le_abs_self _)
    rw [← abs_mul, leadingWave_pair hne hl hm, abs_mul (4 * (zeroMult z : ℝ))]
    exact le_mul_of_one_le_left (abs_nonneg _) hm4
  filter_upwards [one_factor_miss hv hs hmx hb hp hx K,
    one_factor_miss hv hs hmx hb hp hy K] with r hr₁ hr₂
  refine le_trans ?_ (show _ ≤ 2 from
    (Finset.card_union_le _ _).trans (Nat.add_le_add hr₁ hr₂))
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi',hb'⟩ := Finset.mem_filter.mp hi
  let t := runCenter (runIndex v (r+i))
  apply Finset.mem_union.mpr
  rcases le_total |Real.cos (t*x)| |Real.cos (t*y)| with h | h
  · refine Or.inl (Finset.mem_filter.mpr ⟨hi',hb',?_⟩)
    rw [sq]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (bound t)
  · refine Or.inr (Finset.mem_filter.mpr ⟨hi',hb',?_⟩)
    rw [sq]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (bound t)

#print axioms three_stride_cos
#print axioms leadingWave_pair
#print axioms rise_block_lower_of_pair
#print axioms one_miss_of_lags
#print axioms runCount_of_incident
#print axioms incident_of_jumpLog
#print axioms rise_block_of_few_misses
#print axioms two_stride_cos
#print axioms first_two_valuations
#print axioms rise_block_of_pairs
#print axioms rise_block_lower_of_unique
#print axioms rise_block_lower_of_no_gapMiss

end RiemannResearch.Analysis.PrimeRuns
