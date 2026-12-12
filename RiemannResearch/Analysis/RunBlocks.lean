/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# From one sampled progression to every sufficiently long block

The progression of 2-adic order v has stride 2^(v+1). L consecutive
samples fit in every block of length 2^(v+1) L. A separate disjoint-block
argument counts hits and gives a uniform positive lower fraction.
All intervals are half-open. The argument works for any predicate.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

def BoundedGaps (P : ℕ → Prop) : Prop :=
  ∃ L : ℕ, ∀ a : ℕ, ∃ n, a ≤ n ∧ n < a + L ∧ P n

def LongRuns (P : ℕ → Prop) : Prop :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ n : ℕ, a ≤ n → n < a + L → P n

/-- A block length L on the progression costs exactly one factor of
the stride in the full sequence. -/
theorem lift_window {v L : ℕ} {P : ℕ → Prop}
    (h : ∀ r : ℕ, ∃ s, r ≤ s ∧ s < r + L ∧ P (runIndex v s)) (a : ℕ) :
    ∃ n, a ≤ n ∧ n < a + 2^(v+1) * L ∧ P n := by
  obtain ⟨r,hr⟩ := runIndex_block v a L
  obtain ⟨s,hs,hs',hp⟩ := h r
  have hmem := hr (s-r) (by omega)
  rw [show r + (s-r) = s by omega] at hmem
  exact ⟨runIndex v s,hmem.1,hmem.2,hp⟩

theorem lift_gaps {v : ℕ} {P : ℕ → Prop}
    (h : BoundedGaps (fun r => P (runIndex v r))) : BoundedGaps P := by
  obtain ⟨L,hL⟩ := h
  exact ⟨2^(v+1) * L,lift_window (v := v) (P := P) hL⟩

/-- A finite initial segment can be absorbed into the gap bound. -/
theorem boundedGaps_of_tail {A L : ℕ} {P : ℕ → Prop}
    (h : ∀ a : ℕ, A ≤ a → ∃ n, a ≤ n ∧ n < a + L ∧ P n) : BoundedGaps P := by
  refine ⟨A+L, ?_⟩
  intro a
  obtain ⟨n,hn,hn',hp⟩ := h (a+A) (by omega)
  exact ⟨n,by omega,by omega,hp⟩

theorem BoundedGaps.eventually_mono {P Q : ℕ → Prop} (h : BoundedGaps P)
    (hm : ∀ᶠ n in atTop, P n → Q n) : BoundedGaps Q := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨A,hA⟩ := eventually_atTop.mp hm
  apply boundedGaps_of_tail (A := A) (L := L)
  intro a ha
  obtain ⟨n,hn,hn',hp⟩ := hL a
  exact ⟨n,hn,hn',hA n (ha.trans hn) hp⟩

theorem gaps_not_long {P : ℕ → Prop} (h : BoundedGaps P) :
    ¬ LongRuns (fun n => ¬ P n) := by
  intro hrun
  obtain ⟨L,hL⟩ := h
  obtain ⟨a,ha⟩ := hrun L
  obtain ⟨n,hn,hn',hp⟩ := hL a
  exact ha n hn hn' hp

theorem longRuns_iff_not_gaps {P : ℕ → Prop} :
    LongRuns (fun n => ¬ P n) ↔ ¬ BoundedGaps P := by
  refine ⟨fun hrun h => gaps_not_long h hrun, ?_⟩
  intro h L
  by_contra hno
  apply h
  refine ⟨L, ?_⟩
  intro a
  by_contra hna
  apply hno
  exact ⟨a,fun n hn hn' hp => hna ⟨n,hn,hn',hp⟩⟩

theorem LongRuns.after {P : ℕ → Prop} (h : LongRuns P) (A L : ℕ) :
    ∃ a, A ≤ a ∧ ∀ n, a ≤ n → n < a + L → P n := by
  obtain ⟨b,hb⟩ := h (A+L)
  refine ⟨b+A,by omega,?_⟩
  intro n hn hn'
  exact hb n (by omega) (by omega)

/-- Number of hits of P on [a,a+N). -/
def runCount (P : ℕ → Prop) (a N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (a+N)).filter (fun n => a ≤ n ∧ P n)).card

def runFraction (P : ℕ → Prop) (a N : ℕ) : ℝ :=
  (runCount P a N : ℝ) / (N : ℝ)

/-- Choose one hit from each of K disjoint subintervals. The choice is
strictly increasing, including for intervals touching at an endpoint. -/
theorem runCount_of_blocks {P : ℕ → Prop} {L : ℕ}
    (h : ∀ a : ℕ, ∃ n, a ≤ n ∧ n < a + L ∧ P n)
    (a N K : ℕ) (hk : K*L ≤ N) : K ≤ runCount P a N := by
  classical
  let f := fun i : ℕ => Classical.choose (h (a + i*L))
  have hf (i : ℕ) : a + i*L ≤ f i ∧ f i < a + (i+1)*L ∧ P (f i) := by
    rw [Nat.add_mul,one_mul,← Nat.add_assoc]
    exact Classical.choose_spec (h (a + i*L))
  have hm : StrictMono f := by
    intro i j hij
    have hle := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hij)
    exact (hf i).2.1.trans_le ((Nat.add_le_add (Nat.le_refl a) hle).trans (hf j).1)
  have hsub : (Finset.range K).image f ⊆
      (Finset.range (a+N)).filter (fun n => a ≤ n ∧ P n) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have hle := (Nat.mul_le_mul_right L (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_,(hf i).2.2⟩
    · exact (hf i).2.1.trans_le (Nat.add_le_add (Nat.le_refl a) hle)
    · exact (Nat.le_add_right _ _).trans (hf i).1
  have hb := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hm.injective,Finset.card_range] at hb
  exact hb

theorem BoundedGaps.count_lower {P : ℕ → Prop} (h : BoundedGaps P) :
    ∃ L : ℕ, 0 < L ∧ ∀ a N, N / L ≤ runCount P a N := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨n,_,hn,_⟩ := hL 0
  exact ⟨L,by omega,fun a N => runCount_of_blocks hL a N _ (Nat.div_mul_le_self N L)⟩

/-- A uniform lower fraction 1/(2L) works for all starts and all
lengths at least L. The preceding floor bound is sharper near multiples. -/
theorem BoundedGaps.positive_fraction {P : ℕ → Prop} (h : BoundedGaps P) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ a N : ℕ, L ≤ N → c ≤ runFraction P a N := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨n,_,hn,_⟩ := hL 0
  have hL0 : 0 < L := by omega
  refine ⟨1 / (2*(L:ℝ)),by positivity,L,?_⟩
  intro a N hN
  have hone := runCount_of_blocks hL a N 1 (by simpa only [one_mul] using hN)
  have hnext : N < (runCount P a N + 1) * L := by
    by_contra hno
    have hb := runCount_of_blocks hL a N _ (le_of_not_gt hno)
    omega
  have hle : N ≤ 2 * L * runCount P a N := by
    rw [Nat.add_mul,one_mul] at hnext
    have hmul := Nat.mul_le_mul_right L hone
    rw [one_mul] at hmul
    rw [mul_assoc,mul_comm L (runCount P a N)]
    omega
  have hr : (N:ℝ) ≤ 2 * (L:ℝ) * (runCount P a N:ℝ) := by exact_mod_cast hle
  have hN0 := hL0.trans_le hN
  unfold runFraction
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (runCount P a N:ℝ)]
  exact hr

/-- A quantifier form of vanishing lower interval density. Both the
start and the length can be required to exceed prescribed thresholds. -/
theorem longRuns_iff_sparse_intervals {P : ℕ → Prop} :
    LongRuns (fun n => ¬ P n) ↔
      ∀ ε : ℝ, 0 < ε → ∀ A K : ℕ, ∃ a N : ℕ,
        A ≤ a ∧ K < N ∧ runFraction P a N < ε := by
  constructor
  · intro h ε hε A K
    obtain ⟨a,ha,hblock⟩ := h.after A (K+1)
    have hz : runCount P a (K+1) = 0 := by
      classical
      unfold runCount
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hi,hl,hp⟩ := Finset.mem_filter.mp hn
      exact hblock n hl (Finset.mem_range.mp hi) hp
    refine ⟨a,K+1,ha,Nat.lt_succ_self _,?_⟩
    simpa only [runFraction,hz,Nat.cast_zero,zero_div] using hε
  · intro hs
    apply longRuns_iff_not_gaps.mpr
    intro hg
    obtain ⟨c,hc,L,hL⟩ := hg.positive_fraction
    obtain ⟨a,N,_,hn,hx⟩ := hs c hc 0 L
    exact hx.not_ge (hL a N hn.le)

#print axioms lift_gaps
#print axioms gaps_not_long
#print axioms BoundedGaps.count_lower
#print axioms BoundedGaps.positive_fraction
#print axioms longRuns_iff_sparse_intervals

end RiemannResearch.Analysis.PrimeRuns
