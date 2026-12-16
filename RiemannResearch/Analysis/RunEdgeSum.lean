import RiemannResearch.Analysis.RunEdgeOrbitDensity
import RiemannResearch.Analysis.RunRiseOrbit
import RiemannResearch.Analysis.RunRiseBlockLower
import RiemannResearch.Analysis.RunCubeTest
import RiemannResearch.Analysis.RunCubeSpectrum
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Adding the full-stream obstructions from distinct valuations

Give an edge to its even endpoint. Each observable valuation now pays
its own reciprocal stride, including when different slopes contribute.
A single upper bound along long intervals limits the sum of these charges.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def edgeValuation (n : ℕ) : ℕ :=
  (if 2 ∣ n then n else n+1).factorization 2

def edgePart (P : ℕ → Prop) (S : Finset ℕ) (n : ℕ) : Prop :=
  edgeValuation n ∈ S ∧ P n

theorem edgePart_insert {P : ℕ → Prop} {S : Finset ℕ} {v : ℕ}
    (hv : v ∉ S) (a L : ℕ) :
    runCount (edgePart P (insert v S)) a L =
      runCount (edgePart P {v}) a L + runCount (edgePart P S) a L := by
  classical
  let t (U : Finset ℕ) :=
    (Finset.range (a+L)).filter (fun n => a ≤ n ∧ edgePart P U n)
  have mem (n : ℕ) (U : Finset ℕ) :
      n ∈ t U ↔ n ∈ Finset.range (a+L) ∧ a ≤ n ∧ edgeValuation n ∈ U ∧ P n :=
    Finset.mem_filter
  have he : t (insert v S) = t {v} ∪ t S := by
    ext n
    rw [Finset.mem_union, mem n (insert v S), mem n {v}, mem n S,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn,hl,h|h,hp⟩
      · exact Or.inl ⟨hn,hl,h,hp⟩
      · exact Or.inr ⟨hn,hl,h,hp⟩
    · rintro (⟨hn,hl,h,hp⟩|⟨hn,hl,h,hp⟩)
      · exact ⟨hn,hl,Or.inl h,hp⟩
      · exact ⟨hn,hl,Or.inr h,hp⟩
  have hd : Disjoint (t {v}) (t S) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have heq := Finset.mem_singleton.mp (Finset.mem_filter.mp hn).2.2.1
    exact hv (heq ▸ (Finset.mem_filter.mp hn').2.2.1)
  change (t (insert v S)).card = (t {v}).card + (t S).card
  rw [he, Finset.card_union_of_disjoint hd]

theorem SparseMisses.own_density {v : ℕ} (hv : 0 < v) {b c : ℝ} (hb : 0 ≤ b)
    (hc : b < c) (h : SparseMisses v c) (C : ℝ) {ρ : ℝ}
    (hp : 0 < ρ) (hlt : ρ * (2 : ℝ) ^ (v + 1) < 1) :
    ∃ N : ℕ, ∀ a L : ℕ, N ≤ L →
      ρ ≤ runFraction (edgePart (edgeRise C b) {v}) a L := by
  refine density_of_stride_counts ?_ hp hlt
  intro δ hd
  obtain ⟨R,N,hh⟩ := h δ hd
  obtain ⟨S,hs⟩ := eventually_atTop.mp (edge_incident hv hb hc C)
  refine ⟨runIndex v (max R S),N,fun a K ha hK => ?_⟩
  refine runCount_of_incident hv K _ (max R S) _
    (fun r hr => hh K hK r ((le_max_left _ _).trans hr)) ?_ a ha
  intro r hr hj
  obtain ⟨n,hn,hn',he⟩ := hs r ((le_max_right _ _).trans hr) hj
  refine ⟨n,hn,hn',Finset.mem_singleton.mpr ?_,he⟩
  have hm : 2 ∣ runIndex v r := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
  have heq : (if 2 ∣ n then n else n+1) = runIndex v r := by split <;> omega
  rw [edgeValuation, heq, runIndex_factorization]

def edgeWeight (v : ℕ) : ℝ := 1 / (2:ℝ)^(v+1)

/-- The error can be chosen after the finite set, with uniformity in the start. -/
theorem edge_sum_lower {S : Finset ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ v ∈ S, 0 < v ∧ ∃ c : ℝ, b < c ∧ SparseMisses v c)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ a L : ℕ, N ≤ L →
      ∑ v ∈ S, edgeWeight v ≤ runFraction (edgePart (edgeRise C b) S) a L + ε := by
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0,fun a L _ => ?_⟩
    rw [Finset.sum_empty,runFraction]
    positivity
  | @insert v S hv ih =>
    obtain ⟨hvp,c,hc,hm⟩ := hs v (Finset.mem_insert_self _ _)
    have hw : 0 < edgeWeight v := by unfold edgeWeight; positivity
    let t := min (edgeWeight v/2) (ε/2)
    have ht : 0 < t := lt_min (half_pos hw) (half_pos hε)
    have hp : 0 < edgeWeight v - t :=
      sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self hw))
    have hlt : (edgeWeight v - t) * (2:ℝ)^(v+1) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (sub_lt_self _ ht)
    obtain ⟨M,hM⟩ := hm.own_density hvp hb hc C hp hlt
    obtain ⟨N,hN⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)) (half_pos hε)
    refine ⟨max M N,fun a L hL => ?_⟩
    have h₁ := hM a L ((le_max_left _ _).trans hL)
    have h₂ := hN a L ((le_max_right _ _).trans hL)
    rw [Finset.sum_insert hv,runFraction,edgePart_insert hv,Nat.cast_add,add_div]
    unfold runFraction at h₁ h₂
    linarith only [h₁,h₂,show t ≤ ε/2 from min_le_right _ _]

/-- No positivity requirement on rho and no late-start hypothesis. -/
def EdgeUpper (C b ρ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ a L : ℕ, N ≤ L ∧ runFraction (edgeRise C b) a L ≤ ρ

theorem EdgeUpper.sum_le {C b ρ : ℝ} (h : EdgeUpper C b ρ) (hb : 0 ≤ b)
    {S : Finset ℕ} (hs : ∀ v ∈ S, 0 < v ∧ ∃ c : ℝ, b < c ∧ SparseMisses v c) :
    ∑ v ∈ S, edgeWeight v ≤ ρ := by
  classical
  by_contra! hlt
  obtain ⟨N,hN⟩ := edge_sum_lower hb hs C (half_pos (sub_pos.mpr hlt))
  obtain ⟨a,L,hL,ht⟩ := h N
  have hl : runFraction (edgePart (edgeRise C b) S) a L ≤ runFraction (edgeRise C b) a L := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hr,h₀,_,hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hr,h₀,hp⟩
  linarith only [hN a L hL,hl,ht,hlt]

/-- At a subcritical level every *finite* budget has strict slack.
There is another observable valuation outside the entire finite set. -/
theorem EdgeUpper.sum_lt {C b ρ : ℝ} (h : EdgeUpper C b ρ) (hb : 0 ≤ b)
    {j : ℕ} (hj : 4 ≤ j) (hp : b < slopeRate j)
    {S : Finset ℕ} (hs : ∀ v ∈ S, 0 < v ∧ ∃ c : ℝ, b < c ∧ SparseMisses v c) :
    ∑ v ∈ S, edgeWeight v < ρ := by
  obtain ⟨B,_,hB⟩ := subcritical_uniform_all_slopes hj (hb.trans_lt hp)
  obtain ⟨v,he,hv,hn⟩ := ((frequent_slope j hj).and_eventually
    ((eventually_gt_atTop 0).and (eventually_gt_atTop ((B ∪ S).sup id)))).exists
  have hout : v ∉ B ∪ S := fun hv' => hn.not_ge (Finset.le_sup (f := id) hv')
  have hvs : v ∉ S := fun hi => hout (Finset.mem_union_right _ hi)
  obtain ⟨c,hl,hu⟩ := exists_between hp
  have hh := h.sum_le hb (S := insert v S) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨hv,c,hl,sparseMisses_of_uniform (hB _ (fun hi =>
        hout (Finset.mem_union_left _ hi)) hv he c (hb.trans hl.le) hu)⟩
    · exact hs i hi)
  rw [Finset.sum_insert hvs] at hh
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (show 0 < edgeWeight v by
    unfold edgeWeight; positivity)) hh

/-- Equality at the reciprocal stride already excludes an observable
valuation. Another valuation would add a strictly positive contribution. -/
theorem EdgeUpper.excludes {C b ρ : ℝ} (h : EdgeUpper C b ρ) (hb : 0 ≤ b)
    {v : ℕ} (hv : 0 < v) (hρ : ρ ≤ edgeWeight v) {c : ℝ} (hc : b < c) :
    ¬ SparseMisses v c := by
  intro hm
  have hd := (edgeBlocks_iff_below (by norm_num : (0:ℝ) < 1) hb).mp
    ⟨v,hv,hm.edges hv hb hc 1⟩
  obtain ⟨j,hj,hp⟩ := ((eventually_ge_atTop 4).and
    (slopeRate_tendsto.eventually_const_lt hd)).exists
  have hh := h.sum_lt hb hj hp (S := {v}) (by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact ⟨hv,c,hc,hm⟩)
  rw [Finset.sum_singleton] at hh
  exact hh.not_ge hρ

/-- For two unequal leaders the first two possible strides suffice,
even with a non-strict observed ceiling. -/
theorem EdgeUpper.unequal_rate_le {j q : ℕ} (hj : 5 ≤ j) (hq : q = 2 ^ (2 ^ (j-4)))
    {C b : ℝ} (hb : 0 ≤ b) (h : EdgeUpper C b (1 / (q:ℝ)^3))
    {z w : ℂ} (hne : z ≠ w) (hl : leaders j (slopeRate j) = {z,w})
    (hm : zeroMult z ≠ zeroMult w) : slopeRate j ≤ b := by
  by_contra! hp
  obtain ⟨v,hv,_,he,hu⟩ := first_two_unequal hj hq
    (fun _ hz => rate_le_slopeRate hz) hne hl hm
  obtain ⟨c,hc,ht⟩ := exists_between hp
  apply h.excludes hb hv _ hc (hu c (hb.trans hc.le) ht).1
  unfold edgeWeight
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hq' : 1 ≤ q := by
    rw [hq]
    exact one_le_pow₀ (by decide)
  have hle : 2^(v+1) ≤ q^3 := by
    rcases he with he|he
    · rw [he]
      simpa only [pow_one] using pow_le_pow_right₀ hq' (by decide : 1 ≤ 3)
    · exact he.le
  exact_mod_cast hle

/-- For j ≥ 5, the full test starts with valuation 2^(j−4)−1.
The last of the first M tests has stride q^(2M−1), q = 2^(2^(j−4)). -/
def edgeProbe (j M : ℕ) : ℝ :=
  1 / (2:ℝ) ^ runIndex (j-4) (M-1)

/-- A single, non-strict fraction ceiling excludes a positive leading rate.
The budget M need only cover the number of signed leaders. -/
theorem EdgeUpper.rate_le {j M : ℕ} (hj : 5 ≤ j)
    {C b : ℝ} (hb : 0 ≤ b) (h : EdgeUpper C b (edgeProbe j M))
    (hm : (signedLeaders j).card ≤ M) : slopeRate j ≤ b := by
  by_contra! hp
  obtain ⟨B,hB,hu⟩ := subcritical_uniform_all_slopes (by omega : 4 ≤ j) (hb.trans_lt hp)
  let f := fun k => runIndex (j-4) k - 1
  have mono : StrictMono f := by
    intro i k hi
    have hlt : runIndex (j-4) i < runIndex (j-4) k :=
      Nat.mul_lt_mul_of_pos_left (by omega : 2*i+1 < 2*k+1) (by positivity)
    have := runIndex_pos (j-4) i
    unfold f
    omega
  obtain ⟨k,hk,hout⟩ : ∃ k < M, f k ∉ B := by
    by_contra! hall
    have hsub : (Finset.range M).image f ⊆ B := by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
      exact hall k (Finset.mem_range.mp hk)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ mono.injective,Finset.card_range] at hc
    omega
  have hr (i) : f i + 1 = runIndex (j-4) i := Nat.sub_add_cancel (runIndex_pos _ _)
  have hs : 4 + (f k + 1).factorization 2 = j := by
    rw [hr,runIndex_factorization]
    omega
  have hv : 0 < f k := by
    by_contra! hn
    rw [show f k = 0 by omega] at hs
    norm_num at hs
    omega
  obtain ⟨c,hl,ht⟩ := exists_between hp
  have hh := h.sum_lt hb (by omega : 4 ≤ j) hp (S := {f k}) (by
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact ⟨hv,c,hl,sparseMisses_of_uniform (hu _ hout hv hs c (hb.trans hl.le) ht)⟩)
  rw [Finset.sum_singleton,edgeProbe,edgeWeight,← hr] at hh
  apply hh.not_ge
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (mono.monotone (by omega))))

theorem EdgeUpper.cube_rate_le {j : ℕ} (hj : 5 ≤ j)
    {C b : ℝ} (hb : 0 ≤ b) (h : EdgeUpper C b (edgeProbe j (cubeBudget j))) :
    slopeRate j ≤ b := by
  refine h.rate_le hj hb ?_
  have ht := leading_test_budget (by omega : 4 ≤ j) (slopeRate_nonneg j)
  rw [signedLeaders_card,cubeBudget]
  omega

theorem edge_probe_cofinal_iff_RH {C : ℝ} (hC : 0 < C) :
    (∃ᶠ j : ℕ in atTop, EdgeUpper C 0 (edgeProbe j (cubeBudget j))) ↔
      RiemannHypothesis := by
  constructor
  · intro hs
    apply maximalDisplacement_eq_zero_iff_RH.mp
    refine le_antisymm (le_of_not_gt fun hd => ?_) maximalDisplacement_nonneg
    obtain ⟨j,h,hj,hp⟩ := (hs.and_eventually ((eventually_ge_atTop 5).and
      (slopeRate_tendsto.eventually_const_lt hd))).exists
    exact hp.not_ge (h.cube_rate_le hj le_rfl)
  · intro hr
    apply Eventually.frequently
    filter_upwards with j
    intro N
    obtain ⟨a,L,_,hn,hh⟩ := (edgeRise_sparse_iff_RH hC).mpr hr
      (edgeProbe j (cubeBudget j)) (by unfold edgeProbe; positivity) 0 N
    exact ⟨a,L,hn.le,hh.le⟩

#print axioms edgePart_insert
#print axioms SparseMisses.own_density
#print axioms edge_sum_lower
#print axioms EdgeUpper.sum_lt
#print axioms EdgeUpper.excludes
#print axioms EdgeUpper.unequal_rate_le
#print axioms EdgeUpper.cube_rate_le
#print axioms edge_probe_cofinal_iff_RH
end RiemannResearch.Analysis.PrimeRuns
