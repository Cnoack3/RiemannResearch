/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.AnchoredPrimeStopLoss
import RiemannResearch.Analysis.FourEdgeCommonCutoffs
import RiemannResearch.Analysis.TruncatedPrimeCountingWindow

/-!
# Detecting a skipped rank with two stop-loss strikes

A trial height is allowed to miss its nominal rank in either direction.
The absolute rank residual is passed through a call spread with strikes
1/3 and 2/3. Evaluation error ≤ 1/3 gives the exact integer miss indicator.
This precision is independent of both the height and the block length.
Every tie forces a miss for every trial height. On a finite block regular
rational probes attain equality, using one common set of four-edge cutoffs.
Completeness gives no rate for the probe spacing or the three cutoffs.

The right-edge truncation of the signed prime prefix is handled separately.
Its other edges are retained exactly. The all-edge arithmetic theorem uses
`FourEdgeCommonCutoffs` and `FourEdgeCertificate`.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnchoredPrimeStopLoss
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow ThreePrimeFirstGap
open FiniteDirichletTaylor FiniteLandauRectangle FourEdgeCertificate FiniteLandauQuadrature

def spread (x : ℝ) := 3 * (max (x-1/3) 0 - max (x-2/3) 0)

theorem spread_plateaus {x : ℝ} :
    (x ≤ 1/3 → spread x = 0) ∧ (2/3 ≤ x → spread x = 1) := by
  unfold spread
  constructor
  · intro h
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro h
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

theorem spread_integer {x : ℝ} (n r : ℕ) (h : |x-(n:ℝ)| ≤ 1/3) :
    spread |x-(r:ℝ)| = if n=r then 0 else 1 := by
  by_cases e : n=r
  · subst r
    simpa using spread_plateaus.1 h
  rw [if_neg e]
  apply spread_plateaus.2
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  rcases lt_or_gt_of_ne e with hlt | hgt
  · have he : (n:ℝ)+1 ≤ r := by exact_mod_cast (show n+1 ≤ r by omega)
    linarith [neg_le_abs (x-(r:ℝ))]
  · have he : (r:ℝ)+1 ≤ n := by exact_mod_cast (show r+1 ≤ n by omega)
    linarith [le_abs_self (x-(r:ℝ))]

theorem spread_truncated_prime (H : ℝ) (r : ℕ) :
    spread |truncatedPrefix 1 1 H - (r:ℝ)| = if Ncount 0 H=r then 0 else 1 := by
  apply spread_integer
  have h := abs_truncatedPrefix_sub_count_le (X:=1) le_rfl zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty H
  simp only [Nat.cast_one, mul_one] at h
  exact h.trans (one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le)

def rankMiss (H : ℝ) (j : ℕ) : ℕ := if Ncount 0 H=j+1 then 0 else 1

theorem mark_le_rankMiss (j : ℕ) (H : ℝ) : mark j ≤ rankMiss H j := by
  unfold rankMiss
  by_cases h : Ncount 0 H=j+1
  · have hx := endRank_le (H:=H) (show j < Ncount 0 H by omega)
    rw [if_pos h, mark_eq, if_neg (by omega)]
  · rw [if_neg h]
    exact mark_le_one j

theorem rankMiss_eq_mark {H : ℝ} {j : ℕ} (h : Ncount 0 H = endRank j) :
    rankMiss H j = mark j := by
  have h0 := lt_endRank j
  rw [rankMiss, h, mark_eq]
  split_ifs <;> omega

theorem anchored_prime_spread (j : ℕ) :
    spread |truncatedPrefix 1 1 (contourOrdinate 1 j) - (↑(j+1):ℝ)| = mark j := by
  rw [spread_truncated_prime,
    contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty]
  exact_mod_cast (rankMiss_eq_mark (H:=ordinate j) (j:=j) rfl)

structure ProbeTable where
  height : ℕ → ℚ
  delta : ℝ
  mesh : ℕ
  order : ℕ
  terms : ℕ

def ProbeTable.good (p : ProbeTable) (j : ℕ) : Prop :=
  let H := (p.height j : ℝ)
  1 ≤ H ∧ 0 < p.delta ∧ 0 < p.mesh ∧ 2 ≤ p.terms ∧
    OnSamples H p.mesh (fun s => p.delta + valueError H p.order p.terms +
      meshWidth H p.mesh * derivativeBound H ≤ ‖reading 0 (p.order,p.terms) s‖) ∧
    certificateBound H 0 p.delta p.mesh p.order p.terms ≤ 1/3

def ProbeTable.loss (p : ProbeTable) (j : ℕ) : ℝ :=
  spread |(finiteLandauRectangle (p.height j) 0 (p.mesh,p.order,p.terms)).re - (↑(j+1):ℝ)|

theorem ProbeTable.loss_eq (p : ProbeTable) {j : ℕ} (h : p.good j) :
    p.loss j = (rankMiss (p.height j) j : ℝ) := by
  let H := (p.height j : ℝ)
  obtain ⟨hH,hd,hm,hx,ht,hb⟩ := h
  have hv := (explicit_four_edge_error 0 hH hm hx hd ht).2
  have he := (Complex.abs_re_le_norm
    (finiteLandauRectangle H 0 (p.mesh,p.order,p.terms) - landauSum H 0)).trans (hv.trans hb)
  rw [Complex.sub_re, show (landauSum H 0).re = (Ncount 0 H:ℝ) by simp [landauSum]] at he
  simpa [ProbeTable.loss, rankMiss, H] using spread_integer (Ncount 0 H) (j+1) he

/-- Endpoint probes may be placed arbitrarily close to the true rank on its right.
No quantitative lower bound on the next positive gap is used. -/
theorem regular_probe (j : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ q : ℚ, ordinate j < (q:ℝ) ∧ (q:ℝ) < ordinate j + w ∧ 1 ≤ (q:ℝ) ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ (q:ℝ)) ∧ Ncount 0 (q:ℝ) = endRank j := by
  have ho : 1 < ordinate j := by
    rw [← not_le, AriasRodgersHeight.ordinate_le_iff_count, count_eq_sum,
      ActualZeroReciprocalConstant.cutoff_one_empty]
    simp
  obtain ⟨b,hb,hg⟩ := exists_right_gap (ordinate j)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hb (lt_add_of_pos_right _ hw))
  obtain ⟨he,hr⟩ := hg (q:ℝ) ⟨hq,hq'.trans_le (min_le_left _ _)⟩
  refine ⟨q,hq,hq'.trans_le (min_le_right _ _), (ho.trans hq).le, hr (by linarith), ?_⟩
  simp only [endRank, count_eq_sum, he]

theorem exists_exact_table (I : Finset ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ p : ProbeTable, ∀ j ∈ I, p.good j ∧ p.loss j = mark j ∧
      ordinate j < (p.height j:ℝ) ∧ (p.height j:ℝ) < ordinate j + w := by
  classical
  choose q hlo hhi h1 hr he using fun j => regular_probe j hw
  let S := I.image (fun i => (q i:ℝ))
  have hH : ∀ H ∈ S, 1 ≤ H := by
    intro H hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    exact h1 j
  have hreg : ∀ H ∈ S, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ H := by
    intro H hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    exact hr j
  obtain ⟨δ,hd,M,J,X,hm,_,hx,hc⟩ := exists_common_certificates S {0} hH hreg
    (show (0:ℝ)<1/3 by norm_num) 0 0 0
  let p : ProbeTable := ⟨q,δ,M,J,X⟩
  refine ⟨p,fun j hj => ?_⟩
  obtain ⟨ht,hb⟩ := hc _ (Finset.mem_image_of_mem _ hj)
  have hp : p.good j := ⟨h1 j, hd, hm, hx, ht, (hb 0 (by simp)).le⟩
  exact ⟨hp, (p.loss_eq hp).trans (congrArg Nat.cast (rankMiss_eq_mark (he j))), hlo j, hhi j⟩

def ProbeTable.valid (p : ProbeTable) (a n : ℕ) := ∀ j < n, p.good (a+j)

def ProbeTable.total (p : ProbeTable) (a n : ℕ) := ∑ j ∈ Finset.range n, p.loss (a+j)

theorem ProbeTable.total_lower (p : ProbeTable) {a n : ℕ} (h : p.valid a n) :
    (block mark a n:ℝ) ≤ p.total a n := by
  simp only [block, Nat.cast_sum, ProbeTable.total]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [p.loss_eq (h j (Finset.mem_range.mp hj))]
  exact_mod_cast mark_le_rankMiss (a+j) (p.height (a+j))

theorem exact_block_table (a n : ℕ) :
    ∃ p : ProbeTable, p.valid a n ∧ p.total a n = (block mark a n:ℝ) := by
  obtain ⟨p,hp⟩ := exists_exact_table (Finset.range (a+n)) zero_lt_one
  have h (j : ℕ) (hj : j < n) := hp (a+j) (Finset.mem_range.mpr (Nat.add_lt_add_left hj a))
  refine ⟨p,fun j hj => (h j hj).1,?_⟩
  simp only [block, Nat.cast_sum, ProbeTable.total]
  exact Finset.sum_congr rfl (fun j hj => (h j (Finset.mem_range.mp hj)).2.1)

/-- The arithmetic threshold at any anchor is sharp, even for the empty block. -/
theorem table_budget_iff (a n : ℕ) (x : ℝ) :
    (∃ p : ProbeTable, p.valid a n ∧ p.total a n ≤ x) ↔ (block mark a n:ℝ) ≤ x := by
  constructor
  · rintro ⟨p,hp,ht⟩
    exact (p.total_lower hp).trans ht
  · intro h
    obtain ⟨p,hp,he⟩ := exact_block_table a n
    exact ⟨p,hp,he.le.trans h⟩

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.anchored_prime_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_prime_spread

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.exists_exact_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_exact_table

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.table_budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_budget_iff

end RiemannResearch.Analysis.AnchoredPrimeStopLoss
