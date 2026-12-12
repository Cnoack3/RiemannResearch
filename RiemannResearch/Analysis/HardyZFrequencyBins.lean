import RiemannResearch.Analysis.HardyZPoissonRotation
import RiemannResearch.Analysis.HardyZPackedBlock
import RiemannResearch.RH.WeilExplicitFormula.ThmD.ZeroSideD
import RiemannResearch.RH.WeilExplicitFormula.ZeroSide.Mult

/-!
# Packing in the extended height interval

Three ordinates in a single bin give a usable rotation. Consequently at
most twice the number of bins can remain after maximal pairing.
-/
noncomputable section
open MeasureTheory Filter Zeta23 Zeta23.ThmD Real
open scoped Topology
namespace RiemannResearch.Analysis.CriticalSignDetector

open Finset ZeroSide RHLinalg

private theorem bin_triple {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℝ) {W : ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ W)
    (hs : 2 * (⌊W / 24⌋₊ + 1) < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      |x i - x j| ≤ 24 ∧ |x j - x k| ≤ 24 ∧ |x i - x k| ≤ 24 := by
  let f (i : ι) := ⌊x i / 24⌋₊
  let t := range (⌊W / 24⌋₊ + 1)
  have ht : ∀ i ∈ s, f i ∈ t := fun i _ =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(h i).2] : x i/24 ≤ W/24)))
  have hb : ∃ b ∈ t, 2 < (s.filter (fun i => f i = b)).card := by
    by_contra! hu
    have hg := sum_le_sum hu
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem ht] at hg
    exact (not_le.mpr hs) (by simpa [t, mul_comm] using hg)
  obtain ⟨b,_,hb⟩ := hb
  let u := s.filter (fun i => f i = b)
  change 2 < u.card at hb
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < u.card)
  have h' : 1 < (u.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp h'
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  have close {l m : ι} (hl : l ∈ u) (hm : m ∈ u) : |x l - x m| ≤ 24 := by
    have hf (z : ι) (hz : z ∈ u) : (b : ℝ) ≤ x z / 24 ∧ x z / 24 < b + 1 := by
      rw [← (mem_filter.mp hz).2]
      exact ⟨Nat.floor_le (by linarith [(h z).1]), Nat.lt_floor_add_one _⟩
    rw [abs_le]
    constructor <;> linarith [(hf l hl).1, (hf l hl).2, (hf m hm).1, (hf m hm).2]
  exact ⟨i,(mem_filter.mp hi).1,j,(mem_filter.mp hj).1,k,(mem_filter.mp hk).1,
    hji.symm,hjk,hki.symm,close hi hj,close hj hk,close hi hk⟩

def unmatchedCap (P : Params) (T : ℝ) : ℕ :=
  2 * (⌊P.L T * (T + 2*D0 T) / 24⌋₊ + 1)

theorem packed_zero_score (Z : ZeroConfig) {P : Params} {T : ℝ}
    (hP : P.Valid) (hl : 99 / 100 ≤ P.lam) (hL : 86400 * P.w ≤ P.L T)
    (ha : 0 < (P.atD T).a T) (ha' : (P.atD T).a T ≤ 1) :
    let R := P.atD T
    4 * rtrace (R.hat T (Z.Az R T)) - frobSq (R.hat T (Z.Az R T)) -
      2 * (Z.NIprime T : ℝ) ≤
      Z.s1 T - overlapRate^2*((Z.s1 T : ℝ) - unmatchedCap P T) := by
  classical
  let R := P.atD T
  have hv : PhiHatConj T R := fun z => GzGp.phiHat_conj _ T z
  let D := blockData Z T R hv
  have h8 : 8 * P.w ≤ P.L T := by linarith [hP.one_le_w]
  have hpos : 0 < P.L T := by linarith [hP.one_le_w]
  have hc : 0 < R.a T * R.L T ^ 2 := mul_pos ha (pow_pos hpos 2)
  dsimp only
  rw [hat_Az_eq_hatP_add_hatQ Z T R hv, NIprime_eq_mk Z T _ (evalVec_reflect hv),
    s1_eq_mk Z T _ (evalVec_reflect hv)]
  refine packed_block D (mkPairReps Z T _ _) hc
    (sum_normSq_v_le Z T R hv (fun r => GzGp.phiHat_ofReal _ T r) (poissonSqD hP h8))
    (by unfold overlapRate; norm_num) ?_
  intro s hs
  let γ (i : D.onLine) := (i.val : ℂ).im
  let x (i : D.onLine) := P.L T * (γ i - (T - D0 T))
  have hx (i : D.onLine) : 0 ≤ x i ∧ x i ≤ P.L T * (T + 2*D0 T) := by
    have h := ((mem_ZIprime_iff Z T).mp ((mem_ZI Z T).mp i.val.property)).2
    change T - D0 T < γ i ∧ γ i ≤ 2*T + D0 T at h
    exact ⟨mul_nonneg hpos.le (by linarith [h.1]), mul_le_mul_of_nonneg_left
      (by linarith [h.2]) hpos.le⟩
  obtain ⟨i,hi,j,hj,k,hk,hij,hjk,hik,h₁,h₂,h₃⟩ := bin_triple s x hx hs
  have he (u v : D.onLine) : x u - x v = P.L T * (γ u - γ v) := by unfold x; ring
  rw [he] at h₁ h₂ h₃
  have hh := overlap_triple hP hl hL (γ i - γ j) (γ j - γ k) h₁ h₂
    (by rw [sub_add_sub_cancel]; exact h₃)
  rw [sub_add_sub_cancel] at hh
  rcases hh with H | H | H
  · exact ⟨i,hi,j,hj,hij,rotation_of_overlap Z hP h8 ha ha' hv i j H⟩
  · exact ⟨j,hj,k,hk,hjk,rotation_of_overlap Z hP h8 ha ha' hv j k H⟩
  · exact ⟨i,hi,k,hk,hik,rotation_of_overlap Z hP h8 ha ha' hv i k H⟩

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_zero_score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_zero_score

end RiemannResearch.Analysis.CriticalSignDetector
