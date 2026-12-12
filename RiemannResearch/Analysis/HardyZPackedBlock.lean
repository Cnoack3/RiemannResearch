import RiemannResearch.Analysis.HardyZPairPacking
import RiemannResearch.RH.WeilExplicitFormula.ZeroSide.Mult

/-!
# Multiplicity-aware trace with a saving on the simple rows
-/
noncomputable section
open Zeta23.ZeroSide.ZeroBlockData
open Finset RHLinalg Zeta23.ZeroSide Zeta23.ZeroSide.RankTraceMult
namespace RiemannResearch.Analysis.CriticalSignDetector

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]

theorem packed_block (D : ZeroBlockData ι d) (Pr : D.PairReps) {c : ℝ} (hc : 0 < c)
    (hPois : ∀ z ∈ D.onLine, ∑ k, ‖D.v z k‖ ^ 2 ≤ c)
    {δ : ℝ} (hd : 0 ≤ δ) {M : ℕ}
    (hp : ∀ a : Finset D.onLine, M < a.card →
      ∃ i ∈ a, ∃ j ∈ a, i ≠ j ∧ rotationBound δ (D.vhat c i) (D.vhat c j)) :
    4 * rtrace (D.blockP c + D.blockQ c) - frobSq (D.blockP c + D.blockQ c) -
      2 * (D.Ncount : ℝ) ≤ D.s₁ - δ^2*((D.s₁ : ℝ) - M) := by
  classical
  let s := (univ : Finset D.onLine).filter (fun z : D.onLine => D.m z = 1)
  have he : s.card = D.s₁ :=
    (D.card_sub_filter (fun n => n = 1)).trans D.card_onLine_m_eq_one
  have hs (i : D.onLine) (hi : i ∈ s) : D.mhat i = 1 ∧ kc 2 (D.mhat i) = 3 := by
    have he' : D.mhat i = 1 := by
      have hi' : D.m i = 1 := (mem_filter.mp hi).2
      simp [ZeroBlockData.mhat, hi']
    exact ⟨he', by rw [he', kc_two_one]⟩
  have hb (i : D.onLine) : kc 2 (D.mhat i * xsq (D.vhat c) i) ≤ kc 2 (D.mhat i) :=
    kc_mono (by norm_num) (mul_le_of_le_one_right (D.mhat_nonneg i) (D.xsq_vhat_le hc hPois i))
  have hR := packed_frame hd s D.mhat (D.vhat c) (fun i => kc 2 (D.mhat i)) D.mhat_nonneg
    hb hs (fun a _ => hp a) (D.blockQ_isHermitian c) (D.posIndex_blockQ_le Pr hc)
  rw [← D.blockP_eq_Pmat hc,he] at hR
  have hk : ∑ z : D.onLine, kc 2 (D.mhat z) = 3 * (D.s₁ : ℝ) + 4 * (D.s₂ : ℝ) := by
    have := sum_kc_two_nat (fun z : D.onLine => D.m z) (fun z => D.one_le_m z)
    simp only [mhat] at this ⊢
    rw [this, D.card_sub_filter (fun n => n = 1), D.card_sub_filter (fun n => 2 ≤ n),
      D.card_onLine_m_eq_one]
    have h2 : (D.onLine.filter (fun z => 2 ≤ D.m z)).card = D.s₂ := by
      unfold s₂ S₂ onLine; rw [Finset.filter_filter]
    rw [h2]
  have hN := D.s₁_add_two_s₂_add_two_p_le_Ncount Pr
  have hN' : (D.s₁ : ℝ) + 2 * D.s₂ + 2 * Pr.p ≤ D.Ncount := by exact_mod_cast hN
  rw [hk] at hR
  linarith

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.packed_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packed_block

end RiemannResearch.Analysis.CriticalSignDetector
