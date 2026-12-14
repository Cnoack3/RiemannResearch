import RiemannResearch.Analysis.RunWindowLower
import RiemannResearch.Analysis.RunPrimeEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# The median of the observable decay rates recovers maximal displacement

Source: user-provided argument, Prime Windows and Fixed Zeros, §5.
An extended value handles zero probabilities. We allow any median,
including both middle order statistics.
-/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def windowExponent (j : ℕ) : ℝ≥0∞ :=
  liminf (fun n : ℕ => if smallProbability j n = 0 then ⊤ else
    ENNReal.ofReal (-Real.log (smallProbability j n)/n)) atTop

theorem exponent_of_peak {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j)
    (hd : 1 / (j : ℝ) < slopeRate j) :
    windowExponent j = ENNReal.ofReal (slopeRate j-1/j) := by
  obtain ⟨hn,hl⟩ := log_rate_limit hj hp hd
  unfold windowExponent
  apply Tendsto.liminf_eq
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl).congr'
  filter_upwards [hn] with n h
  simp [h.ne']

theorem exponent_of_RH (h : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) :
    windowExponent j = 0 := by
  unfold windowExponent
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [smallProbability_of_RH h hj] with n hn
  simp [hn]

def IsWindowMedian (M : ℕ) (a : ℝ≥0∞) : Prop :=
  (Finset.Icc 2 M).card ≤ 2*(squareHead (fun m => windowExponent (m^2) ≤ a) M).card ∧
  (Finset.Icc 2 M).card ≤ 2*(squareHead (fun m => a ≤ windowExponent (m^2)) M).card

private theorem few_bad {P : ℝ≥0∞ → Prop}
    (hP : ∀ᶠ j in atTop, P (ENNReal.ofReal (slopeRate j - 1 / j)))
    (h : ¬RiemannHypothesis) :
    ∀ᶠ M in atTop, 2*(squareHead (fun m => ¬P (windowExponent (m^2))) M).card <
      (Finset.Icc 2 M).card := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 4).and ((above_threshold h).and hP))
  obtain ⟨_,_,_,_,hzero⟩ := exceptional_exponents h
  filter_upwards [hzero.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),
    eventually_gt_atTop (4*N+4)] with M hM hMN
  have hp : 0 < M := by omega
  have hsmall := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*M)).mp hM
  have hcount : 4*(squareHead exceptional M).card < M := by
    exact_mod_cast (show (4:ℝ) * ((squareHead exceptional M).card:ℝ) < M by linarith)
  have hsub : squareHead (fun m => ¬P (windowExponent (m^2))) M ⊆
      Finset.range N ∪ squareHead exceptional M := by
    intro m hm
    obtain ⟨hm',he⟩ := mem_squareHead.mp hm
    rcases lt_or_ge m N with hl|hl
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hl)
    refine Finset.mem_union_right _ (mem_squareHead.mpr ⟨hm',?_⟩)
    intro hu
    obtain ⟨hj,hd,hp'⟩ := hN (m^2) (by nlinarith)
    rw [exponent_of_peak hj hu hd] at he
    exact he hp'
  have hs := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hs
  rw [Nat.card_Icc]
  omega

theorem windowMedian_tendsto {a : ℕ → ℝ≥0∞} (ha : ∀ᶠ M in atTop, IsWindowMedian M (a M)) :
    Tendsto a atTop (𝓝 (ENNReal.ofReal maximalDisplacement)) := by
  by_cases h : RiemannHypothesis
  · rw [maximalDisplacement_eq_zero_iff_RH.mpr h,ENNReal.ofReal_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [ha,eventually_ge_atTop 2] with M hm hM
    have hn : 0 < (squareHead (fun m => a M ≤ windowExponent (m^2)) M).card := by
      have hx := hm.2
      rw [Nat.card_Icc] at hx
      omega
    obtain ⟨m,hh⟩ := Finset.card_pos.mp hn
    obtain ⟨⟨ht,_⟩,he⟩ := mem_squareHead.mp hh
    rw [exponent_of_RH h (by nlinarith : 4 ≤ m^2)] at he
    exact le_antisymm bot_le he
  have ht := slopeRate_tendsto.sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop)
  rw [sub_zero] at ht
  have hl : Tendsto (fun j : ℕ => ENNReal.ofReal (slopeRate j-1/j)) atTop
      (𝓝 (ENNReal.ofReal maximalDisplacement)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [ha,few_bad (P:=fun x => b < x) (hl.eventually (Ioi_mem_nhds hb)) h]
      with M hm hf
    by_contra! hh
    have sub : squareHead (fun m => windowExponent (m^2) ≤ a M) M ⊆
        squareHead (fun m => ¬b < windowExponent (m^2)) M := by
      intro m hx
      obtain ⟨ht',he⟩ := mem_squareHead.mp hx
      exact mem_squareHead.mpr ⟨ht',(he.trans hh).not_gt⟩
    exact hf.not_ge (hm.1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)))
  · intro b hb
    filter_upwards [ha,few_bad (P:=fun x => x < b) (hl.eventually_lt_const hb) h]
      with M hm hf
    by_contra! hh
    have sub : squareHead (fun m => a M ≤ windowExponent (m^2)) M ⊆
        squareHead (fun m => ¬windowExponent (m^2) < b) M := by
      intro m hx
      obtain ⟨ht',he⟩ := mem_squareHead.mp hx
      exact mem_squareHead.mpr ⟨ht',(hh.trans he).not_gt⟩
    exact hf.not_ge (hm.2.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)))

#print axioms windowMedian_tendsto

end RiemannResearch.Analysis.PrimeRuns
