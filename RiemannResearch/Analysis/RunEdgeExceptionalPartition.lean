import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.RunPrimeEdge
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exceptional part of the marked partition

The same strict tail that has a small additive effect on a CDF carries
the entire strip obstruction. A polynomial allowance on its exponential
weight suffices, with a fixed logarithmic slope for each tolerance.
The argument uses pointwise visibility only after fixing an occurrence.
See MARKED_AIRY_PREFACTOR_BOUNDS.md, Section 12.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- Tilted mass discarded by the ordinary CDF sandwich, before normalization. -/
def exceptionalPartition (T δ b : ℝ) : ℝ :=
  ∑ i : Copies T, if δ < |i.1.1.re - 1/2| then
    Real.exp (b * passageDisplacement .decreasing (rows T) i.1.1) else 0

theorem edgePartition_split (T δ b : ℝ) :
    edgePartition .decreasing (rows T) T b = exceptionalPartition T δ b +
      ∑ i : Copies T, if |i.1.1.re - 1/2| ≤ δ then
        Real.exp (b * passageDisplacement .decreasing (rows T) i.1.1) else 0 := by
  rw [edgePartition, exceptionalPartition, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_or_ge δ |i.1.1.re - 1/2| with h | h
  · rw [if_pos h, if_neg h.not_ge, add_zero]
  · rw [if_neg h.not_gt, if_pos h, zero_add]

theorem edgePartition_good_le {T δ b : ℝ} (hn : 0 < rows T) (hb : 0 ≤ b) :
    edgePartition .decreasing (rows T) T b - exceptionalPartition T δ b ≤
      (Ncount 0 T : ℝ) * Real.exp (b * δ) := by
  rw [edgePartition_split T δ b, add_sub_cancel_left, ← edge_copy_sum_one T, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [one_mul]
  split_ifs with h
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((passageDisplacement_le .decreasing hn _).trans h) hb)
  · exact (Real.exp_pos _).le

theorem exceptionalPartition_zero_tilt (T δ : ℝ) :
    exceptionalPartition T δ 0 = strictTail T δ := by
  rw [exceptionalPartition, strictTail_eq_realSum, realSum_eq_copies]
  simp only [zero_mul, Real.exp_zero]

theorem exceptionalPartition_anchor {T δ b : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) (hδ : δ < |ρ.re - 1/2|) :
    Real.exp (b * passageDisplacement .decreasing (rows T) ρ) ≤
      exceptionalPartition T δ b := by
  let i : Copies T := ⟨⟨ρ,hρ⟩,⟨0,multiplicity_pos hρ⟩⟩
  let w := fun j : Copies T => if δ < |j.1.1.re - 1/2| then
    Real.exp (b * passageDisplacement .decreasing (rows T) j.1.1) else 0
  have hi : w i = Real.exp (b * passageDisplacement .decreasing (rows T) ρ) := if_pos hδ
  rw [← hi]
  exact Finset.single_le_sum (f := w) (fun j _ => by unfold w; split <;> positivity)
    (Finset.mem_univ i)

/-- At fixed reciprocal slope ε, a quadratic allowance forces the strip
of half-width c + 2ε. Only the exceptional sum has to be estimated. -/
theorem primeTailExponent_le_of_exceptionalPartition {δ : ℝ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (h : ∃ᶠ T : ℝ in atTop,
      exceptionalPartition T (δ T) (Real.log (Ncount 0 T) / ε) ≤
        (Ncount 0 T : ℝ)^2 * Real.exp (Real.log (Ncount 0 T) / ε * c)) :
    PrimeRuns.primeTailExponent ≤ c + 2*ε := by
  rw [PrimeRuns.primeTailExponent_eq]
  apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl | ⟨H,ρ,hρ,rfl⟩)
  · positivity
  obtain ⟨hz,hγ,hH⟩ := mem_cutoff.mp hρ
  by_contra! hh
  have hd0 : 0 < |ρ.re - 1/2| := by linarith only [hc,hε,hh]
  have hv := (passageDisplacement_tendsto .decreasing ρ hγ).comp cubic_schedule_limits.rows_atTop
  have hcount : ∀ᶠ T : ℝ in atTop, 1 < (Ncount 0 T : ℝ) := by
    filter_upwards [eventually_count_ge_log, eventually_gt_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (16*Real.pi)] with T hN ht hl
    apply ht.trans_le
    apply le_trans _ hN
    calc
      T = 1 / (16 * Real.pi) * T * (16 * Real.pi) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  obtain ⟨T,ht,hT,hN,hδ,hvT⟩ := (h.and_eventually ((eventually_ge_atTop H).and
    (hcount.and ((hd.eventually_lt_const hd0).and (hv.eventually_const_lt hh))))).exists
  have hρT : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hγ,hH.trans hT⟩
  have hL := Real.log_pos hN
  have hl := Real.log_le_log (Real.exp_pos _) ((exceptionalPartition_anchor hρT hδ).trans ht)
  have hN0 := zero_lt_one.trans hN
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hl
  norm_num at hl
  apply hvT.not_ge
  apply (mul_le_mul_iff_right₀ (div_pos hL hε)).mp
  rw [mul_add, show Real.log (Ncount 0 T) / ε * (2 * ε) = 2 * Real.log (Ncount 0 T) by
    field_simp]
  exact hl.trans_eq (add_comm _ _)

/-- An exact criterion in terms of the exponential weight of the same
exceptional fraction used by the Ingham CDF estimate. -/
theorem cofinal_exceptionalPartition_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ in atTop,
      exceptionalPartition T (inghamMarkCut T) (Real.log (Ncount 0 T) / ε) ≤
        (Ncount 0 T : ℝ)^2) ↔ RiemannHypothesis := by
  constructor
  · intro h
    have hd : Tendsto inghamMarkCut atTop (𝓝 0) := by
      unfold inghamMarkCut
      simpa only [pow_one, mul_zero, mul_div_assoc] using
        (loglog_power_over_log 1).const_mul 3
    apply PrimeRuns.primeTailExponent_zero_iff_RH.mp
    have hn : 0 ≤ PrimeRuns.primeTailExponent := by
      rw [PrimeRuns.primeTailExponent_eq]
      exact maximalDisplacement_nonneg
    apply le_antisymm _ hn
    by_contra! hpos
    have hε : 0 < PrimeRuns.primeTailExponent / 3 := by positivity
    have hle := primeTailExponent_le_of_exceptionalPartition hd (le_refl 0) hε
      (by simpa only [mul_zero, Real.exp_zero, mul_one] using h _ hε)
    linarith only [hpos,hle]
  · intro hr ε _
    apply Eventually.frequently
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0]
      with T hL hX
    have hcut : 0 ≤ inghamMarkCut T := by unfold inghamMarkCut; positivity
    have hgood (i : Copies T) : |i.1.1.re - 1/2| ≤ inghamMarkCut T :=
      ((displacement_le_maximal i.1.2).trans_eq
        (maximalDisplacement_eq_zero_iff_RH.mpr hr)).trans hcut
    have hno (i : Copies T) : ¬ inghamMarkCut T < |i.1.1.re - 1/2| := not_lt.mpr (hgood i)
    simp only [exceptionalPartition, hno, if_false, Finset.sum_const_zero]
    exact sq_nonneg _

#print axioms edgePartition_split
#print axioms edgePartition_good_le
#print axioms exceptionalPartition_zero_tilt
#print axioms primeTailExponent_le_of_exceptionalPartition
#print axioms cofinal_exceptionalPartition_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
