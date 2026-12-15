import RiemannResearch.Analysis.FZComparisonPacking
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.FZExteriorMass
import Mathlib.Tactic

/-!
# A density-one separation consequence for actual zero occurrences

This theorem is conditional on the comparison, which is not deduced
from square summability. The separation is a fixed positive fraction
of the local spacing scale. Multiplicities and reflected pairs are tested.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric


open scoped Classical in
def omittedCopies (T δ a : ℝ) :=
  (Finset.univ : Finset (Copies T)).filter fun i =>
    δ < |i.1.1.re - 1 / 2| ∨ nearCore T δ a i

theorem omitted_bound {T c : ℝ} (ht : 1 < T) (hc : 0 ≤ c) (δ a : ℝ) :
    ((omittedCopies T δ a).card : ℝ) ≤ exterior T c δ + crowdedCount T δ a := by
  classical
  have hL := Real.log_pos ht
  rw [omittedCopies, ← Finset.sum_boole]
  unfold exterior badWeightedSum FiniteStrictTail.badSum crowdedCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : 1 ≤ Real.exp (c * Real.log T * copyDisplacement T i) :=
    Real.one_le_exp_iff.mpr (by unfold copyDisplacement; positivity)
  unfold copyDisplacement at *
  split_ifs <;> first | linarith | tauto

theorem retained_neighbor {T δ a : ℝ} (i j : Copies T)
    (hi : i ∉ omittedCopies T δ a)
    (hj : |j.1.1.re - 1 / 2| ≤ δ)
    (hd : |j.1.1.im - i.1.1.im| ≤ a / 2 / Real.log T) : j = i := by
  classical
  by_contra hn
  apply hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  exact or_iff_not_imp_left.mpr fun h => ⟨le_of_not_gt h, j, hn, hj, hd⟩

theorem retained_core {T δ a : ℝ} (i : Copies T)
    (hi : i ∉ omittedCopies T δ a) : |i.1.1.re - 1 / 2| ≤ δ := by
  classical
  by_contra! h
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)

theorem retained_simple_line {T δ a : ℝ} (ht : 1 < T) (ha : 0 < a) (i : Copies T)
    (hi : i ∉ omittedCopies T δ a) : i.1.1.re = 1 / 2 ∧ zeroMult i.1.1 = 1 := by
  have hL := Real.log_pos ht
  have hz := retained_core i hi
  let ρ := i.1.1
  have hρ : ρ ∈ cutoff T := i.1.2
  let j : Copies T := ⟨⟨reflect ρ, reflect_mem hρ⟩, ⟨0, multiplicity_pos (reflect_mem hρ)⟩⟩
  have hj : j = i := retained_neighbor i j hi
    (by change |(reflect ρ).re - 1 / 2| ≤ δ; rw [abs_displacement_reflect]; exact hz)
    (by change |(reflect ρ).im - ρ.im| ≤ _; rw [reflect_im, sub_self, abs_zero]; positivity)
  have heq := congrArg (fun x : Copies T => x.1.1.re) hj
  change (reflect ρ).re = ρ.re at heq
  rw [reflect_re] at heq
  change ρ.re = 1 / 2 ∧ zeroMult ρ = 1
  refine ⟨by linarith, ?_⟩
  have he (l : Fin (zeroMult ρ)) :
      (⟨⟨ρ, hρ⟩, l⟩ : Copies T) = i := retained_neighbor i _ hi hz
        (by change |ρ.im - ρ.im| ≤ _; rw [sub_self, abs_zero]; positivity)
  have hpos := multiplicity_pos hρ
  by_contra hm
  have h2 : 1 < zeroMult ρ := by omega
  have h01 := congrArg (fun x : Copies T => x.2.val)
    ((he ⟨0, hpos⟩).trans (he ⟨1, h2⟩).symm)
  exact Nat.zero_ne_one h01

/-- Uniform separation on a density-one family of simple line occurrences.
No gap law, zero simplicity hypothesis or moment assumption is used. -/
def SeparatedBulk : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ E : ∀ T : ℝ, Finset (Copies T),
    Tendsto (fun T => ((E T).card : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ T : ℝ in atTop, ∀ i : Copies T, i ∉ E T →
      i.1.1.re = 1 / 2 ∧ zeroMult i.1.1 = 1 ∧
      ∀ j : Copies T, j ∉ E T → j ≠ i → b / Real.log T < |j.1.1.im - i.1.1.im|

theorem separatedBulk_of_shiftedComparison {α c κ K : ℝ} (hα : 0 < α)
    (hc : 0 < c) (hc' : c < 1) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ)
    (hp : ShiftedComparison α c κ K) : SeparatedBulk := by
  obtain ⟨a, ha, ha'⟩ := crowd_sparse_of_comparison hα hc hc' hk hK hκ hp
  obtain ⟨D, hD, hd⟩ := selberg_exterior uniformSelbergDensity_one hc.le hc'
  obtain ⟨B, hB, hb⟩ := exists_count_normalization
  let δ (T : ℝ) := radiusCut 1 1 c T 0
  let E (T : ℝ) := omittedCopies T (δ T) a
  refine ⟨a / 2, by positivity, E, ?_, ?_⟩
  · have hf : Tendsto (fun T => (D / Real.log T + crowdedCount T (δ T) a /
        (T * Real.log T)) / B) atTop (𝓝 0) := by
      simpa [δ] using (((tendsto_const_nhds (x := D)).div_atTop Real.tendsto_log_atTop).add
        ha').div_const B
    refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hf
    filter_upwards [hd, hb, eventually_gt_atTop (1:ℝ)] with T he hn ht
    have hL := Real.log_pos ht
    have ht0 := zero_lt_one.trans ht
    have h := he 0 le_rfl
    rw [neg_zero, Real.exp_zero, mul_one] at h
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hn).trans ?_
    have hh : ((E T).card : ℝ) ≤ D * T + crowdedCount T (δ T) a :=
      (omitted_bound ht hc.le _ _).trans (add_le_add h le_rfl)
    exact (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ B * T * Real.log T)).trans_eq
      (by field_simp)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  intro i hi
  obtain ⟨hr, hm⟩ := retained_simple_line ht ha i hi
  refine ⟨hr, hm, ?_⟩
  intro j hj hn
  exact lt_of_not_ge (fun hd => hn (retained_neighbor i j hi (retained_core j hj) hd))

theorem not_shiftedComparison_of_not_separated (h : ¬ SeparatedBulk)
    {α c κ K : ℝ} (hα : 0 < α) (hc : 0 < c) (hc' : c < 1)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ) :
    ¬ ShiftedComparison α c κ K :=
  fun hp => h (separatedBulk_of_shiftedComparison hα hc hc' hk hK hκ hp)

#print axioms separatedBulk_of_shiftedComparison

end RiemannResearch.Analysis.FZInterval
