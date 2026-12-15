import RiemannResearch.Analysis.ParetoGapPairing
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.ParetoGapSurvival
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.ActualFirstGapMarginal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A fixed-width obstruction after midpoint pairing

Source: Christian Noack, user-provided reflected Landau rows note §4.
We bound the Fredholm series directly, without assuming existence of a point
process or any asymptotic law for the zeros.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ParetoComparison
open PrimeCountingWindow ActualZeroOrdinate MontgomeryPositiveGap ParetoGap

theorem palm_half : (5 : ℝ) / 6 < palmTwoGapVoid 0 (1 / 2) := by
  let s : ℝ := 1 / 2
  let a (k : ℕ) := (-1 : ℝ)^k * palmWindowMoment 0 s k
  let b (k : ℕ) := s ^ k / (k.factorial : ℝ)
  have hs : 0 ≤ s := by norm_num [s]
  have he : HasSum b (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  have ha (k : ℕ) : ‖a k‖ ≤ b k := by
    simp only [a, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (palmWindowMoment_bounds le_rfl hs k).1]
    simpa only [zero_add, b] using (palmWindowMoment_bounds le_rfl hs k).2
  have hu : Summable a := he.summable.of_norm_bounded ha
  have ha₀ : palmWindowMoment 0 s 0 = 1 := by
    unfold palmWindowMoment
    simp only [neg_zero, Matrix.det_isEmpty, Nat.factorial_zero, Nat.cast_one, div_one,
      setIntegral_const, smul_eq_mul, mul_one]
    change (volume (Set.univ.pi fun _ : Fin 0 => Set.Ioc 0 s)).toReal = 1
    simpa only [Finset.univ_eq_empty, Finset.prod_empty] using!
      Real.volume_pi_Ioc_toReal (a := fun _ : Fin 0 => (0 : ℝ))
      (b := fun _ => s) (fun _ => hs)
  have ha₁ : palmWindowMoment 0 s 1 ≤ Real.pi ^ 2 / 9 * s ^ 3 := by
    rw [palmWindowMoment_one le_rfl hs]
    simpa [sineGapMass] using sineGapMass_le_cubic hs
  have ha₂ := (palmWindowMoment_bounds le_rfl hs 2).1
  have htail := (summable_nat_add_iff 3).mpr hu
  have htb := (summable_nat_add_iff 3).mpr he.summable
  have ht := (norm_tsum_le_tsum_norm htail.norm).trans
    (htail.norm.tsum_le_tsum (fun k => ha (k + 3)) htb)
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  have hb := he.summable.sum_add_tsum_nat_add 3
  rw [he.tsum_eq] at hb
  have hx := Real.exp_bound' hs (show s ≤ 1 by norm_num [s]) (by decide : 0 < 4)
  change 5 / 6 < ∑' k, a k
  rw [← hu.sum_add_tsum_nat_add 3]
  rw [Real.norm_eq_abs] at ht
  have hz := (abs_le.mp ht).1
  norm_num [Finset.sum_range_succ, a, ha₀, b, Nat.factorial, s] at hx hb ha₁ ha₂ hz ⊢
  linarith

/-- The upper bound allows even the last root an arbitrary next occurrence. -/
theorem not_palm (l : ℝ → List Level)
    (hd : Tendsto (fun T => (raw (l T)).length) atTop atTop) (L u : ℝ → ℝ) :
    ¬ Lower (fun T s => fraction (L T) s (u T) (l T)) (palmTwoGapVoid 0) := by
  intro h
  have ha := h (1 / 2) (by norm_num) (5 / 6) (by norm_num; exact palm_half)
  have hb := hd.eventually_gt_atTop 2
  obtain ⟨T, ht, hn⟩ := (ha.and hb).exists
  have hc := fraction_le (L T) (u T) (s := ((1 / 2 : ℚ) : ℝ)) (by norm_num) (l T)
  have hu := ht.trans hc
  have hp : 2 < ((raw (l T)).length : ℝ) := by exact_mod_cast hn
  have hd' : 0 < 3 * ((raw (l T)).length : ℝ) := by linarith
  have hv : (1 : ℝ) / 6 ≤ 1 / (3 * ((raw (l T)).length : ℝ)) := by linarith
  rw [le_div_iff₀ hd'] at hv
  linarith

open Zeta23

open InfiniteDyadicPrimePath (count count_atTop)

/-- Analytic copies in (T,2T], sorted before grouping. -/
def sample (T : ℝ) : List ℂ := by
  classical
  exact (((Finset.univ : Finset (Copies (2 * T))).filter
    (fun c => T < c.1.1.im)).toList.map (fun c => c.1.1)).mergeSort
      (fun x y => x.im ≤ y.im)

theorem sample_ordered (T : ℝ) : ordered (sample T) := by
  classical
  unfold sample ordered
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun x y : ℂ => decide (x.im ≤ y.im))
    (fun x y z => by simp only [decide_eq_true_eq]; exact le_trans)
    (fun x y => by simpa using le_total x.im y.im)
    (((Finset.univ : Finset (Copies (2 * T))).filter
      (fun c => T < c.1.1.im)).toList.map (fun c => c.1.1))

theorem sample_mem (T : ℝ) (z : ℂ) :
    z ∈ sample T ↔ z ∈ cutoff (2 * T) ∧ T < z.im := by
  classical
  unfold sample
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c.1.2,hc⟩
  · rintro ⟨hz,ht⟩
    exact ⟨⟨⟨z,hz⟩,⟨0,multiplicity_pos hz⟩⟩,ht,rfl⟩

theorem sample_groups (T : ℝ) :
    ∃ l : List Level, raw l = sample T ∧ distinct l := by
  apply group_levels _ (sample_ordered T)
  intro z hz
  obtain ⟨h₁,h₂⟩ := (sample_mem T z).mp hz
  exact (sample_mem _ _).mpr ⟨reflect_mem h₁, by simpa only [reflect_im] using h₂⟩

open MontgomeryLocalMass

theorem sample_length {T : ℝ} (ht : 0 ≤ T) : (sample T).length = count T := by
  classical
  let D := (Finset.univ : Finset (Copies (2 * T))).filter (fun c => T < c.1.1.im)
  let e : D ≃ WindowCopies T (2 * T) :=
    { toFun := fun i =>
        ⟨⟨i.1.1.1, by
          have hi := (Finset.mem_filter.mp i.2).2
          rw [Set.Finite.mem_toFinset]
          exact ⟨(mem_cutoff.mp i.1.1.2).1, hi, (mem_cutoff.mp i.1.1.2).2.2⟩⟩, i.1.2⟩
      invFun := fun i =>
        let hi := (Set.Finite.mem_toFinset _).mp i.1.2
        ⟨⟨⟨i.1.1, mem_cutoff.mpr ⟨hi.1, ht.trans_lt hi.2.1, hi.2.2⟩⟩, i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [count, ← card_windowCopies T (2 * T)]
  simpa only [sample, List.length_mergeSort, List.length_map, Finset.length_toList,
    Fintype.card_coe, D] using Fintype.card_congr e

def levels (T : ℝ) := (sample_groups T).choose

theorem raw_levels (T : ℝ) : raw (levels T) = sample T := (sample_groups T).choose_spec.1

theorem distinct_levels (T : ℝ) : distinct (levels T) := (sample_groups T).choose_spec.2

theorem modified_ordered (T : ℝ) : ordered (paired (levels T)) := by
  apply paired_ordered
  rw [raw_levels]
  exact sample_ordered T

theorem modified_length {T : ℝ} (ht : 0 ≤ T) : (paired (levels T)).length = count T := by
  rw [same_length, raw_levels, sample_length ht]

theorem modified_not_palm (u : ℝ → ℝ) :
    ¬ Lower (fun T s => fraction (unfoldingScale T) s (u T) (levels T)) (palmTwoGapVoid 0) := by
  apply not_palm
  apply count_atTop.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
  rw [raw_levels, sample_length ht]

end RiemannResearch.Analysis.ParetoComparison
