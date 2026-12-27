import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Bounded detection of occupied dyadic blocks

Source: user-provided reversible pair mask. The bounded transform is
defined entirely from the mass. The arithmetic bit is used in the proof.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open Zeta23

def gain (j : ℕ) : ℝ := (4 * 2 ^ j * mass j ^ 2) ^ j

def boundedMass (j : ℕ) : ℝ := gain j / (1 + gain j)

def bit (j : ℕ) : ℝ := if 0 < delta j then 1 else 0

theorem gain_nonneg (j : ℕ) : 0 ≤ gain j := by unfold gain; positivity

theorem bounded_range (j : ℕ) : 0 ≤ boundedMass j ∧ boundedMass j ≤ 1 := by
  have h := gain_nonneg j
  unfold boundedMass
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem empty_gain {j : ℕ} (h : |mass j| ≤ 1 / (4 * (2 : ℝ) ^ j)) :
    gain j ≤ (1 / 2 : ℝ) ^ (j * j) := by
  rw [gain,pow_mul,div_pow,one_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← sq_abs]
  calc
    _ ≤ 4 * 2 ^ j * (1 / (4 * (2 : ℝ) ^ j)) ^ 2 := by gcongr
    _ ≤ _ := by field_simp; norm_num

theorem occupied_gain {j : ℕ} (h : 1 / 2 ≤ mass j) :
    (2 : ℝ) ^ (j * j) ≤ gain j := by
  rw [gain, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = 4 * 2 ^ j * ((1 : ℝ) / 2) ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem bit_error (rh : RiemannHypothesis) :
    ∀ᶠ j : ℕ in atTop, |boundedMass j - bit j| ≤ (1 / 2 : ℝ) ^ (j * j) := by
  filter_upwards [dyadic_mass rh] with j hj
  have h : |mass j - delta j| ≤ 1 / (4 * (2 : ℝ) ^ j) := hj.1
  have ha := gain_nonneg j
  by_cases hd : 0 < delta j
  · have h1 : 1 ≤ (delta j : ℝ) := by exact_mod_cast hd
    have h2 : 1 / (4 * (2 : ℝ) ^ j) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 2)]
    have he := occupied_gain (j := j) (by linarith [(abs_le.mp h).1])
    rw [bit,if_pos hd,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (bounded_range j).2)]
    rw [boundedMass, one_sub_div (by positivity : 1 + gain j ≠ 0), add_sub_cancel_right,
      div_pow,one_pow]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  · have hz : delta j = 0 := by omega
    rw [hz,Nat.cast_zero,sub_zero] at h
    rw [bit,if_neg hd,sub_zero,abs_of_nonneg (bounded_range j).1]
    exact (div_le_self ha (by linarith : 1 ≤ 1 + gain j)).trans (empty_gain h)

theorem all_radii (rh : RiemannHypothesis) (R : ℝ) :
    Summable (fun j : ℕ => (boundedMass j - bit j) * R ^ j) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hl := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  apply Summable.of_norm_bounded_eventually h
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [bit_error rh,hl.eventually (eventually_ge_atTop (2 * |R|))] with j he hj
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ |R|^j)).trans ?_
  rw [pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_pow,one_pow,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith

theorem bit_summable (rh : RiemannHypothesis) :
    Summable (fun j => boundedMass j - bit j) := by
  simpa using all_radii rh 1

theorem bounded_summable_iff (rh : RiemannHypothesis) :
    Summable boundedMass ↔ ¬ ∀ N : ℕ, ∃ p > N, Twin p := by
  constructor
  · intro hs h
    have hb : Summable bit := by
      simpa only [sub_sub_cancel] using hs.sub (bit_summable rh)
    obtain ⟨J,hJ⟩ := eventually_atTop.mp
      ((dyadic_mass rh).and (hb.tendsto_atTop_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))
    obtain ⟨j,hj,hj'⟩ := (fixed_pair_iff rh).mpr h J
    have hd : 0 < delta j := (hJ j hj).1.2.mp hj'
    have he : bit j < 1 := (hJ j hj).2
    simp [bit,hd] at he
  · intro h
    apply Summable.of_norm_bounded_eventually (bit_summable rh).norm
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [finite_delta h] with j hj
    simp [bit,hj]

theorem weighted_summable_iff (rh : RiemannHypothesis) {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun j : ℕ => boundedMass j * R ^ j) ↔ ¬ ∀ N : ℕ, ∃ p > N, Twin p := by
  constructor
  · intro hs
    apply (bounded_summable_iff rh).mp
    exact Summable.of_nonneg_of_le (fun j => (bounded_range j).1)
      (fun j => le_mul_of_one_le_right (bounded_range j).1 (one_le_pow₀ hR)) hs
  · intro h
    apply Summable.of_norm_bounded_eventually (all_radii rh R).norm
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [finite_delta h] with j hj
    simp [bit,hj]

def leakage (j : ℕ) := boundedMass j * (1 - boundedMass j)

theorem leak_le (j : ℕ) : 0 ≤ leakage j ∧ leakage j ≤ |boundedMass j - bit j| := by
  obtain ⟨hl,hu⟩ := bounded_range j
  refine ⟨mul_nonneg hl (sub_nonneg.mpr hu),?_⟩
  unfold leakage bit
  split
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hu) hu
  · rw [sub_zero,abs_of_nonneg hl]
    exact mul_le_of_le_one_right hl (by linarith)

theorem leakage_summable (rh : RiemannHypothesis) : Summable leakage := by
  exact Summable.of_nonneg_of_le (fun j => (leak_le j).1)
    (fun j => by simpa only [Real.norm_eq_abs] using (leak_le j).2)
    (bit_summable rh).norm

end RiemannResearch.Analysis.PrimeShift.Reversible
