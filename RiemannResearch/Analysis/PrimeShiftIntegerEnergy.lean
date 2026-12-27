import RiemannResearch.Analysis.PrimeShiftInfiniteWave
import RiemannResearch.Analysis.PrimeShiftTupleAbel
import RiemannResearch.Analysis.PrimeShiftTupleOccupancy
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Inverting positive integer samples of the Fourier energy

Source: user-provided inverse Mellin and Fourier question. Integer samples
give Hausdorff moments. Their alternating differences have positive kernels.
All differences are taken before any limiting argument.
-/
noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

def diff : ℕ → ℕ → ℝ
  | 0, n => energy ((n : ℝ) + 1)
  | m + 1, n => diff m n - diff m (n + 1)

def node (j : ℕ) : ℝ := 1 / (2 : ℝ) ^ j

def kernel (m n j : ℕ) :=
  square j * node j ^ (n + 1) * (1 - node j) ^ m

def sampleTest (k : ℕ) : ℝ := (2 : ℝ) ^ k * diff (2 ^ k) 0

theorem node_mem (j : ℕ) : 0 < node j ∧ node j ≤ 1 := by
  unfold node
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩

theorem radius_integer (n j : ℕ) : radius ((n : ℝ) + 1) ^ j = node j ^ (n + 1) := by
  have he : radius ((n : ℝ) + 1) = (1 / 2 : ℝ) ^ (n + 1) := by
    have h1 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ)<2),one_div]
    rw [radius,h1,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he,← pow_mul, Nat.mul_comm (n + 1) j, pow_mul, div_pow,one_pow,node]

theorem kernel_nonneg (m n j : ℕ) : 0 ≤ kernel m n j := by
  obtain ⟨hl,hu⟩ := node_mem j
  exact mul_nonneg (mul_nonneg (square_range j).1 (pow_nonneg hl.le _))
    (pow_nonneg (sub_nonneg.mpr hu) _)

theorem diff_sum (m n : ℕ) : HasSum (kernel m n) (diff m n) := by
  induction m generalizing n with
  | zero =>
    have hs : 0 < (n : ℝ) + 1 := by positivity
    rw [diff,energy_eq hs,abel]
    have he : kernel 0 n = fun j => square j * radius ((n : ℝ) + 1) ^ j := by
      funext j
      rw [kernel,radius_integer,pow_zero,mul_one]
    rw [he]
    exact (damped_summable square_range hs).hasSum
  | succ m ih =>
    have he : kernel (m + 1) n = fun j => kernel m n j - kernel m (n + 1) j := by
      funext j
      unfold kernel
      rw [pow_succ (1 - node j) m,pow_succ (node j) (n + 1)]
      ring
    rw [he,diff]
    exact (ih n).sub (ih (n + 1))

theorem diff_nonneg (m n : ℕ) : 0 ≤ diff m n := by
  rw [← (diff_sum m n).tsum_eq]
  exact tsum_nonneg (kernel_nonneg m n)

theorem bernoulli_lower {q : ℝ} (_hq : 0 ≤ q) (hu : q ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * q ≤ (1 - q) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu))
    nlinarith only [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg q)]

theorem node_power_lower {j : ℕ} (hj : 0 < j) :
    (1 / 4 : ℝ) ≤ (1 - node j) ^ (2 ^ j) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hb := bernoulli_lower (node_mem (i + 1)).1.le (node_mem (i + 1)).2 (2 ^ i)
  have he : ((2 ^ i : ℕ) : ℝ) * node (i + 1) = 1 / 2 := by
    rw [node, Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    field_simp
  rw [he] at hb
  rw [pow_succ (2 : ℕ) i,pow_mul]
  exact (show (1 / 4 : ℝ) ≤ (1 - 1 / 2) ^ 2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hb _)

theorem sample_lower {j : ℕ} (hj : 0 < j) : square j / 4 ≤ sampleTest j := by
  have hs := diff_sum (2 ^ j) 0
  rw [sampleTest,← hs.tsum_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.summable.le_tsum j (fun i _ => kernel_nonneg _ _ i)) (by positivity : 0 ≤ (2 : ℝ) ^ j))
  rw [kernel,zero_add,pow_one]
  have he : (2 : ℝ) ^ j * (square j * node j * (1 - node j) ^ (2 ^ j)) =
      square j * (1 - node j) ^ (2 ^ j) := by
    rw [show (2 : ℝ) ^ j * (square j * node j * (1 - node j) ^ (2 ^ j)) =
      ((2 : ℝ) ^ j * node j) * (square j * (1 - node j) ^ (2 ^ j)) by ring,
      show (2 : ℝ) ^ j * node j = 1 by unfold node; field_simp,one_mul]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (node_power_lower hj) (square_range j).1]

theorem damp_bound {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (m : ℕ) :
    ((m : ℝ) * q) ^ 2 * (1 - q) ^ m ≤ 4 := by
  have h0 := sub_nonneg.mpr hu
  have h1 : 0 ≤ (1 + q / 2) ^ 2 * (1 - q) := mul_nonneg (sq_nonneg _) h0
  have h2 : (1 + q / 2) ^ 2 * (1 - q) ≤ 1 := by
    nlinarith only [sq_nonneg q,mul_nonneg hq (sq_nonneg q)]
  have h3 (l : ℕ) : 1 + (l : ℝ) * (q / 2) ≤ (1 + q / 2) ^ l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
      nlinarith only [mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) (sq_nonneg q)]
  have h4 := pow_le_one₀ (n := m) h1 h2
  rw [mul_pow,← pow_mul,Nat.mul_comm 2 m,pow_mul] at h4
  have h5 : (m : ℝ) * q ≤ 2 * (1 + q / 2) ^ m := by linarith [h3 m]
  have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h5 2)
    (pow_nonneg h0 m)
  linarith only [h4,h6]

theorem kernel_upper (k j : ℕ) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ k * kernel (2 ^ k) 0 j) ≤ 4 * (boundedMass j * (2 : ℝ) ^ j) := by
  have hb := damp_bound (node_mem j).1.le (node_mem j).2 (2 ^ k)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hb
  have he : square j ≤ boundedMass j := by
    rw [square,sq]
    exact mul_le_of_le_one_right (bounded_range j).1 (bounded_range j).2
  have hn : node j * (2 : ℝ) ^ j = 1 := by unfold node; field_simp
  have heq : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * kernel (2 ^ k) 0 j) =
      (((2 : ℝ) ^ k * node j) ^ 2 * (1 - node j) ^ (2 ^ k)) * (square j * (2 : ℝ) ^ j) := by
    rw [kernel,zero_add,pow_one]
    linear_combination -((2 : ℝ) ^ k) ^ 2 * square j * node j * (1 - node j) ^ (2 ^ k) * hn
  rw [heq]
  exact mul_le_mul hb (mul_le_mul_of_nonneg_right he (by positivity))
    (mul_nonneg (square_range j).1 (by positivity)) (by norm_num)

theorem finite_samples (rh : RiemannHypothesis) (hf : ¬ ∀ N : ℕ, ∃ p > N, Twin p) :
    ∃ C : ℝ, ∀ k : ℕ, (2 : ℝ) ^ k * sampleTest k ≤ C := by
  have h := (weighted_summable_iff rh (by norm_num : (1 : ℝ) ≤ 2)).mpr hf
  refine ⟨∑' j, 4 * (boundedMass j * (2 : ℝ) ^ j),fun k => ?_⟩
  have g := ((diff_sum (2 ^ k) 0).mul_left ((2 : ℝ) ^ k)).mul_left ((2 : ℝ) ^ k)
  rw [sampleTest,← g.tsum_eq]
  exact g.summable.tsum_le_tsum (kernel_upper k) (h.mul_left 4)

theorem integer_samples_iff (rh : RiemannHypothesis) {b : ℝ} (hb : 0 < b) (hu : b < 1 / 4) :
    (∀ M : ℕ, ∃ j ≥ M, b < sampleTest j) ↔ Tendsto energy (𝓝[>] 0) atTop := by
  rw [infinite_energy_iff rh]
  constructor
  · intro h
    by_contra hf
    obtain ⟨C,hC⟩ := finite_samples rh hf
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
        (eventually_gt_atTop (C / b)))
    obtain ⟨j,hj,he⟩ := h N
    have hm : C < (2 : ℝ) ^ j * b := (div_lt_iff₀ hb).mp (hN j hj)
    exact (not_lt.mpr (hC j)) (hm.trans (mul_lt_mul_of_pos_left he (by positivity)))
  · intro h M
    have ht := (bit_summable rh).tendsto_atTop_zero
    have h1 : Tendsto (fun j => (boundedMass j - bit j + 1) ^ 2 / 4) atTop (𝓝 (1 / 4 : ℝ)) := by
      simpa only [zero_add,one_pow] using (((ht.add_const 1).pow 2).div_const 4)
    obtain ⟨L,hL⟩ := eventually_atTop.mp
      ((dyadic_mass rh).and (h1.eventually (lt_mem_nhds hu)))
    obtain ⟨j,hj,he⟩ := (fixed_pair_iff rh).mpr h (max M L + 1)
    have ha := hL j (by omega)
    have hd : 0 < delta j := ha.1.2.mp he
    have he' : b < square j / 4 := by
      simpa only [square,bit,if_pos hd,sub_add_cancel] using ha.2
    exact ⟨j,by omega,he'.trans_le (sample_lower (by omega))⟩

end RiemannResearch.Analysis.PrimeShift.Reversible
