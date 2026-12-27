import RiemannResearch.Analysis.PrimeShiftInfiniteWave
import RiemannResearch.Analysis.PrimeShiftTupleAbel
import RiemannResearch.Analysis.PrimeShiftTupleOccupancy
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A quantitative alternative for the drop in Fourier energy

Source: user-provided inverse Mellin and Fourier rigidity program.
At damping 1 / j the weight of the j-th block in the energy difference
is exactly one quarter. The existence of arbitrarily late occupied
blocks is left open.
-/
noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

def dropEnergy (σ : ℝ) := energy σ - energy (2 * σ)

def piece (σ : ℝ) (j : ℕ) :=
  square j * (radius σ ^ j * (1 - radius σ ^ j))

theorem radius_double (σ : ℝ) : radius (2 * σ) = radius σ ^ 2 := by
  rw [radius,radius,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem piece_eq (σ : ℝ) (j : ℕ) :
    piece σ j = square j * radius σ ^ j - square j * radius (2 * σ) ^ j := by
  rw [piece,radius_double,← pow_mul,Nat.mul_comm 2 j,pow_mul]
  ring

theorem piece_nonneg {σ : ℝ} (hs : 0 < σ) (j : ℕ) : 0 ≤ piece σ j := by
  obtain ⟨hl,hu⟩ := radius_mem hs
  exact mul_nonneg (square_range j).1 (mul_nonneg (pow_nonneg hl.le _)
    (sub_nonneg.mpr (pow_le_one₀ hl.le hu.le)))

theorem drop_series {σ : ℝ} (hs : 0 < σ) : HasSum (piece σ) (dropEnergy σ) := by
  rw [dropEnergy,energy_eq hs,energy_eq (by positivity : 0 < 2 * σ)]
  rw [show piece σ = fun j => square j * radius σ ^ j - square j * radius (2 * σ) ^ j
    from funext (piece_eq σ)]
  exact (damped_summable square_range hs).hasSum.sub
    (damped_summable square_range (by positivity : 0 < 2 * σ)).hasSum

theorem drop_nonneg {σ : ℝ} (hs : 0 < σ) : 0 ≤ dropEnergy σ := by
  rw [← (drop_series hs).tsum_eq]
  exact tsum_nonneg (piece_nonneg hs)

theorem dilation_remainder (σ : ℝ) (j : ℕ) :
    2 * piece σ j - piece (2 * σ) j =
      square j * radius σ ^ j * (1 - radius σ ^ j) ^ 2 * (radius σ ^ j + 2) := by
  rw [piece,piece,radius_double,← pow_mul,Nat.mul_comm 2 j,pow_mul]
  ring

theorem dilation_bound {σ : ℝ} (hs : 0 < σ) :
    dropEnergy (2 * σ) ≤ 2 * dropEnergy σ := by
  have h := (drop_series hs).mul_left 2
  have g := drop_series (by positivity : 0 < 2 * σ)
  rw [← g.tsum_eq,← h.tsum_eq]
  apply g.summable.tsum_le_tsum _ h.summable
  intro j
  rw [← sub_nonneg, dilation_remainder]
  have := (square_range j).1
  have := (radius_mem hs).1
  positivity

theorem peak {j : ℕ} (hj : 0 < j) : radius (1 / (j : ℝ)) ^ j = 1 / 2 := by
  have hj' : 0 < (j : ℝ) := by positivity
  rw [radius,← Real.exp_nat_mul,
      show (j : ℝ) * (-(1 / (j : ℝ)) * Real.log 2) = -Real.log 2 by field_simp,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),one_div]

theorem peak_lower {j : ℕ} (hj : 0 < j) :
    square j / 4 ≤ dropEnergy (1 / (j : ℝ)) := by
  have hs : 0 < 1 / (j : ℝ) := by positivity
  have h := drop_series hs
  rw [← h.tsum_eq]
  have he : piece (1 / (j : ℝ)) j = square j / 4 := by
    rw [piece,peak hj]
    ring
  rw [← he]
  exact h.summable.le_tsum j (fun i _ => piece_nonneg hs i)

theorem piece_upper {σ : ℝ} (hs : 0 < σ) (j : ℕ) :
    piece σ j ≤ (σ * Real.log 2) * (boundedMass j * (2 : ℝ) ^ j) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hr,hu⟩ := radius_mem hs
  have h1 : 1 - radius σ ^ j ≤ (σ * Real.log 2) * j := by
    rw [radius,← Real.exp_nat_mul]
    linarith only [Real.add_one_le_exp ((j : ℝ) * (-σ * Real.log 2))]
  have h2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have h3 : square j ≤ boundedMass j := by
    rw [square,sq]
    exact mul_le_of_le_one_right (bounded_range j).1 (bounded_range j).2
  have h4 : 0 ≤ 1 - radius σ ^ j := sub_nonneg.mpr (pow_le_one₀ hr.le hu.le)
  rw [piece,← mul_assoc]
  have he : square j * radius σ ^ j ≤ boundedMass j :=
    (mul_le_of_le_one_right (square_range j).1 (pow_le_one₀ hr.le hu.le)).trans h3
  refine (mul_le_mul he (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    h4 (bounded_range j).1).trans ?_
  exact le_of_eq (by ring)

theorem finite_bound (rh : RiemannHypothesis) (hf : ¬ ∀ N : ℕ, ∃ p > N, Twin p) :
    ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → dropEnergy σ ≤ C * σ := by
  have hu := (weighted_summable_iff rh (by norm_num : (1 : ℝ) ≤ 2)).mpr hf
  refine ⟨Real.log 2 * (∑' j, boundedMass j * (2 : ℝ) ^ j),?_⟩
  intro σ hs
  have h := drop_series hs
  rw [← h.tsum_eq]
  refine (h.summable.tsum_le_tsum (piece_upper hs) (hu.mul_left (σ * Real.log 2))).trans ?_
  rw [tsum_mul_left]
  exact le_of_eq (by ring)

theorem reciprocal_zero :
    Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem occupied_lower (rh : RiemannHypothesis) {b : ℝ} (hb : b < 1 / 4) :
    ∀ᶠ j : ℕ in atTop, 0 < delta j → b < dropEnergy (1 / (j : ℝ)) := by
  have ht := (bit_summable rh).tendsto_atTop_zero
  have h1 : Tendsto (fun j => (boundedMass j - bit j + 1) ^ 2 / 4) atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa only [zero_add,one_pow] using (((ht.add_const 1).pow 2).div_const 4)
  filter_upwards [eventually_gt_atTop 0,h1.eventually (lt_mem_nhds hb)] with j hj hm hd
  have h : b < square j / 4 := by
    simpa only [square,bit,if_pos hd,sub_add_cancel] using hm
  exact h.trans_le (peak_lower hj)

theorem drop_iff (rh : RiemannHypothesis) {b : ℝ} (hb : 0 < b) (hu : b < 1 / 4) :
    (∀ M : ℕ, ∃ j ≥ M, b < dropEnergy (1 / (j : ℝ))) ↔ Tendsto energy (𝓝[>] 0) atTop := by
  rw [infinite_energy_iff rh]
  constructor
  · intro hh
    by_contra hf
    obtain ⟨C,hC⟩ := finite_bound rh hf
    have ht : Tendsto (fun j : ℕ => C * (1 / (j : ℝ))) atTop (𝓝 0) := by
      simpa using reciprocal_zero.const_mul C
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hb))
    obtain ⟨j,hj,he⟩ := hh (N + 1)
    have hj' : 0 < j := by omega
    exact (not_lt.mpr (he.trans_le (hC _ (by positivity))).le)
      (hN j (by omega))
  · intro h M
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((dyadic_mass rh).and (occupied_lower rh hu))
    obtain ⟨j,hj,he⟩ := (fixed_pair_iff rh).mpr h (max M N)
    have ha := hN j ((le_max_right M N).trans hj)
    exact ⟨j,(le_max_left M N).trans hj,ha.2 (ha.1.2.mp he)⟩

theorem no_linear_bound_iff (rh : RiemannHypothesis) :
    (∀ C : ℝ, ∀ η : ℝ, 0 < η → ∃ σ : ℝ, 0 < σ ∧ σ < η ∧ C * σ < dropEnergy σ) ↔
      Tendsto energy (𝓝[>] 0) atTop := by
  constructor
  · intro h
    rw [infinite_energy_iff rh]
    by_contra hf
    obtain ⟨C,hC⟩ := finite_bound rh hf
    obtain ⟨σ,hs,_,hd⟩ := h C 1 zero_lt_one
    exact (not_lt.mpr (hC σ hs)) hd
  · intro h C η he
    have ht : Tendsto (fun j : ℕ => C * (1 / (j : ℝ))) atTop (𝓝 0) := by
      simpa using reciprocal_zero.const_mul C
    obtain ⟨M,hM⟩ := eventually_atTop.mp ((reciprocal_zero.eventually (gt_mem_nhds he)).and
      (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))
    obtain ⟨j,hj,hd⟩ := (drop_iff rh (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num)).mpr h (M + 1)
    have ha := hM j (by omega)
    have hj' : 0 < j := by omega
    exact ⟨1 / (j : ℝ),by positivity,ha.1,lt_trans ha.2 hd⟩

end RiemannResearch.Analysis.PrimeShift.Reversible
