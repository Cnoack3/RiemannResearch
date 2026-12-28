import RiemannResearch.Analysis.PrimeShiftForwardPhase
import RiemannResearch.Analysis.PrimeShiftForwardEnergy
import RiemannResearch.Analysis.PrimeShiftTupleVote
import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleInversion
import RiemannResearch.Analysis.PrimeShiftIncrement
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimeShiftMomentOrder
import RiemannResearch.Analysis.PrimeShiftMellin
import RiemannResearch.Analysis.PrimeShiftGrid
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Fixed-width quadratic energy on dyadic windows

Source: user-provided exact phase proposal. We compare with the earlier
cubic iteration, the inverse Mellin readout and the Dirichlet GRH grid.
Cofinality of any of the equivalent lower bounds remains open.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible.Forward

open Zeta23 RiemannResearch.NumberTheory.GRHProgressions

def energy (k j : ℕ) := Q (2 ^ j) k

def leakageSq (k j : ℕ) := noise (2 ^ j) k

def D (a : ℝ) (k : ℕ) := constant a k / Real.log 2

theorem dyadic_error (rh : RiemannHypothesis) :
    ∃ a : ℝ, 0 < a ∧ ∀ j : ℕ, 2 ≤ j → ∀ k : ℕ, 0 < k →
      leakageSq k j ≤ D a k ^ 2 * (1 / (j : ℝ) ^ 2) := by
  obtain ⟨a,ha,h⟩ := binary_recovery rh
  refine ⟨a,ha,?_⟩
  intro j hj k hk
  have hx : 3 ≤ (2 : ℕ) ^ j := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega
  have hx' : 3 ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hl := Real.log_pos (by linarith : 1 < ((2 ^ j : ℕ) : ℝ))
  have he : 0 ≤ error a ((2 ^ j : ℕ) : ℝ) k := by unfold error; positivity
  refine (noise_le (h _ hx k hk)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (error_bound ha hx' k) 2) hx0.le).trans ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hx0.le, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, D]
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact le_of_eq (by field_simp <;> ring)

theorem summable_noise (rh : RiemannHypothesis) (k : ℕ) (hk : 0 < k) :
    Summable (leakageSq k) := by
  obtain ⟨a,_,h⟩ := dyadic_error rh
  have hs : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  apply Summable.of_norm_bounded_eventually (hs.mul_left (D a k ^ 2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 2] with j hj
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ leakageSq k j from noise_nonneg _ _)]
  exact h j hj k hk

theorem accurate_of_small {X k : ℕ} (hn : noise X k < 1 / 16) :
    Accurate X k (1 / 4) := by
  intro p hp
  have hh : residual X k p ^ 2 ≤ noise X k :=
    single_le_sum (f := fun t => residual X k t ^ 2) (fun _ _ => sq_nonneg _) hp
  rw [abs_le]
  constructor <;> nlinarith

theorem eventual_tests (rh : RiemannHypothesis) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ j : ℕ in atTop,
      (1 / 4 < energy k j ↔ 0 < delta j) ∧
      |cubic (2 ^ j) k - delta j| ≤ 4 * leakageSq k j := by
  filter_upwards [eventually_ge_atTop 3,(summable_noise rh k hk).tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with j hj he
  have hx := hj.trans (Nat.lt_two_pow_self.le : j ≤ 2 ^ j)
  have hh : noise (2 ^ j) k < 1 / 16 := he
  have ha := accurate_of_small hh
  refine ⟨?_, cubic_le hx ha le_rfl⟩
  unfold energy delta
  constructor
  · intro h
    by_contra! h0
    rw [empty_eq (Nat.eq_zero_of_le_zero h0)] at h
    linarith
  · intro h
    have ht : 1 ≤ (increment (2 ^ j) : ℝ) := by exact_mod_cast h
    linarith only [occupied_le hx ha (by norm_num),ht]

theorem summable_cubic_error (rh : RiemannHypothesis) (k : ℕ) (hk : 0 < k) :
    Summable (fun j : ℕ => |cubic (2 ^ j) k - delta j|) := by
  apply Summable.of_norm_bounded_eventually ((summable_noise rh k hk).mul_left 4)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventual_tests rh k hk] with j hj
  rw [Real.norm_eq_abs, abs_abs]
  exact hj.2

theorem vote_comparison (rh : RiemannHypothesis) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ j : ℕ in atTop, 1 / 4 < energy k j ↔ 1 / (4 * (2 : ℝ) ^ j) < mass j := by
  filter_upwards [eventual_tests rh k hk,dyadic_mass rh] with j h1 h2
  exact h1.1.trans h2.2.symm

theorem crossing_iff (rh : RiemannHypothesis) (k : ℕ) (hk : 0 < k) :
    (∀ M : ℕ, ∃ j ≥ M, 1 / 4 < energy k j) ↔ ∀ N : ℕ, ∃ p > N, Twin p := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventual_tests rh k hk)
  constructor
  · intro h
    by_contra hf
    obtain ⟨M,hM⟩ := eventually_atTop.mp (finite_delta hf)
    obtain ⟨j,hj,he⟩ := h (max B M)
    have hp := (hB j ((le_max_left B M).trans hj)).1.mp he
    exact (Nat.ne_of_gt hp) (hM j ((le_max_right B M).trans hj))
  · intro h M
    obtain ⟨p,hp,ht⟩ := h (2 ^ (max B M))
    let j := Nat.log 2 (p - 1)
    have h2 := ht.1.two_le
    have hlo : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
    have hhi : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hj : max B M ≤ j := by
      by_contra! hn
      have hs := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ max B M by omega)
      omega
    refine ⟨j,(le_max_right B M).trans hj,(hB j ((le_max_left B M).trans hj)).1.mpr ?_⟩
    rw [delta,increment_count]
    rw [pow_succ, Nat.mul_comm] at hhi
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ht⟩⟩

theorem summable_iff (rh : RiemannHypothesis) (k : ℕ) (hk : 0 < k) :
    Summable (energy k) ↔ ¬ ∀ N : ℕ, ∃ p > N, Twin p := by
  constructor
  · intro hs ht
    obtain ⟨J,hJ⟩ := eventually_atTop.mp
      (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    obtain ⟨j,hj,he⟩ := (crossing_iff rh k hk).mpr ht J
    exact (not_lt.mpr he.le) (hJ j hj)
  · intro h
    apply Summable.of_norm_bounded_eventually (summable_noise rh k hk)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [finite_delta h] with j hj
    change increment (2 ^ j) = 0 at hj
    rw [Real.norm_eq_abs, energy, abs_of_nonneg (Q_nonneg _ _), empty_eq hj, leakageSq]

def partialEnergy (k J : ℕ) := ∑ j ∈ range J, energy k j

theorem divergence_iff (rh : RiemannHypothesis) (k : ℕ) (hk : 0 < k) :
    Tendsto (partialEnergy k) atTop atTop ↔ ∀ N : ℕ, ∃ p > N, Twin p := by
  have h : ∀ j, 0 ≤ energy k j := fun _ => Q_nonneg _ _
  rw [show partialEnergy k = fun J => ∑ j ∈ range J, energy k j from rfl,
    ← not_summable_iff_tendsto_nat_atTop_of_nonneg h, summable_iff rh k hk, not_not]

theorem inverse_comparison (rh : RiemannHypothesis) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop,
      (1 / 4 < energy k j ↔
        ratio (2 ^ j) ^ testOrder (edge (j + 1)) / 2 <
          readout B (edge (j + 1)) (testOrder (edge (j + 1)))) := by
  obtain ⟨B,hB,h⟩ := mask_certificate rh
  refine ⟨B,hB,?_⟩
  filter_upwards [vote_comparison rh k hk,h] with j hv hm
  exact hv.trans hm

theorem grid_comparison (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ (Tendsto (partialEnergy 2) atTop atTop ↔
      ∀ M : ℕ, ∃ j ≥ M, hit B c (2 ^ j)) := by
  obtain ⟨B,c,hB,hc,h⟩ := grid_divergence rh grh
  exact ⟨B,c,hB,hc,(divergence_iff rh 2 (by decide)).trans
    ((Reversible.divergence_iff rh).symm.trans h)⟩

end RiemannResearch.Analysis.PrimeShift.Reversible.Forward
