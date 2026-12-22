/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A shift-two comparison with a bounded error under a smoothed progression estimate

Source for the first Riesz mean formulation: Dudek, Grenié and Molteni,
Explicit Short Intervals for Primes in Arithmetic Progressions on GRH,
https://arxiv.org/abs/1606.08616, sections 2 and 3. We take the arithmetic
estimate as input. No derivation of it from Dirichlet L-functions is used.
Offsets 2 and 4 modulo 3 put the two endpoints on the same index set.
The proper-power correction acts on the joint term. Both marginal
Riesz means retain the full von Mangoldt weights.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.TwinRieszGram
open CalibratedTwins TwinPowerTransfer

def ramp (N i : ℕ) : ℝ := ((N-i : ℕ) : ℝ)

def riesz (q a N : ℕ) : ℝ := ∑ i ∈ range N, ramp N i * Λ (q*i+a)

def size (M : ℕ) : ℝ := (M:ℝ) * Real.sqrt M

/-- First Riesz mean form of the arithmetic hypothesis. Constants can
depend on the fixed progression. No shifted product occurs in this input. -/
def ProgressionGRH : Prop :=
  ∀ q a : ℕ, 0 < q → 0 < a → Nat.Coprime a q →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |riesz q a N - (q:ℝ) / (2 * Nat.totient q) * (N:ℝ)^2| ≤ C * size N

def weight (M i : ℕ) : ℝ :=
  ramp (4 * M) i - ramp (3 * M) i - ramp (2 * M) i + ramp M i

theorem weight_formula (M i : ℕ) :
    weight M i = ((min (min (i-M) M) (4 * M-i) : ℕ) : ℝ) := by
  have h : 4 * M-i + (M-i) = 3 * M-i + (2 * M-i) + min (min (i-M) M) (4 * M-i) := by
    omega
  have hc := congrArg (fun n : ℕ => (n:ℝ)) h
  simp only [Nat.cast_add] at hc
  unfold weight ramp
  linarith only [hc]

theorem weight_nonneg (M i : ℕ) : 0 ≤ weight M i := by
  rw [weight_formula]
  positivity

theorem weight_left {M i : ℕ} (h : i ≤ M) : weight M i = 0 := by
  rw [weight_formula, show min (min (i-M) M) (4 * M-i) = 0 by omega, Nat.cast_zero]

theorem plateau {M i : ℕ} (h : 2 * M ≤ i) (k : i ≤ 3 * M) : weight M i = M := by
  rw [weight_formula, show min (min (i-M) M) (4 * M-i) = M by omega]

theorem ramp_mass (N : ℕ) :
    (∑ i ∈ range N, ramp N i) = (N:ℝ)*(N+1)/2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have he : ∀ i, ramp (n+1) (i+1) = ramp n i := by
      intro i
      simp [ramp]
    simp only [he, ih]
    simp only [ramp, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    ring

theorem weight_mass (M : ℕ) :
    (∑ i ∈ range (4 * M), weight M i) = 2*(M:ℝ)^2 := by
  have pad (N : ℕ) (hn : N ≤ 4 * M) :
      (∑ i ∈ range (4 * M), ramp N i) = (N:ℝ)*(N+1)/2 := by
    rw [← ramp_mass]
    symm
    apply sum_subset (range_mono hn)
    intro i _ hi
    rw [ramp, Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hi)), Nat.cast_zero]
  simp only [weight, sum_add_distrib, sum_sub_distrib]
  rw [pad (4 * M) le_rfl, pad (3 * M) (by omega), pad (2 * M) (by omega), pad M (by omega)]
  push_cast
  ring

def jump (a i : ℕ) : ℝ := Λ (3 * i+a)

def total (M a : ℕ) : ℝ := ∑ i ∈ range (4 * M), weight M i * jump a i

theorem padded (a N K : ℕ) (h : N ≤ K) :
    (∑ i ∈ range K, ramp N i * jump a i) = riesz 3 a N := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  have hn : N ≤ i := le_of_not_gt (fun h => hi (mem_range.mpr h))
  simp [ramp, Nat.sub_eq_zero_of_le hn]

theorem total_riesz (M a : ℕ) :
    total M a = riesz 3 a (4 * M) - riesz 3 a (3 * M) - riesz 3 a (2 * M) + riesz 3 a M := by
  simp only [total, weight, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [padded a _ _ le_rfl, padded a (3 * M) _ (by omega),
    padded a (2 * M) _ (by omega), padded a M _ (by omega)]

theorem size_le {N M : ℕ} (h : N ≤ 4 * M) : size N ≤ 8 * size M := by
  have hn : (N:ℝ) ≤ 4 * M := by exact_mod_cast h
  have hs : Real.sqrt N ≤ 2 * Real.sqrt M := by
    refine (Real.sqrt_le_sqrt hn).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
  unfold size
  exact (mul_le_mul hn hs (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem total_bound (grh : ProgressionGRH) {a : ℕ} (ha : 0 < a) (hc : Nat.Coprime a 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop,
      |total M a - 3 * (M:ℝ)^2| ≤ C * size M := by
  obtain ⟨C,hC,h⟩ := grh 3 a (by decide) ha hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨32*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with M hm
  have h' (j : ℕ) (hj : N ≤ j) (hj' : j ≤ 4 * M) :
      |riesz 3 a j - 3/4 * (j:ℝ)^2| ≤ C * (8 * size M) := by
    have hh := (hN j hj).trans (mul_le_mul_of_nonneg_left (size_le hj') hC.le)
    norm_num [show Nat.totient 3 = 2 by decide] at hh
    exact hh
  have h1 := abs_le.mp (h' M hm (by omega))
  have h2 := abs_le.mp (h' (2 * M) (by omega) (by omega))
  have h3 := abs_le.mp (h' (3 * M) (by omega) (by omega))
  have h4 := abs_le.mp (h' (4 * M) (by omega) le_rfl)
  push_cast at h2 h3 h4
  rw [total_riesz, abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

theorem imbalance_bound (grh : ProgressionGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop,
      |total M 2 - total M 4| ≤ C * size M := by
  obtain ⟨C,hC,h⟩ := total_bound grh (a := 2) (by decide) (by decide)
  obtain ⟨D,hD,k⟩ := total_bound grh (a := 4) (by decide) (by decide)
  refine ⟨C+D, add_pos hC hD, ?_⟩
  filter_upwards [h,k] with M hm km
  rw [abs_le] at hm km ⊢
  constructor <;> linarith

/-- Only the product is masked. These marginals are the original jumps. -/
def primeJump (n : ℕ) : ℝ := if n.Prime then Λ n else 0

def primeTerm (i : ℕ) := primeJump (3 * i + 2) * primeJump (3 * i + 4)

open Classical in
def excess (i : ℕ) : ℝ :=
  if proper (3 * i + 2) ∨ proper (3 * i + 4) then jump 2 i * jump 4 i else 0

theorem excess_split (i : ℕ) : excess i = jump 2 i * jump 4 i - primeTerm i := by
  classical
  by_cases h : proper (3 * i + 2) ∨ proper (3 * i + 4)
  · rw [excess, if_pos h]
    rcases h with h|h
    · simp [primeTerm, primeJump, h.2]
    · simp [primeTerm, primeJump, h.2]
  rw [excess, if_neg h]
  obtain ⟨hl,hr⟩ := not_or.mp h
  have ht (n : ℕ) (hn : ¬proper n) : primeJump n = Λ n := by
    rw [primeJump]
    split
    · rfl
    · next hp => exact (vonMangoldt_eq_zero_iff.mpr (fun h => hn ⟨h,hp⟩)).symm
  rw [primeTerm, ht _ hl, ht _ hr, jump, jump, sub_self]

def mass (M : ℕ) : ℝ := ∑ i ∈ range (4 * M), weight M i * primeTerm i

/-- Center the second column by its weighted mean. -/
def centered (M : ℕ) : ℝ := ∑ i ∈ range (4 * M),
  weight M i * jump 2 i * (jump 4 i - total M 4 / (2*(M:ℝ)^2))

def charge (M : ℕ) : ℝ := ∑ i ∈ range (4 * M), weight M i * excess i

/-- Restore the square of the pooled mean instead of multiplying two means. -/
def readout (M : ℕ) : ℝ := (centered M - charge M) / M +
    (total M 2 + total M 4)^2 / (8*(M:ℝ)^3)

def penalty (M : ℕ) : ℝ := (total M 2 - total M 4)^2 / (8*(M:ℝ)^3)

theorem centered_identity (M : ℕ) :
    centered M - charge M =
      mass M - total M 2 * (total M 4 / (2*(M:ℝ)^2)) := by
  have h : total M 2 = ∑ i ∈ range (4 * M), weight M i * jump 2 i := rfl
  rw [centered, charge, mass, h, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [excess_split]
  ring

theorem readout_exact {M : ℕ} (hm : 0 < M) :
    readout M = mass M / M + penalty M := by
  rw [readout, centered_identity, penalty]
  field_simp
  ring

theorem penalty_nonneg (M : ℕ) : 0 ≤ penalty M := by
  unfold penalty
  positivity

theorem penalty_bound (grh : ProgressionGRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℕ in atTop, penalty M ≤ K := by
  obtain ⟨C,hC,h⟩ := imbalance_bound grh
  refine ⟨C^2 / 8, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with M hm hx
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs, size, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
  rw [penalty, div_le_iff₀ (by positivity)]
  exact h2.trans (le_of_eq (by ring))

theorem no_pair_bound (grh : ProgressionGRH) (h : ¬Twins) :
    ∃ K : ℝ, ∀ᶠ M : ℕ in atTop, readout M ≤ K := by
  unfold Twins at h
  obtain ⟨N,hN⟩ := not_forall.mp h
  obtain ⟨K,_,hK⟩ := penalty_bound grh
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_gt_atTop N] with M hk hm
  have hz : mass M = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ≤ M
    · rw [weight_left hi, zero_mul]
    by_cases hp : Nat.Prime (3 * i + 2)
    · have hq : ¬Nat.Prime (3 * i + 4) := by
        exact fun hprime => hN ⟨3 * i + 2,by omega,hp,hprime⟩
      simp [primeTerm, primeJump, hq]
    · simp [primeTerm, primeJump, hp]
  rw [readout_exact (by omega : 0 < M), hz, zero_div, zero_add]
  exact hk

theorem residue {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h : 3 < p) :
    ∃ i : ℕ, p = 3 * i + 2 := by
  have hn : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h'|h' <;> omega
  have hn' : ¬ 3 ∣ p + 2 := fun hd => by
    rcases (Nat.dvd_prime hq).mp hd with h'|h' <;> omega
  exact ⟨p/3, by omega⟩

theorem term_nonneg (i : ℕ) : 0 ≤ primeTerm i := by
  have hn (n : ℕ) : 0 ≤ primeJump n := by
    unfold primeJump
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  exact mul_nonneg (hn _) (hn _)

theorem full_pair {M i : ℕ} (hm : 1 < M) (hl : 2 * M ≤ i) (hu : i ≤ 3 * M)
    (hp : Nat.Prime (3 * i + 2)) (hq : Nat.Prime (3 * i + 4)) :
    (Real.log M) ^ 2 ≤ readout M := by
  have hM : (0:ℝ) < M := by positivity
  have hi : i ∈ range (4 * M) := mem_range.mpr (by omega)
  have h := single_le_sum (f := fun j => weight M j * primeTerm j)
    (fun j _ => mul_nonneg (weight_nonneg _ _) (term_nonneg _)) hi
  change weight M i * primeTerm i ≤ mass M at h
  rw [plateau hl hu, primeTerm, primeJump, primeJump, if_pos hp, if_pos hq,
    vonMangoldt_apply_prime hp, vonMangoldt_apply_prime hq] at h
  rw [readout_exact (by omega : 0 < M)]
  refine le_add_of_le_of_nonneg ?_ (penalty_nonneg _)
  rw [le_div_iff₀ hM, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hM.le) h
  have h₀ := Real.log_pos (show (1:ℝ) < M by exact_mod_cast hm)
  have h₁ := Real.log_le_log hM (Nat.cast_le.mpr (by omega : M ≤ 3 * i + 2))
  have h₂ := Real.log_le_log hM (Nat.cast_le.mpr (by omega : M ≤ 3 * i + 4))
  rw [pow_two]
  exact mul_le_mul h₁ h₂ h₀.le (h₀.le.trans h₁)

/-- Every sufficiently large pair is in the full-height part of some
window. This direction needs no distribution estimate. -/
theorem crossings_of_twins (h : Twins) :
    ∃ᶠ M : ℕ in atTop, (Real.log M) ^ 2 ≤ readout M := by
  rw [frequently_atTop]
  intro N
  obtain ⟨p,hp,h₁,h₂⟩ := h (6*N+20)
  obtain ⟨i,hi⟩ := residue h₁ h₂ (by omega)
  subst p
  refine ⟨i/2,by omega,full_pair (i := i) (by omega) (by omega) (by omega) h₁ h₂⟩

/-- A divergent threshold no larger than a full contribution is enough. -/
theorem twins_iff_threshold (grh : ProgressionGRH) (b : ℕ → ℝ)
    (hb : Tendsto b atTop atTop)
    (hu : ∀ᶠ M : ℕ in atTop, b M ≤ (Real.log M) ^ 2) :
    Twins ↔ ∃ᶠ M : ℕ in atTop, b M ≤ readout M := by
  constructor
  · intro h
    exact ((crossings_of_twins h).and_eventually hu).mono fun _ he => he.2.trans he.1
  · intro h
    by_contra hn
    obtain ⟨K,hK⟩ := no_pair_bound grh hn
    obtain ⟨M,hm,hk,hg⟩ :=
      (h.and_eventually (hK.and (hb.eventually (eventually_gt_atTop K)))).exists
    exact (not_le.mpr hg) (hm.trans hk)

/-- The remaining condition is a signed lower bound at fixed shift two. -/
theorem twins_iff_log (grh : ProgressionGRH) :
    Twins ↔ ∃ᶠ M : ℕ in atTop, Real.log M ≤ readout M := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine twins_iff_threshold grh (fun M => Real.log M) ht ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ))] with M hm
  have h : 1 ≤ Real.log M := hm
  nlinarith

/-- info: 'RiemannResearch.Analysis.TwinRieszGram.twins_iff_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_log

end RiemannResearch.Analysis.TwinRieszGram
