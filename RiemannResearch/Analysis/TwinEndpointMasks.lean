import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Comparing deletion of twin starts and twin ends

Source: the user's suggestion to compare masking either endpoint.
The untwisted difference retains just the cutoff terms. Multiplication
by the real character modulo three aligns both contributions from
every pair after (3,5). We keep the exact correction at that pair.
-/

namespace RiemannResearch.Analysis.TwinEndpointMasks
noncomputable section
open CalibratedTwins Filter Finset
open scoped Topology

/-- Prime labels retained after deleting starts. -/
def A (n : ℕ) : ℝ := indicator n * (1 - indicator (n + 2))

/-- Prime labels retained after deleting ends. Natural subtraction is harmless below two. -/
def B (n : ℕ) : ℝ := indicator n * (1 - indicator (n - 2))

def pair (n : ℕ) : ℝ := indicator n * indicator (n + 2)

def diff (n : ℕ) := A n - B n

def chi (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

theorem A_support (n : ℕ) : A n = if n.Prime ∧ ¬ (n + 2).Prime then 1 else 0 := by
  by_cases hp : n.Prime <;> by_cases hq : (n + 2).Prime <;> simp [A, indicator, hp, hq]

theorem B_support (n : ℕ) : B n = if n.Prime ∧ ¬ (n - 2).Prime then 1 else 0 := by
  by_cases hp : n.Prime <;> by_cases hq : (n - 2).Prime <;> simp [B, indicator, hp, hq]

theorem both_twin_free (n : ℕ) : A n * A (n + 2) = 0 ∧ B n * B (n + 2) = 0 := by
  rw [A_support, A_support, B_support, B_support, Nat.add_sub_cancel]
  by_cases hp : n.Prime <;> by_cases hq : (n + 2).Prime <;> simp [hp, hq]

theorem pair_eq (n : ℕ) : pair n = if n.Prime ∧ (n + 2).Prime then 1 else 0 := by
  by_cases hp : n.Prime <;> simp [pair, indicator, hp]

theorem pair_nonneg (n : ℕ) : 0 ≤ pair n := by
  rw [pair_eq]
  split <;> norm_num

theorem difference_step (n : ℕ) : diff (n + 2) = pair n - pair (n + 2) := by
  unfold diff A B pair
  rw [Nat.add_sub_cancel]
  ring

private theorem nonzero_mod {n : ℕ} (hn : 3 < n) (hp : n.Prime) : n % 3 ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega

theorem residue {n : ℕ} (hn : 3 < n) (hp : n.Prime) (hq : (n + 2).Prime) :
    n % 3 = 2 ∧ (n + 2) % 3 = 1 := by
  have h₁ := nonzero_mod hn hp
  have h₂ := nonzero_mod (by omega) hq
  omega

theorem off_residue {n : ℕ} (hn : 3 < n) (hr : n % 3 ≠ 2) : pair n = 0 := by
  rw [pair_eq, if_neg (fun h => hr (residue hn h.1 h.2).1)]

theorem character_step {n : ℕ} (hn : 3 < n) :
    chi (n + 2) * diff (n + 2) = pair n + pair (n + 2) := by
  have h₁ : chi (n + 2) * pair n = pair n := by
    rw [pair_eq]
    split
    next hp => simp [chi, (residue hn hp.1 hp.2).2]
    next => simp
  have h₂ : chi (n + 2) * pair (n + 2) = -pair (n + 2) := by
    rw [pair_eq]
    split
    next hp => simp [chi, (residue (by omega) hp.1 hp.2).1]
    next => simp
  rw [difference_step, mul_sub, h₁, h₂, sub_neg_eq_add]

/-- The overlapping pairs at 3 and 5 delete the label 5 from both dictionaries. -/
theorem initial_overlap :
    diff 3 = -1 ∧ A 5 = 0 ∧ B 5 = 0 ∧ diff 7 = 1 := by
  norm_num [diff, A_support, B_support]

theorem block {k : ℕ} (hk : 2 ≤ k) :
    diff (6 * k - 1) = -pair (6 * k - 1) ∧
    diff (6 * k + 1) = pair (6 * k - 1) := by
  have l := difference_step (6 * k - 3)
  have r := difference_step (6 * k - 1)
  rw [show 6 * k - 3 + 2 = 6 * k - 1 by omega,
    off_residue (by omega : 3 < 6 * k - 3) (by omega), zero_sub] at l
  rw [show 6 * k - 1 + 2 = 6 * k + 1 by omega,
    off_residue (by omega : 3 < 6 * k + 1) (by omega), sub_zero] at r
  exact ⟨l,r⟩

/-- All three sums have an exclusive upper endpoint. -/
def total (N : ℕ) := ∑ n ∈ range N, pair n
def ordinary (N : ℕ) := ∑ n ∈ range N, diff n
def contrast (N : ℕ) := ∑ n ∈ range N, chi n * diff n

theorem total_eq (N : ℕ) : total N = (CalibratedTwins.count (range N) : ℝ) :=
  score_exact (range N)

theorem total_succ (N : ℕ) : total (N + 1) = total N + pair N := sum_range_succ _ _

theorem ordinary_eq (N : ℕ) : ordinary (N + 2) = total N - total (N + 2) := by
  induction N with
  | zero =>
    unfold ordinary total
    rw [sum_range_succ diff 1, sum_range_succ diff 0,
      sum_range_succ pair 1, sum_range_succ pair 0]
    norm_num [diff, A_support, B_support, pair_eq]
  | succ N ih =>
    rw [show N + 1 + 2 = N + 2 + 1 by omega, total_succ (N + 2), total_succ N]
    unfold ordinary at ih ⊢
    rw [sum_range_succ, ih, difference_step]
    ring

theorem contrast_eq {N : ℕ} (h : 4 ≤ N) :
    contrast (N + 2) = total N + total (N + 2) - 3 := by
  induction N, h using Nat.le_induction with
  | base =>
    unfold total
    rw [sum_range_succ pair 5, sum_range_succ pair 4, sum_range_succ pair 3,
      sum_range_succ pair 2, sum_range_succ pair 1, sum_range_succ pair 0]
    norm_num [contrast, sum_range_succ, diff, A_support, B_support, pair_eq, chi]
  | succ N h ih =>
    rw [show N + 1 + 2 = N + 2 + 1 by omega, total_succ (N + 2), total_succ N]
    unfold contrast at ih ⊢
    rw [sum_range_succ, ih, character_step (by omega)]
    ring

theorem complete_blocks {k : ℕ} (hk : 1 ≤ k) :
    ordinary (6 * k + 2) = 0 ∧ contrast (6 * k + 2) = 2 * total (6 * k + 2) - 3 := by
  have he : total (6 * k + 2) = total (6 * k) := by
    rw [total_succ (6 * k + 1), total_succ, off_residue (by omega : 3 < 6 * k) (by omega),
      off_residue (by omega : 3 < 6 * k + 1) (by omega), add_zero, add_zero]
  rw [ordinary_eq, contrast_eq (by omega), he, sub_self, two_mul]
  exact ⟨rfl,rfl⟩

theorem total_mono : Monotone total := by
  apply monotone_nat_of_le_succ
  intro n
  rw [total_succ]
  exact le_add_of_nonneg_right (pair_nonneg _)

theorem total_large (ht : Twins) (k : ℕ) : ∃ N, (k : ℝ) ≤ total N := by
  induction k with
  | zero => exact ⟨0, by simp [total]⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨p,hp,h₁,h₂⟩ := ht N
    refine ⟨p + 1, ?_⟩
    rw [total_succ, pair_eq, if_pos ⟨h₁,h₂⟩, Nat.cast_succ]
    exact add_le_add (hN.trans (total_mono hp.le)) le_rfl

theorem contrast_top_iff : Tendsto contrast atTop atTop ↔ Twins := by
  constructor
  · intro hc N
    by_contra hn
    have ht : ∀ n ≥ N + 1, total n = total (N + 1) := by
      intro n h
      induction n, h using Nat.le_induction with
      | base => rfl
      | succ n h ih =>
        have hbad : ¬ (n.Prime ∧ (n + 2).Prime) := fun a => hn ⟨n, h, a⟩
        rw [total_succ, pair_eq, if_neg hbad, add_zero, ih]
    obtain ⟨n,h₁,h₂⟩ := ((eventually_ge_atTop (N + 6)).and
      (hc.eventually (eventually_ge_atTop (2 * total (N + 1))))).exists
    have he := contrast_eq (by omega : 4 ≤ n - 2)
    rw [Nat.sub_add_cancel (by omega), ht (n - 2) (by omega), ht n (by omega)] at he
    change 2 * total (N + 1) ≤ contrast n at h₂
    linarith
  · intro ht
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨k,hk⟩ := exists_nat_gt (b + 3)
    obtain ⟨N,hN⟩ := total_large ht k
    filter_upwards [eventually_ge_atTop (N + 6)] with n hn
    have he := contrast_eq (by omega : 4 ≤ n - 2)
    rw [Nat.sub_add_cancel (by omega)] at he
    linarith only [he, total_mono (by omega : N ≤ n - 2), total_mono (by omega : N ≤ n),
      hN, hk, Nat.cast_nonneg (α := ℝ) k]

end
end RiemannResearch.Analysis.TwinEndpointMasks

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinEndpointMasks.A_support,
      ``RiemannResearch.Analysis.TwinEndpointMasks.B_support,
      ``RiemannResearch.Analysis.TwinEndpointMasks.both_twin_free,
      ``RiemannResearch.Analysis.TwinEndpointMasks.pair_eq,
      ``RiemannResearch.Analysis.TwinEndpointMasks.pair_nonneg,
      ``RiemannResearch.Analysis.TwinEndpointMasks.difference_step,
      ``RiemannResearch.Analysis.TwinEndpointMasks.residue,
      ``RiemannResearch.Analysis.TwinEndpointMasks.off_residue,
      ``RiemannResearch.Analysis.TwinEndpointMasks.character_step,
      ``RiemannResearch.Analysis.TwinEndpointMasks.initial_overlap,
      ``RiemannResearch.Analysis.TwinEndpointMasks.block,
      ``RiemannResearch.Analysis.TwinEndpointMasks.total_eq,
      ``RiemannResearch.Analysis.TwinEndpointMasks.total_succ,
      ``RiemannResearch.Analysis.TwinEndpointMasks.ordinary_eq,
      ``RiemannResearch.Analysis.TwinEndpointMasks.contrast_eq,
      ``RiemannResearch.Analysis.TwinEndpointMasks.complete_blocks,
      ``RiemannResearch.Analysis.TwinEndpointMasks.total_mono,
      ``RiemannResearch.Analysis.TwinEndpointMasks.total_large,
      ``RiemannResearch.Analysis.TwinEndpointMasks.contrast_top_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
