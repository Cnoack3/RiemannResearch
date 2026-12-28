import RiemannResearch.Analysis.OrdinateConsecutive
import RiemannResearch.Analysis.TwinDivisorSurvivors
import RiemannResearch.Analysis.TwinDivisorTerminalBound
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorLiminf
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogMarginAsymptotics
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Exact changes and variation of the dyadic twin count

Source: user's question about Delta(X). A twin enters and a twin
leaves at distinct residues modulo three. This gives pointwise inversion
of the count sequence and its variation on the entire dyadic block.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.TwinDelta
open TwinPowerTransfer CalibratedTwins TwinDivisorProgressions OrdinateJacobi
open RiemannResearch.NumberTheory.GRHProgressions

def delta (X : ℕ) := count (block X)
def bit (n : ℕ) : ℕ := if n.Prime ∧ (n+2).Prime then 1 else 0
def down (n : ℕ) := delta (n-1) - delta n
def up (n : ℕ) := delta n - delta (n-1)

theorem delta_sum (X : ℕ) : delta X = ∑ n ∈ block X, bit n := by
  simp [delta,count,bit,← sum_filter]

theorem support {n : ℕ} (hn : 3 < n) (h : bit n ≠ 0) :
    n % 2 = 1 ∧ n % 3 = 2 := by
  have h₁ : n.Prime ∧ (n+2).Prime := by
    by_contra he
    exact h (if_neg he)
  have ha : ¬ 3 ∣ n := fun e => by
    rcases h₁.1.eq_one_or_self_of_dvd 3 e with h|h <;> omega
  have hb : ¬ 3 ∣ n+2 := fun e => by
    rcases h₁.2.eq_one_or_self_of_dvd 3 e with h|h <;> omega
  rcases h₁.1.eq_two_or_odd with h|h <;> omega

theorem step {X : ℕ} (hx : 3 ≤ X) :
    delta (X+1) + bit (X+1) = delta X + bit (2*X+1) := by
  have he : insert (X+1) (block (X+1)) =
      insert (2*X+2) (insert (2*X+1) (block X)) := by
    ext n
    simp only [mem_insert,block,mem_Ioc]
    omega
  have h0 : bit (2*X+2) = 0 := by
    by_contra h
    have := (support (by omega) h).1
    omega
  have h := congrArg (fun S : Finset ℕ => ∑ n ∈ S, bit n) he
  simp only [sum_insert (show X+1 ∉ block (X+1) by simp [block]),
    sum_insert (show 2*X+2 ∉ insert (2*X+1) (block X) by simp [block] <;> omega),
    sum_insert (show 2*X+1 ∉ block X by simp [block]),h0,← delta_sum] at h
  omega

/-- Both new boundary contributions are separately recoverable.
Truncated subtraction is on natural numbers. -/
theorem inversion {X : ℕ} (hx : 3 ≤ X) :
    down (X+1) = bit (X+1) ∧ up (X+1) = bit (2*X+1) := by
  have hh := step hx
  have he : bit (X+1) = 0 ∨ bit (2*X+1) = 0 := by
    by_contra! h
    have h₁ := (support (by omega) h.1).2
    have h₂ := (support (by omega) h.2).2
    omega
  simp only [down,up,Nat.add_sub_cancel]
  omega

theorem down_eq {n : ℕ} (hn : 3 < n) : down n = bit n := by
  obtain ⟨X,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (inversion (X := X) (by omega)).1

theorem doubled {X : ℕ} (hx : 3 ≤ X) : up (X+1) = down (2*X+1) := by
  rw [(inversion hx).2,down_eq (by omega)]

theorem down_sum {X : ℕ} (hx : 3 ≤ X) :
    (∑ n ∈ block X, down n) = delta X := by
  rw [delta_sum]
  refine sum_congr rfl fun n hn => down_eq ?_
  have := (mem_Ioc.mp hn).1
  omega

private theorem telescope (a b : ℕ) (hab : a ≤ b) :
    (∑ n ∈ Ioc a b, delta (n-1)) + delta b =
      (∑ n ∈ Ioc a b, delta n) + delta a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have he : Ioc a (b+1) = insert (b+1) (Ioc a b) := by
      ext n
      simp only [mem_Ioc,mem_insert]
      omega
    rw [he,sum_insert (by simp),sum_insert (by simp),Nat.add_sub_cancel]
    omega

theorem variation {X : ℕ} (hx : 3 ≤ X) :
    (∑ n ∈ block X, down n) = delta X ∧
    (∑ n ∈ block X, up n) = delta (2*X) ∧
    (∑ n ∈ block X, (down n + up n)) = delta X + delta (2*X) := by
  have h : (∑ n ∈ block X, (up n + delta (n-1))) =
      (∑ n ∈ block X, (down n + delta n)) := by
    refine sum_congr rfl fun n _ => ?_
    unfold up down
    omega
  rw [sum_add_distrib,sum_add_distrib,down_sum hx] at h
  have ht := telescope X (2*X) (by omega)
  change (∑ n ∈ block X, delta (n-1)) + delta (2*X) =
    (∑ n ∈ block X, delta n) + delta X at ht
  rw [sum_add_distrib]
  have hd := down_sum hx
  omega

/-- Two consecutive block readings recover the exact twin bit. -/
theorem packet_down (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ block X,
      down n = 1 ↔ gap (zeros X) X n (n+2) := by
  filter_upwards [consecutive_iff rh,eventually_ge_atTop (3:ℕ)] with X he hx
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  rw [down_eq (by omega),he n _ hl (by omega),consecutive_two (by omega)]
  simp [bit]

theorem twins_iff_falls : Twins ↔ ∃ᶠ X : ℕ in atTop, delta (X+1) < delta X := by
  rw [frequently_atTop]
  constructor
  · intro ht N
    obtain ⟨p,hp,h1,h2⟩ := ht (max N 3)
    have h : down p = 1 := by
      rw [down_eq (by omega)]
      simp [bit,h1,h2]
    refine ⟨p-1,by omega,?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    unfold down at h
    omega
  · intro hf N
    obtain ⟨X,hX,he⟩ := hf (max N 3)
    refine ⟨X+1,by omega,?_⟩
    by_contra h
    have hd := (inversion (X := X) (by omega)).1
    simp [down,bit,h] at hd
    omega

/-- The cost of replacing delta by the candidate count tends to zero
at the positive-density normalization. -/
def candidateDensity (X : ℕ) := onePair X * ((survivors X).card : ℝ)

theorem candidate_error :
    ∀ᶠ X : ℕ in atTop, 0 ≤ candidateDensity X - pairDensity X ∧
      candidateDensity X - pairDensity X ≤
        terminalConstant * (Real.log (Real.log X) / Real.log X) := by
  filter_upwards [cutoff_le,terminal_bound,eventually_gt_atTop (1:ℕ)] with X hd hb hx
  have h0 : (0:ℝ) < X := by exact_mod_cast zero_lt_one.trans hx
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  rw [candidateDensity,survivor_split hd.1,Nat.cast_add,mul_add,pairDensity,
    add_sub_cancel_left]
  refine ⟨mul_nonneg (onePair_pos hx).le (Nat.cast_nonneg _),
    (mul_le_mul_of_nonneg_left hb (onePair_pos hx).le).trans_eq ?_⟩
  unfold onePair
  field_simp

theorem candidate_limit :
    Tendsto (fun X => candidateDensity X - pairDensity X) atTop (𝓝 0) := by
  have he := (Real.log_div_self_tendsto_zero.comp log_top).const_mul terminalConstant
  rw [mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (candidate_error.mono fun _ h => h.1) (candidate_error.mono fun _ h => h.2)

/-- Signed correction with the actual short survivor count. -/
theorem candidate_compensation (g : Goldbach.GRH) {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun X => candidateDensity X + comparison C properMass X)
      atTop (𝓝 (2 * Real.log 2 - 1)) := by
  have h := candidate_limit.add (compensation g hc (V := properMass) (Or.inl rfl))
  rw [zero_add] at h
  exact h.congr fun X => by simp only [Pi.add_apply]; ring

run_cmd do
  for decl in [``delta_sum,
      ``support,
      ``step,
      ``inversion,
      ``down_eq,
      ``doubled,
      ``down_sum,
      ``variation,
      ``packet_down,
      ``twins_iff_falls,
      ``candidate_error,
      ``candidate_limit,
      ``candidate_compensation] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinDelta
end
