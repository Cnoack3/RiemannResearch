import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.MellinTwinZeroTest
import RiemannResearch.Analysis.MellinPrimeResolvent
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A growing even moment of the actual ordinate sums

At the limiting height the energy is at most 169/175 on the entire
non-twin interval [0, 13/8]. One twin site has energy at least
361/175 > 2. The normalized moment therefore tends to zero on
empty windows. The exponent grows only logarithmically.
-/

namespace RiemannResearch.Analysis.MellinPrimeResolvent
noncomputable section
open Finset Filter
open scoped Topology

def level (X : ℕ) := Nat.log 2 X + 1

def prefixValue (n : ℕ) := ∑ m ∈ range (2 * n + 1), term n m

def energy (z : ℝ) := (16 * z - 13) ^ 2 / 175

theorem energy_nonneg (z : ℝ) : 0 ≤ energy z := by unfold energy; positivity

theorem energy_small {n : ℕ} (hn : 1 < n) (h : ¬ (n.Prime ∧ (n + 2).Prime)) :
    energy (prefixValue n) ≤ 169 / 175 := by
  have h₀ : 0 ≤ prefixValue n := sum_nonneg (fun m _ => term_nonneg n m)
  have h₁ : prefixValue n ≤ 13 / 8 := by
    unfold prefixValue
    linarith only [total_bound hn (2 * n + 1), (mass_dichotomy hn).2 h]
  unfold energy
  linarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

theorem energy_large {n : ℕ} (h : n.Prime ∧ (n + 2).Prime) :
    361 / 175 ≤ energy (prefixValue n) := by
  have hd : term n n ≤ prefixValue n :=
    single_le_sum (fun i _ => term_nonneg n i) (mem_range.mpr (by omega))
  rw [term_diag h.1.one_lt, (mass_dichotomy h.1.one_lt).1 h] at hd
  unfold energy
  nlinarith only [hd, sq_nonneg (prefixValue n - 2)]

def moment (X : ℕ) (T : ℝ) :=
  ∑ i ∈ range X, energy (zeroTest (X + i) T) ^ level X

def limitingMoment (X : ℕ) :=
  ∑ i ∈ range X, energy (prefixValue (X + i)) ^ level X

theorem moment_limit (X : ℕ) :
    Tendsto (moment X) atTop (𝓝 (limitingMoment X)) := by
  unfold moment limitingMoment energy prefixValue
  apply tendsto_finsetSum
  intro i _
  exact (((((zeroTest_limit (X + i)).const_mul 16).sub_const 13).pow 2).div_const 175).pow _

theorem empty_bound {X : ℕ} (hx : 1 < X)
    (h : ¬ ∃ i < X, (X + i).Prime ∧ (X + i + 2).Prime) :
    limitingMoment X ≤ X * (169 / 175 : ℝ) ^ level X := by
  have hs : limitingMoment X ≤ ∑ _i ∈ range X, (169 / 175 : ℝ) ^ level X := by
    apply sum_le_sum
    intro i hi
    exact pow_le_pow_left₀ (energy_nonneg _) (energy_small (by omega : 1 < X + i)
      (fun hp => h ⟨i, mem_range.mp hi, hp⟩)) _
  simpa [nsmul_eq_mul] using hs

theorem occupied_bound {X : ℕ} (h : ∃ i < X, (X + i).Prime ∧ (X + i + 2).Prime) :
    (361 / 175 : ℝ) ^ level X ≤ limitingMoment X := by
  obtain ⟨i,hi,hp⟩ := h
  refine le_trans (pow_le_pow_left₀ (by norm_num) (energy_large hp) (level X)) ?_
  exact single_le_sum (fun j _ => pow_nonneg (energy_nonneg (prefixValue (X + j))) (level X))
    (mem_range.mpr hi)

theorem lt_level_pow (X : ℕ) : (X : ℝ) < 2 ^ level X := by
  unfold level
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) X

theorem level_top : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2 ^ k : ℕ)] with X hX
  by_contra! h
  have hlt : X < 2 ^ level X := by exact_mod_cast lt_level_pow X
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h.le)) (hX.trans_lt hlt)

theorem empty_rate :
    Tendsto (fun X => (169 / 175 : ℝ) ^ level X) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 169 / 175)
    (by norm_num)).comp level_top

theorem occupied_rate :
    Tendsto (fun X => (361 / 350 : ℝ) ^ level X) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 361 / 350)).comp level_top

theorem moment_window_iff {X : ℕ} (hx : 1 < X) {c : ℝ}
    (hc : (169 / 175 : ℝ) ^ level X < c) (hc' : c ≤ (361 / 350 : ℝ) ^ level X) :
    (∃ᶠ T : ℝ in atTop, c * X < moment X T) ↔
      ∃ i < X, (X + i).Prime ∧ (X + i + 2).Prime := by
  constructor
  · intro h
    by_contra hemp
    have hlt : limitingMoment X < c * X := by
      rw [mul_comm c]
      exact (empty_bound hx hemp).trans_lt (mul_lt_mul_of_pos_left hc (by positivity))
    obtain ⟨T,hT,hsmall⟩ := (h.and_eventually ((moment_limit X).eventually
      (gt_mem_nhds hlt))).exists
    exact lt_asymm hT hsmall
  · intro hp
    have hlt : c * X < limitingMoment X := by
      calc
        _ ≤ (361 / 350 : ℝ) ^ level X * X := mul_le_mul_of_nonneg_right hc' (by positivity)
        _ < (361 / 350 : ℝ) ^ level X * 2 ^ level X :=
          mul_lt_mul_of_pos_left (lt_level_pow X) (by positivity)
        _ = (361 / 175 : ℝ) ^ level X := by rw [← mul_pow]; norm_num
        _ ≤ _ := occupied_bound hp
    exact ((moment_limit X).eventually (lt_mem_nhds hlt)).frequently

end
end RiemannResearch.Analysis.MellinPrimeResolvent

run_cmd do
  for decl in [``RiemannResearch.Analysis.MellinPrimeResolvent.energy_nonneg,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.energy_small,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.energy_large,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.moment_limit,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.empty_bound,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.occupied_bound,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.lt_level_pow,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.level_top,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.empty_rate,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.occupied_rate,
      ``RiemannResearch.Analysis.MellinPrimeResolvent.moment_window_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
