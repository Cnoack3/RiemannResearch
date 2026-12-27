import Lean.Util.CollectAxioms
import RiemannResearch.RH.ParetoPrimePair
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The reciprocal diagonal determinant and infinite twin pairs

Source: Pareto Prime Atoms and Fredholm Holes, page 5 (user supplied).
Entries below two are zero, giving a finite diagonal determinant
with two extra identity entries whenever N ≥ 1.
-/

namespace RiemannResearch.RH.ParetoTwinQuotient
noncomputable section
open Filter Finset RiemannResearch.Analysis.CalibratedTwins
open scoped Topology

def gap (N : ℕ) : ℝ :=
  (1 + Matrix.diagonal (fun i : Fin (N + 1) => factor i.val)).det⁻¹

theorem gap_product (N : ℕ) : gap N = ∏ n ∈ range (N + 1), (1 + factor n)⁻¹ := by
  have he : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
      Matrix.diagonal (fun i : Fin (N + 1) => factor i.val) =
      Matrix.diagonal (fun i : Fin (N + 1) => 1 + factor i.val) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [gap, he, Matrix.det_diagonal, ← Finset.prod_inv_distrib]
  exact Fin.prod_univ_eq_prod_range (fun n : ℕ => (1 + factor n)⁻¹) _

theorem gap_pos (N : ℕ) : 0 < gap N := by
  rw [gap_product]
  exact prod_pos fun n _ => inv_pos.mpr (by linarith only [factor_nonneg n])

theorem gap_step (N : ℕ) :
    gap (N + 1) = gap N * (1 + factor (N + 1))⁻¹ := by
  rw [gap_product, gap_product, prod_range_succ]

theorem gap_antitone : Antitone gap := by
  apply antitone_nat_of_succ_le
  intro n
  rw [gap_step]
  apply mul_le_of_le_one_right (gap_pos n).le
  exact inv_le_one_of_one_le₀ (by linarith [factor_nonneg (n + 1)])

theorem gap_at_pair {n : ℕ} (hp : n.Prime) (hq : (n + 2).Prime) :
    gap n ≤ gap (n - 1) * (4 / 13) := by
  have h : gap n = gap (n - 1) * (1 + factor n)⁻¹ := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using gap_step (n - 1)
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (gap_pos _).le
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [factor_nonneg n]) (by norm_num)]
  linarith [pair_bound hp hq]

/-- A single late pair gives a relative bound decreasing on the log(n)/n scale. -/
theorem gap_at_pair_log {n : ℕ} (hp : n.Prime) (hq : (n + 2).Prime) :
    3 * (n : ℝ) * (n + 1) * gap n ≤
      4 * (n + 2) * (Real.log ((n : ℝ) + 1) + 3) * gap (n - 1) := by
  have h : gap n = gap (n - 1) * (1 + factor n)⁻¹ := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using gap_step (n - 1)
  have he : gap n * (1 + factor n) = gap (n - 1) := by
    rw [h, mul_assoc, inv_mul_cancel₀ (by linarith [factor_nonneg n] : 1 + factor n ≠ 0),
      mul_one]
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hl : 0 ≤ 4 * ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 1) + 3) := by positivity
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right (harmonic_gain hp hq) (gap_pos n).le,
    mul_nonneg hl (gap_pos n).le]


theorem eventual_plateau (h : ¬ Twins) : ∃ N : ℕ, ∀ n ≥ N, gap n = gap N := by
  unfold Twins at h
  obtain ⟨N,hN⟩ := not_forall.mp h
  refine ⟨N, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hz : ¬ ((n + 1).Prime ∧ (n + 1 + 2).Prime) :=
      fun hh => hN ⟨n + 1, by omega, hh⟩
    rw [gap_step, off_pair hz, add_zero, inv_one, mul_one, ih]

theorem arbitrarily_small (h : Twins) (k : ℕ) :
    ∃ n, gap n ≤ gap 0 * (4 / 13) ^ k := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨p,hp,ha,hb⟩ := h n
    refine ⟨p, (gap_at_pair ha hb).trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((gap_antitone (by omega : n ≤ p - 1)).trans hn)
      (by norm_num)

theorem gap_zero_iff : Tendsto gap atTop (𝓝 0) ↔ Twins := by
  constructor
  · intro hg
    by_contra h
    obtain ⟨N,hN⟩ := eventual_plateau h
    obtain ⟨n,hn,hlt⟩ := ((eventually_ge_atTop N).and
      (hg.eventually (gt_mem_nhds (gap_pos N)))).exists
    change gap n < gap N at hlt
    rw [hN n hn] at hlt
    exact (lt_irrefl _) hlt
  · intro ht
    have hc : Tendsto (fun k : ℕ => gap 0 * (4 / 13) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 4 / 13) (by norm_num)).const_mul (gap 0)
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun n =>
      ha.trans (gap_pos n)), fun b hb => ?_⟩
    obtain ⟨k,hk⟩ := (hc.eventually (gt_mem_nhds hb)).exists
    obtain ⟨n,hn⟩ := arbitrarily_small ht k
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (gap_antitone hj).trans_lt (hn.trans_lt hk)

end
end RiemannResearch.RH.ParetoTwinQuotient

run_cmd do
  for decl in [``RiemannResearch.RH.ParetoTwinQuotient.gap_product,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_pos,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_step,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_antitone,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_at_pair,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_at_pair_log,
      ``RiemannResearch.RH.ParetoTwinQuotient.eventual_plateau,
      ``RiemannResearch.RH.ParetoTwinQuotient.arbitrarily_small,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_zero_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
