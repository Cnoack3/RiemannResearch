import Lean.Util.CollectAxioms
import RiemannResearch.RH.ParetoTwinDeterminant
import RiemannResearch.RH.ParetoPrimePair
import RiemannResearch.Analysis.MellinPrimeResolvent
import RiemannResearch.Analysis.MellinTwinZeroTest
import RiemannResearch.Analysis.MellinTwinMoment
import RiemannResearch.Analysis.MellinRawSignal
import RiemannResearch.Analysis.TwinEulerSurplus
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Order.Filter.AtTopBot.Basic
import Lean.Elab.Tactic.Omega

/-!
# Rigidity at individual prime labels

Exact equivalences linking a linear reading of the log-zeta coefficients,
the actual adjacent Mellin signal and the prime quotient determinant.
No infinitude premise is obtained from a one-point prime theorem.
-/

namespace RiemannResearch.RH.ParetoTwinQuotient
open Filter
open scoped Topology
open RiemannResearch.Analysis CalibratedTwins MellinTwinResidual MellinPrimeResolvent

theorem reading_factor_iff {n : ℕ} (hn : 1 < n) :
    7 / 4 < MellinPrimeResolvent.reading n ↔ 0 < factor n :=
  (reading_iff hn).trans (factor_pos_iff n).symm

theorem reading_raw_iff (m : ℕ → ℕ) {X : ℕ} (hx : 1 < X) (hr : X % 3 = 2)
    (hy : 6 ≤ Gallagher.logCut X) (hm : ∀ t ≥ X, m t ≤ t) :
    7 / 4 < MellinPrimeResolvent.reading (2 * X + 1) ↔ 1 / 2 < rawDiff m X :=
  (reading_iff (by omega : 1 < 2 * X + 1)).trans (raw_test m hx hr hy hm).symm

theorem gap_iff_mellin (m : ℕ → ℕ) (hm : ∀ᶠ X in atTop, m X ≤ X) :
    Tendsto gap atTop (𝓝 0) ↔
      ∃ᶠ X : ℕ in atTop, X % 3 = 2 ∧ 1 / 2 < rawDiff m X :=
  gap_zero_iff.trans (raw_iff m hm)

theorem gap_iff_reading :
    Tendsto gap atTop (𝓝 0) ↔ ∃ᶠ n : ℕ in atTop, 7 / 4 < MellinPrimeResolvent.reading n := by
  rw [gap_zero_iff, frequently_atTop]
  constructor
  · intro h N
    obtain ⟨p,hp,ha,hb⟩ := h N
    exact ⟨p, hp.le, (reading_iff ha.one_lt).mpr ⟨ha,hb⟩⟩
  · intro h N
    obtain ⟨n,hn,hr⟩ := h (N + 2)
    exact ⟨n,by omega,(reading_iff (by omega : 1 < n)).mp hr⟩

theorem gap_iff_zeros :
    Tendsto gap atTop (𝓝 0) ↔
      ∃ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, 7 / 4 < zeroTest n T := by
  rw [gap_zero_iff, frequently_atTop]
  constructor
  · intro h N
    obtain ⟨p,hp,ha,hb⟩ := h N
    exact ⟨p, hp.le, (zeroTest_iff ha.one_lt).mpr ⟨ha,hb⟩⟩
  · intro h N
    obtain ⟨n,hn,hr⟩ := h (N + 2)
    exact ⟨n,by omega,(zeroTest_iff (by omega : 1 < n)).mp hr⟩

/-- For any fixed positive constant, arbitrarily late
crossings of the actual ordinate moment detect determinant decay. -/
theorem gap_iff_moment {c : ℝ} (hc : 0 < c) :
    Tendsto gap atTop (𝓝 0) ↔
      ∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, c * X < MellinPrimeResolvent.moment X T := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((empty_rate.eventually (gt_mem_nhds hc)).and
    (occupied_rate.eventually (eventually_ge_atTop c)))
  rw [gap_zero_iff, frequently_atTop]
  constructor
  · intro h N
    obtain ⟨p,hp,ha,hb⟩ := h (N + K)
    refine ⟨p, by omega, (moment_window_iff ha.one_lt (hK p (by omega)).1 (hK p (by omega)).2).mpr
      ⟨0, ha.pos, ?_⟩⟩
    simpa using And.intro ha hb
  · intro h N
    obtain ⟨X,hX,hT⟩ := h (N + K + 2)
    obtain ⟨i,hi,ha,hb⟩ := (moment_window_iff (by omega : 1 < X) (hK X (by omega)).1
      (hK X (by omega)).2).mp hT
    exact ⟨X + i, by omega, ha, hb⟩

end RiemannResearch.RH.ParetoTwinQuotient

run_cmd do
  for decl in [``RiemannResearch.RH.ParetoTwinQuotient.reading_factor_iff,
      ``RiemannResearch.RH.ParetoTwinQuotient.reading_raw_iff,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_iff_mellin,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_iff_reading,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_iff_zeros,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_iff_moment] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
