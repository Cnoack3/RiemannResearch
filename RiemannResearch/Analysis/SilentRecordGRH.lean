import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SilentFirstTrace
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDivisorLimits
import RiemannResearch.Analysis.TwinDivisorSieve
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# What the progression estimate supplies for strict trace records

Source: the user's question about GRH. The short progression model
minus the actual proper divisors approximates the normalized count.
Its sign relative to half the singular series is a separate condition.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent
open LogarithmicPrimePairs TwinPowerTransfer TwinDivisorProgressions
open RiemannResearch.NumberTheory.GRHProgressions

/-- Removing the logarithmic weights has vanishing additive cost in
density units, without an assumption of convergence of the density. -/
theorem unweight_limit :
    Tendsto (fun X : ℕ => primeOnlyBlock X (2 * X) 2 / X - rate twin X)
      atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := raw_linear
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (fun X : ℕ => Real.log 4 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hq := ((((tendsto_const_nhds (x := (1:ℝ))).add hd).pow 2).sub
    (tendsto_const_nhds (x := (1:ℝ)))).mul_const C
  rw [add_zero,one_pow,sub_self,zero_mul] at hq
  refine squeeze_zero_norm' ?_ hq
  filter_upwards [hb, eventually_gt_atTop (1:ℕ)] with X hu hx
  have hx0 : (0:ℝ) < X := by exact_mod_cast (zero_lt_one.trans hx)
  have hlog := Real.log_pos (show (1:ℝ) < X from by exact_mod_cast hx)
  have hp : 0 ≤ leakage X := by
    rw [leakage_exact]
    exact sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  rw [leakage] at hp
  have hcap : primeOnlyBlock X (2 * X) 2 / X ≤ C :=
    (div_le_iff₀ hx0).mpr (by linarith only [hu,hp])
  have he : rate twin X = onePair X * (CalibratedTwins.count (block X) : ℝ) := twin_rate X
  obtain ⟨ha,hs⟩ := primeOnly_count_squeeze hx
  rw [← he] at ha hs
  have hd0 : 0 ≤ Real.log 4 / Real.log X :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog.le
  have hmul := mul_le_mul_of_nonneg_left (ha.trans hcap)
    (show 0 ≤ (1 + Real.log 4 / Real.log X)^2 - 1 by nlinarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha)]
  linarith only [hs,hmul]

/-- GRH supplies an o(1) approximation. Both the proper-divisor
subtraction and the sign of the error matter at the boundary. -/
theorem measured_rate_limit (grh : Goldbach.GRH) :
    Tendsto (fun X : ℕ => measured X / X - rate twin X) atTop (𝓝 0) := by
  have h := (measured_limit grh).add unweight_limit
  rw [zero_add] at h
  exact h.congr fun X => by rw [sub_div]; ring

/-- A fixed positive excess in the measured quantity suffices under GRH.
GRH is not a proof of the excess. -/
theorem early_of_measured (grh : Goldbach.GRH) {c : ℝ} (hc : S / 2 < c)
    (h : ∃ᶠ X : ℕ in atTop, c < measured X / X) :
    ∃ᶠ k : ℕ in atTop, ∃ X, FirstTrace k X ∧
      S / 2 < Real.log X ^ 2 / X * (k : ℝ) := by
  rw [early_iff_rate]
  have hε := (measured_rate_limit grh).eventually_lt_const (sub_pos.mpr hc)
  exact (h.and_eventually hε).mono fun X hX => by linarith only [hX.1,hX.2]

/-- With a fixed positive margin the two tests are equivalent. The
margin may shrink when transferring between them. -/
theorem measured_margin_iff (grh : Goldbach.GRH) :
    (∃ c : ℝ, S / 2 < c ∧ ∃ᶠ X : ℕ in atTop, c < measured X / X) ↔
    ∃ c : ℝ, S / 2 < c ∧ ∃ᶠ X : ℕ in atTop, c < rate twin X := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨d,hd,hcd⟩ := exists_between hc
    have he := (measured_rate_limit grh).eventually_lt_const (sub_pos.mpr hcd)
    exact ⟨d, hd, (h.and_eventually he).mono fun _ hh => by linarith only [hh.1,hh.2]⟩
  · rintro ⟨c,hc,h⟩
    obtain ⟨d,hd,hcd⟩ := exists_between hc
    have he := (tendsto_order.mp (measured_rate_limit grh)).1 _ (sub_neg.mpr hcd)
    exact ⟨d, hd, (h.and_eventually he).mono fun _ hh => by linarith only [hh.1,hh.2]⟩

end RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent

run_cmd do
  for decl in [``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.unweight_limit,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.measured_rate_limit,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.early_of_measured,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.measured_margin_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
