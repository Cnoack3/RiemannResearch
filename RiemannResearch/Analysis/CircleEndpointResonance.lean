import RiemannResearch.Analysis.OrbitHorizontalReadout
import RiemannResearch.Analysis.CircleHarmonicLimits
import RiemannResearch.Analysis.HarmonicCutoffTransfer
import RiemannResearch.Analysis.HarmonicCover
import RiemannResearch.Analysis.HarmonicEdgeList
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualUniformRationalLandau
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dense endpoint exceptions on the circle

Source: the user-provided common endpoint statement. The full-measure
conclusion does not allow an arbitrary prescribed scale. Along the powers
of any single prime the resonant scales already meet every open interval
of positive scales. Only the transfer to ordinates here invokes RH.
-/

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.HorizontalCircle
open ActualZeroOrdinate HorizontalEdge

/-- Every fixed circle harmonic eventually lies below the exact endpoint. -/
theorem eventually_below_endpoint (u : ℝ) :
    ∀ᶠ T : ℝ in atTop, |u| ≤ HorizontalHarmonicCover.cutoff T 0 := by
  filter_upwards [width_limit.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    width_pos, Real.tendsto_log_atTop.eventually_ge_atTop |u|] with T hw hw' ht
  change |u| ≤ (2 * Real.log T - 0) / (1 - 2 * width T)
  apply (le_div_iff₀ (by linarith : 0 < 1 - 2 * width T)).mpr
  nlinarith [abs_nonneg u]

/-- The normalized Landau value at a resonant harmonic cannot decay. -/
theorem resonance_obstructs_endpoint {α : ℝ} {k : ℤ} (hk : k ≠ 0)
    {n : ℕ} (hn : 1 < n) (hv : Λ n ≠ 0) (hf : freq α k = Real.log n) :
    ¬ NonzeroBand α (fun _ => 0) landau := by
  intro H
  have hz : Tendsto (fun T => landau T (freq α k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [H ε hε, eventually_below_endpoint (freq α k)] with T ht hc
    rw [dist_zero_right]
    exact ht k hk hc
  have hl := tendsto_rational_landau_div (by decide : 1 ≤ 1) hn
  rw [hf] at hz
  simp only [Nat.cast_one, div_one] at hl
  have he := tendsto_nhds_unique hl hz
  have hn' : 0 < (n : ℝ) := by positivity
  have hmain : rationalLandauMain n 1 ≠ 0 := by
    rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (by decide) hn, if_pos (one_dvd n),
      Nat.div_one, Nat.cast_one, div_one]
    exact div_ne_zero hv (by positivity)
  exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hmain)) he

/-- Positive prime-power log frequencies give explicit excluded scales. -/
theorem prime_power_obstruction {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n) :
    ¬ NonzeroBand (Real.log p / (2*Real.pi) * m / n) (fun _ => 0) landau := by
  have hpow := one_lt_pow₀ hp.one_lt hm.ne'
  apply resonance_obstructs_endpoint (k := (n : ℤ)) (by exact_mod_cast hn.ne') hpow
  · exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mpr (hp.isPrimePow.pow hm.ne')
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [freq, Nat.cast_pow, Real.log_pow, Int.cast_natCast]
    field_simp
    <;> ring

/-- Every interval of positive scales contains a failed harmonic, already
using the powers of 2. -/
theorem exists_resonant_scale {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ α ∈ Ioo a b, ¬ NonzeroBand α (fun _ => 0) landau := by
  let d := Real.log (2:ℕ) / (2*Real.pi)
  have hd : 0 < d := div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (d / (b-a))
  have hn' : 0 < (n:ℝ) := (div_pos hd (sub_pos.mpr hab)).trans hn
  have hd' := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  let m := ⌊a*n/d⌋₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm₁ : a * n < (m:ℝ) * d := by
    apply (div_lt_iff₀ hd).mp
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a*n/d)
  have hm₂ : ((m:ℝ)-1)*d ≤ a*n := by
    apply (le_div_iff₀ hd).mp
    simpa only [m, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      Nat.floor_le (div_nonneg (mul_nonneg ha hn'.le) hd.le)
  refine ⟨d*m/n, ⟨(lt_div_iff₀ hn').mpr ?_, (div_lt_iff₀ hn').mpr ?_⟩,
    prime_power_obstruction Nat.prime_two hm (by exact_mod_cast hn')⟩
  · linarith only [hm₁]
  · linarith only [hm₂, hd']

/-- The *actual* positive bad scales for the projected ordinate reading. -/
def exceptionalScales : Set ℝ :=
  {α | 0 < α ∧ ¬ NonzeroBand α (fun _ => 0) ordinate}

/-- Under RH the two failure sets coincide. The minimal common exceptional
set has dimension zero and meets every positive open interval. -/
theorem dense_endpoint_exceptions_of_rh (hRH : RiemannHypothesis) :
    exceptionalScales = {α | 0 < α ∧ ¬ NonzeroBand α (fun _ => 0) landau} ∧
    dimH exceptionalScales = 0 ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → ∃ α ∈ Ioo a b, α ∈ exceptionalScales := by
  have he : exceptionalScales = {α | 0 < α ∧ ¬ NonzeroBand α (fun _ => 0) landau} := by
    simp only [exceptionalScales, NonzeroBand, landau, raw_transfer_of_rh hRH, ordinate]
  refine ⟨he, ?_, ?_⟩
  · obtain ⟨E,_,hd,h⟩ := ordinate_exceptional_zero
    have hsub : exceptionalScales ⊆ E := by
      intro α hα
      by_contra hn
      exact hα.2 (h α hα.1 hn)
    exact le_antisymm ((dimH_mono hsub).trans_eq hd) (by simp)
  · intro a b ha hab
    obtain ⟨α,hi,hα⟩ := exists_resonant_scale ha hab
    rw [he]
    exact ⟨α,hi,ha.trans_lt hi.1,hα⟩

open Lean in
run_cmd do
  for decl in [``resonance_obstructs_endpoint,
               ``prime_power_obstruction,
               ``exists_resonant_scale,
               ``dense_endpoint_exceptions_of_rh] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.HorizontalCircle
