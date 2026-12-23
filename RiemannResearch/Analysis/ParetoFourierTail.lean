/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoCubicNoise
import RiemannResearch.Analysis.ParetoFourierArrival
import RiemannResearch.Analysis.ParetoFourierTwins
import RiemannResearch.Analysis.ParetoSummableNoise
import RiemannResearch.Analysis.ParetoTwinArrival
import RiemannResearch.Analysis.ParetoRHPrimeGap
import RiemannResearch.Analysis.TwinRieszGram
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.FMZBandReconstruction
import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.NumberTheory.PrimeGapProviders
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Quantitative Fourier recovery and the remaining lower bound

Source: Section 2 of ParetoTwinArrival.md. Telescope the dyadic error
over arbitrary finite frequency sets. The lower test is an equivalence.
-/

noncomputable section
open Finset Filter MeasureTheory AddCircle

namespace RiemannResearch.Analysis.ParetoFourierTwins
open PrimeWordSampling FMZBands
open ParetoTwin (arrival offTwin offTwin_nonneg squareTerm)
local notation "ν" => (@AddCircle.haarAddCircle 1 inferInstance)

/-- On the full dyadic interval, even frequencies vanish and every genuine
gap of two contributes one unit of arrival energy. -/
theorem dyadic_offTwin_eq {X : ℕ} (hx : 8192 ≤ X) :
    ∑ n ∈ Ioc X (2*X), offTwin n =
      ParetoTwin.energy X - ((ParetoRHPrimeGap.gapIndices X).card : ℝ) := by
  rw [ParetoRHPrimeGap.energy_split hx, add_sub_cancel_left, ParetoRHPrimeGap.noise,
    ParetoTwin.block, sum_filter, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have h7 : 7 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  by_cases ho : n % 2 = 1 <;> by_cases hp : n.Prime ∧ (n + 2).Prime <;>
    simp [offTwin, squareTerm, h7, ho, hp]

private theorem log_tail_step {C t d : ℝ} (hc : 0 < C) (hd : 0 < d) (ht : d ≤ t) :
    C / t^3 + (4*C/d) / (t+d)^2 ≤ (4*C/d) / t^2 := by
  have hp : 0 < t := hd.trans_le ht
  have h : (t+d)^2 ≤ 4*t*(2*t+d) := by
    nlinarith only [sq_nonneg t, mul_nonneg hp.le hd.le,
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+d by positivity)]
  rw [← le_sub_iff_add_le]
  calc
    C / t^3 = C * (t+d)^2 / (t^3 * (t+d)^2) := by field_simp
    _ ≤ C * (4*t*(2*t+d)) / (t^3 * (t+d)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) (by positivity)
    _ = 4*C/d / t^2 - 4*C/d / (t+d)^2 := by
      field_simp
      ring

/-- The explicit constant obtained by telescoping the block errors. -/
def tailConstant : ℝ := 4 * ParetoTwin.cubicConstant / Real.log 2

/-- Telescope the dyadic bounds. The same constant works for arbitrary
finite subsets of the tail, independently of their upper endpoints. -/
theorem finite_tail_rate :
    ∀ᶠ X : ℕ in atTop, ∀ I : Finset ℕ, (∀ n ∈ I, X < n) →
      ∑ n ∈ I, offTwin n ≤ tailConstant / Real.log (X : ℝ)^2 := by
  let C := ParetoTwin.cubicConstant
  have hc : 0 < C := ParetoTwin.cubicConstant_pos
  have he := ParetoTwin.cubic_gap
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  have hd : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < tailConstant := by
    unfold tailConstant
    have := ParetoTwin.cubicConstant_pos
    positivity
  have aux (m : ℕ) : ∀ X : ℕ, M ≤ X → 8192 ≤ X → ∀ I : Finset ℕ,
      (∀ n ∈ I, X < n ∧ n ≤ X + m) →
      ∑ n ∈ I, offTwin n ≤ tailConstant / Real.log (X : ℝ)^2 := by
    induction m with
    | zero =>
      intro X _ _ I hi
      have hi' : I = ∅ := by
        ext n
        have hn : n ∉ I := fun h => by have := hi n h; omega
        simp [hn]
      rw [hi', sum_empty]
      positivity
    | succ m ih =>
      intro X hm hx I hi
      have hs : I.filter (fun n => n ≤ 2*X) ⊆ Ioc X (2*X) := by
        intro n hn
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
        exact mem_Ioc.mpr ⟨(hi n h₁).1,h₂⟩
      have hleft := sum_le_sum_of_subset_of_nonneg hs (f := offTwin)
        (fun n _ _ => offTwin_nonneg n)
      rw [dyadic_offTwin_eq hx] at hleft
      have hright := ih (2*X) (by omega) (by omega) (I.filter fun n => ¬ n ≤ 2*X)
        (fun n hn => by
          obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
          have := hi n h₁
          omega)
      have hx' : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
      have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx'
      have hlog : Real.log ((↑(2*X : ℕ)) : ℝ) = Real.log (X : ℝ) + Real.log 2 := by
        have hpos : 0 < (X:ℝ) := by linarith
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hpos.ne', add_comm]
      rw [hlog] at hright
      rw [← sum_filter_add_sum_filter_not I (fun n => n ≤ 2*X)]
      exact (add_le_add (hleft.trans (hM X hm).2) hright).trans (log_tail_step hc hd ht)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 8192] with X hm hx
  intro I hi
  exact aux (I.sup id) X hm hx I fun n hn =>
    ⟨hi n hn, (show n ≤ I.sup id from le_sup (f := id) hn).trans (by omega)⟩

/-- Quantitative version of the summable noise tail. -/
theorem tsum_tail_rate :
    ∀ᶠ X : ℕ in atTop,
      (∑' n : ℕ, if X < n then offTwin n else 0) ≤ tailConstant / Real.log (X : ℝ)^2 := by
  have h := finite_tail_rate
  filter_upwards [h] with X hx
  have hu (I : Finset ℕ) :
      ∑ n ∈ I, (if X < n then offTwin n else 0) ≤ tailConstant / Real.log (X : ℝ)^2 := by
    rw [← sum_filter]
    exact hx _ fun _ hn => (mem_filter.mp hn).2
  have hs : Summable (fun n : ℕ => if X < n then offTwin n else 0) := by
    refine summable_of_sum_le (c := tailConstant / Real.log (X : ℝ)^2) ?_ hu
    intro n
    change 0 ≤ if X < n then offTwin n else 0
    split
    · exact offTwin_nonneg n
    · exact le_rfl
  exact le_of_tendsto hs.hasSum (Eventually.of_forall hu)

/-- Quantitative version of `uniform_tail` for the squared Fourier error. -/
theorem uniform_tail_rate :
    ∀ᶠ X : ℕ in atTop, ∀ I : Finset ℕ, (∀ n ∈ I, X < n) →
      ∀ (N R : ℕ) (a : ℕ → ℝ), Valid I N R (fun _ => 1) →
        (∫ t, ‖wave I amp t - signal I N R a (fun _ => 1) t‖ ^ 2 ∂ν) ≤
          tailConstant / Real.log (X : ℝ)^2 := by
  have h := finite_tail_rate
  filter_upwards [h, eventually_ge_atTop 6] with X hx h6
  intro I hi N R a hv
  have hI (n : ℕ) (hn : n ∈ I) : 7 ≤ n := by have := hi n hn; omega
  rw [exact_error hv hI a]
  exact hx I hi

open ParetoTwin (cubicConstant cubic_gap)
open ParetoRHPrimeGap (gapIndices)
open RiemannResearch.NumberTheory.PrimeGapProviders

/-- The dyadic error is the squared norm of the residual, including
the last possible start even if its partner lies outside the block. -/
theorem dyadic_fourier_rate :
    ∀ᶠ X : ℕ in atTop, ∀ (R : ℕ), R ≤ X → ∀ a : ℕ → ℝ,
      let I := Ioc X (2*X)
      let G := ((gapIndices X).card : ℝ)
      let E := rowEnergy I amp
      (∫ t, ‖signal I (2*X+2) R a (fun _ => 1) t‖ ^ 2 ∂ν) = G ∧
      E = G + ∑ n ∈ I, offTwin n ∧
      (∫ t, ‖wave I amp t - signal I (2*X+2) R a (fun _ => 1) t‖ ^ 2 ∂ν) = E - G ∧
      0 ≤ E - G ∧ E - G ≤ cubicConstant / Real.log X ^ 3 := by
  filter_upwards [cubic_gap, eventually_ge_atTop 8192] with X h hx
  intro R hr a
  dsimp only
  have hv : Valid (Ioc X (2*X)) (2*X+2) R (fun _ => 1) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact ⟨by omega, hr.trans_lt hl, by omega, zero_le_one⟩
  have hi (n : ℕ) (hn : n ∈ Ioc X (2*X)) : 7 ≤ n := by
    have := (mem_Ioc.mp hn).1
    omega
  rw [dyadic_gap_energy (by omega) hr a, dyadic_arrival (by omega),
    exact_error hv hi a, dyadic_offTwin_eq hx]
  exact ⟨rfl, by ring, rfl, h⟩

/-- An eventual threshold test requiring only the arrival Fourier energy. -/
theorem cubic_detector :
    ∀ᶠ X : ℕ in atTop,
      (cubicConstant < Real.log X ^ 3 * rowEnergy (Ioc X (2*X)) amp ↔
        0 < (gapIndices X).card) := by
  have ht : Tendsto (fun X : ℕ => Real.log X ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [cubic_gap, ht.eventually_gt_atTop cubicConstant, eventually_ge_atTop 6]
    with X h hc hx
  have hl : 0 < Real.log X ^ 3 := ParetoTwin.cubicConstant_pos.trans hc
  rw [dyadic_arrival hx]
  constructor
  · intro he
    by_contra! hzero
    have hu := (le_div_iff₀ hl).mp h.2
    rw [show (gapIndices X).card = 0 by omega, Nat.cast_zero, sub_zero, mul_comm] at hu
    exact he.not_ge hu
  · intro hg
    have hg' : (1 : ℝ) ≤ (gapIndices X).card := by
      exact_mod_cast (show 1 ≤ (gapIndices X).card from hg)
    have h1 : 1 ≤ ParetoTwin.energy X := by linarith only [hg',h.1]
    exact hc.trans_le (le_mul_of_one_le_right hl.le h1)

/-- No screened prime amplitudes occur in the test. -/
def CubicLower : Prop :=
  ∀ B : ℝ, ∀ M : ℕ, ∃ X ≥ M, B < Real.log X ^ 3 * rowEnergy (Ioc X (2*X)) amp

theorem cubic_lower_iff : CubicLower ↔ ParetoTwin.PositiveEnergy := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := eventually_atTop.mp (cubic_detector.and cubic_gap)
    refine ⟨1,one_pos,fun M => ?_⟩
    obtain ⟨X,hx,he⟩ := h cubicConstant (max M K)
    obtain ⟨hd,hg⟩ := hK X (by omega)
    have h1 : 1 ≤ (gapIndices X).card := hd.mp he
    exact ⟨X,by omega,(show (1 : ℝ) ≤ (gapIndices X).card by exact_mod_cast h1).trans
      (sub_nonneg.mp hg.1)⟩
  · intro h B M
    have ht : Tendsto (fun X : ℕ => Real.log X ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually_gt_atTop (max B 0))
    obtain ⟨n,hn,hp,hq⟩ := ParetoTwin.equation_three_iff.mp h (max M (max K 7))
    refine ⟨n-1,by omega,?_⟩
    rw [dyadic_arrival (by omega)]
    have hl := hK (n-1) (by omega)
    exact ((le_max_left B 0).trans_lt hl).trans_le
      (le_mul_of_one_le_right ((le_max_right B 0).trans hl.le)
        (ParetoTwin.energy_of_twin (by omega) hp hq))

theorem infinite_iff_cubic :
    (∀ M : ℕ, ∃ i ≥ M, gap i = 2) ↔ CubicLower :=
  ParetoRHPrimeGap.cofinal_gap_iff.symm.trans cubic_lower_iff.symm

open Zeta23

/-- RH gives a second formulation, still requiring a strict lower bound. -/
theorem cubic_iff_quartic (rh : RiemannHypothesis) (z : ℕ → ℝ) :
    CubicLower ↔ ∃ᶠ X : ℕ in atTop, (Real.log X)^2 / X / 2 <
      TiltedPrimeOrdinate.signal TiltedPrimeOrdinate.twin X ((X:ℝ)^4) (z X) :=
  cubic_lower_iff.trans (ParetoRHPrimeGap.positive_iff_quartic rh z)

/-- The progression GRH premise is needed only for the Riesz comparison. -/
theorem cubic_iff_riesz (grh : TwinRieszGram.ProgressionGRH) :
    CubicLower ↔ ∃ᶠ M : ℕ in atTop, Real.log M ≤ TwinRieszGram.readout M :=
  cubic_lower_iff.trans (ParetoRHPrimeGap.pareto_riesz_iff grh)

end RiemannResearch.Analysis.ParetoFourierTwins
end
