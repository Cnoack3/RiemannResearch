import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleOccupancy
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.FMZBalancedBands
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Abel limits and Fourier energy of the bounded reversible observation

Source: user-provided Mellin and Fourier rigidity argument. We take
finite Fourier sections first and then pass to their energy limit.
The Abel sum probes occupied blocks on the log scale.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open Zeta23 FMZBands AddCircle
open scoped ComplexConjugate

def radius (σ : ℝ) := Real.exp (-σ * Real.log 2)

def abel (f : ℕ → ℝ) (σ : ℝ) := ∑' j : ℕ, f j * radius σ ^ j

theorem radius_mem {σ : ℝ} (hs : 0 < σ) : 0 < radius σ ∧ radius σ < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (Real.log_pos (by norm_num))

theorem damped_summable {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {σ : ℝ} (hs : 0 < σ) : Summable (fun j => f j * radius σ ^ j) := by
  obtain ⟨hl,hu⟩ := radius_mem hs
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (hf j).1 (pow_nonneg hl.le j))
    (fun j => mul_le_of_le_one_left (pow_nonneg hl.le j) (hf j).2)
    (summable_geometric_of_lt_one hl.le hu)

theorem abel_iff {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    Tendsto (abel f) (𝓝[>] 0) atTop ↔ ¬ Summable f := by
  have hpos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  constructor
  · intro h hs
    obtain ⟨σ,hσ,ht⟩ := (hpos.and
      (h.eventually (eventually_gt_atTop (∑' j, f j)))).exists
    have hh : 0 < σ := hσ
    obtain ⟨hl,hu⟩ := radius_mem hh
    exact (not_lt.mpr ((damped_summable hf hh).tsum_le_tsum
      (fun j => mul_le_of_le_one_right (hf j).1 (pow_le_one₀ hl.le hu.le)) hs)) ht
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    have hex : ∃ J : ℕ, b < ∑ j ∈ range J, f j := by
      by_contra! hc
      exact h (summable_of_sum_range_le (fun j => (hf j).1) hc)
    obtain ⟨J,hJ⟩ := hex
    have hr : Tendsto radius (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have he : Continuous radius := by unfold radius; fun_prop
      simpa [radius] using he.tendsto 0
    have hm : Tendsto (fun σ => ∑ j ∈ range J, f j * radius σ ^ j)
        (𝓝[>] 0) (𝓝 (∑ j ∈ range J, f j)) := by
      apply tendsto_finsetSum
      intro j _
      simpa only [one_pow,mul_one] using (hr.pow j).const_mul (f j)
    filter_upwards [hpos,hm.eventually (lt_mem_nhds hJ)] with σ hs hσ
    have hs' : 0 < σ := hs
    exact (le_of_lt hσ).trans ((damped_summable hf hs').sum_le_tsum _
      (fun j _ => mul_nonneg (hf j).1 (pow_nonneg (radius_mem hs').1.le _)))

theorem zero_frequency_iff (rh : RiemannHypothesis) :
    Tendsto (abel boundedMass) (𝓝[>] 0) atTop ↔ Tendsto cumulative atTop atTop := by
  rw [abel_iff bounded_range,bounded_summable_iff rh,not_not,divergence_iff rh]

def square (j : ℕ) := boundedMass j ^ 2

theorem square_range (j : ℕ) : 0 ≤ square j ∧ square j ≤ 1 := by
  obtain ⟨hl,hu⟩ := bounded_range j
  exact ⟨sq_nonneg _,pow_le_one₀ hl hu⟩

theorem leak_range (j : ℕ) : 0 ≤ leakage j ∧ leakage j ≤ 1 := by
  obtain ⟨hl,hu⟩ := bounded_range j
  exact ⟨(leak_le j).1,(mul_le_of_le_one_right hl (by linarith : 1 - boundedMass j ≤ 1)).trans hu⟩

theorem energy_split {σ : ℝ} (hs : 0 < σ) :
    abel square σ + abel leakage σ = abel boundedMass σ := by
  unfold abel
  rw [← (damped_summable square_range hs).tsum_add (damped_summable leak_range hs)]
  apply tsum_congr
  intro j
  unfold square leakage
  ring

theorem uniform_leakage (rh : RiemannHypothesis) {σ : ℝ} (hs : 0 < σ) :
    0 ≤ abel leakage σ ∧ abel leakage σ ≤ ∑' j, leakage j := by
  obtain ⟨hl,hu⟩ := radius_mem hs
  exact ⟨tsum_nonneg (fun j => mul_nonneg (leak_range j).1 (pow_nonneg hl.le _)),
    (damped_summable leak_range hs).tsum_le_tsum (fun j =>
      mul_le_of_le_one_right (leak_range j).1 (pow_le_one₀ hl.le hu.le)) (leakage_summable rh)⟩

theorem energy_iff (rh : RiemannHypothesis) :
    Tendsto (abel square) (𝓝[>] 0) atTop ↔ Tendsto cumulative atTop atTop := by
  rw [← zero_frequency_iff rh]
  have hp : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  constructor
  · apply tendsto_atTop_mono'
    filter_upwards [hp] with σ hs
    exact (le_add_of_nonneg_right (uniform_leakage rh hs).1).trans (energy_split hs).le
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hp,h.eventually (eventually_ge_atTop (b + ∑' j, leakage j))] with σ hs hb
    linarith only [hb,energy_split hs,(uniform_leakage rh hs).2]

def coefficient (σ : ℝ) (j : ℕ) := boundedMass j * radius (σ / 2) ^ j

def fourierEnergy (σ : ℝ) (J : ℕ) :=
  (fourierCoeff (fun x : AddCircle (1 : ℝ) =>
    conj (FMZBands.wave (range J) (coefficient σ) x) *
      FMZBands.wave (range J) (coefficient σ) x)
    ((0 : ℕ) : ℤ)).re

theorem energy_exact (σ : ℝ) (J : ℕ) :
    fourierEnergy σ J = ∑ j ∈ range J, square j * radius σ ^ j := by
  have hr : radius (σ / 2) ^ 2 = radius σ := by
    rw [radius,radius, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he : (range J).filter (fun j => j + 0 ∈ range J) = range J := by
    ext j
    simp
  rw [fourierEnergy, cross_lag (range J) _ _ 0, Complex.ofReal_re, he]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_zero,← sq,coefficient,mul_pow,← pow_mul,Nat.mul_comm j 2,pow_mul,hr]
  rfl

theorem energy_limit {σ : ℝ} (hs : 0 < σ) :
    Tendsto (fourierEnergy σ) atTop (𝓝 (abel square σ)) := by
  apply (damped_summable square_range hs).hasSum.tendsto_sum_nat.congr
  exact fun J => (energy_exact σ J).symm

end RiemannResearch.Analysis.PrimeShift.Reversible
