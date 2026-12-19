/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.ActualScaledHorizontalTightness
import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import RiemannResearch.Analysis.SharedPrimeArrayPassage
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.RunEdgeRate
import RiemannResearch.Analysis.SparsePrimeCellPassage
import RiemannResearch.Analysis.SparsePrimeCellWeakLimit
import RiemannResearch.Analysis.PassageKMTTheoremOne
import RiemannResearch.Analysis.PhysicalWienerPassageRows
import RiemannResearch.Analysis.CubicStrongRowProduct
import RiemannResearch.Analysis.ProductBrownianPassageRows
import RiemannResearch.RH.WeilExplicitFormula.RvM.Halving
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Reflection on labeled prime arrays

Source for the questions: Prime Phases and the Airy Sheet, v60, rh-proofs,
reflected-passage and sparse-prime-passage. The identities compare the
same mesh, primes and occurrence. The last theorem takes a scalar KMT
coupling and weak convergence of the native Brownian laws as inputs.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ZeroOrdinate

variable {T : ℝ}

/-- Keep the original index in the multiplicity fibre, even off the line. -/
def mirrorCopy (c : Copies T) : Copies T :=
  ⟨⟨reflect c.1.1, reflect_mem c.1.2⟩, ⟨c.2.val, by
    change c.2.val < zeroMult (reflect c.1.1)
    rw [zetaSeam.mult_reflect _ (mem_cutoff.mp c.1.2).1]
    exact c.2.isLt⟩⟩

theorem mirror_phase (c : Copies T) (p : ℕ) :
    (mirrorCopy c).2.val = c.2.val ∧
    phase (Real.log p) (mirrorCopy c).1.1.im = phase (Real.log p) c.1.1.im := by
  exact ⟨rfl, congrArg (phase (Real.log p)) (reflect_im _)⟩

theorem copy_line (rh : RiemannHypothesis) (c : Copies T) : c.1.1.re = 1 / 2 :=
  RH_implies_on_line rh (mem_cutoff.mp c.1.2).1

theorem mirror_fixed (rh : RiemannHypothesis) (c : Copies T) : mirrorCopy c = c := by
  have he : (mirrorCopy c).1 = c.1 := by
    apply Subtype.ext
    change reflect c.1.1 = c.1.1
    exact Complex.ext (by rw [reflect_re, copy_line rh c]; norm_num) (reflect_im _)
  have ext (u v : Copies T) (h : u.1 = v.1) (hi : u.2.val = v.2.val) : u = v := by
    rcases u with ⟨x,i⟩
    rcases v with ⟨y,j⟩
    change x = y at h
    subst y
    exact congrArg (Sigma.mk x) (Fin.ext hi)
  exact ext _ _ he rfl

theorem weighted_phase_sum (rh : RiemannHypothesis) (u : ℝ) (w : Copies T → ℂ) :
    (∑ c : Copies T, w c * Complex.exp ((u : ℂ) * (c.1.1 - 1 / 2))) =
      ∑ c : Copies T, w c * phase u c.1.1.im := by
  apply Finset.sum_congr rfl
  intro c _
  rw [exp_centered_eq, copy_line rh c, sub_self, mul_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one]

theorem line_rows (rh : RiemannHypothesis) (c : Copies T) (v : View) (m : ℕ) :
    row v m (c.1.1.re - 1 / 2) c.1.1.im = row .orbit m 0 c.1.1.im := by
  funext j t
  cases v <;> simp [row, step, View.amplitude, copy_line rh c]

/-- Every candidate partition agrees. No uniqueness of the optimizer is needed. -/
theorem pathwise_passage (rh : RiemannHypothesis) (c : Copies T) (v : View)
    (o : RowOrder) (n m : ℕ) (a b center scale : ℝ) :
    let F := fun j : Fin n => row v m (c.1.1.re - 1 / 2) c.1.1.im (o.index j)
    let G := fun j : Fin n => row .orbit m 0 c.1.1.im (o.index j)
    score F a b = score G a b ∧ passage F a b = passage G a b ∧
      scale * (passage F a b - center) = scale * (passage G a b - center) := by
  dsimp only
  rw [line_rows rh c v m]
  exact ⟨rfl, rfl, rfl⟩

theorem exact_field (rh : RiemannHypothesis) (c : Copies T) (v : View)
    (o : RowOrder) (n m : ℕ) :
    field v o n m (c.1.1.re - 1 / 2) c.1.1.im = fun x y => edgeField n m c.1.1.im x y o := by
  funext x y
  rw [← field_orbit o n m 0, field, field, line_rows rh c v m]

/-- Any common deterministic finite optimization, including threshold events. -/
theorem finite_path_max {ι : Type*} (rh : RiemannHypothesis) (c : Copies T)
    (paths : Finset ι) (hp : paths.Nonempty) (reward : Copies T → ι → ℝ)
    (center scale s : ℝ) :
    let V := fun d => scale * (paths.sup' hp (reward d) - center)
    |V (mirrorCopy c) - V c| = 0 ∧ (s < V (mirrorCopy c) ↔ s < V c) := by
  simp [mirror_fixed rh c]

theorem discrepancy_zero (rh : RiemannHypothesis) (K : Set (ℝ × ℝ)) [CompactSpace K]
    (o : RowOrder) (H : ℝ) : meanSquareDiscrepancy K o H = 0 := by
  have he (c : Copies H) (v : View) :
      observation K v o H c.1.1 = observation K .orbit o H c.1.1 := by
    ext z
    change field v o _ _ _ _ _ _ = field .orbit o _ _ _ _ _ _
    rw [exact_field rh c v, exact_field rh c .orbit]
  have hd (c : Copies H) : three K o H c.1.1 = diagonal (observation K .orbit o H c.1.1) := by
    rw [three, he c .pareto, he c .ingham]
    rfl
  simp [meanSquareDiscrepancy, hd]

theorem displacement_zero (rh : RiemannHypothesis) (c : Copies T) (o : RowOrder)
    {n : ℕ} (hn : 0 < n) : passageDisplacement o n c.1.1 = 0 := by
  have h := passageDisplacement_le o hn c.1.1
  rw [copy_line rh c, sub_self, abs_zero] at h
  exact le_antisymm h (passageDisplacement_nonneg _ _ _)

theorem partition_count (rh : RiemannHypothesis) (o : RowOrder) {n : ℕ} (hn : 0 < n)
    (H τ : ℝ) : edgePartition o n H τ = Ncount 0 H := by
  simp only [edgePartition, displacement_zero rh (o := o) (hn := hn), mul_zero, Real.exp_zero,
    edge_copy_sum_one]

/-- Neither a cap on the level nor asymptotically large tilts are needed. -/
theorem finite_tilt_ratio (rh : RiemannHypothesis) (o : RowOrder) {n : ℕ} (hn : 0 < n)
    (hT : 0 < Ncount 0 T) (a b s : ℝ) :
    tiltedOriginCDF o n T a s = tiltedOriginCDF o n T b s ∧
    flooredEdgeCDF o n T a s / flooredEdgeCDF o n T b s = 1 := by
  have he : tiltedOriginCDF o n T a s = tiltedOriginCDF o n T b s := by
    simp only [tiltedOriginCDF, partition_count rh o hn, displacement_zero rh (o := o) (hn := hn),
      mul_zero, Real.exp_zero]
  refine ⟨he, ?_⟩
  rw [flooredEdgeCDF, flooredEdgeCDF, he, partition_count rh o hn, partition_count rh o hn]
  exact div_self (ne_of_gt (lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hT))
    (le_max_left _ _)))

theorem tight_of_line (rh : RiemannHypothesis) : ScaledHorizontalTight := by
  intro ε hε
  refine ⟨0, le_rfl, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
  rw [scaledHorizontalTail_eq_copies hH]
  simpa [copy_line rh] using hε

namespace SparseCells
open Cells

/-- Compare all three views after the same substitutions. -/
theorem modified_exact (rh : RiemannHypothesis) (c : Copies T) (v : View)
    (o : RowOrder) (K : Set (ℝ × ℝ)) :
    modifiedObservation K v o T c.1.1 = modifiedObservation K .orbit o T c.1.1 := by
  have he : @data v o T (c.1.1.re - 1/2) c.1.1.im (rows T) (mesh T) =
      @data .orbit o T (c.1.1.re - 1/2) c.1.1.im (rows T) (mesh T) := by
    funext i r
    cases v <;> simp [data, reward, View.amplitude, copy_line rh c]
  unfold modifiedObservation
  rw [he]

local instance pathMeas : MeasurableSpace C(ℝ, ℝ) := borel _
local instance pathBorel : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩
variable (K : Set (ℝ × ℝ)) [CompactSpace K]
local instance : MeasurableSpace C(K, ℝ) := borel _
local instance : BorelSpace C(K, ℝ) := ⟨rfl⟩

/-- The target law is supplied by weak convergence of the physical Wiener
passage fields. No separate density or exponential coupling moment is used. -/
theorem joint_of_RH_native_weak (rh : RiemannHypothesis)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hkmt : KMTTheoremOneAt μ rewardLaw) (sheet : ProbabilityMeasure C(K, ℝ))
    (hweak : Tendsto (productPassageLaw K physicalWienerLaw) atTop (𝓝 sheet)) :
    Tendsto (fun H => sampleLaw H (fun ρ =>
      (modifiedObservation K .orbit .decreasing H ρ,
       modifiedObservation K .pareto .decreasing H ρ,
       modifiedObservation K .ingham .decreasing H ρ))) atTop
      (𝓝 (sheet.map (f := diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  obtain ⟨P,hP,⟨s⟩⟩ := exists_cubicStrongRows_of_scalar_kmt K μ hkmt
    physicalWienerLaw physicalWienerLaw_standard
  let _ := hP
  exact modified_orbit_reflected_signed_of_strong_rows K P .decreasing (tight_of_line rh)
    (fun H => productPassageLaw K physicalWienerLaw (rows H)) sheet s
    (hweak.comp cubic_schedule_limits.rows_atTop)

end SparseCells

open Lean in
run_cmd do
  let names : Array Name := #[
    ``mirror_phase, ``copy_line, ``mirror_fixed, ``weighted_phase_sum, ``line_rows,
    ``pathwise_passage, ``exact_field, ``finite_path_max, ``discrepancy_zero,
    ``displacement_zero, ``partition_count, ``finite_tilt_ratio, ``tight_of_line,
    ``SparseCells.modified_exact, ``SparseCells.joint_of_RH_native_weak]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in names do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
