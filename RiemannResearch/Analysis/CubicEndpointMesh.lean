/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CompactEndpointMesh
import RiemannResearch.Analysis.CubicStrongRowProduct
import RiemannResearch.Analysis.PhysicalWienerPassageRows
import RiemannResearch.Analysis.FourPrimeAiryTransport
import RiemannResearch.Analysis.PassageKMTTheoremOne
import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer
import RiemannResearch.Analysis.PassageRowCoupling
import RiemannResearch.Analysis.SharedPrimeArrayPassage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The physical chart and the two marked cubic passage fields

KA-01. Source: user-provided interpolation argument. We use the normalization
of SharedPrimeArrayBounds and PassageRowCoupling, corresponding to
Dauvergne–Ortmann–Virág, Theorem 1.3, https://arxiv.org/abs/1812.00309.
The scalar strong approximation and compact sheet coupling remain hypotheses.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh
open SharedArray SharedArray.SparseCells

/-- The physical times corresponding to the two edge coordinates. -/
def physical (n : ℕ) (z : ℝ × ℝ) := (left n z.1, right n z.2)

/-- Pull a rounded pair of times back to its own edge coordinates. -/
def edge (n : ℕ) (t : ℝ × ℝ) : ℝ × ℝ :=
  (t.1 / (2 * (n : ℝ) ^ (-1 / 3 : ℝ)), (t.2 - 1) / (2 * (n : ℝ) ^ (-1 / 3 : ℝ)))

def scale (n : ℕ) := (n : ℝ) ^ (1 / 6 : ℝ)
def center (n : ℕ) (z : ℝ × ℝ) := 2 * Real.sqrt n + 2 * (z.2 - z.1) * scale n

theorem physical_edge {n : ℕ} (hn : 0 < n) (t : ℝ × ℝ) : physical n (edge n t) = t := by
  have hd : 0 < (n : ℝ) ^ (-1 / 3 : ℝ) := by positivity
  ext <;> simp only [physical, left, right, edge] <;> field_simp
  ring

theorem edge_physical {n : ℕ} (hn : 0 < n) (z : ℝ × ℝ) : edge n (physical n z) = z := by
  have hd : 0 < (n : ℝ) ^ (-1 / 3 : ℝ) := by positivity
  ext <;> simp only [physical, left, right, edge] <;> field_simp
  ring

/-- Both coordinates use the same dilation. The shift by one cancels. -/
theorem edge_distance {n : ℕ} (hn : 0 < n) (s t : ℝ × ℝ) :
    dist (edge n s) (edge n t) = dist s t / (2 * (n : ℝ) ^ (-1 / 3 : ℝ)) := by
  have hd : 0 < 2 * (n : ℝ) ^ (-1 / 3 : ℝ) := by positivity
  simp only [Prod.dist_eq, edge, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
    abs_div, abs_of_pos hd]
  rcases le_total |s.1 - t.1| |s.2 - t.2| with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hd.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hd.le)]

/-- A physical rounding error of at most one mesh interval per endpoint. -/
theorem cubic_locality {n : ℕ} (hn : 0 < n) (t z : ℝ × ℝ)
    (ht : dist t (physical n z) ≤ 1 / (n : ℝ) ^ 3) :
    dist (edge n t) z ≤ (n : ℝ) ^ (-(8 / 3) : ℝ) / 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← edge_physical hn z, edge_distance hn]
  apply (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2 * (n : ℝ) ^ (-1 / 3 : ℝ))).trans_eq
  rw [show (-(8 / 3) : ℝ) = -((↑(3 : ℕ) : ℝ) + (-1 / 3)) by norm_num,
    Real.rpow_neg hn'.le, Real.rpow_add hn', Real.rpow_natCast]
  ring

theorem cubic_radius_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(8 / 3) : ℝ) / 2) atTop (𝓝 0) := by
  simpa only [zero_div, Function.comp_apply] using
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 8 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).div_const 2

/-- Post-centering minus interpolation of the natively centered values.
This equality keeps the signed boundary correction, in scaled units. -/
theorem centering_eq {ι : Type*} (s : Finset ι) (w L : ι → ℝ)
    (c : ι → ℝ) (a d : ℝ) (hs : ∑ i ∈ s, w i = 1) :
    a * ((∑ i ∈ s, w i * L i) - d) - (∑ i ∈ s, w i * (a * (L i - c i))) =
      a * ∑ i ∈ s, w i * (c i - d) := by
  have he : (∑ i ∈ s, w i * (a * (L i - c i))) =
      a * ∑ i ∈ s, w i * (L i - c i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  ring

theorem center_drift {ι : Type*} (n : ℕ) (s : Finset ι) (w : ι → ℝ)
    (u : ι → ℝ × ℝ) (z : ℝ × ℝ) (hs : ∑ i ∈ s, w i = 1) :
    scale n * (∑ i ∈ s, w i * (center n (u i) - center n z)) =
      2 * scale n ^ 2 * ((∑ i ∈ s, w i * ((u i).2 - (u i).1)) - (z.2 - z.1)) := by
  have he (i : ι) : w i * (center n (u i) - center n z) =
      2 * scale n * (w i * ((u i).2 - (u i).1) - w i * (z.2 - z.1)) := by
    unfold center
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  ring

/-- No correction is charged for a stencil reproducing the endpoint difference. -/
theorem center_exact {ι : Type*} (n : ℕ) (s : Finset ι) (w L : ι → ℝ)
    (u : ι → ℝ × ℝ) (z : ℝ × ℝ) (hs : ∑ i ∈ s, w i = 1)
    (hz : (∑ i ∈ s, w i * ((u i).2 - (u i).1)) = z.2 - z.1) :
    scale n * ((∑ i ∈ s, w i * L i) - center n z) =
      ∑ i ∈ s, w i * (scale n * (L i - center n (u i))) := by
  apply sub_eq_zero.mp
  rw [centering_eq s w L (fun i => center n (u i)) _ _ hs,
    center_drift n s w u z hs, hz, sub_self, mul_zero]

/-- Clipping at the boundary can break affine reproduction. -/
theorem center_bound {ι : Type*} (n : ℕ) (s : Finset ι) (w L : ι → ℝ)
    (u : ι → ℝ × ℝ) (z : ℝ × ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hu : ∀ i ∈ s, 0 < w i → dist (u i) z ≤ h) :
    |scale n * ((∑ i ∈ s, w i * L i) - center n z) -
      (∑ i ∈ s, w i * (scale n * (L i - center n (u i))))| ≤
      4 * (n : ℝ) ^ (1 / 3 : ℝ) * h := by
  rw [centering_eq s w L (fun i => center n (u i)) _ _ hs, center_drift n s w u z hs,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * scale n ^ 2)]
  have hc : (n : ℝ) ^ (1 / 3 : ℝ) = scale n ^ 2 := by
    unfold scale
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [hc, show 4 * scale n ^ 2 * h = 2 * scale n ^ 2 * (2 * h) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply active_average s w _ _ _ hw hs (by positivity)
  intro i hi hp
  have h' := hu i hi hp
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at h'
  rw [abs_le]
  constructor <;> linarith only [h'.1.1, h'.1.2, h'.2.1, h'.2.2]

section Application

variable (K : Set (ℝ × ℝ)) [CompactSpace K]

omit [CompactSpace K] in
/-- Check the chart and both deterministic terms against literal Brownian passage. -/
theorem brownian_native {n : ℕ} (w : RowCoupling.Rows n) (z : K) :
    RowCoupling.field K w z = scale n *
      (passage (fun j t => w j t) (physical n z.val).1 (physical n z.val).2 - center n z.val) := by
  rw [center, ← sub_sub]
  rfl

omit [CompactSpace K] in
/-- The same identity for the actual occurrence at height T, before resampling. -/
theorem actual_native (v : View) (o : RowOrder) (T : ℝ) (ρ : ℂ) (z : K) :
    observation K v o T ρ z = scale (rows T) *
      (passage (fun j : Fin (rows T) => SharedArray.row v (mesh T) (ρ.re - 1/2) ρ.im (o.index j))
        (physical (rows T) z.val).1 (physical (rows T) z.val).2 - center (rows T) z.val) := by
  rw [center, ← sub_sub]
  rfl

/-- Extract Pareto and Ingham from the same stored triple. -/
def marks (a : Triple K) (j : Bool) : C(K, ℝ) := if j then a.2.2 else a.1

omit [CompactSpace K] in
theorem marks_continuous : Continuous (marks K) := by
  refine continuous_pi fun j => ?_
  cases j
  · exact continuous_fst
  · exact continuous_snd.comp continuous_snd

variable {X : Type*} [MetricSpace X] [CompactSpace X] {e : C(X, K)}

omit [CompactSpace X] in
/-- For the ordinary array, both marks reduce to the orbit on RH. Hence one
and the same Haar plan controls both grids, even for different stencils. -/
theorem two_grid_RH (o : RowOrder) (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ (V : Type*) [Fintype V] (h : ℝ) (M : Mesh Bool V e h)
      (i : ActualZeroOrdinate.Copies T) (y : Cells.PhaseTorus (rows T) (mesh T)),
      dist (M.sample (marks K (three K o T i.1.1)))
        (M.sample (fun _ => Cells.torusField K (rows T) (mesh T) o y)) ≤
      (rows T : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (6 *
        radiansSq (actualAngles T (PrimeOrbitCosine.firstPrimes (cubicDim (rows T))) i) y) := by
  filter_upwards [compact_duration K,
    (rowCount_tendsto (by norm_num : (0 : ℝ) < 1 / 5)).eventually_gt_atTop 0]
      with T hc hn V inst h M i y
  have ht := torus_mesh_dist K hn (pow_pos hn 3) (fun z => (hc z).1) o
    (actualAngles T (PrimeOrbitCosine.firstPrimes (cubicDim (rows T))) i) y
  have he : Cells.torusField K (rows T) (mesh T) o
      (actualAngles T (PrimeOrbitCosine.firstPrimes (cubicDim (rows T))) i) =
      observation K .orbit o T i.1.1 := by
    rw [observation_orbit]
    exact Cells.torusField_primeOrbit K _ _ o i.1.1.im
  rw [he] at ht
  apply (M.sample_le _ _).trans
  have hl := observation_on_line K o T (zero_line_iff.mpr hRH T _ i.1.2)
  apply (dist_pi_le_iff (dist_nonneg.trans ht)).2
  intro j
  cases j
  · change dist (observation K .pareto o T i.1.1) _ ≤ _
    rw [hl .pareto]
    exact ht
  · change dist (observation K .ingham o T i.1.1) _ ≤ _
    rw [hl .ingham]
    exact ht

variable [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
  [SecondCountableTopology C(K, ℝ)]
  [MeasurableSpace C(X, ℝ)] [BorelSpace C(X, ℝ)] [SecondCountableTopology C(X, ℝ)]

local instance : MeasurableSpace C(ℝ, ℝ) := borel _
local instance : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

/-- Cumulative actual occurrences with analytic multiplicities. One scalar
KMT source and the native compact DOV moment suffice. The limiting law is
the pair of restrictions of a single sheet. No RH premise is needed here. -/
theorem two_marked_cubic_weak {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hkmt : KMTTheoremOneAt μ Cells.rewardLaw)
    (S : ProbabilityMeasure C(K, ℝ))
    (hdov : CompactDOVMoment K (productPassageLaw K physicalWienerLaw) S)
    {W : ℕ → Type*} [∀ n, Fintype (W n)] {r : ℕ → ℝ}
    (M : ∀ n, Mesh Bool (W n) e (r n)) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun T => sampleLaw T (fun ρ =>
      (M (rows T)).observe (marks K (three K .decreasing T ρ)))) atTop
      (𝓝 (S.map (f := fun f => restrict e (fun _ : Bool => f))
        ((continuous_restrict e).comp (continuous_pi fun _ =>
          continuous_id)).measurable.aemeasurable)) := by
  obtain ⟨P, hP, ⟨s⟩⟩ := exists_cubicStrongRows_of_scalar_kmt K μ hkmt
    physicalWienerLaw physicalWienerLaw_standard
  have ht : Tendsto rows atTop atTop := rowCount_tendsto (by norm_num : (0 : ℝ) < 1 / 5)
  have hbase := (orbit_and_minimum_of_strong_rows K P .decreasing _ S s
    ((CompactDOVMoment.weak K hdov).comp ht)).2.1
  have hres := weak_of_weak (fun T => M (rows T)) (hr.comp ht) (marks K)
    (marks_continuous K) hbase
  have hc (T : ℝ) := ((M (rows T)).continuous_observe.comp (marks_continuous K)).measurable
  have hdiag : Continuous (fun f : C(K, ℝ) => restrict e (fun _ : Bool => f)) :=
    (continuous_restrict e).comp (continuous_pi fun _ => continuous_id)
  have he : (S.map (f := diagonal) (continuous_id.prodMk
      (continuous_id.prodMk continuous_id)).measurable.aemeasurable).map
      ((continuous_restrict e).comp (marks_continuous K)).measurable.aemeasurable =
        S.map hdiag.measurable.aemeasurable := by
    apply Subtype.ext
    change Measure.map (restrict e ∘ marks K) (Measure.map diagonal (S : Measure C(K, ℝ))) =
      Measure.map (fun f => restrict e (fun _ : Bool => f)) (S : Measure C(K, ℝ))
    have hd : Measurable (diagonal : C(K, ℝ) → Triple K) :=
      (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable
    rw [Measure.map_map ((continuous_restrict e).comp (marks_continuous K)).measurable hd]
    have hfun : (restrict e ∘ marks K) ∘ diagonal = fun f => restrict e (fun _ : Bool => f) := by
      funext f j
      cases j <;> rfl
    rw [hfun]
  rw [he] at hres
  exact hres.congr' (Eventually.of_forall fun T =>
    sampleLaw_map T (three K .decreasing T) _ (hc T))

end Application
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.cubic_locality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_locality

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.center_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms center_bound

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.two_grid_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_grid_RH

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh.two_marked_cubic_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_marked_cubic_weak

end RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh
