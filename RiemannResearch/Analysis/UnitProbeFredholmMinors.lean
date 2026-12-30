import RiemannResearch.Analysis.UnitProbeFredholmEnergy
import RiemannResearch.Analysis.UnitProbeWeightedFredholm
import RiemannResearch.Analysis.UnitProbeTraceJensen
import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.UnitProbeMarkedCells
import RiemannResearch.Analysis.SineWindowClustering
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Finite spectral minors and the ordinary sine law

A coefficientwise spectral approximation is sufficient. The product
formula and the second kernel trace both follow, so neither is needed as
a separate assumption. The spectral approximation itself is explicit.

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint
open VoidAverage

/-- The coefficient of order two gives the actual squared-kernel trace. -/
theorem second_coefficient (s : Finset Center) :
    2 * fredholmTerm s 2 = (∫ x, symbol s x)^2 - sineTraceTwo s := by
  let H (p : ℝ × ℝ) := symbol s p.1 * symbol s p.2
  have hH : Integrable H (volume.prod volume) := (symbol_int s).mul_prod (symbol_int s)
  have hf : weightedGram s 2 = (fun p => H p - crossRow s p) ∘
      (MeasurableEquiv.finTwoArrow (α := ℝ)) := by
    funext z
    change (sineGram z).det * (∏ i, symbol s (z i)) =
      symbol s (z 0) * symbol s (z 1) - symbol s (z 0) * symbol s (z 1) *
        sineSquare (z 0 - z 1)
    rw [Matrix.det_fin_two, Fin.prod_univ_two]
    simp only [sineGram, S, sineSquare, sub_self, mul_zero, Real.sinc_zero]
    rw [show Real.pi * (z 1 - z 0) = -(Real.pi * (z 0 - z 1)) by ring, Real.sinc_neg]
    ring
  have hh : (∫ p, H p ∂volume.prod volume) = (∫ x, symbol s x) ^ 2 := by
    unfold H
    rw [integral_prod_mul, sq]
  have hi : (∫ z, weightedGram s 2 z) = (∫ x, symbol s x)^2 - sineTraceTwo s := by
    rw [hf]
    refine ((volume_preserving_finTwoArrow ℝ).integral_comp' (fun p => H p - crossRow s p)).trans ?_
    change (∫ p, H p - crossRow s p ∂volume.prod volume) = _
    rw [integral_sub hH (cross_int s), hh]
    rfl
  rw [fredholmTerm, hi]
  norm_num [Nat.factorial]
  ring

/-- The nonnegative elementary symmetric polynomial of order k. -/
def exteriorMass (u : ℕ → ℝ) (F : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ t ∈ F.powersetCard k, ∏ i ∈ t, u i

def signedMinor (u : ℕ → ℝ) (F : Finset ℕ) (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * exteriorMass u F k

theorem finite_product_series (u : ℕ → ℝ) (F : Finset ℕ) :
    HasSum (signedMinor u F) (∏ i ∈ F, (1 - u i)) := by
  have he : (∏ i ∈ F, (1 - u i)) =
      ∑ k ∈ Finset.range (F.card + 1), signedMinor u F k := by
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_one_add, Finset.sum_powerset]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [signedMinor, exteriorMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hlt : F.card < k := by simpa using (Nat.le_of_not_gt (mt Finset.mem_range.mpr hk))
  simp [signedMinor, exteriorMass, Finset.powersetCard_eq_empty.mpr hlt]

theorem signedMinor_norm_mono {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (k : ℕ) :
    Monotone (fun F => ‖signedMinor u F k‖) := by
  have h (F : Finset ℕ) : 0 ≤ exteriorMass u F k :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hu i
  intro F G hFG
  simp only [signedMinor, norm_mul, Real.norm_of_nonneg (h _)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powersetCard_mono hFG) (fun _ _ _ => Finset.prod_nonneg fun i _ => hu i))
    (norm_nonneg _)

/-- The elementary symmetric limit suffices to identify the infinite product. -/
theorem product_of_minors (sine : SineProcessExists) (s : Finset Center)
    {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hl : ∀ k, Tendsto (fun F => signedMinor u F k) atTop (𝓝 (fredholmTerm s k))) :
    HasProd (fun i => 1 - u i) (sineTest sine s) := by
  have h : Tendsto (fun F => ∑' k, signedMinor u F k) atTop
      (𝓝 (∑' k, fredholmTerm s k)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun k => ‖fredholmTerm s k‖)
    · exact fredholm_summable s
    · exact hl
    · refine Eventually.of_forall fun F k => ?_
      exact ge_of_tendsto (hl k).norm ((eventually_ge_atTop F).mono fun _ hFG =>
        signedMinor_norm_mono hu k hFG)
  rw [(weighted_fredholm sine s).tsum_eq] at h
  exact h.congr (fun F => (finite_product_series u F).tsum_eq)

end RiemannResearch.Analysis.UnitProbe

end

/-!
# Recovering both spectral identities from finite minors
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open RiemannResearch.Probability.OrderedPalm
open VoidAverage

theorem exteriorMass_insert (u : ℕ → ℝ) {F : Finset ℕ} {j : ℕ}
    (hj : j ∉ F) (k : ℕ) :
    exteriorMass u (insert j F) (k+1) =
      exteriorMass u F (k+1) + u j * exteriorMass u F k := by
  unfold exteriorMass
  rw [Finset.powersetCard_succ_insert hj k, Finset.sum_union,
      Finset.sum_image, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    exact Finset.prod_insert (fun h => hj ((Finset.mem_powersetCard.mp ht).1 h))
  · exact Finset.insert_erase_invOn.2.injOn.mono fun t ht =>
      Finset.notMem_mono (Finset.mem_powersetCard.mp ht).1 hj
  · refine Finset.disjoint_left.mpr fun t ht hg => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    exact hj ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))

theorem finite_second_minor (u : ℕ → ℝ) (F : Finset ℕ) :
    2 * signedMinor u F 2 = (∑ i ∈ F, u i)^2 - ∑ i ∈ F, u i ^ 2 := by
  have hon (A : Finset ℕ) : exteriorMass u A 1 = ∑ i ∈ A, u i := by
    simp [exteriorMass, Finset.powersetCard_one]
  induction F using Finset.induction_on with
  | empty =>
    have h : (∅ : Finset ℕ).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by decide)
    simp [signedMinor, exteriorMass, h]
  | @insert j F hj ih =>
    have he := exteriorMass_insert u hj 1
    rw [hon] at he
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    unfold signedMinor at ih ⊢
    rw [he]
    linear_combination ih

/-- Finite spectral approximations to the integrated Gram determinants.
The input has no dependence on a sine process or a zeta statistic. -/
structure MinorData (s : Finset Center) where
  w : ℕ → ℝ → ℝ
  int : ∀ i, Integrable (w i)
  nonneg : ∀ i x, 0 ≤ w i x
  normalized : ∀ i, (∫ x, w i x) = 1
  resolution : ∀ᵐ x, HasSum (fun i => w i x) 1
  minors : ∀ k, Tendsto (fun F => signedMinor
    (fun i => ∫ x, symbol s x * w i x) F k) atTop (𝓝 (fredholmTerm s k))

namespace MinorData
variable {s : Finset Center} (D : MinorData s)

theorem second : powerTrace s D.w 2 = sineTraceTwo s := by
  let u (i : ℕ) := ∫ x, symbol s x * D.w i x
  have ha : HasSum u (∫ x, symbol s x) :=
    diagonal_hasSum (symbol_int s) (symbol_nonneg s) D.int D.nonneg D.resolution
  have hb : HasSum (fun i => u i ^ 2) (powerTrace s D.w 2) :=
    (compression_power_trace (symbol_int s) (symbol_nonneg s)
      (fun x => (symbol_le s x).trans (cap_lt_one s).le)
      D.int D.nonneg D.normalized D.resolution (by decide : 0 < 2)).1.hasSum
  change Tendsto (fun F : Finset ℕ => ∑ i ∈ F, u i) atTop (𝓝 (∫ x, symbol s x)) at ha
  change Tendsto (fun F : Finset ℕ => ∑ i ∈ F, u i ^ 2) atTop (𝓝 (powerTrace s D.w 2)) at hb
  have ht : Tendsto (fun F : Finset ℕ => 2 * signedMinor u F 2) atTop
      (𝓝 ((∫ x, symbol s x)^2 - powerTrace s D.w 2)) :=
    ((ha.pow 2).sub hb).congr
      (fun F => (finite_second_minor u F).symm)
  have h := tendsto_nhds_unique ht ((D.minors 2).const_mul 2)
  rw [second_coefficient] at h
  linarith

/-- Product and second trace supplied by the same coefficient identities. -/
def toBandData (sine : SineProcessExists) : BandData sine s where
  w := D.w
  int := D.int
  nonneg := D.nonneg
  normalized := D.normalized
  resolution := D.resolution
  second := D.second
  product_eq := product_of_minors sine s
    (fun i => integral_nonneg fun x => mul_nonneg (symbol_nonneg s x) (D.nonneg i x))
    D.minors

include D in
theorem enclosure (sine : SineProcessExists) (hs : s.Nonempty) :
    0 < Real.exp (-(s.card : ℝ)) * (Real.exp (deficitTwo s / 2) - 1) ∧
    Real.exp (-(s.card : ℝ)) * (Real.exp (deficitTwo s / 2) - 1) ≤
      sineTest sine s - baseline s ^ 2 ∧
    sineTest sine s - baseline s ^ 2 ≤
      Real.exp (-(s.card : ℝ)) * (Real.exp ((s.card : ℝ) - moment s 1) - 1) :=
  ⟨mul_pos (Real.exp_pos _) (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (half_pos (deficit_strict hs)))),
    (D.toBandData sine).energy_enclosure⟩

end MinorData
end RiemannResearch.Analysis.UnitProbe

end
