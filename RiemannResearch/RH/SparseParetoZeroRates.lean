import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.HilbertNuclearComparison
import RiemannResearch.Analysis.NuclearSynthesis
import RiemannResearch.Analysis.SquareSummableSynthesis
import RiemannResearch.RH.MellinFrequencyMeasure
import RiemannResearch.RH.SparseParetoMellin
import RiemannResearch.RH.SparseParetoWindowCompression
import RiemannResearch.RH.SparseParetoMellinFredholm
import RiemannResearch.RH.SparseParetoZeroQuadrature
import RiemannResearch.RH.SparseParetoZeroFredholm
import RiemannResearch.RH.SparseParetoZeroSelection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Finiteness
import Lean.Elab.Tactic.Omega
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative sparse Mellin quadrature on positive zeta occurrences

Quantitative companion to the actual-occurrence Fredholm construction at
revision 7304ab0655789627208bfd5373d5980cf279839c. This module proves the
transport and operator estimates with explicit hypotheses.

The finite-height estimates take the uniform RvM remainder as an explicit
hypothesis. SparseParetoZeroCountRates supplies a squared-logarithm
remainder for the actual zeros. Bellotti and Wong, arXiv:2412.15470v2, Theorem 1.1, supply
the paper estimate. The module constructs equal-cell transport. SparseParetoZeroLipschitz supplies a uniform
prefix modulus from first Taylor coefficients. We use the unphased modulus L = 234 in the paper's
normalization, so no unitary change of phase is needed here.
The determinant-to-PGF transfer at the end can be used independently.

## Results and hypotheses

* quantile_exists and empirical_entry construct sorted, multiplicity-aware
  cells and identify the finite block of the mode Gram.
* empirical_rate uses CountBound, PrefixModulus and a Hilbert
  basis for the common L² window. Its cost uses W-infinity. Sections
  4 and 5 give sharper phased and bias estimates on paper.
* determinant_rate, subsetCountPGF_rate, parity_rate and empty_rate take
  SpectralData. Instantiate with ε = q_T + δ_r, M = τ + q_T. The max and
  gap arithmetic is head_spectral_budgets. SparseParetoZeroObservableRates
  also compares the actual finite spectra and passes to the Fredholm limit.
* The sharper published count remainder,
  the numerical derivative estimates, the symmetry gain in tailMass_le,
  and the signed and endpoint-corrected bias expansions are paper results. The count-law
  total variation argument is in the paper only.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.SquareSummableSynthesis
open RiemannResearch.Analysis.HilbertNuclear

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Gram operator of two families of columns in a common Hilbert space. -/
def columnPair (u v : lp (fun _ : ι => H) 2) : Coeff ι →L[ℂ] Coeff ι :=
  (analysis u).comp (synthesis v)

theorem columnPair_single [DecidableEq ι] (u v : lp (fun _ : ι => H) 2) (i j : ι) :
    columnPair u v (lp.single 2 j 1) i = inner ℂ (u i) (v j) := by
  rw [columnPair, ContinuousLinearMap.comp_apply, synthesis_single, analysis_apply]

/-- Only countably many terms have nonzero nuclear cost for any Hilbert basis. -/
theorem columnPair_traceNorm (b : HilbertBasis κ ℂ H)
    (u v : lp (fun _ : ι => H) 2) :
    traceNorm (columnPair u v) ≤ ENNReal.ofReal (‖u‖ * ‖v‖) := by
  obtain ⟨p,q,hs,hc,ht⟩ := product_nuclear_representation u v
    (LinearIsometry.id : H →ₗᵢ[ℂ] H) b
  have he : (analysis u).comp
      ((LinearIsometry.id : H →ₗᵢ[ℂ] H).toContinuousLinearMap.comp (synthesis v)) =
      columnPair u v := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  rw [he] at ht
  let S := Function.support (fun k => ‖p k‖ * ‖q k‖)
  letI : Countable S := hs.countable_support.to_subtype
  have hsub : Function.support (fun k => rankOne (p k) (q k)) ⊆ S := by
    intro k hk
    change rankOne (p k) (q k) ≠ 0 at hk
    change ‖p k‖ * ‖q k‖ ≠ 0
    intro hz
    exact hk (norm_eq_zero.mp (le_antisymm ((rankOne_norm_le _ _).trans_eq hz) (norm_nonneg _)))
  have hcost := (hasSum_subtype_iff_of_support_subset (s:=S) (Set.Subset.refl S)).2 hs.hasSum
  have hsum := (hasSum_subtype_iff_of_support_subset hsub).2 ht
  exact (traceNorm_le_rep (fun i : S => p i.val) (fun i : S => q i.val) hcost hsum).trans
    (ENNReal.ofReal_le_ofReal hc)

/-- No rank factor. The two errors share one column-space realization. -/
theorem columnGram_traceNorm_sub (b : HilbertBasis κ ℂ H)
    (u v : lp (fun _ : ι => H) 2) :
    traceNorm (columnPair u u - columnPair v v) ≤
      ENNReal.ofReal ((‖u‖ + ‖v‖) * ‖u - v‖) := by
  classical
  have he : columnPair u u - columnPair v v =
      columnPair (u - v) u + columnPair v (u - v) := by
    apply ext_single
    intro j
    ext i
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, columnPair_single,
      inner_sub_left, inner_sub_right]
    abel
  rw [he, add_mul, mul_comm ‖u‖ ‖u - v‖, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (traceNorm_add_le _ _).trans
    (add_le_add (columnPair_traceNorm b _ _) (columnPair_traceNorm b _ _))

end RiemannResearch.Analysis.SquareSummableSynthesis

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.Analysis.HilbertNuclear
open RiemannResearch.Analysis.SquareSummableSynthesis
  (columnPair columnPair_single columnGram_traceNorm_sub mask mask_apply mask_norm_le)
open MellinFrequency

abbrev unitBand : Set ℝ := Ioc 0 1
abbrev bandMeasure := frequencyMeasure.restrict unitBand
abbrev Columns := lp (fun _ : ℕ => WindowSpace unitBand) 2

def cdf (T x : ℝ) : ℝ := (Ncount 0 (x * T) : ℝ) / (Ncount 0 T : ℝ)

theorem cdf_eq_copies {T x : ℝ} (hT : 0 < T) (hx : x ≤ 1) :
    cdf T x = (∑ i : Copies T, if copyOrdinate T i / T ≤ x then (1 : ℝ) else 0) /
      (Ncount 0 T : ℝ) := by
  rw [cdf, cumulative_copy_steps (by simpa using mul_le_mul_of_nonneg_right hx hT.le)]
  simp only [div_le_iff₀ hT]

def mainCount (t : ℝ) := t / (2 * Real.pi) * (Real.log t - Real.log (2 * Real.pi) - 1)
def remCount (t : ℝ) := (Ncount 0 t : ℝ) - mainCount t
def drift (T : ℝ) := (T / (2 * Real.pi)) / (Ncount 0 T : ℝ)
def discrepancy (T E : ℝ) := drift T * (Real.exp 1)⁻¹ + 2 * E / (Ncount 0 T : ℝ)

def CountBound (T E : ℝ) : Prop := ∀ t ∈ Icc (0 : ℝ) T, |remCount t| ≤ E

theorem cdf_drift {T x : ℝ} (hT : 0 < T) (hn : 0 < Ncount 0 T) (hx : 0 ≤ x) :
    cdf T x - x = drift T * (x * Real.log x) +
      (remCount (x*T) - x * remCount T) / (Ncount 0 T : ℝ) := by
  have hn' : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hm : mainCount (x*T) = x * mainCount T + T/(2*Real.pi) * (x * Real.log x) := by
    rcases hx.eq_or_lt with rfl | hp
    · simp [mainCount]
    · unfold mainCount
      rw [Real.log_mul hp.ne' hT.ne']
      ring
  unfold cdf drift remCount
  rw [hm]
  field_simp [hn', Real.pi_ne_zero] <;> ring

theorem abs_xlogx {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x * Real.log x| ≤ (Real.exp 1)⁻¹ := by
  rcases hx.1.eq_or_lt with h | hp
  · rw [← h]
    rw [zero_mul, abs_zero]
    positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (Real.exp_pos 1) hp))
  rw [Real.log_inv, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, show x * (Real.exp 1 * x)⁻¹ = (Real.exp 1)⁻¹ by field_simp] at hm
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hx.2))]
  linarith

theorem cdf_discrepancy {T E : ℝ} (hT : 0 < T) (hn : 0 < Ncount 0 T)
    (hE : CountBound T E) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |cdf T x - x| ≤ discrepancy T E := by
  have h1 := hE (x*T) ⟨mul_nonneg hx.1 hT.le, by
    simpa using mul_le_mul_of_nonneg_right hx.2 hT.le⟩
  have h2 := hE T ⟨hT.le, le_rfl⟩
  have ha : 0 ≤ drift T := by unfold drift; positivity
  rw [cdf_drift hT hn hx.1, discrepancy]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (abs_xlogx hx) ha
  · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hx.1]
    have h3 := mul_le_of_le_one_left (abs_nonneg (remCount T)) hx.2
    linarith

/-- Inversion of a CDF bound uses both sides of a possible jump. -/
theorem quantile_displacement {F : ℝ → ℝ} {u q D : ℝ}
    (hu : u ∈ unitBand) (hq : q ∈ Icc (0 : ℝ) 1)
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, |F x - x| ≤ D)
    (hat : u ≤ F q) (hbelow : ∀ x ∈ Icc (0 : ℝ) 1, x < q → F x < u) :
    |q - u| ≤ D := by
  have hD := (abs_nonneg _).trans (hF q hq)
  have hq' := abs_le.mp (hF q hq)
  apply abs_le.mpr
  refine ⟨by linarith, ?_⟩
  by_contra! h
  let y := (u + D + q)/2
  have hy : y ∈ Icc (0 : ℝ) 1 := by
    dsimp [y]
    constructor <;> linarith [hq.2, hu.1]
  have hyl := (abs_le.mp (hF y hy)).1
  have hyu := hbelow y hy (by dsimp [y]; linarith)
  dsimp [y] at hyl
  linarith

/-- Transport interface for the sorted equal cells, including tied ordinates.
The final field specifies pushforward for continuous scalar tests only. -/
structure Quantile (T : ℝ) where
  Q : ℝ → ℝ
  meas : Measurable Q
  rangeQ : ∀ u ∈ unitBand, Q u ∈ Icc (0 : ℝ) 1
  lower : ∀ u ∈ unitBand, u ≤ cdf T (Q u)
  below : ∀ u ∈ unitBand, ∀ x ∈ Icc (0 : ℝ) 1, x < Q u → cdf T x < u
  law : ∀ f : ℝ → ℂ, Continuous f →
    (∫ u, f (Q u) ∂bandMeasure) = quadrature T f

/-- The 2π accounts for the unscaled repository feature on angular measure. -/
def PrefixModulus (L : ℝ) : Prop :=
  ∀ r : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    (∑ k ∈ Finset.range r, ‖feature k x - feature k y‖ ^ 2) ≤
      (2 * Real.pi) * (L * |x-y|) ^ 2

theorem displacement {T E : ℝ} (q : Quantile T) (hT : 0 < T)
    (hn : 0 < Ncount 0 T) (he : CountBound T E) (u : ℝ) (hu : u ∈ unitBand) :
    |q.Q u - u| ≤ discrepancy T E :=
  quantile_displacement hu (q.rangeQ u hu) (cdf_discrepancy hT hn he)
    (q.lower u hu) (q.below u hu)

private theorem band_finite : IsFiniteMeasure bandMeasure := by
  apply isFiniteMeasure_restrict.2
  simp only [frequencyMeasure, unitBand, Measure.smul_apply, smul_eq_mul, Real.volume_Ioc]
  finiteness

private theorem band_const (x : ℝ) :
    (∫ _u, (2 * Real.pi) * x ∂bandMeasure) = x := by
  change (∫ _u in Ioc (0 : ℝ) 1, (2 * Real.pi) * x ∂frequencyMeasure) = x
  simp only [setIntegral_const, measureReal_def, frequencyMeasure, Measure.smul_apply,
    smul_eq_mul, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*Real.pi))]
  field_simp [Real.pi_ne_zero]

variable {T : ℝ}

/-! ## Sorted equal cells on the actual label type -/

private def cell {n : ℕ} (i : Fin n) : Set ℝ :=
  Ioc ((i.val : ℝ) / n) (((i.val : ℝ) + 1) / n)

private theorem cell_iff {n : ℕ} (hn : 0 < (n : ℝ)) (i : Fin n) (u : ℝ) :
    u ∈ cell i ↔ ⌈u * n⌉₊ = i.val + 1 := by
  rw [cell, mem_Ioc, div_lt_iff₀ hn, le_div_iff₀ hn, ← Nat.lt_ceil,
    ← Nat.cast_succ, ← Nat.ceil_le]
  omega

private theorem cell_cover {n : ℕ} (hn : 0 < (n : ℝ)) {u : ℝ} (hu : u ∈ unitBand) :
    ∃ i : Fin n, u ∈ cell i := by
  have hlo : 0 < ⌈u * (n : ℝ)⌉₊ := Nat.lt_ceil.mpr (by
    simpa only [Nat.cast_zero] using mul_pos hu.1 hn)
  have hhi : ⌈u * (n : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr
    (mul_le_of_le_one_left hn.le hu.2)
  refine ⟨⟨⌈u * (n : ℝ)⌉₊ - 1, by omega⟩, (cell_iff hn _ _).mpr ?_⟩
  change ⌈u * (n : ℝ)⌉₊ = ⌈u * (n : ℝ)⌉₊ - 1 + 1
  omega

private theorem cell_mass {n : ℕ} (hn : 0 < (n : ℝ)) (i : Fin n) :
    bandMeasure.real (cell i) = 1/(2*Real.pi) * (n : ℝ)⁻¹ := by
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hsub : cell i ⊆ unitBand := by
    intro x hx
    exact ⟨lt_of_le_of_lt (by positivity : 0 ≤ (i.val : ℝ) / n) hx.1,
      hx.2.trans ((div_le_one hn).mpr hi)⟩
  have hmeas : MeasurableSet (cell i) := measurableSet_Ioc
  rw [measureReal_def, bandMeasure, Measure.restrict_apply hmeas, inter_eq_left.mpr hsub,
    frequencyMeasure, Measure.smul_apply, smul_eq_mul, cell, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*Real.pi)),
    show ((i.val : ℝ) + 1) / n - (i.val : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ by ring,
    ENNReal.toReal_ofReal (by positivity)]

private def onCells {n : ℕ} {E : Type*} [AddCommMonoid E] (x : Fin n → E) (u : ℝ) :=
  ∑ i : Fin n, (cell i).indicator (fun _ => x i) u

private theorem onCells_eq {n : ℕ} (hn : 0 < (n : ℝ)) {E : Type*} [AddCommMonoid E]
    (x : Fin n → E) {u : ℝ} {i : Fin n} (hi : u ∈ cell i) : onCells x u = x i := by
  unfold onCells
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    have hj : u ∉ cell j := by
      intro hu
      have he := ((cell_iff hn i _).mp hi).symm.trans ((cell_iff hn j _).mp hu)
      exact hji (Fin.ext (Nat.succ.inj he.symm))
    simp [hj]
  · simp

private theorem cells_integral {n : ℕ} (hn : 0 < (n : ℝ)) (x : Fin n → ℝ) (f : ℝ → ℂ) :
    (∫ u, f (onCells x u) ∂bandMeasure) =
      (1 / (2 * Real.pi) : ℝ) • ((n : ℝ)⁻¹ • ∑ i, f (x i)) := by
  let := band_finite
  let g := fun i : Fin n => (cell i).indicator (fun _ : ℝ => f (x i))
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (g i) bandMeasure :=
    (integrable_const _).indicator measurableSet_Ioc
  calc
    _ = ∫ u, ∑ i : Fin n, g i u ∂bandMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := frequencyMeasure)
        (measurableSet_Ioc : MeasurableSet unitBand)] with u hu
      obtain ⟨i,hi'⟩ := cell_cover hn hu
      change f (onCells x u) = onCells (fun j => f (x j)) u
      rw [onCells_eq hn x hi', onCells_eq hn _ hi']
    _ = _ := by
      rw [integral_finsetSum _ hi, ← mul_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [g]
      have hmeas : MeasurableSet (cell i) := measurableSet_Ioc
      rw [integral_indicator_const _ hmeas, cell_mass hn i]

/-- Equal-mass transport of the actual copies. The ordered tuple sorts labels,
so distinct copies with the same height are retained. -/
theorem quantile_exists {T : ℝ} (hT : 0 < T) (hN : 0 < Ncount 0 T) :
    Nonempty (Quantile T) := by
  classical
  let n := Ncount 0 T
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hN
  let raw : Copies T → ℝ := fun i => copyOrdinate T i / T
  let e : Fin n ≃ Copies T := (Fintype.equivFinOfCardEq (card_copies T)).symm
  let σ : Fin n ≃ Copies T := (Tuple.sort (raw ∘ e)).trans e
  let x := raw ∘ σ
  have hx : Monotone x := Tuple.monotone_sort (raw ∘ e)
  have hr (i : Fin n) : x i ∈ Icc (0 : ℝ) 1 := by
    have hh := mem_cutoff.mp (σ i).1.property
    exact ⟨div_nonneg hh.2.1.le hT.le, (div_le_one hT).mpr hh.2.2⟩
  have hinv (u : ℝ) (hu : u ∈ unitBand) (y : ℝ) (hy : y ≤ 1) :
      u ≤ cdf T y ↔ onCells x u ≤ y := by
    obtain ⟨i,hi⟩ := cell_cover hn hu
    let k := (Finset.univ.filter fun j => x j ≤ y).card
    have hf : cdf T y = (k : ℝ) / n := by
      rw [cdf_eq_copies hT hy, ← Equiv.sum_comp σ (fun c => if raw c ≤ y then (1 : ℝ) else 0)]
      change (∑ j, if x j ≤ y then (1 : ℝ) else 0) / (n : ℝ) = _
      rw [Finset.sum_boole]
    have hj : i.val < k ↔ x i ≤ y :=
      Tuple.lt_card_le_iff_apply_le_of_monotone hx
    rw [hf, onCells_eq hn x hi, ← hj]
    constructor
    · intro h
      exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp (hi.1.trans_le h)
    · intro h
      exact hi.2.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt h) hn.le)
  have hrange (u : ℝ) (hu : u ∈ unitBand) : onCells x u ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨i,hi⟩ := cell_cover hn hu
    rw [onCells_eq hn x hi]
    exact hr i
  refine ⟨⟨onCells x, ?_, hrange, ?_, ?_, ?_⟩⟩
  · unfold onCells
    exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator
      (measurableSet_Ioc : MeasurableSet (cell i)))
  · intro u hu
    exact (hinv u hu _ (hrange u hu).2).mpr le_rfl
  · intro u hu y hy hyq
    exact lt_of_not_ge (fun h => (not_le.mpr hyq) ((hinv u hu y hy.2).mp h))
  · intro f _hf
    rw [cells_integral hn x f]
    have he : (∑ i, f (x i)) = ∑ i : Copies T, f (raw i) :=
      Equiv.sum_comp σ (fun c => f (raw c))
    rw [he] <;> rfl

private theorem pulled_mem (q : Quantile T) (k : ℕ) :
    MemLp (fun x => feature k (q.Q x)) 2 bandMeasure := by
  let := band_finite
  have hc : Continuous (feature k) := modeFeature_continuous (index k)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
    hc.norm.continuousOn
  refine MemLp.of_bound (hc.measurable.comp q.meas).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := frequencyMeasure)
    (measurableSet_Ioc : MeasurableSet unitBand)] with x hx
  exact hC ⟨q.Q x, q.rangeQ x hx, rfl⟩

def pulled (q : Quantile T) (k : ℕ) : WindowSpace unitBand :=
  (pulled_mem q k).toLp (fun x => feature k (q.Q x))

theorem pulled_ae (q : Quantile T) (k : ℕ) :
    (pulled q k : ℝ → ℂ) =ᵐ[bandMeasure] fun x => feature k (q.Q x) :=
  (pulled_mem q k).coeFn_toLp

def allColumns : Columns :=
  ⟨column unitBand, (memℓp_gen_iff (by norm_num)).2 (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, column_sq] using
      mass_summable unitWindow_subset_box)⟩

def standard (r : ℕ) : Columns := mask (Iio r) allColumns

def sampled (q : Quantile T) (r : ℕ) : Columns :=
  ⟨fun k => if k < r then pulled q k else 0, (memℓp_gen_iff (by norm_num)).2 (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply summable_of_ne_finset_zero (s := Finset.range r)
    intro k hk
    simp [if_neg (mt Finset.mem_range.mpr hk)])⟩

theorem standard_apply (r k : ℕ) :
    standard r k = if k < r then column unitBand k else 0 := by
  classical
  by_cases hk : k < r <;> simp [standard, mask_apply, hk, allColumns]

theorem sampled_apply (q : Quantile T) (r k : ℕ) :
    sampled q r k = if k < r then pulled q k else 0 := rfl

/-- Equality to the concrete finite matrix on retained coordinates. -/
theorem sampled_entry (q : Quantile T) (r : ℕ) (i j : Fin r) :
    columnPair (sampled q r) (sampled q r) (lp.single 2 j.val 1) i.val =
      occurrenceGram r T 1 i j := by
  rw [columnPair_single, sampled_apply, if_pos i.isLt, sampled_apply, if_pos j.isLt]
  let f : ℝ → ℂ := fun x => conj (feature i.val x) * feature j.val x
  have hc (k : ℕ) : Continuous (feature k) := modeFeature_continuous (index k)
  have hf : Continuous f :=
    (Complex.continuous_conj.comp (hc i.val)).mul (hc j.val)
  calc
    _ = ∫ x, f (q.Q x) ∂bandMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [pulled_ae q i.val, pulled_ae q j.val] with x hi hj
      rw [hi, hj]
      simp [f, RCLike.inner_apply, mul_comm]
    _ = quadrature T f := q.law f hf
    _ = _ := by simp [occurrenceGram, quadrature, f]

private theorem l2_sq (v : WindowSpace unitBand) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂bandMeasure := by
  have h := L2.inner_def (𝕜 := ℂ) v v
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

private theorem delta_sq (q : Quantile T) (k : ℕ) :
    ‖pulled q k - column unitBand k‖ ^ 2 =
      ∫ x, ‖feature k (q.Q x) - feature k x‖ ^ 2 ∂bandMeasure := by
  rw [l2_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (pulled q k) (column unitBand k), pulled_ae q k,
    column_ae unitBand k] with x hs hq hc
  rw [hs, Pi.sub_apply, hq, hc]

/-- Integrate a rank-independent vector modulus before taking the matrix norm. -/
theorem sampled_cost (q : Quantile T) (r : ℕ) {L D : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ D)
    (hm : PrefixModulus L) (hQ : ∀ u ∈ unitBand, |q.Q u - u| ≤ D) :
    ‖sampled q r - standard r‖ ≤ L * D := by
  let := band_finite
  let f : ℕ → ℝ → ℝ := fun k x => ‖feature k (q.Q x) - feature k x‖ ^ 2
  have hi (k : ℕ) (_hk : k ∈ Finset.range r) : Integrable (f k) bandMeasure := by
    have hs := (pulled_mem q k).sub ((modeFeature_memLp (index k)).restrict unitBand)
    exact (memLp_two_iff_integrable_sq_norm hs.1).mp hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hl hd)).mp
  rw [RiemannResearch.Analysis.SquareSummableSynthesis.norm_sq]
  calc
    _ = ∑ k ∈ Finset.range r, ‖(sampled q r - standard r) k‖ ^ 2 := by
      apply tsum_eq_sum
      intro k hk
      have hkr : ¬ k < r := mt Finset.mem_range.mpr hk
      simp [lp.coeFn_sub, sampled_apply, standard_apply, hkr]
    _ = ∑ k ∈ Finset.range r, ∫ x, f k x ∂bandMeasure := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkr := Finset.mem_range.mp hk
      rw [lp.coeFn_sub, Pi.sub_apply, sampled_apply, standard_apply, if_pos hkr, if_pos hkr]
      exact delta_sq q k
    _ = ∫ x, ∑ k ∈ Finset.range r, f k x ∂bandMeasure :=
      (integral_finsetSum _ hi).symm
    _ ≤ ∫ _x, (2 * Real.pi) * (L * D) ^ 2 ∂bandMeasure := by
      apply integral_mono_ae (integrable_finsetSum _ hi) (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := frequencyMeasure)
        (measurableSet_Ioc : MeasurableSet unitBand)] with x hx
      refine (hm r (q.Q x) (q.rangeQ x hx) x ⟨hx.1.le,hx.2⟩).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg hl (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hQ x hx) hl) 2)
        (by positivity)
    _ = _ := band_const _

def tailMass (r : ℕ) : ℝ := ∑' k, mass unitBand (k+r)

theorem allColumns_sq : ‖allColumns‖ ^ 2 = ∑' k, mass unitBand k := by
  rw [RiemannResearch.Analysis.SquareSummableSynthesis.norm_sq]
  exact tsum_congr fun k => column_sq unitBand k

theorem omitted_sq (r : ℕ) : ‖standard r - allColumns‖ ^ 2 = tailMass r := by
  let f : ℕ → ℝ := fun k => ‖(standard r - allColumns) k‖ ^ 2
  have hs : Summable f :=
    RiemannResearch.Analysis.SquareSummableSynthesis.summable_sq (standard r - allColumns)
  have hz : ∑ k ∈ Finset.range r, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    change ‖standard r k - column unitBand k‖ ^ 2 = 0
    rw [standard_apply, if_pos (Finset.mem_range.mp hk), sub_self, norm_zero]
    norm_num
  rw [RiemannResearch.Analysis.SquareSummableSynthesis.norm_sq]
  change (∑' k, f k) = _
  rw [← hs.sum_add_tsum_nat_add r, hz, zero_add]
  unfold tailMass
  apply tsum_congr
  intro k
  change ‖standard r (k+r) - column unitBand (k+r)‖ ^ 2 = _
  rw [standard_apply, if_neg (not_lt.mpr (Nat.le_add_left r k)), zero_sub, norm_neg, column_sq]

/-- The positive window tail uses the mass itself. -/
theorem window_tail (r : ℕ) :
    traceNorm (compression unitBand - head unitBand r) = ENNReal.ofReal (tailMass r) :=
  compression_tail_traceNorm_eq_mass unitWindow_subset_box r

/-- This fallback uses the existing geometric estimate. Symmetry improves it
by a factor of two in the manuscript. -/
theorem tailMass_le {r : ℕ} (hr : 1 ≤ r) : tailMass r ≤ 2 * (1/2 : ℝ) ^ r :=
  (mass_tail unitWindow_subset_box hr).2

variable {κ : Type*}

theorem sameRank_cost (basis : HilbertBasis κ ℂ (WindowSpace unitBand))
    (q : Quantile T) (r : ℕ) {d : ℝ} (hc : ‖sampled q r - standard r‖ ≤ d) :
    traceNorm (columnPair (sampled q r) (sampled q r) -
      columnPair (standard r) (standard r)) ≤
      ENNReal.ofReal ((2 * ‖standard r‖ + d) * d) := by
  refine (columnGram_traceNorm_sub basis _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hd := (norm_nonneg _).trans hc
  have h1 : ‖sampled q r‖ ≤ d + ‖standard r‖ := by
    calc
      _ = ‖(sampled q r - standard r) + standard r‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hc le_rfl)
  exact mul_le_mul (by linarith) hc (norm_nonneg _) (by positivity)

/-- In mode coordinates there are also mixed blocks. -/
theorem mode_tail (basis : HilbertBasis κ ℂ (WindowSpace unitBand)) (r : ℕ) :
    traceNorm (columnPair (standard r) (standard r) - columnPair allColumns allColumns) ≤
      ENNReal.ofReal (2 * ‖allColumns‖ * Real.sqrt (tailMass r)) := by
  refine (columnGram_traceNorm_sub basis _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← omitted_sq, Real.sqrt_sq (norm_nonneg _)]
  have hu : ‖standard r‖ ≤ ‖allColumns‖ := mask_norm_le _ _
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- A fully specified conditional trace-norm bound for the operator whose
finite matrix is occurrenceGram. No determinant estimate enters this proof. -/
theorem occurrenceGram_rate (basis : HilbertBasis κ ℂ (WindowSpace unitBand))
    (q : Quantile T) (r : ℕ) {E L : ℝ} (hT : 0 < T) (hn : 0 < Ncount 0 T)
    (he : CountBound T E) (hl : 0 ≤ L) (hm : PrefixModulus L) :
    let d := L * discrepancy T E
    traceNorm (columnPair (sampled q r) (sampled q r) - columnPair allColumns allColumns) ≤
      ENNReal.ofReal ((2 * ‖standard r‖ + d) * d +
        2 * ‖allColumns‖ * Real.sqrt (tailMass r)) := by
  have hd : 0 ≤ discrepancy T E := (abs_nonneg _).trans
    (cdf_discrepancy hT hn he 0 ⟨le_rfl,zero_le_one⟩)
  have hc := sampled_cost q r hl hd hm (displacement q hT hn he)
  change _ ≤ ENNReal.ofReal ((2 * ‖standard r‖ + L * discrepancy T E) * (L * discrepancy T E) +
    2 * ‖allColumns‖ * Real.sqrt (tailMass r))
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (traceNorm_triangle _ (columnPair (standard r) (standard r)) _).trans
    (add_le_add (sameRank_cost basis q r hc) (mode_tail basis r))

/-- A single operator for the sampled Gram with no transport input. -/
def empirical (T : ℝ) (hT : 0 < T) (hn : 0 < Ncount 0 T) (r : ℕ) :
    CoeffSpace →L[ℂ] CoeffSpace :=
  let q := Classical.choice (quantile_exists hT hn)
  columnPair (sampled q r) (sampled q r)

theorem empirical_entry (hT : 0 < T) (hn : 0 < Ncount 0 T) (r : ℕ) (i j : Fin r) :
    empirical T hT hn r (lp.single 2 j.val 1) i.val = occurrenceGram r T 1 i j :=
  sampled_entry (Classical.choice (quantile_exists hT hn)) r i j

theorem empirical_rate (basis : HilbertBasis κ ℂ (WindowSpace unitBand))
    (r : ℕ) {E L : ℝ} (hT : 0 < T) (hn : 0 < Ncount 0 T)
    (he : CountBound T E) (hl : 0 ≤ L) (hm : PrefixModulus L) :
    let d := L * discrepancy T E
    traceNorm (empirical T hT hn r - columnPair allColumns allColumns) ≤
      ENNReal.ofReal ((2 * ‖standard r‖ + d) * d +
        2 * ‖allColumns‖ * Real.sqrt (tailMass r)) :=
  occurrenceGram_rate basis (Classical.choice (quantile_exists hT hn)) r hT hn he hl hm

/-! ## Determinantal observables

Two routes are kept separate. A finite prefix estimate gives a directly
usable error via the repository Fredholm series. The factorwise bound below
uses a spectral matching and gives the sharper unit-disc PGF constant. -/

def fredholmTail (r : ℕ) (w : ℂ) : ℝ :=
  (‖w‖ * Real.exp (‖w‖ * ∑' i, mass unitBand i)) * (2 * (1/2 : ℝ)^r)

theorem determinant_transfer {r : ℕ} (hr : 1 ≤ r) (w : ℂ) {e : ℝ}
    (hp : ‖occurrenceDet r T w 1 - prefixPolynomial unitBand w r‖ ≤ e) :
    ‖occurrenceDet r T w 1 - localFredholm unitBand w‖ ≤ e + fredholmTail r w := by
  have he := localFredholm_error unitWindow_subset_box hr w
  rw [norm_sub_rev] at he
  have h := norm_add_le (occurrenceDet r T w 1 - prefixPolynomial unitBand w r)
    (prefixPolynomial unitBand w r - localFredholm unitBand w)
  rw [sub_add_sub_cancel] at h
  exact h.trans (add_le_add hp he)

private theorem probability_real (r : ℕ) (T : ℝ) (s : Finset (Copies T)) :
    (occurrenceSubsetLaw r T s).toReal = labelProbability r T s := by
  change (ENNReal.ofReal (labelProbability r T s)).toReal = _
  exact ENNReal.toReal_ofReal (labelProbability_nonneg r T s)

theorem selection_norm_le_one (r : ℕ) (T : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖subsetCountPGF r T z‖ ≤ 1 := by
  unfold subsetCountPGF
  refine (_root_.norm_sum_le _ _).trans ?_
  rw [← sum_labelProbability r T]
  apply Finset.sum_le_sum
  intro s _
  rw [norm_mul, norm_pow, probability_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (labelProbability_nonneg r T s)]
  exact mul_le_of_le_one_left (labelProbability_nonneg r T s)
    (pow_le_one₀ (norm_nonneg _) hz)

theorem selection_zero (r : ℕ) (T : ℝ) :
    subsetCountPGF r T 0 = ((occurrenceSubsetLaw r T ∅).toReal : ℂ) := by
  classical
  unfold subsetCountPGF
  rw [Finset.sum_eq_single (∅ : Finset (Copies T))]
  · simp
  · intro s _ hs
    simp [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs))]
  · simp

/-- Recover the normalizer from the public identity at zero. -/
theorem one_le_positive_det (r : ℕ) (T : ℝ) : 1 ≤ ‖occurrenceDet r T 1 1‖ := by
  classical
  have h := selection_zero r T
  rw [subsetCountPGF_eq, probability_real, labelProbability,
    show labelWeight r T ∅ = 1 by simp [labelWeight],
    show occurrenceDet r T 0 1 = 1 by simp [occurrenceDet],
    Complex.ofReal_div, Complex.ofReal_one, one_div, one_div] at h
  have he : occurrenceDet r T 1 1 = (labelNormalizer r T : ℂ) := inv_injective h
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact (one_le_labelNormalizer r T).trans (le_abs_self _)

theorem one_le_positive_fredholm : 1 ≤ ‖localFredholm unitBand 1‖ := by
  have hr : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  apply ge_of_tendsto (occurrenceDet_tendsto_fredholm hr 1).norm
  exact Eventually.of_forall (fun t => one_le_positive_det _ t)

/-- Unit-disc transfer without doubling the exponent from a ratio bound. -/
theorem selection_transfer (r : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) {ez e1 : ℝ}
    (ha : ‖occurrenceDet r T z 1 - localFredholm unitBand z‖ ≤ ez)
    (hb : ‖occurrenceDet r T 1 1 - localFredholm unitBand 1‖ ≤ e1) :
    ‖subsetCountPGF r T z - localFredholm unitBand z / localFredholm unitBand 1‖ ≤
      ez + e1 := by
  let P := subsetCountPGF r T z
  let A := occurrenceDet r T z 1
  let B := occurrenceDet r T 1 1
  let C := localFredholm unitBand z
  let D := localFredholm unitBand 1
  have hB : B ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (one_le_positive_det r T))
  have hD : 1 ≤ ‖D‖ := one_le_positive_fredholm
  have hD0 : D ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hD)
  have hp : P * B = A := by
    change subsetCountPGF r T z * B = A
    rw [subsetCountPGF_eq]
    exact div_mul_cancel₀ _ hB
  have hP : ‖P‖ ≤ 1 := selection_norm_le_one _ _ hz
  have he : (P - C/D) * D = A - C + P * (D - B) := by
    rw [sub_mul, div_mul_cancel₀ _ hD0, mul_sub, hp]
    ring
  calc
    ‖P - C/D‖ ≤ ‖(P - C/D) * D‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) hD
    _ ≤ ez + e1 := by
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ha ?_)
      rw [norm_mul, norm_sub_rev D B]
      exact (mul_le_of_le_one_left (norm_nonneg _) hP).trans hb

theorem parity_transfer (r : ℕ) {em e1 : ℝ}
    (hm : ‖occurrenceDet r T (-1) 1 - localFredholm unitBand (-1)‖ ≤ em)
    (hp : ‖occurrenceDet r T 1 1 - localFredholm unitBand 1‖ ≤ e1) :
    ‖subsetCountPGF r T (-1) - localFredholm unitBand (-1) /
      localFredholm unitBand 1‖ ≤ em + e1 :=
  selection_transfer r (by simp) hm hp

theorem empty_transfer (r : ℕ) {e1 : ℝ}
    (hp : ‖occurrenceDet r T 1 1 - localFredholm unitBand 1‖ ≤ e1) :
    ‖((occurrenceSubsetLaw r T ∅).toReal : ℂ) - (localFredholm unitBand 1)⁻¹‖ ≤ e1 := by
  have hr : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hF : localFredholm unitBand 0 = 1 := tendsto_nhds_unique
    (occurrenceDet_tendsto_fredholm hr 0) (by simpa [occurrenceDet] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1)))
  have h0 : ‖occurrenceDet r T 0 1 - localFredholm unitBand 0‖ ≤ 0 := by
    simp [hF, occurrenceDet]
  simpa only [selection_zero, hF, one_div, zero_add] using
    selection_transfer r (by simp) h0 hp

/-! ## Product estimates for the matched eigenvalues of Section 6

The finite set bounds below are consequences of the min-max comparison
from the paper. In particular, the majorant uses the coordinatewise maximum
of the two spectra, so there is no factor of two in the exponential.
-/

def linFactor (z : ℂ) (x : ℝ) : ℂ := 1 + z * (x : ℂ)
def selFactor (z : ℂ) (x : ℝ) : ℂ := linFactor z x / linFactor 1 x

/-- Passing from same-rank comparison to the full spectrum. Here c is the
spectrum of the retained continuum window. The positive omitted operator
gives c ≤ b term by term. This also controls the common exponential budget. -/
theorem head_spectral_budgets (a b c : ℕ → ℝ) (s : Finset ℕ)
    {q δ τ : ℝ} (hc : ∀ i, c i ≤ b i)
    (hs : (∑ i ∈ s, |a i - c i|) ≤ q)
    (ht : (∑ i ∈ s, (b i - c i)) ≤ δ)
    (hb : (∑ i ∈ s, b i) ≤ τ) :
    (∑ i ∈ s, |a i - b i|) ≤ q + δ ∧
      (∑ i ∈ s, max (a i) (b i)) ≤ τ + q := by
  constructor
  · refine le_trans ?_ (add_le_add hs ht)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply abs_le.mpr
    constructor <;> linarith [hc i, le_abs_self (a i - c i), neg_le_abs (a i - c i)]
  · refine le_trans ?_ (add_le_add hb hs)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact max_le (by linarith [hc i, le_abs_self (a i - c i)])
      (le_add_of_nonneg_right (abs_nonneg _))


structure SpectralData (T : ℝ) (r : ℕ) (ε M : ℝ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ i, 0 ≤ b i
  gap : ∀ s : Finset ℕ, (∑ i ∈ s, |a i - b i|) ≤ ε
  mass : ∀ s : Finset ℕ, (∑ i ∈ s, max (a i) (b i)) ≤ M
  empirical_prod : ∀ z : ℂ, Tendsto (fun s : Finset ℕ => ∏ i ∈ s, linFactor z (a i))
    atTop (𝓝 (occurrenceDet r T z 1))
  window_prod : ∀ z : ℂ, Tendsto (fun s : Finset ℕ => ∏ i ∈ s, linFactor z (b i))
    atTop (𝓝 (localFredholm unitBand z))

private theorem product_change {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℂ) (d t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hf : ∀ i, ‖f i‖ ≤ Real.exp (t i))
    (hg : ∀ i, ‖g i‖ ≤ Real.exp (t i)) (hfg : ∀ i, ‖f i - g i‖ ≤ d i) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (∑ i ∈ s, d i) * Real.exp (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let A := ∏ j ∈ s, f j
    let B := ∏ j ∈ s, g j
    have ha : ‖A‖ ≤ Real.exp (∑ j ∈ s, t j) := by
      unfold A
      rw [norm_prod, Real.exp_sum]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hf j)
    have hd : 0 ≤ d i := (norm_nonneg _).trans (hfg i)
    have he : f i * A - g i * B = (f i - g i) * A + g i * (A - B) := by ring
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.sum_insert hi, Real.exp_add, add_mul]
    change ‖f i * A - g i * B‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (hfg i) (ha.trans (le_mul_of_one_le_left
        (Real.exp_pos _).le (Real.one_le_exp (ht i)))) (norm_nonneg _) hd
    · rw [norm_mul]
      exact (mul_le_mul (hg i) ih (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

private theorem matched_product {r : ℕ} {ε M : ℝ} (s : SpectralData T r ε M)
    (F : ℝ → ℂ) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hF : ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ Real.exp (C*x))
    (hL : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ‖F x - F y‖ ≤ K * |x-y|)
    {A B : ℂ}
    (ha : Tendsto (fun S : Finset ℕ => ∏ i ∈ S, F (s.a i)) atTop (𝓝 A))
    (hb : Tendsto (fun S : Finset ℕ => ∏ i ∈ S, F (s.b i)) atTop (𝓝 B)) :
    ‖A-B‖ ≤ K * Real.exp (C*M) * ε := by
  apply le_of_tendsto (ha.sub hb).norm
  refine Eventually.of_forall fun S => ?_
  have h := product_change S (fun i => F (s.a i)) (fun i => F (s.b i))
    (fun i => K * |s.a i - s.b i|) (fun i => C * max (s.a i) (s.b i))
    (fun i => mul_nonneg hC ((s.ha i).trans (le_max_left _ _)))
    (fun i => (hF _ (s.ha i)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)))
    (fun i => (hF _ (s.hb i)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hC)))
    (fun i => hL _ _ (s.ha i) (s.hb i))
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have he : 0 ≤ ε := by simpa using s.gap ∅
  exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (s.gap S) hK)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (s.mass S) hC))
    (Real.exp_pos _).le (mul_nonneg hK he)).trans_eq (by ring))

private theorem lin_norm (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖linFactor z x‖ ≤ 1 + ‖z‖ * x := by
  simpa only [linFactor, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx] using norm_add_le (1 : ℂ) (z * (x : ℂ))

theorem determinant_rate {r : ℕ} {ε M : ℝ} (s : SpectralData T r ε M) (w : ℂ) :
    ‖occurrenceDet r T w 1 - localFredholm unitBand w‖ ≤
      ‖w‖ * Real.exp (‖w‖ * M) * ε := by
  refine matched_product s (linFactor w) (norm_nonneg w) (norm_nonneg w)
    ?_ ?_ (s.empirical_prod w) (s.window_prod w)
  · intro x hx
    exact (lin_norm w hx).trans (by linarith [Real.add_one_le_exp (‖w‖ * x)])
  · intro x y _ _
    have e : linFactor w x - linFactor w y = w * ((x-y : ℝ) : ℂ) := by
      unfold linFactor
      rw [Complex.ofReal_sub]
      ring
    exact le_of_eq (by rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs])

private theorem base_factor {x : ℝ} (hx : 0 ≤ x) :
    ‖linFactor 1 x‖ = 1 + x := by
  have he : linFactor 1 x = ((1 + x : ℝ) : ℂ) := by simp [linFactor]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1+x)]

private theorem sel_norm (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖selFactor z x‖ ≤ Real.exp (max (‖z‖-1) 0 * x) := by
  let C := max (‖z‖-1) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hle : ‖z‖-1 ≤ C := le_max_left _ _
  rw [selFactor, norm_div, base_factor hx, div_le_iff₀ (by linarith : 0 < 1+x)]
  refine (lin_norm z hx).trans ?_
  calc
    _ ≤ (C*x + 1) * (1+x) := by
      nlinarith [mul_le_mul_of_nonneg_right hle hx, mul_nonneg hC (sq_nonneg x)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith)

private theorem sel_difference (z : ℂ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖selFactor z x - selFactor z y‖ ≤ ‖z-1‖ * |x-y| := by
  have h0 {t : ℝ} (ht : 0 ≤ t) : linFactor 1 t ≠ 0 := by
    apply norm_pos_iff.mp
    rw [base_factor ht]
    linarith
  have he : selFactor z x - selFactor z y =
      (z-1) * ((x-y : ℝ) : ℂ) / (linFactor 1 x * linFactor 1 y) := by
    rw [selFactor, selFactor, div_sub_div _ _ (h0 hx) (h0 hy), Complex.ofReal_sub]
    unfold linFactor
    ring
  rw [he, norm_div, norm_mul, norm_mul, base_factor hx, base_factor hy,
    Complex.norm_real, Real.norm_eq_abs]
  exact div_le_self (by positivity) (by nlinarith [mul_nonneg hx hy])

/-- Finite ordered spectra give simultaneous determinant and selection PGF
bounds. The unit-disc constant vanishes exactly at one. -/
theorem finite_spectral_factors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {ε M : ℝ}
    (hg : (∑ i, |a i-b i|) ≤ ε) (hm : (∑ i, max (a i) (b i)) ≤ M) (z : ℂ) :
    ‖(∏ i, linFactor z (a i)) - ∏ i, linFactor z (b i)‖ ≤
        ‖z‖ * Real.exp (‖z‖*M) * ε ∧
      (‖z‖ ≤ 1 → ‖(∏ i, selFactor z (a i)) - ∏ i, selFactor z (b i)‖ ≤ ‖z-1‖*ε) := by
  have hnon i : 0 ≤ max (a i) (b i) := (ha i).trans (le_max_left _ _)
  have heps : 0 ≤ ε := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans hg
  constructor
  · have hn (i : ι) (x : ℝ) (hx : 0 ≤ x) (h : x ≤ max (a i) (b i)) :
        ‖linFactor z x‖ ≤ Real.exp (‖z‖ * max (a i) (b i)) := by
      refine (lin_norm z hx).trans ?_
      have H := Real.add_one_le_exp (‖z‖ * max (a i) (b i))
      linarith [mul_le_mul_of_nonneg_left h (norm_nonneg z)]
    have hdiff i : ‖linFactor z (a i) - linFactor z (b i)‖ ≤ ‖z‖*|a i-b i| := by
      have hh : linFactor z (a i) - linFactor z (b i) = z*((a i-b i : ℝ) : ℂ) := by
        simp only [linFactor,Complex.ofReal_sub]
        ring
      rw [hh,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have H := product_change Finset.univ (fun i => linFactor z (a i))
      (fun i => linFactor z (b i)) (fun i => ‖z‖*|a i-b i|)
      (fun i => ‖z‖ * max (a i) (b i)) (fun i => mul_nonneg (norm_nonneg _) (hnon i))
      (fun i => hn i _ (ha i) (le_max_left _ _)) (fun i => hn i _ (hb i) (le_max_right _ _)) hdiff
    rw [← Finset.mul_sum,← Finset.mul_sum] at H
    exact H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (norm_nonneg _)))
      (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) heps)).trans_eq (by ring))
  · intro hz
    have hn (x : ℝ) (hx : 0 ≤ x) : ‖selFactor z x‖ ≤ Real.exp (0 : ℝ) := by
      simpa only [max_eq_right (sub_nonpos.mpr hz),zero_mul] using sel_norm z hx
    have H := product_change Finset.univ (fun i => selFactor z (a i))
      (fun i => selFactor z (b i)) (fun i => ‖z-1‖*|a i-b i|) (fun _ => (0 : ℝ))
      (fun _ => le_rfl) (fun i => hn _ (ha i)) (fun i => hn _ (hb i))
      (fun i => sel_difference z _ _ (ha i) (hb i))
    simp only [← Finset.mul_sum,Finset.sum_const_zero,Real.exp_zero,mul_one] at H
    exact H.trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))

theorem subsetCountPGF_rate {r : ℕ} {ε M : ℝ} (s : SpectralData T r ε M) (z : ℂ) :
    ‖subsetCountPGF r T z - localFredholm unitBand z / localFredholm unitBand 1‖ ≤
      ‖z-1‖ * Real.exp (max (‖z‖-1) 0 * M) * ε := by
  have h1 : occurrenceDet r T 1 1 ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (one_le_positive_det r T))
  have h2 : localFredholm unitBand 1 ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le one_le_positive_fredholm)
  rw [subsetCountPGF_eq]
  refine matched_product s (selFactor z) (norm_nonneg _) (le_max_right _ _)
    (fun _ hx => sel_norm z hx) (sel_difference z) ?_ ?_
  · have h := (s.empirical_prod z).div (s.empirical_prod 1) h1
    change Tendsto (fun S : Finset ℕ => (∏ i ∈ S, linFactor z (s.a i)) /
      (∏ i ∈ S, linFactor 1 (s.a i))) atTop (𝓝 (occurrenceDet r T z 1 / occurrenceDet r T 1 1)) at h
    simpa only [selFactor, Finset.prod_div_distrib] using h
  · have h := (s.window_prod z).div (s.window_prod 1) h2
    change Tendsto (fun S : Finset ℕ => (∏ i ∈ S, linFactor z (s.b i)) /
      (∏ i ∈ S, linFactor 1 (s.b i))) atTop (𝓝 (localFredholm unitBand z / localFredholm unitBand 1)) at h
    simpa only [selFactor, Finset.prod_div_distrib] using h

theorem parity_rate {r : ℕ} {ε M : ℝ} (s : SpectralData T r ε M) :
    ‖subsetCountPGF r T (-1) - localFredholm unitBand (-1) /
      localFredholm unitBand 1‖ ≤ 2 * ε := by
  have he : (-1 : ℂ) - 1 = -2 := by ring
  simpa [he, show ‖(2 : ℂ)‖ = 2 by norm_num] using subsetCountPGF_rate s (-1)

theorem empty_rate {r : ℕ} {ε M : ℝ} (s : SpectralData T r ε M) :
    ‖((occurrenceSubsetLaw r T ∅).toReal : ℂ) - (localFredholm unitBand 1)⁻¹‖ ≤ ε := by
  have hr : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hF : localFredholm unitBand 0 = 1 := tendsto_nhds_unique
    (occurrenceDet_tendsto_fredholm hr 0) (by simpa [occurrenceDet] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1)))
  have hh := subsetCountPGF_rate s 0
  rw [selection_zero, hF, one_div, norm_zero, max_eq_right (by norm_num : (0 : ℝ)-1 ≤ 0)] at hh
  simpa using hh

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates
