import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroTriangularIntegral
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.OrdinateCollisionRemainder
import RiemannResearch.Analysis.OccurrenceCollisionMultiplicity
import RiemannResearch.Analysis.CumulativeFejerCriterion
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryCubeRootGap
import RiemannResearch.Analysis.ParetoMixed
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZDyadicFejer
import RiemannResearch.Analysis.FZDyadicEndpoint
import RiemannResearch.Analysis.FZDyadicInterior
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-point reduced Palm test at every actual zero occurrence

Source: user-provided question on changing the determinant order from two to
one. The kernel is the reduced sine kernel of ParetoResiduePalmSineLimit.
The diagonal after centering at one occurrence tests one other occurrence.
Angular bandwidth R is 2π times the bandwidth in cycles. All copies remain,
including the anchor in the complementary sum. See Montgomery (1973),
https://public.websites.umich.edu/hlm/paircor1.pdf, Corollary 1, for the
Fourier triangle convention. The endpoint used below is FZDyadicEndpoint.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.SinePalmOne
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap MontgomeryPrimeTrace AnnularPairs
open RiemannResearch.RH.Pareto.ResidueMellin

/-- The sum of the complements of the one-point Palm diagonals. -/
def reading (T R : ℝ) (i : Copies T) : ℝ :=
  ∑ j : Copies T, sincSquared R (copyOrdinate T i - copyOrdinate T j)

theorem palm_complement (R d : ℝ) :
    1 - reducedSineKernel (R*d/(2*Real.pi)) (R*d/(2*Real.pi)) = sincSquared R d := by
  have he : Real.pi * (R*d/(2*Real.pi)) = R*d/2 := by
    field_simp [Real.pi_ne_zero]
  rw [reducedSineKernel_diag, he, sub_sub_cancel]
  rfl

theorem palm_sum (T R : ℝ) (i : Copies T) :
    (∑ j : Copies T, let x := R*(copyOrdinate T i-copyOrdinate T j)/(2*Real.pi)
      reducedSineKernel x x) = (Ncount 0 T : ℝ) - reading T R i := by
  have h (d : ℝ) : reducedSineKernel (R*d/(2*Real.pi)) (R*d/(2*Real.pi)) =
      1 - sincSquared R d := by linarith only [palm_complement R d]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_copies, nsmul_eq_mul, mul_one, reading]

theorem sum_reading (T R : ℝ) :
    (∑ i : Copies T, reading T R i) = finiteBandEnergy T R := rfl

/-- The total is exactly the triangular inverse Fourier integral. -/
theorem inverse_fourier (T : ℝ) {R : ℝ} (hR : 0 < R) :
    (∑ i : Copies T, reading T R i) = actualTriangularEnergy T R :=
  (actualTriangularEnergy_eq_finiteBandEnergy T hR).symm

theorem one_le (T R : ℝ) (i : Copies T) : 1 ≤ reading T R i := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Copies T => sincSquared R (copyOrdinate T i - copyOrdinate T j))
    (fun _ _ => sincSquared_nonneg _ _) (Finset.mem_univ i)
  simpa only [sub_self, sincSquared_zero, reading] using h

/-- A passing anchor has no other occurrence at its height. -/
theorem unique_of_lt_two {T R : ℝ} {i : Copies T} (h : reading T R i < 2) :
    ∀ j : Copies T, copyOrdinate T i = copyOrdinate T j → i = j := by
  classical
  intro j he
  by_contra hn
  have hs : (∑ k ∈ ({i,j} : Finset (Copies T)),
      sincSquared R (copyOrdinate T i - copyOrdinate T k)) ≤ reading T R i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      sincSquared_nonneg _ _)
  have h' := hs.trans_lt h
  norm_num [hn, he] at h'

/-- At a separated scale the error for a single row costs at most 4N/(Rδ)².
The separation is required only for unequal ordinates. -/
theorem one_row_bound {T R δ : ℝ} (hr : 0 < R) (hd : 0 < δ)
    (sep : ∀ i j : Copies T, copyOrdinate T i ≠ copyOrdinate T j →
      δ ≤ |copyOrdinate T i - copyOrdinate T j|) (i : Copies T) :
    let m := (actualOrdinateMultiplicity T (copyOrdinate T i) : ℝ)
    m ≤ reading T R i ∧
    reading T R i ≤ m + (Ncount 0 T : ℝ) * (4 / (R^2 * δ^2)) := by
  classical
  intro m
  let a := fun j : Copies T => if copyOrdinate T i = copyOrdinate T j then (1:ℝ) else 0
  have hm : m = ∑ j : Copies T, a j := by
    unfold m actualOrdinateMultiplicity
    rw [← collision_row_eq_ordinateMultiplicity]
    simp only [a, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hm]
  constructor
  · refine Finset.sum_le_sum fun j _ => ?_
    by_cases e : copyOrdinate T i = copyOrdinate T j
    · simp [a,e]
    · simpa only [a, if_neg e] using
        sincSquared_nonneg R (copyOrdinate T i - copyOrdinate T j)
  · have hc : (Ncount 0 T : ℝ) * (4 / (R^2 * δ^2)) =
        ∑ _j : Copies T, (4 / (R^2 * δ^2)) := by
      rw [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases e : copyOrdinate T i = copyOrdinate T j
    · simp only [a, if_pos e, sub_eq_zero.mpr e, sincSquared_zero]
      exact le_add_of_nonneg_right (by positivity)
    · simpa only [a, if_neg e, zero_add] using sincSquared_le_gap hr hd (sep i j e)

theorem all_rows_iff (T : ℝ) :
    (∃ R : ℝ, 0 < R ∧ ∀ i : Copies T, reading T R i < 2) ↔
      ∀ z ∈ cutoff T, z.re = 1 / 2 ∧ zeroMult z = 1 := by
  rw [← copyOrdinate_injective_iff]
  constructor
  · rintro ⟨R, _, h⟩ i j e
    exact unique_of_lt_two (h i) j e
  · intro inj
    obtain ⟨δ, hd, sep⟩ := ParetoMixed.separation_exists T
    have hsep : ∀ i j : Copies T, copyOrdinate T i ≠ copyOrdinate T j →
        δ ≤ |copyOrdinate T i - copyOrdinate T j| :=
      fun i j => sep i.1.1 i.1.2 ⟨j.1.1, (mem_cutoff.mp j.1.2).1⟩
    let n : ℝ := Ncount 0 T
    have hn : 0 ≤ n := Nat.cast_nonneg _
    let R := 2*(n+1)/δ
    have hr : 0 < R := by unfold R; positivity
    refine ⟨R, hr, fun i => ?_⟩
    have hm : actualOrdinateMultiplicity T (copyOrdinate T i) = 1 := by
      classical
      unfold actualOrdinateMultiplicity
      rw [← collision_row_eq_ordinateMultiplicity]
      simp [inj.eq_iff]
    have h := (one_row_bound hr hd hsep i).2
    rw [hm, Nat.cast_one] at h
    apply h.trans_lt
    have he : n * (4 / (R^2 * δ^2)) < 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), ← mul_pow,
        show R*δ = 2*(n+1) from div_mul_cancel₀ _ hd.ne']
      nlinarith [sq_nonneg n]
    linarith only [he]

theorem one_cofinal_iff (rh : RiemannHypothesis) :
    (∀ H : ℝ, ∃ T R : ℝ, H ≤ T ∧ 0 < R ∧ ∀ i : Copies T, reading T R i < 2) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  have hh := MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global
  rw [and_iff_right rh] at hh
  rw [← hh]
  constructor
  · intro h H z hz
    obtain ⟨T,R,ht,hr,hb⟩ := h H
    obtain ⟨ha, hp, hu⟩ := mem_cutoff.mp hz
    exact (all_rows_iff T).mp ⟨R,hr,hb⟩ z (mem_cutoff.mpr ⟨ha,hp,hu.trans ht⟩)
  · intro h H
    obtain ⟨R,hr,hb⟩ := (all_rows_iff H).mpr (h H)
    exact ⟨H,R,le_rfl,hr,hb⟩

theorem fejer_scaled (T r : ℝ) :
    fejerPairs T r = finiteBandEnergy T (r*Real.log T) / flatBandMass T := by
  simp only [fejerPairs, pairMean, finiteBandEnergy, sincEnergy, kernelEnergy,
    sincSquared, flatBandMass, unfoldingScale, ← mul_div_assoc, mul_assoc]

/-- Exact average of the one-point deficits at the standard scale. -/
theorem standard_mean (rh : RiemannHypothesis) :
    Tendsto (fun T => (∑ i : Copies T, reading T (Real.log T) i) / (Ncount 0 T : ℝ))
      atTop (𝓝 (4/3)) := by
  have hu := unit_tent_limit rh
  simp only [tentPower, one_pow, one_mul, fejer_scaled] at hu
  have hn : Tendsto (fun T => (Ncount 0 T : ℝ) / flatBandMass T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  have h := hu.div hn one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  simp only [Pi.div_apply]
  rw [sum_reading, div_div_div_cancel_right₀ (flatBandMass_pos ht).ne']

/-- Number of occurrences at which the strict one-point test succeeds. -/
def passed (T R : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Copies T => reading T R i < 2).card

theorem count_lower (T R : ℝ) :
    2 * (Ncount 0 T : ℝ) - finiteBandEnergy T R ≤ (passed T R : ℝ) := by
  classical
  have h : ∑ i : Copies T, (2 - reading T R i) ≤
      ∑ i : Copies T, if reading T R i < 2 then (1:ℝ) else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split <;> linarith [one_le T R i]
  rw [Finset.sum_sub_distrib, sum_reading, Finset.sum_const, Finset.card_univ,
      card_copies, nsmul_eq_mul, mul_comm _ (2:ℝ), ← Finset.sum_filter] at h
  simpa [passed] using h

/-- Strict one-point certificates for at least a two-thirds proportion
in the limit. No simplicity or pair correlation conjecture is assumed. -/
theorem standard_many (rh : RiemannHypothesis) {b : ℝ} (hb : b < 2 / 3) :
    ∀ᶠ T : ℝ in atTop, b * (Ncount 0 T : ℝ) < (passed T (Real.log T) : ℝ) := by
  filter_upwards [(standard_mean rh).eventually_lt_const (show (4:ℝ)/3 < 2-b by linarith),
    eventually_count_pos] with T h hn
  rw [sum_reading, div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ) < Ncount 0 T)] at h
  linarith only [h,count_lower T (Real.log T)]

theorem standard_distinct (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop,
      (actualCollision T : ℝ) + (Ncount 0 T : ℝ)/80 < finiteBandEnergy T (Real.log T) := by
  filter_upwards [(standard_mean rh).eventually_const_lt
      (by norm_num : (13333:ℝ)/10000 < 4/3),
    collision_per_copy_of_RH rh, eventually_count_pos] with T h hc hn
  have hp : (0:ℝ) < Ncount 0 T := by exact_mod_cast hn
  rw [sum_reading, lt_div_iff₀ hp] at h
  rw [div_lt_iff₀ hp] at hc
  linarith only [h,hc,hp]

/-- A lower bound for all anchors together, even with the diagonal subtracted. -/
theorem standard_more_than_two (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) + 2 < actualTriangularEnergy T (Real.log T) := by
  have hn : Tendsto (fun T => (Ncount 0 T : ℝ) / flatBandMass T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [(standard_mean rh).eventually_const_lt
      (by norm_num : (5:ℝ)/4 < 4/3),
    hn.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    flatBandMass_atTop.eventually (eventually_gt_atTop 16), eventually_gt_atTop (1:ℝ),
    eventually_count_pos] with T he hc hd ht hp
  rw [inverse_fourier T (Real.log_pos ht), lt_div_iff₀
    (by exact_mod_cast hp : (0:ℝ) < Ncount 0 T)] at he
  rw [lt_div_iff₀ (flatBandMass_pos ht)] at hc
  linarith

/-- Doubling the scale removes all ties from the difference. For each fixed
unfolded scale below two the distinct-height contribution alone grows
at least proportionally to the main term. -/
theorem distinct_floor (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (hu : r < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      (actualCollision T : ℝ) + c * flatBandMass T ≤
        finiteBandEnergy T (r * Real.log T) := by
  obtain ⟨a, ha, hl⟩ := dyadic_strictly_positive rh (show 0 < 2*r by positivity)
    (show 2*r < 4 by linarith)
  refine ⟨a/(4*r^2), by positivity, ?_⟩
  filter_upwards [hl, eventually_gt_atTop (1:ℝ)] with T h ht
  rw [dyadicLoss, show 2*r/2 = r by ring, tentPower, tentPower, fejer_scaled, fejer_scaled] at h
  have hD := flatBandMass_pos ht
  have hc : (actualCollision T : ℝ) ≤ finiteBandEnergy T (2*r * Real.log T) :=
    collision_le_sincEnergy (copyOrdinate T) _
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← sub_div,
    le_div_iff₀ hD] at h
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_left hc (sq_nonneg r)]

/-- The RH-only collision estimate gives additional strict one-anchor passes
at sufficiently high bandwidth, with the cutoff held fixed first. -/
theorem adaptive_many (rh : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
      (6793106158 / 10000000000) * (Ncount 0 T : ℝ) < (passed T R : ℝ) := by
  filter_upwards [collision_per_copy_of_RH rh, eventually_count_pos] with T h hn
  rw [div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ) < Ncount 0 T)] at h
  filter_upwards [(finiteBandEnergy_tendsto_actualCollision T).eventually_lt_const h]
    with R he
  linarith only [he,count_lower T R]

open MeasureTheory in
/-- Inverse Fourier at one specified occurrence. No average over anchors. -/
theorem row_inverse_fourier (T : ℝ) {R : ℝ} (hR : 0 < R) (i : Copies T) :
    reading T R i = (1/R) * ∫ u in (-R)..R, (1 - |u| / R) *
      ∑ j : Copies T, Real.cos ((copyOrdinate T i - copyOrdinate T j) * u) := by
  have hi (j : Copies T) : IntervalIntegrable
      (fun u : ℝ => (1 - |u| / R) * Real.cos ((copyOrdinate T i - copyOrdinate T j) * u))
      volume (-R) R := Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => (triangular_cos_transform hR _).symm)

/-- Certify the analytic order of the particular root of the passing anchor. -/
theorem simple_of_lt_two {T R : ℝ} {i : Copies T} (h : reading T R i < 2) :
    zeroMult i.1.1 = 1 := by
  have hu := unique_of_lt_two h
  have hp := multiplicity_pos i.1.2
  by_contra hn
  have ht : 1 < zeroMult i.1.1 := by omega
  let a : Copies T := ⟨i.1, ⟨0, hp⟩⟩
  let b : Copies T := ⟨i.1, ⟨1, ht⟩⟩
  have e := (hu a rfl).symm.trans (hu b rfl)
  have h01 : (0:ℕ) = 1 := congrArg (fun j : Copies T => j.2.val) e
  exact Nat.zero_ne_one h01

/-- info: 'RiemannResearch.Analysis.SinePalmOne.one_cofinal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_cofinal_iff

/-- info: 'RiemannResearch.Analysis.SinePalmOne.standard_many' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms standard_many

/-- info: 'RiemannResearch.Analysis.SinePalmOne.standard_more_than_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms standard_more_than_two

/-- info: 'RiemannResearch.Analysis.SinePalmOne.distinct_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_floor

/-- info: 'RiemannResearch.Analysis.SinePalmOne.adaptive_many' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_many

end RiemannResearch.Analysis.SinePalmOne
