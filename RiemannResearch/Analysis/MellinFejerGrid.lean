import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FejerBandwidthAverage
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
import RiemannResearch.Analysis.MontgomeryFejerAliasGrid
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.MontgomeryFejerCellMinimum
import RiemannResearch.Analysis.MontgomeryFejerRationalMinimum
import RiemannResearch.Analysis.MontgomeryFejerRecovery
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.MontgomeryFormFactor
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mellin measurements of the Fejér minimum and the multiplicity excess

Source: user-provided application of the one-third denominator theorem in
RH_MELLIN_FEJER_GRID.md. The inclusive prefix uses all four contour sides.
The exponential convolution is the Cauchy Gram representation of the Montgomery
weight, as in MontgomeryFormFactor.pairSum_gram. No analytic diagonal enters
the measured quantity. RH is used to pass from decoded phases to the signed
prime rectangle, including when the height is itself an ordinate.
-/

noncomputable section
open Filter MeasureTheory Zeta23

namespace RiemannResearch.Analysis.MellinFejerGrid

open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryFormFactor
open PrimeCountingWindow LowFrequencyMellinPrimeDetector FejerBandwidthAverage

/-- Exponential averaging retains the factor 4/(4+d²) on each ordered pair. -/
def tap (F : ℝ → ℂ) (u : ℝ) : ℝ :=
  ∫ s : ℝ, Real.exp (-2 * |s|) * ‖F (u + s)‖ ^ 2

/-- Physical bandwidth v. The grid has M² ordered terms and 2M-1 distinct taps. -/
def energy (F : ℝ → ℂ) (v : ℝ) (M : ℕ) : ℝ :=
  (∑ p : Fin M × Fin M,
    tap F ((((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) * (v / M))) / (M : ℝ) ^ 2

/-- Raw minimum before subtracting any diagonal. -/
def minimum (F : ℝ → ℂ) (W : ℝ) (M q : ℕ)
    (hne : (rationalBandwidthGrid W q).Nonempty) : ℝ :=
  (rationalBandwidthGrid W q).inf' hne fun j => energy F ((j : ℝ) / q) M

/-- The chosen denominator uses only the zero-frequency count. -/
def denominator (F : ℝ → ℂ) : ℕ := max 1 ((⌊(F 0).re⌋₊ + 2) / 3)

theorem marked_eq_ordinate_of_RH (hRH : RiemannHypothesis)
    {a : ℝ} (ha : 0 < a) (hb : cutoff a = ∅) (T : ℝ) :
    markedPrimePrefix a T = ordinateSum T := by
  have hz := (cross_zero_iff_energy_zero T).mp (distinctZeroCollision_zero_of_RH hRH T)
  have hall := (horizontalEnergy_eq_zero_iff T).mp hz
  funext u
  have hc : coshCorrection T u = 0 := by
    rw [coshCorrection, ActualZeroOrdinate.sum]
    apply Finset.sum_eq_zero
    intro ρ hρ
    simp [hall ρ hρ]
  rw [markedPrimePrefix_eq_landauSum ha hb, exact_signed_correction, hc, sub_zero]

theorem tap_eq_pairSum (T u : ℝ) :
    tap (ordinateSum T) u = (pairSum (copyOrdinate T) u).re := by
  rw [tap, pairSum_gram]
  simp only [ordinateSum, sum_eq_copies, copyOrdinate]

theorem energy_eq_grid {T : ℝ} (ht : 1 < T) (v : ℝ) (M : ℕ) :
    energy (ordinateSum T) v M = fejerArithmeticGridEnergy T (v / Real.log T) M := by
  simp only [energy, tap_eq_pairSum, fejerArithmeticGridEnergy, fejerArithmeticGridStep,
    div_mul_cancel₀ _ (Real.log_pos ht).ne']

/-- Exact transfer from the original analytic-subtracted grid. -/
theorem minimum_sub_analytic {T : ℝ} (ht : 1 < T) (R : ℝ) (M q : ℕ)
    (hn : (rationalBandwidthGrid (R * Real.log T) q).Nonempty) :
    minimum (ordinateSum T) (R * Real.log T) M q hn - (analyticPairCount T : ℝ) =
      rationalGridMinimum T R M q hn := by
  let s := rationalBandwidthGrid (R * Real.log T) q
  let f := fun j : ℤ => energy (ordinateSum T) ((j : ℝ) / q) M
  let g := fun j : ℤ => f j - (analyticPairCount T : ℝ)
  have he : rationalGridMinimum T R M q hn = s.inf' hn g := by
    simp only [rationalGridMinimum, s, g, f, energy_eq_grid ht]
  rw [he]
  change s.inf' hn f - _ = s.inf' hn g
  obtain ⟨i, hi, ei⟩ := Finset.exists_mem_eq_inf' hn f
  obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_inf' hn g
  apply le_antisymm
  · rw [ej]
    exact sub_le_sub (Finset.inf'_le f hj) le_rfl
  · rw [ei]
    exact Finset.inf'_le g hi

/-- Every single positive bandwidth already bounds the equal-height count below
the measured energy. There is no resolving hypothesis in this direction. -/
theorem collision_le_energy {T v : ℝ} (ht : 1 < T) (hv : 0 < v)
    {M : ℕ} (hm : 0 < M) :
    (actualCollision T : ℝ) ≤ energy (ordinateSum T) v M := by
  rw [energy_eq_grid ht, collision_eq_analytic_add_distinctZeroCollision, Nat.cast_add]
  linarith only [cross_le_grid_sub_analytic ht (div_pos hv (Real.log_pos ht)) hm]

/-- The original mesh and radius control the raw minimum, including an empty cutoff. -/
theorem minimum_third :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      Ncount 0 T ≤ 3 * q →
      ∃ hn : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        let S := minimum (ordinateSum T) (R * Real.log T) M q hn
        (actualCollision T : ℝ) ≤ S ∧ S < (actualCollision T : ℝ) + 1 ∧
          ⌊S⌋ = (actualCollision T : ℤ) := by
  obtain ⟨C, hC, h⟩ := rationalGridMinimum_third
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hr hm hd
  obtain ⟨hn, hl, hu, _⟩ := h T R M q hT hM hq hr hm hd
  have he := minimum_sub_analytic (by linarith : 1 < T) R M q hn
  have hc : (actualCollision T : ℝ) = (analyticPairCount T : ℝ) + distinctZeroCollision T := by
    rw [collision_eq_analytic_add_distinctZeroCollision, Nat.cast_add]
  have h₁ : (actualCollision T : ℝ) ≤ minimum (ordinateSum T) (R * Real.log T) M q hn :=
    by linarith only [he, hc, hl]
  have h₂ : minimum (ordinateSum T) (R * Real.log T) M q hn < (actualCollision T : ℝ) + 1 :=
    by linarith only [he, hc, hu]
  refine ⟨hn, h₁, h₂, Int.floor_eq_iff.mpr ?_⟩
  rw [Int.cast_natCast]
  exact ⟨h₁, h₂⟩

private theorem shifted_floor {x : ℝ} {c n : ℕ}
    (hl : (c : ℝ) ≤ x) (hu : x < (c : ℝ) + 1) :
    ⌊x - (n : ℝ)⌋ = (c : ℤ) - (n : ℤ) := by
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  constructor <;> linarith only [hl, hu]

/-- If the computed minimum has certified error at most one half, parity
still determines the entire excess. The lower endpoint is inclusive. -/
theorem robust_excess {T S z : ℝ}
    (hl : (actualCollision T : ℝ) ≤ S) (hu : S < (actualCollision T : ℝ) + 1)
    (he : |z - S| ≤ 1 / 2) :
    2 * ⌊(z - (Ncount 0 T : ℝ) + 1 / 2) / 2⌋ =
      (actualCollision T : ℤ) - (Ncount 0 T : ℤ) := by
  obtain ⟨m, hm⟩ := actualCollision_sub_count_even T
  have hh := actualCollision_eq_count_add_excess T
  have ec : actualCollision T = Ncount 0 T + (m + m) := by omega
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  rw [ec, Nat.cast_add, Nat.cast_add] at hl hu
  have hf : ⌊(z - (Ncount 0 T : ℝ) + 1 / 2) / 2⌋ = (m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_natCast]
    constructor <;> linarith only [hl, hu, h₁, h₂]
  rw [hf, ec, Nat.cast_add, Nat.cast_add]
  omega

private theorem count_zero (T : ℝ) : (ordinateSum T 0).re = (Ncount 0 T : ℝ) := by
  simp [ordinateSum, ZeroOrdinate.phase]

private theorem analytic_eq_of_RH (hRH : RiemannHypothesis) (T : ℝ) :
    actualCollision T = analyticPairCount T := by
  rw [collision_eq_analytic_add_distinctZeroCollision, distinctZeroCollision_zero_of_RH hRH,
    Nat.add_zero]

/-- Under RH, two ordinary floors recover the analytic diagonal and the exact
excess over the occurrence count. The measured quantities do not use either
analytic multiplicities or a simplicity assumption. -/
theorem marked_minimum_third_of_RH (hRH : RiemannHypothesis)
    {a : ℝ} (ha : 0 < a) (hb : cutoff a = ∅) :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      Ncount 0 T ≤ 3 * q →
      ∃ hn : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        let F := markedPrimePrefix a T
        let S := minimum F (R * Real.log T) M q hn
        (analyticPairCount T : ℝ) ≤ S ∧ S < (analyticPairCount T : ℝ) + 1 ∧
        ⌊S⌋ = (analyticPairCount T : ℤ) ∧
        ⌊S - (F 0).re⌋ = (analyticPairCount T : ℤ) - (Ncount 0 T : ℤ) ∧
        (S < (F 0).re + 1 ↔ ∀ ρ ∈ cutoff T, zeroMult ρ = 1) := by
  obtain ⟨C, hC, h⟩ := minimum_third
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hr hm hd
  obtain ⟨hn, hl, hu, hf⟩ := h T R M q hT hM hq hr hm hd
  have hc := analytic_eq_of_RH hRH T
  refine ⟨hn, ?_⟩
  dsimp only
  rw [marked_eq_ordinate_of_RH hRH ha hb, count_zero, ← hc]
  refine ⟨hl, hu, hf, shifted_floor hl hu, ?_⟩
  constructor
  · intro hs
    have hx : actualCollision T < Ncount 0 T + 1 := by
      exact_mod_cast (hl.trans_lt hs)
    have hh := actualCollision_eq_count_add_excess T
    have he : actualCollision T = Ncount 0 T := by omega
    exact fun ρ hρ => ((actualCollision_eq_count_iff T).mp he ρ hρ).2
  · intro hall
    have he := (actualCollision_eq_count_iff T).mpr
      (fun ρ hρ => ⟨(collision_eq_analyticPairCount_iff T).mp hc ρ hρ, hall ρ hρ⟩)
    rwa [he] at hu

/-- A single low tap average is the certificate. Only the measured count sets
the denominator. Neither the gap budget nor a mesh threshold enters this predicate. -/
def Witness (F : ℝ → ℂ) : Prop :=
  ∃ (M : ℕ) (j : ℤ), 0 < M ∧ 0 < j ∧
    energy F ((j : ℝ) / (denominator F : ℝ)) M < (F 0).re + 2

theorem witness_iff {T : ℝ} (ht : 9 ≤ T) :
    Witness (ordinateSum T) ↔ actualCollision T < Ncount 0 T + 2 := by
  let q := denominator (ordinateSum T)
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) (le_max_left ..)
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  constructor
  · rintro ⟨M,j,hM,hj,h⟩
    rw [count_zero] at h
    have hv : 0 < (j : ℝ) / q := div_pos (Int.cast_pos.mpr hj) hq0
    have hh := (collision_le_energy (by linarith : 1 < T) hv hM).trans_lt h
    exact_mod_cast hh
  · intro hc
    obtain ⟨C,hC,h⟩ := minimum_third
    let R := Real.sqrt (2 * (fejerGapBudget T + 1))
    let W := R * Real.log T
    have hw : 1 ≤ W := one_le_fejer_bandwidth_of_double_resolving_radius ht le_rfl
    obtain ⟨M, hm⟩ := exists_nat_gt
      (Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * W))
    have hM : 0 < M := Nat.cast_pos.mp ((Real.sqrt_nonneg _).trans_lt hm)
    have hd : Ncount 0 T ≤ 3 * q := by
      dsimp [q, denominator]
      rw [count_zero, Nat.floor_natCast]
      omega
    obtain ⟨hn, _, hu, _⟩ := h T R M q ht hM hq le_rfl hm.le hd
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hn
      (fun j => energy (ordinateSum T) ((j : ℝ) / q) M)
    have hv := ((zero_lt_one.trans_le hw).trans_le ((mem_rationalBandwidthGrid_iff hq j).mp hj).1)
    have hjp : 0 < j := by
      have hj' := (lt_div_iff₀ hq0).mp hv
      rw [zero_mul] at hj'
      exact Int.cast_pos.mp hj'
    have hh := actualCollision_eq_count_add_excess T
    obtain ⟨m, hm'⟩ := actualCollision_sub_count_even T
    have hc' : actualCollision T = Ncount 0 T := by omega
    unfold minimum at hu
    rw [he, hc'] at hu
    refine ⟨M, j, hM, hjp, ?_⟩
    rw [count_zero]
    exact hu.trans (by linarith)

/-- Without RH the decoded criterion detects both horizontal pairs and multiple zeros. -/
theorem cofinal_decoded_iff {a : ℝ} (ha : 0 < a) (hb : cutoff a = ∅) :
    (∃ᶠ T : ℝ in atTop, Witness (decodedPhaseSum a T)) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← frequently_collision_lt_count_add_two_iff_global]
  have hd (T : ℝ) : decodedPhaseSum a T = ordinateSum T := funext (decodedPhaseSum_eq ha hb T)
  simp_rw [hd]
  constructor
  · intro h
    exact (h.and_eventually (eventually_ge_atTop 9)).mono fun _ hx =>
      (witness_iff hx.2).mp hx.1
  · intro h
    exact (h.and_eventually (eventually_ge_atTop 9)).mono fun _ hx =>
      (witness_iff hx.2).mpr hx.1

/-- The independent arithmetic obligation under RH: obtain one strictly low
signed Mellin energy at each of arbitrarily large heights. -/
theorem cofinal_marked_iff_simple_of_RH (hRH : RiemannHypothesis)
    {a : ℝ} (ha : 0 < a) (hb : cutoff a = ∅) :
    (∃ᶠ T : ℝ in atTop, Witness (markedPrimePrefix a T)) ↔
      ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  have he (T : ℝ) : markedPrimePrefix a T = decodedPhaseSum a T :=
    (marked_eq_ordinate_of_RH hRH ha hb T).trans (funext (decodedPhaseSum_eq ha hb T)).symm
  simp_rw [he]
  rw [cofinal_decoded_iff ha hb, and_iff_right hRH]

/--
info: 'RiemannResearch.Analysis.MellinFejerGrid.marked_minimum_third_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms marked_minimum_third_of_RH

/--
info: 'RiemannResearch.Analysis.MellinFejerGrid.robust_excess' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms robust_excess

/--
info: 'RiemannResearch.Analysis.MellinFejerGrid.cofinal_decoded_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_decoded_iff

/--
info: 'RiemannResearch.Analysis.MellinFejerGrid.cofinal_marked_iff_simple_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_marked_iff_simple_of_RH

end RiemannResearch.Analysis.MellinFejerGrid
