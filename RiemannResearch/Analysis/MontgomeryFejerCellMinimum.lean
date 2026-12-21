import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FejerBandwidthAverage
import RiemannResearch.Analysis.FejerCellAverage
import RiemannResearch.Analysis.FejerDenominator
import RiemannResearch.Analysis.MontgomeryFejerAliasGrid
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryFejerCurvature
import RiemannResearch.Analysis.MontgomeryFejerGapMass
import RiemannResearch.Analysis.MontgomeryFejerRationalMinimum
import RiemannResearch.Analysis.MontgomeryFejerRecovery
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.MontgomeryFejerSubinterval
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering cross pairs from complete rational bandwidth cells

Source: user-provided interpolation problem and RH_MELLIN_FEJER_GRID.md §§7–8.
The mean is taken over the convex hull of the admissible grid. This retains
both the inverse-square decay and the full quadratic shape of each chord.
-/

noncomputable section
open Zeta23 MeasureTheory Set
open scoped Interval
namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate FejerBandwidthAverage

/-- Identical indices make no contribution, including at an empty cutoff. -/
theorem fejerGapMass_le_offDiagonal (T : ℝ) :
    fejerGapMass T ≤ (Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1) := by
  have hc : (Ncount 0 T : ℝ) ≤ actualCollision T := by
    exact_mod_cast (show Ncount 0 T ≤ actualCollision T by
      rw [actualCollision_eq_count_add_excess]; exact Nat.le_add_right ..)
  linarith only [fejerGapMass_le T, hc]

/-- A uniform count-only bound on the second derivative in physical bandwidth. -/
theorem physical_grid_curvature_offDiagonal {T : ℝ} (hT : 1 < T)
    {M : ℕ} (hM : 0 < M) (v : ℝ) :
    |deriv (deriv (fun t : ℝ => fejerArithmeticGridEnergy T (t / Real.log T) M)) v| ≤
      2 * (Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1) / 3 := by
  refine (physical_grid_curvature hT hM v).trans ?_
  have hn := mul_nonneg (show (0 : ℝ) ≤ 1 / (M : ℝ) ^ 2 by positivity)
    (fejerGapMass_nonneg T)
  linarith only [hn, fejerGapMass_le_offDiagonal T]

/-- Empty and one-occurrence cutoffs. All positive meshes and all nodes work
without a resolving radius or any mean hypothesis. -/
theorem rationalGridMinimum_small {T R : ℝ} {M q : ℕ} (hT : 1 < T) (hr : 0 < R)
    (hM : 0 < M) (hq : 0 < q) (hn : Ncount 0 T ≤ 1)
    (hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty) :
    distinctZeroCollision T = 0 ∧ analyticPairCount T = Ncount 0 T ∧
      rationalGridMinimum T R M q hne = 0 := by
  have hi : ∀ i j : Copies T, i = j :=
    Fintype.card_le_one_iff.mp (by rwa [card_copies])
  have hc := (actualCollision_eq_count_iff T).mpr
    ((copyOrdinate_injective_iff T).mp (fun ⦃i j⦄ _ => hi i j))
  have ha := (collision_eq_analyticPairCount_iff T).mpr
    (fun z hz => ((actualCollision_eq_count_iff T).mp hc z hz).1)
  have hx : distinctZeroCollision T = 0 := by
    have := collision_eq_analytic_add_distinctZeroCollision T
    omega
  refine ⟨hx, ha.symm.trans hc, ?_⟩
  unfold rationalGridMinimum
  apply Finset.inf'_eq_of_forall
  intro j hj
  let r := ((j : ℝ) / (q : ℝ)) / Real.log T
  have hl := Real.log_pos hT
  have hp : 0 < r := div_pos ((mul_pos hr hl).trans_le
    ((mem_rationalBandwidthGrid_iff hq j).mp hj).1) hl
  have hg : fejerNonzeroGapRemainder T r = 0 := by
    unfold fejerNonzeroGapRemainder
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j' _ => ?_
    exact if_pos (congrArg (copyOrdinate T) (hi i j'))
  obtain ⟨hlo, hhi⟩ := fejerArithmeticGridEnergy_surplus hT hp hM
  rw [show Ncount 0 T - 1 = 0 by omega, Nat.cast_zero, mul_zero, zero_mul, zero_div] at hhi
  have he := normalized_fejer_sub_analytic_eq hT hp
  rw [hg, hx, Nat.cast_zero] at he
  change fejerArithmeticGridEnergy T r M - _ = _
  linarith only [he, hlo, hhi]

private theorem chord_lower {T v x y V : ℝ} {M : ℕ} (hT : 1 < T) (hM : 0 < M)
    (hxy : x < y) (hv : v ∈ Icc x y)
    (hx : V ≤ fejerArithmeticGridEnergy T (x / Real.log T) M - (analyticPairCount T : ℝ))
    (hy : V ≤ fejerArithmeticGridEnergy T (y / Real.log T) M - (analyticPairCount T : ℝ)) :
    V ≤ fejerArithmeticGridEnergy T (v / Real.log T) M - (analyticPairCount T : ℝ) +
      (v - x) * (y - v) * fejerGapMass T / 3 := by
  let a := (y - v) / (y - x)
  let b := (v - x) / (y - x)
  have hp := sub_pos.mpr hxy
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hv.2) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hv.1) hp.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have he : a * x + b * y = v := by dsimp [a, b]; field_simp; ring
  have hs : a * b * (x - y) ^ 2 = (v - x) * (y - v) := by
    dsimp [a, b]; field_simp; ring
  have h := physical_grid_chord hT hM ha hb hab x y
  dsimp only at h
  rw [he, hs] at h
  linarith only [h, mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    congrArg (fun z : ℝ => z * (V + (analyticPairCount T : ℝ))) hab]

private theorem gap_lower_for_surplus {T v x y V : ℝ} {M : ℕ} (hT : 1 < T) (hM : 0 < M)
    (hxy : x < y) (hv : v ∈ Icc x y) (hp : 0 < v)
    (hx : V ≤ fejerArithmeticGridEnergy T (x / Real.log T) M - (analyticPairCount T : ℝ))
    (hy : V ≤ fejerArithmeticGridEnergy T (y / Real.log T) M - (analyticPairCount T : ℝ)) :
    V - (distinctZeroCollision T : ℝ) - fejerGapBudget T * Real.log T ^ 2 / v ^ 2 -
        (v - x) * (y - v) * fejerGapMass T / 3 ≤ bandwidthSurplus (copyOrdinate T) M v := by
  have hl := Real.log_pos hT
  have hr := div_pos hp hl
  have hg := fejerNonzeroGapRemainder_le_gapBudget hT hr
  rw [div_pow, div_div_eq_mul_div] at hg
  rw [← fejerPhysicalBandwidthSurplus_eq hT hp, fejerPhysicalBandwidthSurplus]
  linarith only [normalized_fejer_sub_analytic_eq hT hr, hg, chord_lower hT hM hxy hv hx hy]

/-- Exact hull endpoints and the actual gap budget, before loosening to a
count-only test. The hypothesis on the mean is supplied by the original mesh. -/
theorem rationalGridMinimum_integrated {T R : ℝ} {M q : ℕ}
    (hT : 1 < T) (hM : 0 < M) (hq : 0 < q) (hr : 0 < R)
    (hgrid : ⌈R * Real.log T * (q : ℝ)⌉ < ⌊2 * (R * Real.log T) * (q : ℝ)⌋)
    (hm : bandwidthMean (R * Real.log T) (bandwidthSurplus (copyOrdinate T) M) ≤ 1 / 4)
    (hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty) :
    let W := R * Real.log T
    let a := (⌈W * (q : ℝ)⌉ : ℝ) / q
    let b := (⌊2 * W * (q : ℝ)⌋ : ℝ) / q
    let U := rationalGridMinimum T R M q hne - (distinctZeroCollision T : ℝ)
    0 ≤ U ∧ U ≤ fejerGapBudget T * Real.log T ^ 2 / (a * b) +
      W / (4 * (b - a)) + fejerGapMass T / (18 * (q : ℝ) ^ 2) := by
  let W := R * Real.log T
  let m := ⌈W * (q : ℝ)⌉
  let n := ⌊2 * W * (q : ℝ)⌋
  let a := (m : ℝ) / q
  let b := (n : ℝ) / q
  let U := rationalGridMinimum T R M q hne - (distinctZeroCollision T : ℝ)
  let K := fejerGapBudget T * Real.log T ^ 2
  let f := bandwidthSurplus (copyOrdinate T) M
  have hf : Continuous f := continuous_bandwidthSurplus _ _
  have hW : 0 < W := mul_pos hr (Real.log_pos hT)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have ha : W ≤ a := (le_div_iff₀ hq0).mpr (Int.le_ceil _)
  have hb : b ≤ 2 * W := (div_le_iff₀ hq0).mpr (Int.floor_le _)
  change m < n at hgrid
  have hab : a < b := div_lt_div_of_pos_right (by exact_mod_cast hgrid) hq0
  have hpa := hW.trans_le ha
  have hpb := hpa.trans hab
  constructor
  · apply sub_nonneg.mpr
    unfold rationalGridMinimum
    apply Finset.le_inf'
    intro j hj
    exact cross_le_grid_sub_analytic hT
      (div_pos (hW.trans_le ((mem_rationalBandwidthGrid_iff hq j).mp hj).1) (Real.log_pos hT)) hM
  have hnode (j : ℤ) (hj : m ≤ j) (hj' : j ≤ n) :
      rationalGridMinimum T R M q hne ≤
        fejerArithmeticGridEnergy T (((j : ℝ) / q) / Real.log T) M - (analyticPairCount T : ℝ) := by
    have hmem : j ∈ rationalBandwidthGrid W q := Finset.mem_Icc.mpr ⟨hj, hj'⟩
    exact Finset.inf'_le _ hmem
  have hint : (b - a) * (U - fejerGapMass T / (18 * (q : ℝ) ^ 2)) + K / b - K / a ≤
      ∫ t in a..b, f t := by
    refine integrated_grid_chord (U := U) (J := fejerGapMass T) (K := K)
      hq0 hf hgrid.le hpa ?_
    intro i hi hi' t ht
    have hy := hnode (i + 1) (by omega) (by omega)
    rw [Int.cast_add, Int.cast_one] at hy
    have ht0 := (hpa.trans_le (div_le_div_of_nonneg_right
      (show (m : ℝ) ≤ i by exact_mod_cast hi) hq0.le)).trans_le ht.1
    exact gap_lower_for_surplus hT hM (div_lt_div_of_pos_right (by linarith) hq0)
      ht ht0 (hnode i hi hi'.le) hy
  have hpos : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc W (2 * W))] f :=
    Filter.Eventually.of_forall (bandwidthSurplus_nonneg _ hM)
  have hbound : (b - a) * (U - fejerGapMass T / (18 * (q : ℝ) ^ 2)) + K / b - K / a ≤
      1 / 4 * W :=
    hint.trans ((intervalIntegral.integral_mono_interval ha hab.le hb hpos
      (hf.intervalIntegrable ..)).trans ((div_le_iff₀ hW).mp hm))
  have hba := sub_pos.mpr hab
  apply le_of_mul_le_mul_left _ hba
  change (b - a) * U ≤ (b - a) * (K / (a * b) + W / (4 * (b - a)) +
    fejerGapMass T / (18 * (q : ℝ) ^ 2))
  rw [mul_add, mul_add, show (b - a) * (K / (a * b)) = K / a - K / b by field_simp,
    show (b - a) * (W / (4 * (b - a))) = W / 4 by field_simp]
  linarith only [hbound]

private theorem bandwidth_bounds {T R : ℝ} (hT : 9 ≤ T)
    (hr : Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R) :
    3 < R * Real.log T ∧ (2 ≤ Ncount 0 T → 7 / 2 ≤ R * Real.log T) := by
  have hn := fejerGapBudget_nonneg T
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (fejerGapBudget T + 1) by linarith)
  have hR : 7 / 5 ≤ R := by
    refine le_trans ?_ hr
    nlinarith only [hs, hn, Real.sqrt_nonneg (2 * (fejerGapBudget T + 1))]
  constructor
  · have ht : (2 : ℝ) ^ 19 ≤ T ^ 6 :=
      (by norm_num : (2 : ℝ) ^ 19 ≤ 9 ^ 6).trans (pow_le_pow_left₀ (by norm_num) hT _)
    have hh := Real.log_le_log (by positivity) ht
    rw [Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    have hl : 43 / 20 ≤ Real.log T := by linarith only [hh, Real.log_two_gt_d9]
    linarith only [mul_le_mul hR hl (by norm_num) (by linarith : 0 ≤ R)]
  · intro hN
    have h15 : 15 ≤ T := by
      by_contra! h
      have hc : Ncount 0 T ≤ Ncount 0 15 := by
        rw [count_eq_sum, count_eq_sum]
        exact Finset.sum_le_sum_of_subset (ActualZeroCoshMass.cutoff_subset_of_le h.le)
      rw [XiFirstOrdinateCertificate.count_through_fifteen_eq_one] at hc
      omega
    have ht : (2 : ℝ) ^ 15 ≤ T ^ 4 :=
      (by norm_num : (2 : ℝ) ^ 15 ≤ 15 ^ 4).trans (pow_le_pow_left₀ (by norm_num) h15 _)
    have hh := Real.log_le_log (by positivity) ht
    rw [Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    have hl : 5 / 2 ≤ Real.log T := by linarith only [hh, Real.log_two_gt_d9]
    linarith only [mul_le_mul hR hl (by norm_num) (by linarith : 0 ≤ R)]

private theorem hull_strict {T R : ℝ} {M q : ℕ} (hT : 1 < T) (hM : 0 < M)
    (hq : 0 < q) (hr : Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R)
    (hm : bandwidthMean (R * Real.log T) (bandwidthSurplus (copyOrdinate T) M) ≤ 1 / 4)
    (ht : 2 < R * Real.log T * (q : ℝ)) :
    ∃ hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
      let t := R * Real.log T * (q : ℝ)
      let U := rationalGridMinimum T R M q hne - (distinctZeroCollision T : ℝ)
      0 ≤ U ∧ U < hullCost (fejerGapMass T) t q ⌈t⌉ ⌊2 * t⌋ := by
  let W := R * Real.log T
  let t := W * (q : ℝ)
  let k := (⌈t⌉ : ℝ)
  let l := (⌊2 * t⌋ : ℝ)
  change 2 < t at ht
  have hk : t ≤ k := Int.le_ceil _
  have hkl : k < l := by
    change (⌈t⌉ : ℝ) < (⌊2 * t⌋ : ℝ)
    linarith only [ht, Int.ceil_lt_add_one t, Int.lt_floor_add_one (2 * t)]
  have hgrid : ⌈W * (q : ℝ)⌉ < ⌊2 * W * (q : ℝ)⌋ := by
    rw [mul_assoc (2 : ℝ) W (q : ℝ)]
    exact_mod_cast (show (⌈t⌉ : ℝ) < (⌊2 * t⌋ : ℝ) from hkl)
  have hne : (rationalBandwidthGrid W q).Nonempty :=
    ⟨_, Finset.mem_Icc.mpr ⟨le_rfl, hgrid.le⟩⟩
  have hn := fejerGapBudget_nonneg T
  have hp : 0 < R := (Real.sqrt_pos.mpr (by linarith : 0 < 2 * (fejerGapBudget T + 1))).trans_le hr
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (fejerGapBudget T + 1) by linarith)
  have hsq : 2 * fejerGapBudget T < R ^ 2 := by
    nlinarith only [hs, mul_self_le_mul_self (Real.sqrt_nonneg _) hr]
  obtain ⟨hlo, hu⟩ := rationalGridMinimum_integrated hT hM hq hp hgrid hm hne
  refine ⟨hne, hlo, lt_of_le_of_lt hu ?_⟩
  rw [mul_assoc (2 : ℝ) (R * Real.log T) (q : ℝ)]
  change fejerGapBudget T * Real.log T ^ 2 / (k / q * (l / q)) +
      W / (4 * (l / q - k / q)) + _ < t ^ 2 / (2 * k * l) + t / (4 * (l - k)) + _
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < l := by linarith
  have hw := sub_pos.mpr hkl
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [← sub_div, show W / (4 * ((l - k) / q)) = t / (4 * (l - k)) by
    dsimp [t]; field_simp]
  refine add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ?_ le_rfl) le_rfl
  dsimp [t, W]
  have hlog := Real.log_pos hT
  field_simp
  linarith only [hsq]

/-- The complete-cell estimate implies the proposed refined interpolation
inequality for every positive q. Here qW > 2 follows from the radius. -/
theorem rationalGridMinimum_interpolation :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      ∃ hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        let t := R * Real.log T * (q : ℝ)
        let D := (Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1)
        let U := rationalGridMinimum T R M q hne - (distinctZeroCollision T : ℝ)
        0 ≤ U ∧ U < hullCost (fejerGapMass T) t q ⌈t⌉ ⌊2 * t⌋ ∧
        U < hullCost D t q ⌈t⌉ ⌊2 * t⌋ ∧ U < trimmedCost D t q := by
  obtain ⟨C, hC, hmean⟩ := exists_fejer_bandwidthMean_mesh
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hr hm
  let W := R * Real.log T
  let t := W * (q : ℝ)
  let D := (Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1)
  have hW : 3 < W := (bandwidth_bounds hT hr).1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht : 2 < t := by
    dsimp [t]
    linarith only [hW, mul_le_mul_of_nonneg_left hq1 (by linarith : 0 ≤ W)]
  have h := hmean T W (1 / 4) M hT (by linarith) (by norm_num) hM
    (by dsimp [W]; convert hm using 2; ring)
  obtain ⟨hne, hlo, hu⟩ := hull_strict (by linarith : 1 < T) hM hq hr h ht
  have hd : fejerGapMass T ≤ D := fejerGapMass_le_offDiagonal T
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hu' := lt_of_lt_of_le hu (show hullCost (fejerGapMass T) t q ⌈t⌉ ⌊2 * t⌋ ≤
    hullCost D t q ⌈t⌉ ⌊2 * t⌋ from
    add_le_add le_rfl (div_le_div_of_nonneg_right hd (by positivity)))
  exact ⟨hne, hlo, hu, hu', hu'.trans_le (hullCost_le_trimmedCost ht hq0
    ((fejerGapMass_nonneg T).trans hd) (Int.le_ceil _) (Int.ceil_lt_add_one _).le
    (Int.lt_floor_add_one _).le)⟩

/-- Unconditional ordinary floor recovery with a positive denominator at
least one third of the occurrence count, at the original mesh and radius. -/
theorem rationalGridMinimum_third :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      Ncount 0 T ≤ 3 * q →
      ∃ hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        let V := rationalGridMinimum T R M q hne
        (distinctZeroCollision T : ℝ) ≤ V ∧ V < (distinctZeroCollision T : ℝ) + 1 ∧
          ⌊V⌋ = (distinctZeroCollision T : ℤ) := by
  obtain ⟨C, hC, h⟩ := rationalGridMinimum_interpolation
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hr hm hd
  obtain ⟨hne, hlo, _, hu, _⟩ := h T R M q hT hM hq hr hm
  refine ⟨hne, sub_nonneg.mp hlo, ?_⟩
  have hb : rationalGridMinimum T R M q hne < (distinctZeroCollision T : ℝ) + 1 := by
    by_cases hs : Ncount 0 T ≤ 1
    · have hn := fejerGapBudget_nonneg T
      have hp := (Real.sqrt_pos.mpr (by linarith : 0 < 2 * (fejerGapBudget T + 1))).trans_le hr
      obtain ⟨hx, _, hv⟩ := rationalGridMinimum_small (by linarith) hp hM hq hs hne
      rw [hx, hv, Nat.cast_zero, zero_add]
      exact zero_lt_one
    have hW := (bandwidth_bounds hT hr).2 (by omega)
    have ht : 7 * (q : ℝ) ≤ 2 * (R * Real.log T * (q : ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg (α := ℝ) q)]
    have hh := hu.trans_le ((hullCost_le_one_iff hq ht).mpr hd)
    linarith only [hh]
  refine ⟨hb, Int.floor_eq_iff.mpr ?_⟩
  rw [Int.cast_natCast]
  exact ⟨sub_nonneg.mp hlo, hb⟩

/-- Under RH the recovered cross count is zero. There is no simplicity input. -/
theorem rationalGridMinimum_third_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      Ncount 0 T ≤ 3 * q →
      ∃ hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        let V := rationalGridMinimum T R M q hne
        0 ≤ V ∧ V < 1 ∧ ⌊V⌋ = 0 := by
  simpa only [distinctZeroCollision_zero_of_RH hRH, Nat.cast_zero, zero_add]
    using rationalGridMinimum_third

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.rationalGridMinimum_interpolation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalGridMinimum_interpolation

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.rationalGridMinimum_third' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalGridMinimum_third

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.rationalGridMinimum_third_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalGridMinimum_third_of_RH

end RiemannResearch.Analysis.MontgomeryFormFactor
