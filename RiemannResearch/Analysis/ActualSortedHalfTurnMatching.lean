/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingArcDiscrepancy
import RiemannResearch.Analysis.ActualHorizontalHalfTurnMatching
import RiemannResearch.Analysis.ActualLandauOperatorResidual
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.FourierStarDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sorted half-turns of the actual zero occurrences

The explicit-formula input is the uniform envelope obtained from
Ford and Zaharescu, *On the distribution of imaginary parts of zeros of the
Riemann zeta function*, Lemma 1. Positive-slope Selberg density and the
one-dimensional Erdős–Turán inequality are separate hypotheses. Sorting is
performed after reduction modulo one. The result measures antipodal phase
error and leaves a signed horizontal moment in the endpoint equivalence.
-/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open SortedPhaseMatching ZeroOrdinate

/-- Ford–Zaharescu's uniform prime-formula envelope before taking
the uniform O(T) bound. The constant works for every frequency in the band. -/
def FordZaharescuHeightEnvelope (C : ℝ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ v : ℝ, Real.pi ≤ |v| → |v| ≤ Real.log T / 8 →
    ‖landauSum T v‖ ≤ C * (T * (1 + |v|) * Real.exp (-|v| / 2) +
      Real.exp (|v| / 2) * (Real.log (2 * T) + |v|) ^ 2 +
      Real.exp (-|v| / 2) * Real.log (2 * T) / |v|)

def copyTurn (T u : ℝ) (i : Copies T) : ℝ :=
  Int.fract (u * copyOrdinate T i / (2 * Real.pi))

def phaseSortedCopies (T u : ℝ) : Fin (Zeta23.Ncount 0 T) ≃ Copies T :=
  sortedLabels (Fintype.equivFinOfCardEq (card_copies T)).symm (copyTurn T u)

def sortedCopyTurns (T u : ℝ) : Fin (Zeta23.Ncount 0 T) → ℝ :=
  copyTurn T u ∘ phaseSortedCopies T u

theorem sortedCopyTurns_monotone (T u : ℝ) : Monotone (sortedCopyTurns T u) :=
  monotone_sortedLabels _ _

theorem sortedCopyTurns_mem (T u : ℝ) (j : Fin (Zeta23.Ncount 0 T)) :
    sortedCopyTurns T u j ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The permutation is total even at an empty cutoff. -/
def sortedHalfTurnPerm (T u : ℝ) : Equiv.Perm (Copies T) :=
  (phaseSortedCopies T u).symm.trans ((halfRank _).trans (phaseSortedCopies T u))

theorem sortedHalfTurnPerm_at_rank (T u : ℝ) (j : Fin (Zeta23.Ncount 0 T)) :
    sortedHalfTurnPerm T u (phaseSortedCopies T u j) =
      phaseSortedCopies T u (halfRank _ j) := by simp [sortedHalfTurnPerm]

theorem sortedHalfTurnPerm_involutive (T u : ℝ) : Function.Involutive (sortedHalfTurnPerm T u) := by
  intro i
  obtain ⟨j, rfl⟩ := (phaseSortedCopies T u).surjective i
  rw [sortedHalfTurnPerm_at_rank, sortedHalfTurnPerm_at_rank, halfRank_involutive _ _]

private theorem phase_fract_turn (z : ℝ) : turnPhase (Int.fract z) = turnPhase z := by
  unfold turnPhase OrdinateLagPhase.phase
  have h : Complex.I * ((2 * Real.pi * z : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * Int.fract z : ℝ) : ℂ) +
        (⌊z⌋ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [Int.fract]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem turnPhase_copyTurn (T u : ℝ) (i : Copies T) :
    turnPhase (copyTurn T u i) = phase u (copyOrdinate T i) := by
  rw [copyTurn, phase_fract_turn]
  unfold turnPhase OrdinateLagPhase.phase phase
  rw [show 2 * Real.pi * (u * copyOrdinate T i / (2 * Real.pi)) = u * copyOrdinate T i by
    field_simp [Real.pi_ne_zero]]
  exact congrArg Complex.exp (mul_comm _ _)

theorem sorted_fourierCoeff_eq (T u : ℝ) (k : ℕ) :
    fourierCoeff (sortedCopyTurns T u) k =
      ordinateSum T ((k : ℝ) * u) / (Zeta23.Ncount 0 T : ℂ) := by
  classical
  rw [SortedPhaseMatching.fourierCoeff, ordinateSum, sum_eq_copies]
  congr 1
  change _ = ∑ i : Copies T, phase ((k : ℝ) * u) (copyOrdinate T i)
  rw [← Equiv.sum_comp (phaseSortedCopies T u) (fun i : Copies T =>
    phase ((k : ℝ) * u) (copyOrdinate T i))]
  apply Finset.sum_congr rfl
  intro j _
  change (turnPhase (copyTurn T u _)) ^ k = _
  rw [turnPhase_copyTurn]
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The actual total chord error, with the finite-sample parity allowance. -/
theorem sortedHalfTurn_sum_le {T u D : ℝ} (hN : 0 < Zeta23.Ncount 0 T)
    (hD : StarBound (sortedCopyTurns T u) D) :
    (∑ i, ‖phase u (copyOrdinate T (sortedHalfTurnPerm T u i)) + phase u (copyOrdinate T i)‖) ≤
      (Zeta23.Ncount 0 T : ℝ) * (4 * Real.pi * D) + Real.pi + 2 := by
  classical
  calc
    _ = ∑ j : Fin (Zeta23.Ncount 0 T),
        ‖turnPhase (sortedCopyTurns T u (halfRank _ j)) + turnPhase (sortedCopyTurns T u j)‖ := by
      rw [← Equiv.sum_comp (phaseSortedCopies T u) (fun i : Copies T =>
        ‖phase u (copyOrdinate T (sortedHalfTurnPerm T u i)) + phase u (copyOrdinate T i)‖)]
      apply Finset.sum_congr rfl
      intro j _
      simp [sortedHalfTurnPerm_at_rank, sortedCopyTurns, turnPhase_copyTurn]
    _ ≤ _ := sorted_chord_sum_le (sortedCopyTurns_monotone T u) (sortedCopyTurns_mem T u) hD hN

/-- The kth coefficient in the genuine Landau/Selberg band, uniform in k.
The count on the left and in the density estimate includes multiplicities. -/
theorem sorted_harmonic_le {T u S K : ℝ} {k : ℕ} (hT : 1 < T) (hS : 0 ≤ S)
    {slope : ℝ} (hslope : 0 < slope) (hD : SelbergDensityBound T S slope)
    (hband : |(k : ℝ) * u| ≤ slope / 2 * Real.log T) (hLau : ‖landauSum T ((k : ℝ) * u)‖ ≤ K * T)
    (hcount : (1 / (16 * Real.pi)) * T * Real.log T ≤ (Zeta23.Ncount 0 T : ℝ)) :
    ‖fourierCoeff (sortedCopyTurns T u) k‖ ≤ (16 * Real.pi * K) / Real.log T +
      ((128 / (3 * slope ^ 2)) * Real.pi * S) * u ^ 2 / (Real.log T) ^ 2 * (k : ℝ) ^ 2 := by
  have hL := Real.log_pos hT
  let v := (k : ℝ) * u
  rw [sorted_fourierCoeff_eq]
  have h := ordinate_single_mode_sqrtLog_le (u := v) (a := slope)
    (B := v^2 / Real.log T) hT hS hslope (by positivity) hD
    (by change |(k : ℝ) * u| ≤ _; linarith only [hband])
    (by rw [div_mul_cancel₀ _ hL.ne']) hLau hcount
  apply h.trans_eq
  dsimp [v]
  field_simp [hL.ne', Real.pi_ne_zero]
  ring

/-- Discrepancy at any positive admissible integer cutoff, before optimizing H. -/
theorem sorted_star_le_of_landau_selberg {T u S K E : ℝ} {H : ℕ}
    (hT : 1 < T) (hS : 0 ≤ S) (hK : 0 ≤ K) {slope : ℝ} (hslope : 0 < slope) (hd : SelbergDensityBound T S slope)
    (hcount : (1 / (16 * Real.pi)) * T * Real.log T ≤ (Zeta23.Ncount 0 T : ℝ))
    (hE : 0 ≤ E) (hET : ErdosTuranStar E) (hH : 0 < H)
    (hb : ∀ k ∈ Finset.Icc 1 H, |(k : ℝ) * u| ≤ slope / 2 * Real.log T)
    (hLandau : ∀ k ∈ Finset.Icc 1 H, ‖landauSum T ((k : ℝ) * u)‖ ≤ K * T) :
    StarBound (sortedCopyTurns T u) (E * (1 / (H : ℝ) +
      (16 * Real.pi * K / Real.log T) * (1 + Real.log H) +
      ((128 / (3 * slope ^ 2)) * Real.pi * S * u ^ 2 / (Real.log T) ^ 2) * (H : ℝ) ^ 2)) := by
  have hL := Real.log_pos hT
  have ht : 0 < T := by linarith
  have hn : 0 < (Zeta23.Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  apply fourier_star_le (by exact_mod_cast hn) (sortedCopyTurns_mem T u) hE hET
    (by positivity) (by positivity) hH
  intro k hk
  exact sorted_harmonic_le hT hS hslope hd (hb k hk) (hLandau k hk) hcount

private theorem eventual_cubeRoot_band {b : ℝ} (hb : 0 < b) {c : ℝ} {u : ℝ → ℝ} (hc : 0 < c)
    (hu : Tendsto (fun T => |u T| / Real.sqrt (Real.log T)) atTop (𝓝 c)) :
    ∀ᶠ T : ℝ in atTop, Real.pi ≤ |u T| ∧
      (u T)^2 ≤ (c + 1)^2 * Real.log T ∧
      (Real.log T) ^ (1 / 3 : ℝ) * |u T| ≤ b * Real.log T := by
  have hs : Tendsto (fun T : ℝ => Real.sqrt (Real.log T)) atTop atTop := by
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), hu.eventually_le_const (by linarith : c < c + 1),
    hu.eventually_const_lt (by linarith : c / 2 < c), hs.eventually_ge_atTop (2 * Real.pi / c),
    hr.eventually_ge_atTop ((c + 1) / b)] with T hT hhi hlo hs hr
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have hs0 := Real.sqrt_pos.2 hL
  change (c + 1) / b ≤ L ^ (1 / 6 : ℝ) at hr
  have hu1 := (div_le_iff₀ hs0).mp hhi
  have hu0 := (le_div_iff₀ hs0).mp hlo.le
  have hπ := (div_le_iff₀ hc).mp hs
  have he : (L ^ (1 / 3 : ℝ) * Real.sqrt L) * L ^ (1 / 6 : ℝ) = L := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL, ← Real.rpow_add hL]
    norm_num
  refine ⟨by linarith only [hu0, hπ], ?_, ?_⟩
  · have h := pow_le_pow_left₀ (abs_nonneg _) hu1 2
    simpa only [sq_abs, mul_pow, Real.sq_sqrt hL.le] using h
  · change L ^ (1 / 3 : ℝ) * |u T| ≤ b * L
    have h1 := mul_le_mul_of_nonneg_left hu1 (Real.rpow_pos_of_pos hL (1/3 : ℝ)).le
    have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp hr)
      (mul_nonneg (Real.rpow_pos_of_pos hL (1/3 : ℝ)).le hs0.le)
    linarith only [congrArg (fun x => b * x) he, h1, h2]

/-- At |u| ~ c √log T the floor cutoff H = ⌊(log T)^(1/3)⌋ lies entirely
in the band. The resulting star bound holds simultaneously at every endpoint. -/
theorem eventually_sorted_star_cubeRoot {c C E : ℝ} {u : ℝ → ℝ} (hc : 0 < c)
    (hu : Tendsto (fun T => |u T| / Real.sqrt (Real.log T)) atTop (𝓝 c))
    (hC : 0 ≤ C) (hFZ : FordZaharescuHeightEnvelope C)
    {slope : ℝ} (hslope : 0 < slope) (hSel : UniformSelbergDensity slope) (hE : 0 ≤ E) (hET : ErdosTuranStar E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ T in atTop,
      StarBound (sortedCopyTurns T (u T)) (M / (Real.log T) ^ (1 / 3 : ℝ)) := by
  obtain ⟨S,T₀,hS,_,hd⟩ := hSel
  let A := 16 * Real.pi * (14 * C)
  let B := (128 / (3 * slope ^ 2)) * Real.pi * S * (c + 1)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨E * (2 + A + B), by positivity, ?_⟩
  have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp Real.tendsto_log_atTop
  filter_upwards [eventual_cubeRoot_band (b := 1 / 8) (by norm_num) hc hu,
    eventual_cubeRoot_band (b := slope / 2) (by positivity) hc hu,
    eventually_landau_height_bound_of_fz_envelope hC hFZ,
    eventually_count_ge_log, eventually_ge_atTop T₀, eventually_gt_atTop (1 : ℝ),
    hr.eventually_ge_atTop 2] with T hband hsband hlau hcount hT₀ hT hR
  let L := Real.log T
  let R := L ^ (1 / 3 : ℝ)
  have hL : 0 < L := Real.log_pos hT
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL _
  have hcube : R ^ 3 = L := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  have hN : 0 < (Zeta23.Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  change 2 ≤ R at hR
  apply cubeRoot_fourier_star_le (R := R) (by exact_mod_cast hN) (sortedCopyTurns_mem T (u T))
    hE hET hA hB hR
  intro k hk
  obtain ⟨hk1, hkH⟩ := Finset.mem_Icc.mp hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkR : (k : ℝ) ≤ R := (Nat.cast_le.mpr hkH).trans (Nat.floor_le hR0.le)
  have hv1 : Real.pi ≤ |(k : ℝ) * u T| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hband.1.trans (le_mul_of_one_le_left (abs_nonneg _) hk')
  have hv2 : |(k : ℝ) * u T| ≤ L / 8 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hkR (abs_nonneg _)).trans (by linarith only [hband.2.2])
  have hv3 : |(k : ℝ) * u T| ≤ slope / 2 * L := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hkR (abs_nonneg _)).trans hsband.2.2
  have hm := sorted_harmonic_le hT hS hslope (hd T hT₀) hv3 (hlau _ hv1 hv2) hcount
  rw [hcube]
  apply hm.trans
  change A / L + ((128 / (3 * slope ^ 2)) * Real.pi * S) * (u T)^2 / L^2 * (k : ℝ)^2 ≤
    A / L + (B / L) * (k : ℝ)^2
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ((128 / (3 * slope ^ 2)) * Real.pi * S) * ((c+1)^2 * L) / L^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hband.2.1 (by positivity)) (sq_nonneg L)
    _ = _ := by dsimp [B]; field_simp [hL.ne']

/-- In the repository's height-times-log normalization the rounding cost is
O(1/(T log T)); the count estimate converts the star bound to O(L^(-1/3)). -/
theorem eventually_sorted_unmarked_cubeRoot {u : ℝ → ℝ}
    (hstar : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ T in atTop,
      StarBound (sortedCopyTurns T (u T)) (M / (Real.log T) ^ (1 / 3 : ℝ))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T in atTop,
      unmarkedHalfTurnError T (u T) (sortedHalfTurnPerm T (u T)) ≤
        A / (Real.log T) ^ (1 / 3 : ℝ) := by
  obtain ⟨M,hM,hm⟩ := hstar
  obtain ⟨C,hC,hcount⟩ := exists_count_le_height_log
  refine ⟨C * (4 * Real.pi * M) + Real.pi + 2, by positivity, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_count_ge_log] with T hstar hT hL hcount'
  let R := (Real.log T) ^ (1 / 3 : ℝ)
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith
  have hr : 0 < R := Real.rpow_pos_of_pos hl _
  have hN : 0 < (Zeta23.Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount'
  have hrL : R ≤ Real.log T := by
    simpa [R] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/3 : ℝ) ≤ 1)
  have hrTL : R ≤ T * Real.log T :=
    hrL.trans (le_mul_of_one_le_left hl.le (by linarith))
  rw [unmarkedHalfTurnError]
  apply (div_le_iff₀ (mul_pos ht hl)).mpr
  apply (sortedHalfTurn_sum_le (by exact_mod_cast hN) hstar).trans
  have h1 := mul_le_mul_of_nonneg_right (hcount T hT)
    (show 0 ≤ 4 * Real.pi * (M / R) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hrTL (show 0 ≤ Real.pi + 2 by positivity)
  have h3 : Real.pi + 2 ≤ (Real.pi + 2) / R * (T * Real.log T) := by
    calc
      Real.pi + 2 ≤ ((Real.pi + 2) * (T * Real.log T)) / R := (le_div_iff₀ hr).mpr h2
      _ = _ := by ring
  calc
    _ ≤ C * T * Real.log T * (4 * Real.pi * (M / R)) +
        (Real.pi + 2) / R * (T * Real.log T) := by linarith only [h1,h3]
    _ = _ := by dsimp [R]; ring

/-- The geometric premise of the unmarked endpoint transfer, with the
specified sorted permutation at every height. -/
theorem sorted_unmarked_premise {u : ℝ → ℝ}
    (hm : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T in atTop,
      unmarkedHalfTurnError T (u T) (sortedHalfTurnPerm T (u T)) ≤
        A / (Real.log T) ^ (1 / 3 : ℝ)) :
    Tendsto (fun T => (Real.log (Real.log T)) ^ 4 *
      unmarkedHalfTurnError T (u T) (sortedHalfTurnPerm T (u T))) atTop (𝓝 0) := by
  obtain ⟨A,_,hA⟩ := hm
  have hlim : Tendsto (fun T : ℝ => (Real.log (Real.log T)) ^ 4 /
      (Real.log T) ^ (1/3 : ℝ)) atTop (𝓝 0) := by
    have h := isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3)
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      h.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  apply squeeze_zero' _ _ (by simpa using (tendsto_const_nhds (x := A)).mul hlim)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have ht : 0 < T := by linarith
    have hl := Real.log_pos hT
    unfold unmarkedHalfTurnError
    positivity
  · filter_upwards [hA] with T h
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Real.log (Real.log T))^4)).trans_eq
    ring

/-- The actual Ingham fourth moment gives the quantitative marked phase
error O((log log T)^2 / (log T)^(1/6)) for the sorted occurrence permutation. -/
theorem eventually_sorted_weighted_sixthRoot {u : ℝ → ℝ}
    (hm : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T in atTop,
      unmarkedHalfTurnError T (u T) (sortedHalfTurnPerm T (u T)) ≤
        A / (Real.log T) ^ (1 / 3 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T in atTop,
      halfTurnPhaseError T (u T) (sortedHalfTurnPerm T (u T)) ≤
        B * (Real.log (Real.log T)) ^ 2 / (Real.log T) ^ (1 / 6 : ℝ) := by
  obtain ⟨K,hK,hk⟩ := eventually_halfTurnPhaseError_sq_le
  obtain ⟨A,hA,ha⟩ := hm
  refine ⟨Real.sqrt (2 * K * A), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hk,ha,eventually_gt_atTop (1 : ℝ)] with T hk ha hT
  have hl := Real.log_pos hT
  let v := (Real.log T) ^ (1/6 : ℝ)
  have hv : 0 < v := Real.rpow_pos_of_pos hl _
  have hv2 : v ^ 2 = (Real.log T) ^ (1/3 : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  let e := halfTurnPhaseError T (u T) (sortedHalfTurnPerm T (u T))
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  apply (sq_le_sq₀ he (by positivity)).mp
  calc
    e ^ 2 ≤ _ := hk (u T) (sortedHalfTurnPerm T (u T))
    _ ≤ 2 * K * (Real.log (Real.log T))^4 * (A / (Real.log T)^(1/3 : ℝ)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = (Real.sqrt (2*K*A) * (Real.log (Real.log T))^2 / v)^2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← hv2]
      ring


private theorem unmarked_abs_frequency (T v : ℝ) (p : Equiv.Perm (Copies T)) :
    unmarkedHalfTurnError T |v| p = unmarkedHalfTurnError T v p := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    unfold unmarkedHalfTurnError
    simp only [phase_neg, ← star_add, norm_star]

private theorem imbalance_neg_frequency (T v : ℝ) (p : Equiv.Perm (Copies T)) :
    halfTurnImbalance T (-v) p = star (halfTurnImbalance T v p) := by
  classical
  simp [halfTurnImbalance, phase_neg]

private theorem zero_limit_iff_of_norm_eq {f g : ℝ → ℂ} (h : ∀ T, ‖f T‖ = ‖g T‖) :
    Tendsto f atTop (𝓝 0) ↔ Tendsto g atTop (𝓝 0) := by
  constructor
  · intro hf
    exact squeeze_zero_norm (fun T => (h T).symm.le) (by simpa using hf.norm)
  · intro hg
    exact squeeze_zero_norm (fun T => (h T).le) (by simpa using hg.norm)

/-- Sign-changing frequencies are allowed. Use the same permutation built
from u on the positive-frequency transfer and conjugate at each negative u. -/
theorem sqrtLog_horizontal_transfer_iff_sorted_imbalance {c C E : ℝ} {u : ℝ → ℝ}
    (hc : 0 < c) (hu : Tendsto (fun T => |u T| / Real.sqrt (Real.log T)) atTop (𝓝 c))
    (hC : 0 ≤ C) (hFZ : FordZaharescuHeightEnvelope C)
    {slope : ℝ} (hslope : 0 < slope) (hSel : UniformSelbergDensity slope) (hE : 0 ≤ E) (hET : ErdosTuranStar E) :
    Tendsto (fun T => (landauSum T (u T) - ordinateSum T (u T)) / (T : ℂ)) atTop (𝓝 0) ↔
      Tendsto (fun T => halfTurnImbalance T (u T) (sortedHalfTurnPerm T (u T))) atTop (𝓝 0) := by
  let p (T : ℝ) := sortedHalfTurnPerm T (u T)
  have hgeom := sorted_unmarked_premise (eventually_sorted_unmarked_cubeRoot
    (eventually_sorted_star_cubeRoot hc hu hC hFZ hslope hSel hE hET))
  have hpos := sqrtLog_horizontal_transfer_iff_of_unmarked_matching (u := fun T => |u T|)
    hc.ne' hu p (by simpa only [p, unmarked_abs_frequency] using hgeom)
  refine Iff.trans (zero_limit_iff_of_norm_eq (g := fun T =>
    (landauSum T |u T| - ordinateSum T |u T|) / (T : ℂ)) ?_) (hpos.trans ?_)
  · intro T
    rcases le_total 0 (u T) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, landauSum_neg, ordinateSum_neg, norm_div, norm_div,
        ← star_sub, norm_star]
  · apply zero_limit_iff_of_norm_eq
    intro T
    rcases le_total 0 (u T) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, imbalance_neg_frequency, norm_star]

end RiemannResearch.Analysis.ActualZeroOrdinate
