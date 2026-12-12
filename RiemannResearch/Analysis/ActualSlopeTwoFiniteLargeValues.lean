/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuarticDetectorWeakTail
import RiemannResearch.Analysis.DirichletTailMeanSquare
import RiemannResearch.Analysis.DyadicInverseMiddleCoefficients
import RiemannResearch.Analysis.ActualInghamCriticalMoment
import RiemannResearch.Analysis.ActualSlopeTwoCompactDetector
import RiemannResearch.Analysis.ActualSelbergTransitionWindow
import RiemannResearch.Analysis.ActualSelbergDetectorIngham
import RiemannResearch.Analysis.ActualSelbergDensityAssembly
import RiemannResearch.Analysis.ActualZeroDensityLogExcess
import RiemannResearch.Analysis.ActualSelbergUnitBand
import RiemannResearch.Analysis.ActualBGSTBDensity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Finite large values for the critical-line middle inverse

The Ingham–Selberg endpoint site and `RH/DyadicInverseDetectorEndpoint.md`, (4),
supply the detector and the physical contour argument. The comparison below records
the Perron shift and Littlewood rectangle as a separate analytic input. The finite
level and moment hypotheses concern the original coefficients on the physical interval.
The far-strip reference is Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh,
§6, (6.5), <https://arxiv.org/html/2306.04799v1#S6.E5>.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace RiemannResearch.Analysis.InghamInverse

/-- The filter of sufficiently large physical heights that are powers of two. -/
abbrev detectorDyadicHeights : Filter ℝ :=
  atTop ⊓ Filter.principal (Set.range (fun j : ℕ => (2 : ℝ) ^ j))

/-- The physical critical-line measure for one dyadic zero window (S, 2S]. -/
abbrev detectorMeasure (S : ℝ) : Measure ℝ :=
  volume.restrict (Icc (2 * S / 3) (3 * S))

/-- The detector uses the same normalized mollifier in both factors and its
actual Dirichlet inverse in both prefixes. The terminal cutoff removes floor(S^0.84). -/
def criticalInverseMiddle (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ)
    (hm : ∀ S, m S 1 = 1) (S t : ℝ) : ℂ :=
  let q := detectorInverse (m S) (hm S)
  let U := ⌊S ^ (53 / 100 : ℝ)⌋₊
  let R := ⌊S⌋₊ - ⌊S ^ (84 / 100 : ℝ)⌋₊
  riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
    DirichletMeanSquare.tailPartial (m S) (1 / 2) 0 (D S) t *
    (DirichletMeanSquare.tailPartial q (1 / 2) 0 R t -
      DirichletMeanSquare.tailPartial q (1 / 2) 0 U t)

theorem continuous_criticalInverseMiddle (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ)
    (hm : ∀ S, m S 1 = 1) (S : ℝ) : Continuous (criticalInverseMiddle D m hm S) :=
  (InghamMollifier.continuous_critical_zeta.mul
    (DirichletMeanSquare.continuous_tailPartial _ _ _ _)).mul
    ((DirichletMeanSquare.continuous_tailPartial _ _ _ _).sub
      (DirichletMeanSquare.continuous_tailPartial _ _ _ _))

/-- Quartic cost below the level V and the rescaled first moment above it. -/
def middleQuarticCost (S : ℝ) (g : ℝ → ℂ) (V : ℝ) : ℝ :=
  (∫ t in {t | ‖g t‖ ≤ V}, Real.log (1 + (‖g t‖ / V) ^ 4) ∂detectorMeasure S) +
    (∫ t in {t | V < ‖g t‖}, ‖g t‖ ∂detectorMeasure S) / V

/-- Combine a weak-square bound for the retained levels with the first moment
of the rejected values. The mass of the physical interval is 7S/3. -/
theorem middleQuarticCost_le_of_firstMoment {S A B V : ℝ} (hS : 1 ≤ S)
    (hA : 0 ≤ A) {g : ℝ → ℂ} (hg : Continuous g) (hV : 1 ≤ V)
    (hweak : ∀ z ∈ Icc 1 V, (detectorMeasure S).real {t | z < ‖g t‖} ≤ A * S / z ^ 2)
    (htail : (∫ t in {t | V < ‖g t‖}, ‖g t‖ ∂detectorMeasure S) ≤ B * S / V) :
    middleQuarticCost S g V ≤ (Real.pi * (A + 3) + B) * (S / V ^ 2) := by
  have hs := zero_lt_one.trans_le hS
  have hv := zero_lt_one.trans_le hV
  have hμ : (detectorMeasure S).real univ ≤ (A + 3) * S := by
    rw [detectorMeasure, measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le (by linarith only [hs])]
    nlinarith only [mul_nonneg hA hs.le, hs]
  have hcost := quartic_log_truncated_of_finite_weak_square (detectorMeasure S)
    hg.measurable hV (A := (A + 3) * S) (by positivity) hμ (by
      intro z hz
      apply (hweak _ hz).trans
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : A ≤ A + 3) hs.le) (sq_nonneg _))
  apply (add_le_add hcost (div_le_div_of_nonneg_right htail hv.le)).trans
  apply le_of_eq
  ring

/-- At test scale V only levels through V² are needed for the physical cost.
The coefficients in this estimate are uniform in S and V. -/
theorem middleQuarticCost_le_of_finite_levels {S A B w : ℝ} (hS : 1 ≤ S)
    (hA : 0 ≤ A) {g : ℝ → ℂ} (hg : Continuous g)
    (h43 : (∫ t, ‖g t‖ ^ (4 / 3 : ℝ) ∂detectorMeasure S) ≤ B * S)
    (hweak : ∀ z ∈ Icc 1 (S ^ (2 * w)),
      (detectorMeasure S).real {t | z < ‖g t‖} ≤ A * S / z ^ 2)
    {V : ℝ} (hV : V ∈ Icc 1 (S ^ w)) :
    middleQuarticCost S g V ≤ (Real.pi * (A + 3) + 3 * A + B) * (S / V ^ 2) := by
  have hs := zero_lt_one.trans_le hS
  have hv := zero_lt_one.trans_le hV.1
  have hVV : V ≤ V ^ 2 := by nlinarith only [mul_nonneg hv.le (sub_nonneg.mpr hV.1)]
  have htop : V ^ 2 ≤ S ^ (2 * w) := calc
    _ ≤ (S ^ w) ^ 2 := pow_le_pow_left₀ hv.le hV.2 2
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; push_cast; rw [mul_comm w]
  have hci : Continuous (fun t => ‖g t‖ ^ (4 / 3 : ℝ)) :=
    hg.norm.rpow_const (fun _ => Or.inr (by norm_num))
  have htail := firstMoment_tail_of_finite_weak_square (detectorMeasure S)
    hg.norm.measurable (fun _ => norm_nonneg _) hV.1 (mul_nonneg hA hs.le)
    (hci.integrableOn_Icc) h43 (fun z hz => hweak _ ⟨hV.1.trans hz.1, hz.2.trans htop⟩)
  have hlarge : (∫ t in {t | V < ‖g t‖}, ‖g t‖ ∂detectorMeasure S) ≤ (3 * A + B) * S / V :=
    htail.trans_eq (by ring)
  simpa only [add_assoc] using middleQuarticCost_le_of_firstMoment hS hA hg hV.1
    (fun z hz => hweak z ⟨hz.1, hz.2.trans (hVV.trans htop)⟩) hlarge

end RiemannResearch.Analysis.InghamInverse

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open InghamInverse

/-- Physical Perron–Littlewood comparison at a regular left edge. The three
terms pay for the controlled blocks, the two parts of the middle, and the caps. -/
def MiddleQuarticContourComparison (b : ℝ) (g : ℝ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ σ ∈ Icc (1 / 2 : ℝ) b,
    2 < (σ - 1 / 2) * Real.log S →
    ∃ v ∈ Icc (1 / 2 : ℝ) σ, (σ - v) * Real.log S ∈ Icc (1 / 2 : ℝ) 1 ∧
      let V := S ^ (v - 1 / 2)
      rightLogExcessWindow S (2 * S) v ≤
        C * (S / V ^ 2 + middleQuarticCost S (g S) V + Real.log S)

/-- Two adjacent power-of-two windows cover each real-height dyadic window.
The constants are uniform because the slope-two power lies in [0,1]. -/
private theorem compact_windows_from_dyadic_heights {b C H : ℝ} (hb : b ≤ 1)
    (hC : 0 ≤ C) (hH : 1 < H)
    (h : ∀ T : ℝ, 2 * H ≤ T → T / 2 ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
      ∀ σ ∈ Icc (1 / 2 : ℝ) b,
        rightInclusiveWindow (T / 2) T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) :
    ∃ D H' : ℝ, 0 ≤ D ∧ 1 < H' ∧ ∀ T : ℝ, 2 * H' ≤ T →
      ∀ σ ∈ Icc (1 / 2 : ℝ) b,
        rightInclusiveWindow (T / 2) T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T := by
  refine ⟨8 * C, 2 * H, by positivity, by linarith, ?_⟩
  intro T hT σ hσ
  have ht : 2 ≤ T := by linarith only [hT, hH]
  have ht0 : 0 < T := by linarith only [ht]
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (show 1 ≤ T / 2 by linarith) (by norm_num : (1 : ℝ) < 2)
  let P := (2 : ℝ) ^ j
  have hp : 0 < P := by dsimp [P]; positivity
  have h₁ : P ≤ T / 2 := hj
  have h₂ : T / 2 < 2 * P := by simpa only [P, pow_succ'] using hj'
  have hPH : H ≤ P := by linarith only [h₂, hT]
  have hP1 : 2 * P / 2 = P := by ring
  have hP2 : 4 * P / 2 = 2 * P := by ring
  have hleft := h (2 * P) (by linarith only [hPH]) (by rw [hP1]; exact ⟨j, rfl⟩) σ hσ
  have hright := h (4 * P) (by linarith only [hPH, hp])
    (by rw [hP2]; exact ⟨j + 1, by simp only [P, pow_succ']⟩) σ hσ
  rw [hP1] at hleft
  rw [hP2] at hright
  have hcover : rightInclusiveWindow (T / 2) T σ ≤
      rightInclusiveWindow P (2 * P) σ + rightInclusiveWindow (2 * P) (4 * P) σ := by
    rw [rightInclusiveWindow_eq_sub (by linarith only [ht0] : T / 2 ≤ T),
      rightInclusiveWindow_eq_sub (by linarith only [hp] : P ≤ 2 * P),
      rightInclusiveWindow_eq_sub (by linarith only [hp] : 2 * P ≤ 4 * P)]
    have hmono := rightInclusiveCount_monotone_height σ
    linarith only [hmono h₁, hmono (show T ≤ 4 * P by linarith only [h₂])]
  let p := 2 * (1 - σ)
  have hp0 : 0 ≤ p := by dsimp [p]; linarith only [hσ.2, hb]
  have hp1 : p ≤ 1 := by dsimp [p]; linarith only [hσ.1]
  have hlog : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) ht0.ne']
    linarith only [Real.log_le_log (by norm_num : 0 < (2 : ℝ)) ht]
  have hpower : (2 * T) ^ p ≤ 2 * T ^ p := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht0.le _)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hp1
  have bound {X : ℝ} (hX : 1 ≤ X) (hXT : X ≤ 2 * T) :
      C * X ^ p * Real.log X ≤ 4 * C * T ^ p * Real.log T := by
    have hXp := (Real.rpow_le_rpow (zero_le_one.trans hX) hXT hp0).trans hpower
    have hXl := (Real.log_le_log (zero_lt_one.trans_le hX) hXT).trans hlog
    calc
      _ ≤ C * (2 * T ^ p) * (2 * Real.log T) := mul_le_mul
        (mul_le_mul_of_nonneg_left hXp hC) hXl (Real.log_nonneg hX)
          (mul_nonneg hC (mul_nonneg (by norm_num) (Real.rpow_nonneg ht0.le _)))
      _ = _ := by ring
  have hl := hleft.trans (bound (by linarith only [hPH, hH]) (by linarith only [h₁, ht0]))
  have hr := hright.trans (bound (by linarith only [hPH, hH]) (by linarith only [h₁]))
  change rightInclusiveWindow (T / 2) T σ ≤ 8 * C * T ^ p * Real.log T
  calc
    _ ≤ 4 * C * T ^ p * Real.log T + 4 * C * T ^ p * Real.log T :=
      hcover.trans (add_le_add hl hr)
    _ = _ := by ring

/-- From a physical quartic cost and the regular-edge comparison to the actual
compact dyadic count. Each zero copy contributes its horizontal gap. -/
theorem compact_dyadic_oneLog_of_middleQuarticCost {g : ℝ → ℝ → ℂ} {b : ℝ}
    (hb1 : b < 1) (hrect : MiddleQuarticContourComparison b g) {A : ℝ} (hA : 0 ≤ A)
    (hcost : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ V ∈ Icc 1 (S ^ (b - 1 / 2)),
      middleQuarticCost S (g S) V ≤ A * (S / V ^ 2)) :
    SlopeTwoDyadicWindows b := by
  obtain ⟨C, hC, hc⟩ := hrect
  obtain ⟨B, hB, hb⟩ := exists_selberg_form_on_logarithmic_strip 2 (2 + Real.log 2) (by norm_num)
  obtain ⟨L, hL⟩ := eventually_atTop.1 (eventually_inf_principal.1 (hc.and hcost))
  let k := 2 * (1 - b)
  have hk : 0 < k := by dsimp [k]; linarith
  let D := 2 * (C * (1 + A + 1 / k)) * Real.exp 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply compact_windows_from_dyadic_heights (C := max B D) (H := max 9 L) hb1.le
    (hB.le.trans (le_max_left _ _)) (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 9) (le_max_left _ _))
  intro T hT hdyadic σ hσ
  let S := T / 2
  have hS9 : 9 ≤ S := by dsimp [S]; linarith only [hT, le_max_left (9 : ℝ) L]
  have hSL : L ≤ S := by dsimp [S]; linarith only [hT, le_max_right (9 : ℝ) L]
  have hT9 : 9 ≤ T := by dsimp [S] at hS9; linarith
  have hST : 2 * S = T := by dsimp [S]; ring
  have hs : 1 < S := by linarith only [hS9]
  have hs0 := zero_lt_one.trans hs
  have hl := Real.log_pos hs
  have hST' : S ≤ T := by rw [← hST]; linarith only [hs0]
  have hlo := Real.log_le_log hs0 hST'
  have hexp : 0 ≤ 2 * (1 - σ) := by linarith only [hσ.2, hb1]
  have htlog := hl.le.trans hlo
  have hpow := Real.rpow_nonneg (hs0.le.trans hST') (2 * (1 - σ))
  have hinc {c : ℝ} (h : c ≤ max B D) :
      c * T ^ (2 * (1 - σ)) * Real.log T ≤ max B D * T ^ (2 * (1 - σ)) * Real.log T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hpow) htlog
  by_cases hnear : (σ - 1 / 2) * Real.log S ≤ 2
  · apply le_trans _ (hinc (le_max_left _ _))
    have hlog : Real.log T = Real.log 2 + Real.log S := by
      rw [← hST, Real.log_mul (by norm_num) hs0.ne']
    have hwidth : (σ - 1 / 2) * Real.log T ≤ 2 + Real.log 2 := by
      rw [hlog, mul_add]
      have h := mul_le_mul_of_nonneg_right (show σ - 1 / 2 ≤ 1 by linarith only [hσ.2, hb1])
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      linarith only [h, hnear]
    have hraw := hb T hT9 σ hwidth
    rw [show 1 - 2 * (σ - 1 / 2) = 2 * (1 - σ) by ring] at hraw
    apply le_trans _ hraw
    rw [rightInclusiveWindow_eq_sub hST']
    exact sub_le_self _ (rightInclusiveCount_nonneg _ _)
  · obtain ⟨v, hv, hgap, he⟩ := (hL S hSL hdyadic).1 σ hσ (lt_of_not_ge hnear)
    let V := S ^ (v - 1 / 2)
    let P := S ^ (2 * (1 - v))
    have hV : V ∈ Icc 1 (S ^ (b - 1 / 2)) :=
      ⟨Real.one_le_rpow hs.le (sub_nonneg.mpr hv.1),
       Real.rpow_le_rpow_of_exponent_le hs.le (by linarith only [hv.2, hσ.2])⟩
    have heq : S / V ^ 2 = P := by
      dsimp [V, P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      nth_rw 1 [← Real.rpow_one S]
      rw [← Real.rpow_sub hs0]
      congr 1
      push_cast
      ring
    have hcap : Real.log S ≤ (1 / k) * P := by
      have he₀ : Real.log S * k ≤ S ^ k := by
        rw [Real.rpow_def_of_pos hs0]
        linarith only [Real.add_one_le_exp (Real.log S * k)]
      have he₁ : S ^ k ≤ P := Real.rpow_le_rpow_of_exponent_le hs.le
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hv.2.trans hσ.2) 1) (by norm_num))
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hk).mpr (he₀.trans he₁)
    have hpart := (hL S hSL hdyadic).2 V hV
    change rightLogExcessWindow S (2 * S) v ≤ C * (S / V ^ 2 + middleQuarticCost S (g S) V + Real.log S) at he
    rw [heq] at he hpart
    have hbound : rightLogExcessWindow S (2 * S) v ≤ C * ((1 + A + 1 / k) * P) :=
      he.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hpart, hcap]) hC)
    have hw := rightInclusiveWindow_mul_gap_le S (2 * S) v σ hv.2
    have hw0 := rightInclusiveWindow_nonneg S (2 * S) σ
    have hcount : rightInclusiveWindow S (2 * S) σ ≤ 2 * (C * (1 + A + 1 / k)) * P * Real.log S := by
      nlinarith only [mul_le_mul_of_nonneg_right (hw.trans hbound) hl.le,
        mul_le_mul_of_nonneg_left hgap.1 hw0]
    have hshift : P ≤ Real.exp 2 * S ^ (2 * (1 - σ)) := by
      dsimp [P]
      rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0, ← Real.exp_add, Real.exp_le_exp]
      nlinarith only [hgap.2]
    apply le_trans _ (hinc (le_max_right _ _))
    change rightInclusiveWindow S T σ ≤ _
    rw [← hST]
    calc
      _ ≤ 2 * (C * (1 + A + 1 / k)) * P * Real.log S := hcount
      _ ≤ (2 * (C * (1 + A + 1 / k))) * (Real.exp 2 * S ^ (2 * (1 - σ))) * Real.log S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift (by positivity)) hl.le
      _ = D * S ^ (2 * (1 - σ)) * Real.log S := by dsimp [D]; ring
      _ ≤ D * (2 * S) ^ (2 * (1 - σ)) * Real.log (2 * S) := by
        rw [hST]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le hST' hexp) hD)
          hlo hl.le (mul_nonneg hD hpow)

/-- Specialize the uniform little-o statement of BGSTB (6.5) at the detector's
upper edge. The fixed margin is 3/160 and the chosen little-o tolerance is one. -/
theorem slopeTwo_far_four_fifths_of_bgstb_six_five
    (h : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      ∀ σ ∈ Icc (25 / 32 + η) 1, rightInclusiveCount T σ ≤ ε * T ^ (2 * (1 - σ))) :
    ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (4 / 5 : ℝ) 1,
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ)) := by
  simpa only [show (25 / 32 + 3 / 160 : ℝ) = 4 / 5 by norm_num, one_mul] using
    h (3 / 160) (by norm_num) 1 zero_lt_one

/-- Finite large values for the actual centered middle and its four-thirds budget
feed the quartic detector, regular-edge comparison, and compact windows. The last tested amplitude is S^(2b-1). -/
theorem compact_windows_of_middle_dyadic_levels {b : ℝ} (hb : b < 1)
    (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ) (hm : ∀ S, m S 1 = 1)
    (hrect : MiddleQuarticContourComparison b (criticalInverseMiddle D m hm))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h43 : ∀ᶠ S : ℝ in detectorDyadicHeights,
      (∫ t, ‖criticalInverseMiddle D m hm S t‖ ^ (4 / 3 : ℝ) ∂detectorMeasure S) ≤ B * S)
    (hmesh : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ n : ℕ, (2 : ℝ) ^ n ≤ S ^ (2 * (b - 1 / 2)) →
      (detectorMeasure S).real {t | (2 : ℝ) ^ n < ‖criticalInverseMiddle D m hm S t‖} ≤
        A * S / ((2 : ℝ) ^ n) ^ 2) :
    SlopeTwoDyadicWindows b := by
  apply compact_dyadic_oneLog_of_middleQuarticCost hb hrect
    (A := Real.pi * (4 * A + 3) + 3 * (4 * A) + B) (by positivity)
  have hlarge : ∀ᶠ S : ℝ in detectorDyadicHeights, 1 ≤ S :=
    (eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_left
  filter_upwards [hlarge, h43, hmesh] with S hS hmoment hlevels
  intro V hV
  have hall := finite_weak_square_of_dyadic_levels (detectorMeasure S)
    (fun t => ‖criticalInverseMiddle D m hm S t‖) (mul_nonneg hA (zero_le_one.trans hS)) hlevels
  exact middleQuarticCost_le_of_finite_levels (w := b - 1 / 2) hS (A := 4 * A) (by positivity)
    (continuous_criticalInverseMiddle D m hm S) hmoment
    (fun z hz => by simpa only [mul_assoc] using hall z hz) hV

/-- At slope 8/5 the detector tests only V up to S^(1/5) and dyadic
amplitudes up to S^(2/5). Both analytic estimates and the one-log Ingham
input are displayed separately. -/
theorem uniformSelbergDensity_eight_fifths_of_middle_dyadic_levels
    (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ) (hm : ∀ S, m S 1 = 1)
    (hrect : MiddleQuarticContourComparison (7 / 10) (criticalInverseMiddle D m hm))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h43 : ∀ᶠ S : ℝ in detectorDyadicHeights,
      (∫ t, ‖criticalInverseMiddle D m hm S t‖ ^ (4 / 3 : ℝ) ∂detectorMeasure S) ≤ B * S)
    (hmesh : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ n : ℕ, (2 : ℝ) ^ n ≤ S ^ (2 / 5 : ℝ) →
      (detectorMeasure S).real {t | (2 : ℝ) ^ n < ‖criticalInverseMiddle D m hm S t‖} ≤
        A * S / ((2 : ℝ) ^ n) ^ 2)
    (hi : DyadicInghamOneLog) : UniformSelbergDensity (8 / 5) := by
  have hw : SlopeTwoDyadicWindows (7 / 10) := by
    apply compact_windows_of_middle_dyadic_levels (by norm_num) D m hm hrect hA hB h43
    rw [show 2 * ((7 / 10 : ℝ) - 1 / 2) = 2 / 5 by norm_num]
    exact hmesh
  exact hw.of_ingham_oneLog (by norm_num) (by norm_num) (by norm_num) hi

/-- Finite large values for the actual centered middle and its four-thirds budget
feed the quartic detector, regular-edge comparison, and a far-strip bound of the strength supplied by BGSTB (6.5). -/
theorem uniformSelbergDensity_two_of_middle_dyadic_levels_far
    (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ) (hm : ∀ S, m S 1 = 1)
    (hrect : MiddleQuarticContourComparison (4 / 5) (criticalInverseMiddle D m hm))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h43 : ∀ᶠ S : ℝ in detectorDyadicHeights,
      (∫ t, ‖criticalInverseMiddle D m hm S t‖ ^ (4 / 3 : ℝ) ∂detectorMeasure S) ≤ B * S)
    (hmesh : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ n : ℕ, (2 : ℝ) ^ n ≤ S ^ (3 / 5 : ℝ) →
      (detectorMeasure S).real {t | (2 : ℝ) ^ n < ‖criticalInverseMiddle D m hm S t‖} ≤
        A * S / ((2 : ℝ) ^ n) ^ 2)
    (hfar : ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (4 / 5 : ℝ) 1,
      rightInclusiveCount T σ ≤ T ^ (2 * (1 - σ))) : UniformSelbergDensity 2 := by
  apply uniformSelbergDensity_two_of_compact_dyadic_far (b := (4 / 5 : ℝ)) (by norm_num) _ hfar
  apply compact_windows_of_middle_dyadic_levels (by norm_num) D m hm hrect hA hB h43
  rw [show 2 * ((4 / 5 : ℝ) - 1 / 2) = 3 / 5 by norm_num]
  exact hmesh

/-- Finite large values for the actual centered middle and its four-thirds budget
feed the quartic detector, regular-edge comparison, and named far-strip estimates. -/
theorem uniformSelbergDensity_two_of_middle_dyadic_levels
    (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ) (hm : ∀ S, m S 1 = 1)
    (hrect : MiddleQuarticContourComparison (4 / 5) (criticalInverseMiddle D m hm))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h43 : ∀ᶠ S : ℝ in detectorDyadicHeights,
      (∫ t, ‖criticalInverseMiddle D m hm S t‖ ^ (4 / 3 : ℝ) ∂detectorMeasure S) ≤ B * S)
    (hmesh : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ n : ℕ, (2 : ℝ) ^ n ≤ S ^ (3 / 5 : ℝ) →
      (detectorMeasure S).real {t | (2 : ℝ) ^ n < ‖criticalInverseMiddle D m hm S t‖} ≤
        A * S / ((2 : ℝ) ^ n) ^ 2)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hfree : BellottiKorobovVinogradovCount) : UniformSelbergDensity 2 := by
  exact uniformSelbergDensity_two_of_middle_dyadic_levels_far D m hm hrect hA hB h43 hmesh
    (by simpa only [one_mul] using
      eventually_slopeTwo_far_lewko (b := (4 / 5 : ℝ)) (by norm_num) hL hH hfree 1 zero_lt_one)

/-- The continuous-level test for the physical middle inverse, with BGSTB
(6.5) as its far-strip input. The contour comparison and the uniform physical
four-thirds moment refer to exactly the same middle polynomial. -/
theorem uniformSelbergDensity_two_of_middle_finite_levels_bgstb
    (D : ℝ → ℕ) (m : ℝ → ArithmeticFunction ℂ) (hm : ∀ S, m S 1 = 1)
    (hrect : MiddleQuarticContourComparison (4 / 5) (criticalInverseMiddle D m hm))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h43 : ∀ᶠ S : ℝ in detectorDyadicHeights,
      (∫ t, ‖criticalInverseMiddle D m hm S t‖ ^ (4 / 3 : ℝ) ∂detectorMeasure S) ≤ B * S)
    (hlevels : ∀ᶠ S : ℝ in detectorDyadicHeights, ∀ z ∈ Icc 1 (S ^ (3 / 5 : ℝ)),
      (detectorMeasure S).real {t | z < ‖criticalInverseMiddle D m hm S t‖} ≤ A * S / z ^ 2)
    (hfar : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      ∀ σ ∈ Icc (25 / 32 + η) 1, rightInclusiveCount T σ ≤ ε * T ^ (2 * (1 - σ))) :
    UniformSelbergDensity 2 := by
  apply uniformSelbergDensity_two_of_compact_dyadic_far (b := (4 / 5 : ℝ)) (by norm_num) _
    (slopeTwo_far_four_fifths_of_bgstb_six_five hfar)
  apply compact_dyadic_oneLog_of_middleQuarticCost (by norm_num) hrect
    (A := Real.pi * (A + 3) + 3 * A + B) (by positivity)
  have hlarge : ∀ᶠ S : ℝ in detectorDyadicHeights, 1 ≤ S :=
    (eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_left
  filter_upwards [hlarge, h43, hlevels] with S hS hmoment htest
  intro V hV
  exact middleQuarticCost_le_of_finite_levels (w := 4 / 5 - 1 / 2) hS hA (continuous_criticalInverseMiddle D m hm S)
    hmoment (by rwa [show 2 * ((4 / 5 : ℝ) - 1 / 2) = 3 / 5 by norm_num]) hV

/-- The moving abscissa already has the one-log endpoint with coefficient one
from reflection and the cumulative zero count. -/
theorem eventually_slopeTwo_moving_endpoint_oneLog :
    ∀ᶠ T : ℝ in atTop, rightInclusiveCount T (1 / 2 + 1 / (2 * Real.log T)) ≤
      T * Real.log T / Real.exp 1 := by
  have hpi : 1 < 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hlog : 1 ≤ Real.log (4 * Real.pi) := by
    apply (Real.le_log_iff_exp_le (by positivity)).2
    linarith only [Real.exp_one_lt_three, Real.pi_gt_three]
  have hband := eventually_slopeTwo_unit_microscopic (h := (0 : ℝ))
    (by linarith only [Real.log_pos hpi])
  filter_upwards [hband, eventually_gt_atTop (1 : ℝ)] with T hb hT
  have hL := Real.log_pos hT
  have hσ : 1 / 2 ≤ 1 / 2 + 1 / (2 * Real.log T) :=
    le_add_of_nonneg_right (by positivity)
  have hval : (1 / 2 + 1 / (2 * Real.log T) - 1 / 2) * Real.log T = 1 / 2 := by
    field_simp [hL.ne']; ring
  have hx := hb _ hσ (by rw [hval, zero_div, add_zero]; linarith only [hlog])
  have hp := bgstb_scaled_height hT (1 / 2)
  rw [show (1 / 2 : ℝ) / Real.log T = 1 / (2 * Real.log T) by ring,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num] at hp
  rw [hp] at hx
  simpa only [div_mul_eq_mul_div] using hx

end RiemannResearch.Analysis.ActualZeroOrdinate
