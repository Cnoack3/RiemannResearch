/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.MellinMaskDiagonal
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Coeff.NonSquarefree

/-!
# From localized Mellin readings to the full dyadic masked count

This uses the compact modulated test of LocalizedTwins. No input primality
filter, power exclusions or endpoint deletions are needed for bandCount.
The identification with the signed short-height rectangle uses RH.
-/

noncomputable section
open Filter Finset Zeta23 ArithmeticFunction
open scoped Topology ContDiff
namespace RiemannResearch.Analysis.MellinContourMask
open LocalizedTwins ActualZeroOrdinate FMZPrimeBlocks

/-- Linear interpolation between the two guaranteed regions. -/
def selectPrime (v : ℝ) : ℝ := min 1 (max 0 (4 * (v - 5/8)))

theorem select_exact {n : ℕ} (hn : 1 < n) {v : ℝ}
    (hv : |v - vonMangoldt n / Real.log n| ≤ 1/8) :
    selectPrime v = CalibratedTwins.indicator n := by
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  unfold selectPrime CalibratedTwins.indicator
  by_cases hp : n.Prime
  · rw [vonMangoldt_apply_prime hp,div_self hl.ne'] at hv
    rw [if_pos hp,min_eq_left]
    apply le_max_of_le_right
    linarith [(abs_le.mp hv).1]
  · have hb : vonMangoldt n / Real.log n ≤ 1/2 := by
      apply (div_le_iff₀ hl).mpr
      by_cases hz : vonMangoldt n = 0
      · rw [hz]; positivity
      · linarith [(XiPrime.vonMangoldt_le_log_sub_of_not_prime hz hp).1]
    have hz : 4*(v-5/8) ≤ 0 := by linarith [(abs_le.mp hv).2]
    rw [if_neg hp,max_eq_left hz,min_eq_right zero_le_one]

def bandBit (φ : ℝ → ℂ) (X n : ℕ) : ℝ :=
  selectPrime (CalibratedTwins.reading (height X) (kernel φ X) n)

def bandCount (φ : ℝ → ℂ) (X : ℕ) : ℝ :=
  CalibratedTwins.score (Ioc X (2*X)) (bandBit φ X)

theorem band_exact {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∀ᶠ X : ℕ in atTop, bandCount φ X = ((shiftSet X 2).card : ℝ) := by
  filter_upwards [all_jumps hf hs h0, eventually_ge_atTop 1] with X h hx
  have hbit (n : ℕ) (hl : X < n) (hu : n ≤ 2*X+2) :
      bandBit φ X n = CalibratedTwins.indicator n := by
    have hh := h n hl hu
    rw [CalibratedMultiplicity.psi_jump] at hh
    apply select_exact (by omega : 1 < n)
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
    exact hh.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have he : CalibratedTwins.count (Ioc X (2*X)) = (shiftSet X 2).card := by
    unfold CalibratedTwins.count shiftSet P
    congr 1
    ext p
    simp only [mem_filter,mem_Ioc]
    grind
  rw [← he, ← CalibratedTwins.score_exact,bandCount]
  unfold CalibratedTwins.score
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  rw [hbit n hl (by omega),hbit (n+2) (by omega) (by omega)]

theorem band_and_contour (rh : RiemannHypothesis) {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ X : ℕ in atTop, ∀ A : ℝ, 0 < A → cutoff A = ∅ →
      bandCount φ X = dyadicRead A (L*((X : ℝ) + 1)) X := by
  obtain ⟨L,hL,hh⟩ := linear_height rh
  have ht : Tendsto (fun X : ℕ => (X:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun X : ℕ => (X:ℝ)) (g := fun X => (X:ℝ)+1)
      (fun X => by change (X : ℝ) ≤ (X : ℝ) + 1; linarith) tendsto_natCast_atTop_atTop
  refine ⟨L,hL,?_⟩
  filter_upwards [ht.eventually hh,band_exact hf hs h0] with X h hb
  intro A ha hbase
  rw [hb,dyadic_exact (h A ha hbase)]

end RiemannResearch.Analysis.MellinContourMask
