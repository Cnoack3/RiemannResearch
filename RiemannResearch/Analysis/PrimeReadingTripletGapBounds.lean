import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Two adjacent physical gaps from three readings of the same prime power

The inverse bound is restricted to one half turn. Rank validity excludes
the artificial endpoint in the extended ordinate array. -/

noncomputable section
open Zeta23
namespace RiemannResearch.Analysis.PrimeReadingTripletGapBounds
open ActualZeroOrdinate OrdinateLagPhase

theorem phaseChord_exact (u a b : ℝ) :
    ‖phase u b - phase u a‖ = 2 * |Real.sin (u*(b-a)/2)| := by
  have hid : phase u b - phase u a =
      phase u a * (Complex.exp (Complex.I * (u * (b-a) : ℝ)) - 1) := by
    unfold phase
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hid, norm_mul, norm_phase, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp

theorem phaseChord_halfTurn {u a b : ℝ} (hu : 0 ≤ u) (hab : a ≤ b)
    (hwin : u*(b-a) ≤ Real.pi) :
    (2/Real.pi)*(u*(b-a)) ≤ ‖phase u b - phase u a‖ ∧
      ‖phase u b - phase u a‖ ≤ u*(b-a) := by
  have hx := mul_nonneg hu (sub_nonneg.mpr hab)
  constructor
  · rw [phaseChord_exact]
    have h := Real.mul_le_sin (x := u*(b-a)/2) (by linarith) (by linarith)
    linarith only [h, le_abs_self (Real.sin (u*(b-a)/2))]
  · simpa only [abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr hab)] using
      phase_norm_sub_le u b a

/-- Adding one full turn gives exactly the same prime reading. -/
theorem phaseChord_period {u : ℝ} (hu : u ≠ 0) (a : ℝ) :
    phase u (a + 2 * Real.pi / u) = phase u a := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [phaseChord_exact, show u * (a + 2 * Real.pi / u - a) / 2 = Real.pi by
    field_simp [hu] <;> ring, Real.sin_pi, abs_zero, mul_zero]

/-- The normalized ordinate phase of p^h at the original chronological rank. -/
def primePowerReading (p h : ℕ) (T : ℝ) (j : ℕ) : ℂ :=
  phase ((h : ℝ)*Real.log (p : ℝ)) (cutoffOrdinate T j)

theorem triplet_pair_gap_bounds {p h : ℕ} (hp : Nat.Prime p) (T : ℝ) (j : ℕ)
    (_hvalid : j+2 < Ncount 0 T)
    (hwin : ∀ i < 2, ((h:ℝ)*Real.log (p:ℝ)) * cutoffGap T (j+i) ≤ Real.pi) :
    ∀ i < 2,
      (2/Real.pi) * (((h:ℝ)*Real.log (p:ℝ)) * cutoffGap T (j+i)) ≤
        ‖primePowerReading p h T (j+i+1) - primePowerReading p h T (j+i)‖ ∧
      ‖primePowerReading p h T (j+i+1) - primePowerReading p h T (j+i)‖ ≤
        ((h:ℝ)*Real.log (p:ℝ)) * cutoffGap T (j+i) := by
  have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hu := mul_nonneg (Nat.cast_nonneg h) (Real.log_nonneg hp1)
  intro i hi
  exact phaseChord_halfTurn hu (cutoffOrdinate_monotone T (Nat.le_succ (j+i))) (hwin i hi)

/-- For positive prime powers the measured chord itself brackets each physical gap. -/
theorem triplet_inverse_gap_bounds {p h : ℕ} (hp : Nat.Prime p) (hh : 0 < h)
    (T : ℝ) (j : ℕ) (hvalid : j+2 < Ncount 0 T)
    (hwin : ∀ i < 2, ((h:ℝ)*Real.log (p:ℝ)) * cutoffGap T (j+i) ≤ Real.pi) :
    ∀ i < 2, let u := (h:ℝ)*Real.log (p:ℝ)
             let c := ‖primePowerReading p h T (j+i+1) - primePowerReading p h T (j+i)‖
             c/u ≤ cutoffGap T (j+i) ∧ cutoffGap T (j+i) ≤ Real.pi*c/(2*u) := by
  have hu : 0 < (h:ℝ)*Real.log (p:ℝ) :=
    mul_pos (Nat.cast_pos.mpr hh) (Real.log_pos (by exact_mod_cast hp.one_lt))
  intro i hi
  dsimp only
  obtain ⟨hl, hr⟩ := triplet_pair_gap_bounds hp T j hvalid hwin i hi
  constructor
  · exact (div_le_iff₀ hu).mpr (by simpa only [mul_comm] using hr)
  · apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hu)).mpr
    have hl' : (2 * (((h:ℝ)*Real.log (p:ℝ)) * cutoffGap T (j+i))) / Real.pi ≤
        ‖primePowerReading p h T (j+i+1) - primePowerReading p h T (j+i)‖ := by
      convert hl using 1 <;> ring
    linarith only [(div_le_iff₀ Real.pi_pos).mp hl']

/-- Three balanced real frequencies test both chronological gaps. Setting
u=log p and a,b integer gives signed powers -a, a-b, b at the three labels. -/
theorem balanced_triplet_test (T u a b : ℝ) (j : ℕ) :
    phase (-a*u) (cutoffOrdinate T j) *
      phase ((a-b)*u) (cutoffOrdinate T (j+1)) *
      phase (b*u) (cutoffOrdinate T (j+1+1)) =
      phase u (a*cutoffGap T j + b*cutoffGap T (j+1)) := by
  unfold phase cutoffGap
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end RiemannResearch.Analysis.PrimeReadingTripletGapBounds
