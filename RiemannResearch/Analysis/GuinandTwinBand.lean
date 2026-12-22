import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.PrimeParetoInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Empirical normalization and transfer of a mixed error bound.
The one-mode limit uses (T,2T]. The raw pair limits use (0,T].
The local degree-one transfer below uses a separately stated analytic estimate.
Sources: user-provided GuinandTwinBand.pdf, equations (1)–(3) and page 6,
UnifiedPrimeOrdinate.off_window_limit and CalibratedTwins.count_iff.
-/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.GuinandTwinBand
open ActualZeroOrdinate CalibratedTwins UnifiedPrimeOrdinate

/-- The zero-detuning case of the raw Fourier mode in the positive band.
The fixed integer may be any valid site, independently of the height. -/
theorem band_limit {n : ℕ} (hv : Valid n) :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℂ) / (T : ℂ)) *
      ((coeff n : ℂ) * (ordinateSum (2 * T) (Real.log n) - ordinateSum T (Real.log n))
        / (Ncount 0 T : ℂ))) atTop (𝓝 (indicator n : ℂ)) := by
  have h2 : Tendsto (fun T : ℝ => 2 * T) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0 : ℝ)] with T hb ht
    linarith
  have h := (((channel_limit hv).comp h2).const_mul (2 : ℂ)).sub (channel_limit hv)
  rw [show (2 : ℂ) * (indicator n : ℂ) - (indicator n : ℂ) = (indicator n : ℂ) by ring] at h
  apply h.congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T hN hT
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  simp only [Function.comp_apply, channel]
  push_cast
  field_simp

/-- Average the raw pair sum over the square of the occurrence count. -/
def empirical (X : ℕ) (T : ℝ) : ℂ :=
  ∑ n ∈ sites X, (coeff (n+2) : ℂ) * coeff n *
    (off T (Real.log (n+2:ℕ)) (Real.log n) / (Ncount 0 T : ℂ)^2)

theorem scaled_eq (X : ℕ) {T : ℝ} (hN : 0 < Ncount 0 T) (hT : 0 < T) :
    ((Ncount 0 T : ℂ) / (T : ℂ))^2 * empirical X T =
    ∑ n ∈ sites X, offSite T n := by
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [empirical, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold offSite
  field_simp

theorem empirical_zero {X : ℕ} (hx : 2 ≤ X) :
    Tendsto (empirical X) atTop (𝓝 0) := by
  have h := (tendsto_complex_height_div_count.pow 2).mul (off_window_limit hx)
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T hN hT
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [← scaled_eq X hN hT]
  field_simp

theorem empirical_scaled_limit {X : ℕ} (hx : 2 ≤ X) :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℂ) / (T : ℂ))^2 * empirical X T)
      atTop (𝓝 (count (sites X) : ℂ)) := by
  apply (off_window_limit hx).congr'
  filter_upwards [eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T hN hT
  exact (scaled_eq X hN hT).symm

theorem empirical_twins_iff :
    (∃ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      1 / 2 < (((Ncount 0 T : ℂ) / (T : ℂ))^2 * empirical X T).re) ↔ Twins := by
  rw [← off_twins_iff]
  constructor
  · intro h
    apply h.mono
    intro X hX
    filter_upwards [hX, eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T h hN hT
    rwa [scaled_eq X hN hT] at h
  · intro h
    apply h.mono
    intro X hX
    filter_upwards [hX, eventually_count_pos, eventually_gt_atTop (0 : ℝ)] with T h hN hT
    rwa [scaled_eq X hN hT]

/-- Exact degree-one kernel after evaluating the Pareto transform. -/
def first (φ : ℝ → ℂ) (X : ℕ) : ℝ :=
  let T := LocalizedTwins.height X
  mixed (sites X) T (LocalizedTwins.kernel φ X) (fun d => T^2 / (T^2 + d^2))

theorem kernel_eq {T : ℝ} (ht : 0 < T) :
    (fun d : ℝ => T^2 / (T^2 + d^2)) =
      (fun d => 1 - (PrimePareto.phaseLoss 1 T d)^1) := by
  funext d
  rw [PrimePareto.phaseLoss_eq one_ne_zero ht, PrimePareto.transform, pow_one]
  field_simp
  ring

theorem first_eq (φ : ℝ → ℂ) (X : ℕ) (ht : 0 < LocalizedTwins.height X) :
    first φ X = mixed (sites X) (LocalizedTwins.height X) (LocalizedTwins.kernel φ X)
      (fun d => 1 - (PrimePareto.phaseLoss 1 (LocalizedTwins.height X) d)^1) := by
  rw [← kernel_eq ht]
  rfl

/-- The independent analytic input is the uniform approximation, with a
strict half-unit margin. It does not assert the positivity of any count. -/
theorem first_twins_of_error (φ : ℝ → ℂ) (c : ℕ → ℝ)
    (he : ∀ᶠ X : ℕ in atTop, 1 ≤ c X ∧
      |first φ X - c X * (count (sites X) : ℝ)| < 1 / 2) :
    (∃ᶠ X : ℕ in atTop, 1 / 2 < first φ X) ↔ Twins := by
  rw [← count_iff sites_covers]
  constructor
  · intro h
    apply (h.and_eventually he).mono
    rintro X ⟨hx, _, heX⟩
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, mul_zero, sub_zero] at heX
    exact (not_lt_of_ge hx.le) (abs_lt.mp heX).2
  · intro h
    apply (h.and_eventually he).mono
    rintro X ⟨hx, hc, heX⟩
    have hn : (1 : ℝ) ≤ count (sites X) := by exact_mod_cast (show 1 ≤ count (sites X) from hx)
    have hp := mul_le_mul hc hn zero_le_one (zero_le_one.trans hc)
    linarith [(abs_lt.mp heX).1]

end RiemannResearch.Analysis.GuinandTwinBand
