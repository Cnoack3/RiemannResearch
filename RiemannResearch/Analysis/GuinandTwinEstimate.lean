import RiemannResearch.Analysis.GuinandTwinBand
import RiemannResearch.Analysis.GuinandBandMass
import RiemannResearch.Analysis.TwinSiteDensity
import RiemannResearch.Analysis.GuinandTwinEnvelope
import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.CalibratedMultiplicity
import RiemannResearch.Analysis.PrimeParetoInversion
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The first Pareto degree detects a twin in a moving band

Source: GuinandTwinBand.pdf, equation (3), for the target and the signed weights.
The proof here uses two Fourier envelopes and zero density of the sieve survivors.
All occurrences, ties and identical labels are included. No assumption about
the existence of twin pairs is made in the error estimate.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ContDiff
namespace RiemannResearch.Analysis.GuinandTwinBand
open ActualZeroOrdinate CalibratedTwins LocalizedTwins

/-- The signed part dropped by the degree-one Pareto kernel. -/
def residual (φ : ℝ → ℂ) (X : ℕ) : ℝ :=
  mixed (sites X) (height X) (kernel φ X) (PrimePareto.phaseLoss 1 (height X))

def siteScore (φ : ℝ → ℂ) (X : ℕ) : ℝ :=
  score (sites X) (reading (height X) (kernel φ X))

theorem exact_split (φ : ℝ → ℂ) {X : ℕ} (ht : 0 < height X) :
    first φ X - (count (sites X) : ℝ) =
      (siteScore φ X - (count (sites X) : ℝ)) - residual φ X := by
  rw [first_eq φ X ht, siteScore, residual,
    mixed_split (sites X) (height X) (kernel φ X) 1 (height X) 1]
  simp only [pow_one]
  ring

private theorem scale_calc {X : ℕ} (hx : 1 < (X : ℝ)) (A C : ℝ) :
    (128 * scale X A ^ 2 / (X : ℝ)^2) * (C * X * Real.log X)^2 =
      (8 * A^2 * C^2) / X := by
  have hl := Real.log_pos hx
  have hp : 0 < (X : ℝ) := by linarith
  unfold scale width
  simp only [div_pow, mul_pow, Real.sq_sqrt hp.le]
  field_simp
  ring

theorem residual_bound (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      |residual φ X| ≤ K * ((sites X).card / (X : ℝ)) := by
  classical
  obtain ⟨A,hA,ha⟩ := strip_bound hf hs
  obtain ⟨C,hC,hc⟩ := band_mass
  refine ⟨8 * A^2 * C^2, by positivity, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 2] with X hsum hx
  have hx1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx0 : 0 < (X : ℝ) := by linarith
  let t := copyOrdinate (2 * height X)
  have hm : (∑ i, 1 / q X (t i)) ≤ C * X * Real.log X := hsum
  have hnn : 0 ≤ ∑ i, 1 / q X (t i) :=
    Finset.sum_nonneg (fun i _ => (one_div_pos.mpr (q_pos X (t i))).le)
  have he : (8 * A^2 * C^2) * ((sites X).card / (X : ℝ)) =
      ∑ _n ∈ sites X, (8 * A^2 * C^2) / X := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [residual, mixed, he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  obtain ⟨hlo,hup⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
  let w := fun (m : ℕ) (i : Copies (2 * height X)) =>
    wave (height X) (kernel φ X) m i / Real.log m
  have hw := wave_bound rh hA ha hx hlo (by omega : n ≤ 2 * X + 2)
  have hv := wave_bound rh hA ha hx (by omega : X < n+2) (by omega : n+2 ≤ 2 * X + 2)
  rw [show Real.log ((n : ℝ) + 2) = Real.log (n+2 : ℕ) by push_cast; rfl]
  refine (pair_sum_bound hx0 t (w n) (w (n+2)) hw hv).trans ?_
  rw [← scale_calc hx1 A C]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hm 2) (by positivity)

theorem site_bound {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∀ᶠ X : ℕ in atTop, |siteScore φ X - (count (sites X) : ℝ)| ≤
      (sites X).card / (X : ℝ) := by
  classical
  filter_upwards [jump hf hs h0, eventually_ge_atTop 2] with X hX hx
  have hx' : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < (X : ℝ) := by linarith
  have hd : 1 / (8 * (X : ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold siteScore
  refine (score_bound _ _ (δ := 1 / (8 * (X : ℝ))) ?_).trans ?_
  · intro n hn
    obtain ⟨hi,h1,h2⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
    rw [← jump_indicator (site_valid h1 (by omega)), ← jump_indicator (site_valid h2 (by omega))]
    exact ⟨hX n hl (by omega) h1, hX (n+2) (by omega) (by omega) h2⟩
  · calc
      _ ≤ (sites X).card * ((1 / (8 * (X : ℝ))) * 8) := by gcongr; linarith
      _ = _ := by field_simp

/-- Absolute error on the moving window, with no prime-pair lower input. -/
theorem first_error (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      |first φ X - (count (sites X) : ℝ)| ≤ K * ((sites X).card / (X : ℝ)) := by
  obtain ⟨K,hK,h⟩ := residual_bound rh hf hs
  refine ⟨1 + K, by positivity, ?_⟩
  filter_upwards [h, site_bound hf hs h0, eventually_ge_atTop 1] with X hr he hx
  have hp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  rw [exact_split φ (show 0 < height X by unfold height; positivity), add_mul, one_mul]
  exact (abs_sub _ _).trans (add_le_add he hr)

theorem first_error_zero (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    Tendsto (fun X : ℕ => |first φ X - (count (sites X) : ℝ)|) atTop (𝓝 0) := by
  obtain ⟨K,_,he⟩ := first_error rh hf hs h0
  have ht := sites_density_zero.const_mul K
  rw [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he ht

/-- A one-sided bound for every sufficiently large window. -/
theorem first_lower (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, -ε < first φ X := by
  filter_upwards [(first_error_zero rh hf hs h0).eventually (gt_mem_nhds hε)] with X hx
  linarith [(abs_lt.mp hx).1, Nat.cast_nonneg (α := ℝ) (count (sites X))]

theorem first_window_iff (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∀ᶠ X : ℕ in atTop, 1 / 2 < first φ X ↔ 0 < count (sites X) := by
  filter_upwards [(first_error_zero rh hf hs h0).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X hx
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  constructor
  · intro h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero] at hu
    linarith
  · intro h
    have hp : (1 : ℝ) ≤ count (sites X) := by exact_mod_cast (show 1 ≤ count (sites X) from h)
    linarith

/-- The two directions of equation (3), with the error obligation discharged. -/
theorem first_twins_iff (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    (∃ᶠ X : ℕ in atTop, 1 / 2 < first φ X) ↔ Twins := by
  apply first_twins_of_error φ (fun _ => 1)
  filter_upwards [(first_error_zero rh hf hs h0).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X h
  exact ⟨le_rfl, by simpa only [one_mul] using h⟩

/-- Any fixed strictly positive amount on a cofinal sequence would suffice. -/
theorem first_positive_iff (rh : RiemannHypothesis) {φ : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ φ) (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ᶠ X : ℕ in atTop, ε < first φ X) ↔ Twins := by
  constructor
  · rintro ⟨ε, hε, h⟩
    apply (count_iff sites_covers).mp
    apply (h.and_eventually ((first_error_zero rh hf hs h0).eventually
      (gt_mem_nhds hε))).mono
    rintro X ⟨hx,he⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, sub_zero] at he
    exact (not_lt_of_ge hx.le) (abs_lt.mp he).2
  · exact fun h => ⟨1 / 2, by norm_num, (first_twins_iff rh hf hs h0).mpr h⟩

end RiemannResearch.Analysis.GuinandTwinBand
