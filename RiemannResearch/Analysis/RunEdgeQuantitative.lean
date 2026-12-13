import RiemannResearch.Analysis.RunEdgePrefactor
import RiemannResearch.Analysis.RunEdgeSurvivors
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.RelativeLogError
import RiemannResearch.Analysis.SharedPrimeArrayBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quantitative marked prefactors, uniformly in every real tilt

The exact identity from commit 053f3dc910cfd82e451114893eaa9a171cf17d55
is used before estimating anything. A two-sided CDF sandwich gives the
sum of ordinary actual-ordinate error, exceptional fraction, and the
endpoint modulus at the field budget. At half a positive reference CDF
the centered logarithmic error is at most twice the relative error.

All ordinary CDF estimates below are explicit hypotheses. This module
does not provide an actual-ordinate Airy convergence theorem. Moving
levels require estimates at their moving neighboring levels; fixed-level
pointwise convergence is not silently substituted for those estimates.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- The two endpoint oscillations suffice for the CDF sandwich. For a
monotone CDF and B ≥ 0 this is its symmetric local modulus on the interval. -/
def edgeCDFModulus (F : ℝ → ℝ) (s B : ℝ) : ℝ :=
  max |F (s - B) - F s| |F (s + B) - F s|

/-- Only the two neighboring actual-ordinate CDF readings are required. -/
def OrdinaryEdgeError (F : ℝ → ℝ) (T s B ε : ℝ) : Prop :=
  |occurrenceCDF T (s - B) - F (s - B)| ≤ ε ∧
  |occurrenceCDF T (s + B) - F (s + B)| ≤ ε

def edgeErrorBudget (F : ℝ → ℝ) (s B ε E : ℝ) : ℝ :=
  ε + E + edgeCDFModulus F s B

/-- Finite deterministic transport, with an arbitrary horizontal cutoff. -/
theorem markedEdgeCDF_sandwich {T cut B : ℝ}
    (hgood : ∀ z : ℂ, |z.re - 1 / 2| ≤ cut →
      |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤ B) (s : ℝ) :
    occurrenceCDF T (s - B) ≤ markedEdgeCDF T s +
        strictTail T cut / (Ncount 0 T : ℝ) ∧
      markedEdgeCDF T s ≤ occurrenceCDF T (s + B) +
        strictTail T cut / (Ncount 0 T : ℝ) := by
  unfold occurrenceCDF markedEdgeCDF
  constructor
  · apply copyCDF_le_add_strictTail
    intro i hi hf
    change originScore T i.1.1.im ≤ s - B at hf
    change markedOriginScore .decreasing (rows T) i.1.1 ≤ s
    linarith only [hf, (abs_le.mp (hgood i.1.1 hi)).2]
  · apply copyCDF_le_add_strictTail
    intro i hi hf
    change markedOriginScore .decreasing (rows T) i.1.1 ≤ s at hf
    change originScore T i.1.1.im ≤ s + B
    linarith only [hf, (abs_le.mp (hgood i.1.1 hi)).1]

/-- The exceptional fraction and ordinary CDF errors enter additively.
No continuity, positivity, or distributional convergence is assumed here. -/
theorem markedEdgeCDF_error {F : ℝ → ℝ} {T s cut B ε E : ℝ}
    (hgood : ∀ z : ℂ, |z.re - 1 / 2| ≤ cut →
      |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤ B)
    (htail : strictTail T cut / (Ncount 0 T : ℝ) ≤ E)
    (hbase : OrdinaryEdgeError F T s B ε) :
    |markedEdgeCDF T s - F s| ≤ edgeErrorBudget F s B ε E := by
  obtain ⟨hl, hu⟩ := markedEdgeCDF_sandwich hgood s
  obtain ⟨hbl, hbu⟩ := hbase
  have hml : |F (s - B) - F s| ≤ edgeCDFModulus F s B := le_max_left _ _
  have hmu : |F (s + B) - F s| ≤ edgeCDFModulus F s B := le_max_right _ _
  rw [abs_le]
  unfold edgeErrorBudget
  constructor
  · linarith only [hl, htail, (abs_le.mp hbl).1, (abs_le.mp hml).1]
  · linarith only [hu, htail, (abs_le.mp hbu).2, (abs_le.mp hmu).2]

/-- An arbitrary real tilt incurs no additional error. -/
theorem tiltedOriginCDF_prefactor_error {F : ℝ → ℝ} {T s cut B ε E : ℝ}
    (hn : 0 < rows T) (hN : 0 < Ncount 0 T)
    (hs : s ≤ passageEdgeThreshold (rows T) 0)
    (hgood : ∀ z : ℂ, |z.re - 1 / 2| ≤ cut →
      |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤ B)
    (htail : strictTail T cut / (Ncount 0 T : ℝ) ≤ E)
    (hbase : OrdinaryEdgeError F T s B ε) (τ : ℝ) :
    |edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ) *
      tiltedOriginCDF .decreasing (rows T) T τ s - F s| ≤ edgeErrorBudget F s B ε E := by
  rw [tiltedOriginCDF_prefactor_eq hn hN hs τ]
  exact markedEdgeCDF_error hgood htail hbase

/-- Finite logarithmic estimate from any certified marked CDF error.
Its constant is independent of the tilt, including negative tilts. -/
theorem tiltedOriginCDF_centered_log_error {T s f η : ℝ}
    (hn : 0 < rows T) (hN : 0 < Ncount 0 T)
    (hs : s ≤ passageEdgeThreshold (rows T) 0) (hf : 0 < f)
    (herr : |markedEdgeCDF T s - f| ≤ η) (hsmall : η ≤ f / 2) (τ : ℝ) :
    0 < tiltedOriginCDF .decreasing (rows T) T τ s ∧
      |(-Real.log (tiltedOriginCDF .decreasing (rows T) T τ s) -
        Real.log (edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ))) +
          Real.log f| ≤ 2 * η / f := by
  obtain ⟨i⟩ : Nonempty (Copies T) :=
    Fintype.card_pos_iff.mp (by rw [card_copies]; exact hN)
  have hZ : 0 < edgePartition .decreasing (rows T) T τ :=
    (Real.exp_pos _).trans_le (edgePartition_ge_weight .decreasing (rows T) τ i.1.2)
  apply centered_log_error_le (div_pos hZ (Nat.cast_pos.mpr hN)) hf
  · rwa [tiltedOriginCDF_prefactor_eq hn hN hs τ]
  · exact hsmall

/-- The stronger checked Ingham strip improves both parts of the transport. -/
theorem eventually_markedOriginScore_close_ingham :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℂ, |z.re - 1 / 2| ≤ inghamMarkCut T →
      |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤ inghamFieldBudget T := by
  let K : Set (ℝ × ℝ) := {(0,0)}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_singleton
  let p : K := ⟨(0,0),by simp [K]⟩
  filter_upwards [good_field_bound_ingham K .decreasing] with T h z hz
  have hd := (ContinuousMap.dist_apply_le_dist
    (f := observation K .pareto .decreasing T z)
    (g := observation K .orbit .decreasing T z) p).trans (h z hz .pareto .orbit)
  rw [observation_orbit,Real.dist_eq] at hd
  exact hd

/-- A finite-height error certificate, simultaneous in every admissible
level and every tilt, with only the ordinary CDF error left as a premise. -/
theorem eventually_prefactor_error_ingham :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ F : ℝ → ℝ, ∀ s ε : ℝ,
      s ≤ passageEdgeThreshold (rows T) 0 →
      OrdinaryEdgeError F T s (inghamFieldBudget T) ε → ∀ τ : ℝ,
      |edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ) *
        tiltedOriginCDF .decreasing (rows T) T τ s - F s| ≤
          edgeErrorBudget F s (inghamFieldBudget T) ε (C / (Real.log T)^2) := by
  obtain ⟨C, hC, ht⟩ := exceptional_fraction_ingham
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_markedOriginScore_close_ingham, ht,
    cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0, eventually_count_pos]
    with T hg he hn hN F s ε hs hb τ
  exact tiltedOriginCDF_prefactor_error hn hN hs hg he hb τ

/-- Lipschitz control can replace the endpoint modulus by a linear budget. -/
theorem edgeCDFModulus_le {F : ℝ → ℝ} {s B K : ℝ} (hB : 0 ≤ B)
    (hF : ∀ x : ℝ, |F x - F s| ≤ K * |x - s|) : edgeCDFModulus F s B ≤ K * B := by
  apply max_le
  · simpa only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hB] using hF (s - B)
  · simpa only [add_sub_cancel_left, abs_of_nonneg hB] using hF (s + B)

/-- Relative error, rather than absolute error alone, controls moving levels. -/
theorem tiltedOriginCDF_moving_relative_tendsto (τ : ℝ → ℝ)
    {F : ℝ → ℝ} {s η : ℝ → ℝ}
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hp : ∀ᶠ T : ℝ in atTop, 0 < F (s T))
    (he : ∀ᶠ T : ℝ in atTop, |markedEdgeCDF T (s T) - F (s T)| ≤ η T)
    (hrel : Tendsto (fun T => η T / F (s T)) atTop (𝓝 0)) :
    Tendsto (fun T => (edgePartition .decreasing (rows T) T (τ T) /
      (Ncount 0 T : ℝ) * tiltedOriginCDF .decreasing (rows T) T (τ T) (s T)) /
        F (s T)) atTop (𝓝 1) := by
  have hd : Tendsto (fun T => (edgePartition .decreasing (rows T) T (τ T) /
      (Ncount 0 T : ℝ) * tiltedOriginCDF .decreasing (rows T) T (τ T) (s T)) /
        F (s T) - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hrel
    filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
      eventually_count_pos, hs, hp, he] with T hn hN hS hP hE
    rw [Real.norm_eq_abs, tiltedOriginCDF_prefactor_eq hn hN hS (τ T)]
    have hid : markedEdgeCDF T (s T) / F (s T) - 1 =
        (markedEdgeCDF T (s T) - F (s T)) / F (s T) := by field_simp
    rw [hid, abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right hE hP.le
  simpa only [sub_add_cancel, zero_add] using hd.add_const 1

/-- At moving levels the centered log error tends to zero for every tilt
schedule whenever the certified error is little-o of the reference CDF. -/
theorem tiltedOriginCDF_moving_centered_log_tendsto (τ : ℝ → ℝ)
    {F : ℝ → ℝ} {s η : ℝ → ℝ}
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hp : ∀ᶠ T : ℝ in atTop, 0 < F (s T))
    (he : ∀ᶠ T : ℝ in atTop, |markedEdgeCDF T (s T) - F (s T)| ≤ η T)
    (hrel : Tendsto (fun T => η T / F (s T)) atTop (𝓝 0)) :
    Tendsto (fun T => (-Real.log (tiltedOriginCDF .decreasing (rows T) T (τ T) (s T)) -
      Real.log (edgePartition .decreasing (rows T) T (τ T) / (Ncount 0 T : ℝ))) +
        Real.log (F (s T))) atTop (𝓝 0) := by
  have htwo : Tendsto (fun T => 2 * η T / F (s T)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using hrel.const_mul 2
  apply squeeze_zero_norm' _ htwo
  filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    eventually_count_pos, hs, hp, he,
    hrel.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with T hn hN hS hP hE hsmall
  have hh : η T ≤ F (s T) / 2 := by
    have h := (div_le_iff₀ hP).mp hsmall
    linarith only [h]
  rw [Real.norm_eq_abs]
  exact (tiltedOriginCDF_centered_log_error hn hN hS hP hE hh (τ T)).2

#print axioms markedEdgeCDF_error
#print axioms tiltedOriginCDF_centered_log_error
#print axioms eventually_prefactor_error_ingham
#print axioms tiltedOriginCDF_moving_relative_tendsto
#print axioms tiltedOriginCDF_moving_centered_log_tendsto

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
