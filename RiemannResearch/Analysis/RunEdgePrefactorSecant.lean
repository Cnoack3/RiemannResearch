import RiemannResearch.Analysis.RunEdgePrefactor
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.RunEdgeQuantitative
import RiemannResearch.Analysis.RunEdgeSecant
import RiemannResearch.Analysis.RelativeLogError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative prefactors and unfloored marked secants

The exact prefactor identity supplies positivity for every real tilt from one
positive empirical marked CDF. Consequently the floor in the marked-edge
secant criterion can be removed at admissible moving levels. The common
survivor count cancels exactly; its approximation error is not divided by
the spacing of the tilts. Independently perturbed logarithmic readings do
have the usual inverse-spacing sensitivity.

Sources for the exact identities and existing asymptotic criteria:
* RiemannResearch commit 053f3dc910cfd82e451114893eaa9a171cf17d55,
  RunEdgePrefactor.lean (prefactor identity).
* RiemannResearch commit 13e404c201468cd8c62401e86fb8941e24b5b2e4,
  RunEdgeSecant.lean (partition secant and RH equivalence).

The positivity assumption below can be supplied by the quantitative CDF
sandwich when its total error is at most half the positive reference CDF.
No ordinary actual-ordinate Airy convergence is proved or assumed silently.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- One positive marked count works simultaneously for every real tilt. -/
theorem tiltedOriginCDF_pos_of_markedEdgeCDF {T s : ℝ} (hn : 0 < rows T)
    (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold (rows T) 0)
    (hp : 0 < markedEdgeCDF T s) (τ : ℝ) :
    0 < tiltedOriginCDF .decreasing (rows T) T τ s := by
  obtain ⟨i⟩ : Nonempty (Copies T) :=
    Fintype.card_pos_iff.mp (by rw [card_copies]; exact hN)
  have hZ : 0 < edgePartition .decreasing (rows T) T τ :=
    (Real.exp_pos _).trans_le
      (edgePartition_ge_weight .decreasing (rows T) τ i.1.2)
  have hA : 0 < edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ) :=
    div_pos hZ (Nat.cast_pos.mpr hN)
  have hprod : 0 < edgePartition .decreasing (rows T) T τ / (Ncount 0 T : ℝ) *
      tiltedOriginCDF .decreasing (rows T) T τ s := by
    rw [tiltedOriginCDF_prefactor_eq hn hN hs τ]
    exact hp
  by_contra h
  exact hprod.not_ge (mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_gt h))

/-- The secant of the actual tilted CDFs, with no floor convention. -/
def rawEdgeSecant (order : RowOrder) (n : ℕ) (T a b s : ℝ) : ℝ :=
  (Real.log (tiltedOriginCDF order n T a s) -
    Real.log (tiltedOriginCDF order n T b s)) / (b - a)

theorem rawEdgeSecant_eq_edgeSecant {T s : ℝ} (hn : 0 < rows T)
    (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold (rows T) 0)
    (hp : 0 < markedEdgeCDF T s) (a b : ℝ) :
    rawEdgeSecant .decreasing (rows T) T a b s =
      edgeSecant .decreasing (rows T) T a b s := by
  rw [rawEdgeSecant, edgeSecant,
    flooredEdgeCDF_eq_of_pos .decreasing hn hs
      (tiltedOriginCDF_pos_of_markedEdgeCDF hn hN hs hp a),
    flooredEdgeCDF_eq_of_pos .decreasing hn hs
      (tiltedOriginCDF_pos_of_markedEdgeCDF hn hN hs hp b)]

/-- Exact cancellation at the common level, with no approximation term.
The identity also holds at equal tilts under Lean's total division convention. -/
theorem rawEdgeSecant_eq {T s : ℝ} (hn : 0 < rows T)
    (hN : 0 < Ncount 0 T) (hs : s ≤ passageEdgeThreshold (rows T) 0)
    (hp : 0 < markedEdgeCDF T s) (a b : ℝ) :
    rawEdgeSecant .decreasing (rows T) T a b s =
      (Real.log (edgePartition .decreasing (rows T) T b) -
        Real.log (edgePartition .decreasing (rows T) T a)) / (b - a) := by
  rw [rawEdgeSecant_eq_edgeSecant hn hN hs hp]
  exact edgeSecant_eq .decreasing hn hN hs a b

/-- Positivity may vary with a moving level; no fixed positive lower bound
on its reference CDF is needed. The spacing of the tilts can shrink freely. -/
theorem rawEdgeSecant_prime_limit {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {b s : ℝ → ℝ}
    (hb : ∀ᶠ T : ℝ in atTop, u T * Real.log (Ncount 0 T) < b T)
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hp : ∀ᶠ T : ℝ in atTop, 0 < markedEdgeCDF T (s T)) :
    Tendsto (fun T => rawEdgeSecant .decreasing (rows T) T
      (u T * Real.log (Ncount 0 T)) (b T) (s T))
      atTop (𝓝 PrimeRuns.primeTailExponent) := by
  apply (edgeSecant_prime_limit .decreasing cubic_schedule_limits.rows_atTop hu hb hs).congr'
  filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    eventually_count_pos, hs, hp] with T hn hN hS hP
  exact (rawEdgeSecant_eq_edgeSecant hn hN hS hP _ _).symm

theorem rawEdgeSecant_zero_iff_RH {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {b s : ℝ → ℝ}
    (hb : ∀ᶠ T : ℝ in atTop, u T * Real.log (Ncount 0 T) < b T)
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hp : ∀ᶠ T : ℝ in atTop, 0 < markedEdgeCDF T (s T)) :
    Tendsto (fun T => rawEdgeSecant .decreasing (rows T) T
      (u T * Real.log (Ncount 0 T)) (b T) (s T)) atTop (𝓝 0) ↔
      RiemannHypothesis := by
  have h := rawEdgeSecant_prime_limit hu hb hs hp
  constructor
  · intro hz
    exact PrimeRuns.primeTailExponent_zero_iff_RH.mp (tendsto_nhds_unique h hz)
  · intro hr
    rwa [PrimeRuns.primeTailExponent_zero_iff_RH.mpr hr] at h

/-- An explicit ordinary actual-ordinate error certificate supplies the
survivors needed by the raw marked-edge RH criterion, even at moving levels.
The total error need only be at most half the positive reference CDF;
relative convergence to zero is not required for this exact secant criterion.
Taking `F = airyFredholm` leaves the ordinary Airy estimate as a visible premise. -/
theorem rawEdgeSecant_zero_iff_RH_of_ordinary_error
    {F : ℝ → ℝ} {s cut B ε E : ℝ → ℝ}
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) {b : ℝ → ℝ}
    (hb : ∀ᶠ T : ℝ in atTop, u T * Real.log (Ncount 0 T) < b T)
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hgood : ∀ᶠ T : ℝ in atTop, ∀ z : ℂ, |z.re - 1 / 2| ≤ cut T →
      |markedOriginScore .decreasing (rows T) z - originScore T z.im| ≤ B T)
    (htail : ∀ᶠ T : ℝ in atTop,
      strictTail T (cut T) / (Ncount 0 T : ℝ) ≤ E T)
    (hbase : ∀ᶠ T : ℝ in atTop, OrdinaryEdgeError F T (s T) (B T) (ε T))
    (hF : ∀ᶠ T : ℝ in atTop, 0 < F (s T))
    (hsmall : ∀ᶠ T : ℝ in atTop,
      edgeErrorBudget F (s T) (B T) (ε T) (E T) ≤ F (s T) / 2) :
    Tendsto (fun T => rawEdgeSecant .decreasing (rows T) T
      (u T * Real.log (Ncount 0 T)) (b T) (s T)) atTop (𝓝 0) ↔
      RiemannHypothesis := by
  apply rawEdgeSecant_zero_iff_RH hu hb hs
  filter_upwards [hgood, htail, hbase, hF, hsmall] with T hg ht he hf hh
  exact pos_of_abs_sub_le_half hf (markedEdgeCDF_error hg ht he) hh

/-- The checked Ingham zero-secant window also transfers to the raw CDFs.
This window is distinct from the superlogarithmic RH-testing regime. -/
theorem rawEdgeSecant_ingham {a b s : ℝ → ℝ} (r : ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, 0 ≤ b T ∧
      b T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T))
    (hab : ∀ᶠ T : ℝ in atTop, a T < b T)
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hp : ∀ᶠ T : ℝ in atTop, 0 < markedEdgeCDF T (s T)) :
    Tendsto (fun T => rawEdgeSecant .decreasing (rows T) T (a T) (b T) (s T))
      atTop (𝓝 0) := by
  apply (edgeSecant_ingham .decreasing
    (cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0) r hb hab hs).congr'
  filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    eventually_count_pos, hs, hp] with T hn hN hS hP
  exact (rawEdgeSecant_eq_edgeSecant hn hN hS hP _ _).symm

theorem tiltedOriginCDF_ratio_prime_limit {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {s : ℝ → ℝ}
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hp : ∀ᶠ T : ℝ in atTop, 0 < markedEdgeCDF T (s T)) :
    Tendsto (fun T =>
      tiltedOriginCDF .decreasing (rows T) T (u T * Real.log (Ncount 0 T)) (s T) /
      tiltedOriginCDF .decreasing (rows T) T (u T * Real.log (Ncount 0 T) + 1) (s T))
      atTop (𝓝 (Real.exp PrimeRuns.primeTailExponent)) := by
  apply (edgeRatio_prime_limit .decreasing cubic_schedule_limits.rows_atTop hu hs).congr'
  filter_upwards [cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0,
    eventually_count_pos, hs, hp] with T hn hN hS hP
  rw [flooredEdgeCDF_eq_of_pos .decreasing hn hS
      (tiltedOriginCDF_pos_of_markedEdgeCDF hn hN hS hP _),
    flooredEdgeCDF_eq_of_pos .decreasing hn hS
      (tiltedOriginCDF_pos_of_markedEdgeCDF hn hN hS hP _)]

theorem tiltedOriginCDF_ratio_one_iff_RH {u : ℝ → ℝ} (hu : Tendsto u atTop atTop)
    {s : ℝ → ℝ}
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ passageEdgeThreshold (rows T) 0)
    (hp : ∀ᶠ T : ℝ in atTop, 0 < markedEdgeCDF T (s T)) :
    Tendsto (fun T =>
      tiltedOriginCDF .decreasing (rows T) T (u T * Real.log (Ncount 0 T)) (s T) /
      tiltedOriginCDF .decreasing (rows T) T (u T * Real.log (Ncount 0 T) + 1) (s T))
      atTop (𝓝 1) ↔ RiemannHypothesis := by
  have h := tiltedOriginCDF_ratio_prime_limit hu hs hp
  constructor
  · intro h1
    apply PrimeRuns.primeTailExponent_zero_iff_RH.mp
    have he := congrArg Real.log (tendsto_nhds_unique h h1)
    rwa [Real.log_exp, Real.log_one] at he
  · intro hr
    rwa [PrimeRuns.primeTailExponent_zero_iff_RH.mpr hr, Real.exp_zero] at h

/-- Unlike the exact common numerator, independent errors in the two
observed logarithms are amplified by the inverse tilt spacing. -/
theorem rawEdgeSecant_reading_error (order : RowOrder) (n : ℕ)
    {T a b s x y εa εb : ℝ} (hab : a < b)
    (ha : |x - Real.log (tiltedOriginCDF order n T a s)| ≤ εa)
    (hb : |y - Real.log (tiltedOriginCDF order n T b s)| ≤ εb) :
    |(x - y) / (b - a) - rawEdgeSecant order n T a b s| ≤ (εa + εb) / (b - a) := by
  rw [rawEdgeSecant, ← sub_div, abs_div, abs_of_pos (sub_pos.mpr hab)]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hab).le
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp ha).1, (abs_le.mp hb).2]
  · linarith only [(abs_le.mp ha).2, (abs_le.mp hb).1]

#print axioms rawEdgeSecant_eq
#print axioms rawEdgeSecant_prime_limit
#print axioms rawEdgeSecant_zero_iff_RH
#print axioms rawEdgeSecant_zero_iff_RH_of_ordinary_error
#print axioms rawEdgeSecant_ingham
#print axioms tiltedOriginCDF_ratio_one_iff_RH
#print axioms rawEdgeSecant_reading_error

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
