import RiemannResearch.Analysis.SignedPrimeRadialCount
import RiemannResearch.Analysis.ActualDyadicInghamDetector
import RiemannResearch.Analysis.ActualInghamOccupiedRectangles
import RiemannResearch.Analysis.ActualSelbergDyadicAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moving inclusive radial detector for actual zeta zeros

The two height cutoffs use the same radius. Taking the radius just outside
the target includes all boundary roots, even when the target circle contains
a multiple root. The argument principle and signed prime Newton sums are in
SignedPrimeRadialCount. The quantitative input is the dyadic one-log estimate
in RiemannResearch/INGHAM_DYADIC_ONE_LOG_20261125.md.
-/
noncomputable section
open Filter Set Complex Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SignedPrimeRadialCount
open ActualZeroOrdinate

/-- Circle selecting the right exterior at real displacement d. -/
def detectorRadius (d : ℝ) : ℝ := Real.exp (-(Real.log 2) * d)

/-- The signed argument-principle reading on one half-open height interval. -/
def windowDetector (a b r : ℝ) : ℂ := radialCoefficient b r - radialCoefficient a r

private theorem root_le_radius (ρ : ℂ) (d : ℝ) :
    ‖root ρ‖ ≤ detectorRadius d ↔ 1 / 2 + d ≤ ρ.re := by
  rw [root_norm, detectorRadius, Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff,
    mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  constructor <;> intro h <;> linarith

/-- At a fixed height the outer one-sided value is exactly the inclusive count.
The regular neighborhood can depend on both the height and the displacement. -/
theorem eventually_radial_inclusive (T : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (detectorRadius d), regularRadius T r ∧
      radialCoefficient T r = (rightInclusiveCount T (1 / 2 + d) : ℂ) := by
  classical
  let R := detectorRadius d
  have hR : 0 < R := Real.exp_pos _
  have hR1 : R < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hd)
  have habove : ∀ᶠ r in 𝓝[>] R, R < r := self_mem_nhdsWithin
  have hbelow : ∀ᶠ r in 𝓝[>] R, r < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds hR1)
  have hall : ∀ᶠ r in 𝓝[>] R, ∀ c : Copies T,
      ‖root c.1.1‖ ≠ r ∧ (‖root c.1.1‖ < r ↔ ‖root c.1.1‖ ≤ R) := by
    apply Filter.eventually_all.mpr
    intro c
    by_cases hc : ‖root c.1.1‖ ≤ R
    · exact habove.mono fun _ hr =>
        ⟨(hc.trans_lt hr).ne, iff_of_true (hc.trans_lt hr) hc⟩
    · have h := lt_of_not_ge hc
      have he : ∀ᶠ r in 𝓝[>] R, r < ‖root c.1.1‖ :=
        nhdsWithin_le_nhds (Iio_mem_nhds h)
      exact he.mono fun _ hr => ⟨hr.ne', iff_of_false (not_lt_of_ge hr.le) hc⟩
  filter_upwards [habove, hbelow, hall] with r hr hr1 h
  have hreg : regularRadius T r := ⟨hR.trans hr, hr1, fun c => (h c).1⟩
  refine ⟨hreg, ?_⟩
  rw [radialCoefficient_eq_count hreg, rightInclusiveCount, realSum_eq_copies, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hc := (h c).2.trans (root_le_radius c.1.1 d)
  by_cases hi : 1 / 2 + d ≤ c.1.1.re
  · rw [if_pos (hc.mpr hi), if_pos hi, Complex.ofReal_one]
  · rw [if_neg (fun hl => hi (hc.mp hl)), if_neg hi, Complex.ofReal_zero]

/-- One common regular radius includes the vertical boundary at both heights.
Subtracting removes precisely the zeros up to and including the lower height. -/
theorem eventually_windowDetector_eq_count {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (detectorRadius d), regularRadius a r ∧ regularRadius b r ∧
      windowDetector a b r = (rightInclusiveWindow a b (1 / 2 + d) : ℂ) := by
  filter_upwards [eventually_radial_inclusive a hd, eventually_radial_inclusive b hd]
    with r ha hb
  refine ⟨ha.1, hb.1, ?_⟩
  rw [windowDetector, ha.2, hb.2, rightInclusiveWindow_eq_sub hab, Complex.ofReal_sub]

/-- A reading below one certifies both exterior rectangles by reflection. -/
theorem eventually_windowDetector_lt_one_iff {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (detectorRadius d), ‖windowDetector a b r‖ < 1 ↔
      ∀ ρ ∈ cutoff b, a < ρ.im → |ρ.re - 1 / 2| < d := by
  filter_upwards [eventually_windowDetector_eq_count hab hd] with r hr
  rw [hr.2.2, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rightInclusiveWindow_nonneg _ _ _), rectangle_lt_one_iff]

/-- Exact inverse of the curved Ingham exponent at saving g on the log-height scale. -/
def inghamDisplacement (S g : ℝ) : ℝ := 3 * g / (4 * Real.log S + 2 * g)

theorem inghamDisplacement_calibration {S g : ℝ} (hS : 1 < S)
    (hg : 0 < g) (hgL : g < Real.log S) :
    0 < inghamDisplacement S g ∧ inghamDisplacement S g < 1 / 2 ∧
      S ^ (3 * (1 - (1 / 2 + inghamDisplacement S g)) /
        (2 - (1 / 2 + inghamDisplacement S g))) = S * Real.exp (-g) := by
  have hL := Real.log_pos hS
  let d := inghamDisplacement S g
  have hb : 0 < 4 * Real.log S + 2*g := by positivity
  have hd : 0 < d := div_pos (by positivity) hb
  have hd' : d < 1/2 := (div_lt_iff₀ hb).mpr (by linarith)
  refine ⟨hd, hd', ?_⟩
  have he : (4 * Real.log S + 2 * g) * d = 3 * g := by
    dsimp [d, inghamDisplacement]
    field_simp
  have hden : 0 < 2 - (1/2 + d) := by linarith
  have hq : Real.log S * (3 * (1 - (1/2+d)) / (2-(1/2+d))) = Real.log S - g := by
    rw [← mul_div_assoc, div_eq_iff hden.ne']
    nlinarith only [he]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hS), hq, sub_eq_add_neg,
    Real.exp_add, Real.exp_log (zero_lt_one.trans hS)]

private theorem subwindow_le_dyadic {S a b : ℝ} (hSa : S ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2*S) (σ : ℝ) :
    rightInclusiveWindow a b σ ≤ rightInclusiveWindow S (2*S) σ := by
  rw [rightInclusiveWindow_eq_sub hab, rightInclusiveWindow_eq_sub (hSa.trans (hab.trans hb))]
  exact sub_le_sub (rightInclusiveCount_monotone_height σ hb)
    (rightInclusiveCount_monotone_height σ hSa)

/-- The analytic one-log hypothesis gives one constant for all dyadic heights,
all interior savings and every nested scan interval. No short-height gain is assumed. -/
theorem movingDetector_oneLog (h : DyadicInghamOneLog) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop, ∀ g : ℝ, 0 < g → g < Real.log S →
      ∀ a b : ℝ, S ≤ a → a ≤ b → b ≤ 2*S →
      ∀ᶠ r in 𝓝[>] (detectorRadius (inghamDisplacement S g)),
        windowDetector a b r = (rightInclusiveWindow a b (1/2 + inghamDisplacement S g) : ℂ) ∧
        ‖windowDetector a b r‖ ≤ C * S * Real.log S * Real.exp (-g) := by
  obtain ⟨C,H,hC,hH,hcount⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop H] with S hS g hg hgL a b hSa hab hb
  have hd := inghamDisplacement_calibration (hH.trans_le hS) hg hgL
  let d := inghamDisplacement S g
  have hσ : 1/2+d ∈ Ico (1/2 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2.1]⟩
  have he := (subwindow_le_dyadic hSa hab hb (1/2+d)).trans (hcount S hS _ hσ)
  rw [hd.2.2] at he
  filter_upwards [eventually_windowDetector_eq_count hab hd.1] with r hr
  refine ⟨hr.2.2, ?_⟩
  rw [hr.2.2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rightInclusiveWindow_nonneg _ _ _)]
  exact he.trans_eq (by ring)

/-- Scan a finite height partition, with a freely chosen displacement in each cell. -/
def scanAlarms (t d : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i =>
    1 ≤ rightInclusiveWindow (t i) (t (i+1)) (1/2+d i)

/-- Every detected cell consumes a distinct occurrence of the fixed inclusive
exterior. Heights and displacements may vary from one cell to the next. -/
theorem scanAlarms_le_exterior {S σ : ℝ} (t d : ℕ → ℝ) (n : ℕ)
    (ht : Monotone t) (h₀ : S ≤ t 0) (hₙ : t n ≤ 2*S)
    (hfloor : ∀ i < n, σ ≤ 1/2+d i) :
    ((scanAlarms t d n).card : ℝ) ≤ rightInclusiveWindow S (2*S) σ := by
  classical
  have hsub : scanAlarms t d n ⊆ occupiedBandRectangles t n σ := by
    intro i hi
    obtain ⟨hri,alarm⟩ := Finset.mem_filter.mp hi
    obtain ⟨ρ,hρ,hh,hb⟩ := (one_le_rightInclusiveWindow_iff _ _ _).mp alarm
    exact Finset.mem_filter.mpr ⟨hri, (one_le_rightInclusiveWindow_iff _ _ _).mpr
      ⟨ρ,hρ,hh,(hfloor i (Finset.mem_range.mp hri)).trans hb⟩⟩
  have htime := ht (Nat.zero_le n)
  calc
    _ ≤ ((occupiedBandRectangles t n σ).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ rightInclusiveWindow (t 0) (t n) σ := by
      rw [rightInclusiveWindow_eq_sub htime]
      exact occupiedBandRectangles_le_sub t ht n σ
    _ ≤ _ := subwindow_le_dyadic h₀ htime hₙ σ

/-- At least S log S disjoint scan cells suffice for an e^(-g) bound on the
fraction of alarms. Neither the cell widths nor the detector radii need agree. -/
theorem scanAlarms_fraction_oneLog (h : DyadicInghamOneLog) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop, ∀ g : ℝ, 0 < g → g < Real.log S →
      ∀ (t d : ℕ → ℝ) (n : ℕ), Monotone t → S ≤ t 0 → t n ≤ 2*S →
      S * Real.log S ≤ n → (∀ i < n, inghamDisplacement S g ≤ d i) →
      ((scanAlarms t d n).card : ℝ) / n ≤ C * Real.exp (-g) := by
  obtain ⟨C,H,hC,hH,hcount⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop H] with S hS g hg hgL t d n ht h₀ hₙ hsize hfloor
  have hS1 := hH.trans_le hS
  have hLp := Real.log_pos hS1
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (mul_pos (zero_lt_one.trans hS1) hLp) hsize
  have hd := inghamDisplacement_calibration hS1 hg hgL
  let σ := 1/2+inghamDisplacement S g
  have hσ : σ ∈ Ico (1/2 : ℝ) 1 := ⟨by dsimp [σ]; linarith [hd.1],
    by dsimp [σ]; linarith [hd.2.1]⟩
  have hscan := (scanAlarms_le_exterior t d n ht h₀ hₙ
    (fun i hi => by dsimp [σ]; linarith only [hfloor i hi])).trans (hcount S hS σ hσ)
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ C * (S * Real.exp (-g)) * Real.log S := by simpa only [σ, hd.2.2] using hscan
    _ = (C * Real.exp (-g)) * (S * Real.log S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize (mul_nonneg hC (Real.exp_pos _).le)

/-- A wider scan also has an unconditional bound from the checked Ingham
profile. The height used in its logarithmic margin is 2S. -/
theorem scanAlarms_ingham_margin :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop, ∀ σ g : ℝ, 1/2 ≤ σ →
      3 * Real.log (Real.log (2*S)) + g ≤ (4/3) * Real.log (2*S) * (σ-1/2) →
      ∀ (t d : ℕ → ℝ) (n : ℕ), Monotone t → S ≤ t 0 → t n ≤ 2*S →
      (∀ i < n, σ ≤ 1/2+d i) →
      ((scanAlarms t d n).card : ℝ) ≤ C * (2*S) * Real.exp (-g) := by
  obtain ⟨C,hC,h⟩ := ingham_movingBand_count_bound
  have hdouble : Tendsto (fun S : ℝ => 2*S) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hdouble.eventually h, eventually_ge_atTop (0:ℝ)] with S hS hp σ g hs hg t d n ht h₀ hₙ hf
  have hw := scanAlarms_le_exterior t d n ht h₀ hₙ hf
  rw [rightInclusiveWindow_eq_sub (by linarith : S ≤ 2*S)] at hw
  exact (hw.trans (sub_le_self _ (rightInclusiveCount_nonneg _ _))).trans (hS σ g hs hg)

/-- info: 'RiemannResearch.Analysis.SignedPrimeRadialCount.eventually_windowDetector_eq_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_windowDetector_eq_count

/-- info: 'RiemannResearch.Analysis.SignedPrimeRadialCount.scanAlarms_fraction_oneLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scanAlarms_fraction_oneLog

/-- info: 'RiemannResearch.Analysis.SignedPrimeRadialCount.scanAlarms_ingham_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scanAlarms_ingham_margin

end RiemannResearch.Analysis.SignedPrimeRadialCount
