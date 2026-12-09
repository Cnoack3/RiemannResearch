import RiemannResearch.Analysis.DyadicMovingRadialDetector
import RiemannResearch.Analysis.ActualDyadicInghamOccupiedBoundary
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous scans with the signed radial zero detector

An actual zero at height γ is visible at starting heights in [γ − h, γ).
The associated finite union bound permits a different vertical edge at every
start and requires no spacing assumption on the zeta ordinates.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped ENNReal BigOperators Topology
namespace RiemannResearch.Analysis.SignedPrimeRadialCount
open ActualZeroOrdinate

/-- A whole scan through a bounded range of heights can use the same regular
radius, even when a zero lies on the target circle. The choice precedes all
the real height endpoints. -/
theorem eventually_all_windows_eq_count (G : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in 𝓝[>] (detectorRadius d), ∀ a b : ℝ, a ≤ b → b ≤ G →
      regularRadius a r ∧ regularRadius b r ∧
      windowDetector a b r = (rightInclusiveWindow a b (1/2+d) : ℂ) := by
  classical
  let R := detectorRadius d
  have habove : ∀ᶠ r in 𝓝[>] R, R < r := self_mem_nhdsWithin
  have hside (ρ : ℂ) : ‖root ρ‖ ≤ R ↔ 1/2+d ≤ ρ.re := by
    dsimp only [R,detectorRadius]
    rw [root_norm, Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff,
      mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    constructor <;> intro H <;> linarith
  have hadd : ∀ᶠ r in 𝓝[>] R, ∀ z : {ρ // ρ ∈ cutoff G},
      (‖root z.1‖ < r ↔ ‖root z.1‖ ≤ R) := by
    apply Filter.eventually_all.mpr
    intro z
    by_cases hz : ‖root z.1‖ ≤ R
    · exact habove.mono fun r hr => iff_of_true (hz.trans_lt hr) hz
    · have hlow : ∀ᶠ r in 𝓝[>] R, r < ‖root z.1‖ :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hz))
      exact hlow.mono fun r hr => iff_of_false (not_lt_of_ge hr.le) hz
  filter_upwards [eventually_radial_inclusive G hd, hadd] with r hreg hclass
  have all (T : ℝ) (hT : T ≤ G) :
      regularRadius T r ∧ radialCoefficient T r = (rightInclusiveCount T (1/2+d) : ℂ) := by
    let liftCopy (c : Copies T) : Copies G :=
      ⟨⟨c.1.1,mem_cutoff.mpr ⟨(mem_cutoff.mp c.1.2).1,(mem_cutoff.mp c.1.2).2.1,
        (mem_cutoff.mp c.1.2).2.2.trans hT⟩⟩,c.2⟩
    have hr : regularRadius T r := ⟨hreg.1.1,hreg.1.2.1,fun c => hreg.1.2.2 (liftCopy c)⟩
    refine ⟨hr,?_⟩
    rw [radialCoefficient_eq_count hr, rightInclusiveCount, realSum_eq_copies, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro c _
    have hc := (hclass (liftCopy c).1).trans (hside c.1.1)
    by_cases hz : 1/2+d ≤ c.1.1.re
    · rw [if_pos (hc.mpr hz),if_pos hz,Complex.ofReal_one]
    · rw [if_neg (fun h => hz (hc.mp h)),if_neg hz,Complex.ofReal_zero]
  intro a b hab hb
  obtain ⟨ha,qa⟩ := all a (hab.trans hb)
  obtain ⟨hr,qb⟩ := all b hb
  refine ⟨ha,hr,?_⟩
  rw [windowDetector,qa,qb,rightInclusiveWindow_eq_sub hab,Complex.ofReal_sub]

/-- Starting heights that see an occurrence at or beyond their chosen edge. -/
def alarmStarts (S h : ℝ) (edge : ℝ → ℝ) : Set ℝ :=
  {t ∈ Icc S (2 * S - h) | 0 < rightInclusiveWindow t (t + h) (edge t)}

/-- The Lebesgue outer measure of the starting heights that fire is bounded
by h times the count with analytic multiplicity in the parent slab. -/
theorem volume_alarmStarts_le {S h σ : ℝ} (hh : 0 ≤ h) (edge : ℝ → ℝ)
    (he : ∀ t ∈ Icc S (2 * S - h), σ ≤ edge t) :
    volume (alarmStarts S h edge) ≤ ENNReal.ofReal (h * rightInclusiveWindow S (2*S) σ) := by
  classical
  let z := fun c : Copies (2*S) => c.1.1
  let p := fun c : Copies (2*S) => S < (z c).im ∧ σ ≤ (z c).re
  let B := fun c : Copies (2*S) => if p c then Ico ((z c).im - h) (z c).im else ∅
  have hcover : alarmStarts S h edge ⊆ ⋃ c, B c := by
    rintro t ⟨ht, ha⟩
    obtain ⟨ρ,hρ,hl,hr⟩ := (rightInclusiveWindow_pos_iff _ _ _).mp ha
    obtain ⟨hz,hpos,hupper⟩ := mem_cutoff.mp hρ
    have hmem : ρ ∈ cutoff (2*S) := mem_cutoff.mpr ⟨hz,hpos,by linarith [ht.2]⟩
    let c : Copies (2*S) := ⟨⟨ρ,hmem⟩,⟨0,multiplicity_pos hmem⟩⟩
    have hp : p c := ⟨ht.1.trans_lt hl,(he t ht).trans hr⟩
    refine mem_iUnion.mpr ⟨c,?_⟩
    change t ∈ (if p c then Ico ((z c).im-h) (z c).im else ∅)
    rw [if_pos hp]
    change ρ.im - h ≤ t ∧ t < ρ.im
    exact ⟨by linarith,hl⟩
  let f := fun c : Copies (2*S) => if p c then (1 : ℝ) else 0
  have hf (c : Copies (2*S)) : 0 ≤ f c := by dsimp [f]; split_ifs <;> norm_num
  have hvol (c : Copies (2*S)) : volume (B c) = ENNReal.ofReal (h * f c) := by
    by_cases hp : p c
    · simp only [B,f,if_pos hp,Real.volume_Ico,mul_one]
      congr 1
      ring
    · simp [B,f,hp]
  have hsum : (∑ c, f c) = rightInclusiveWindow S (2*S) σ := by
    rw [rightInclusiveWindow,realSum_eq_copies]
  calc
    volume (alarmStarts S h edge) ≤ volume (⋃ c, B c) := measure_mono hcover
    _ ≤ ∑' c, volume (B c) := measure_iUnion_le _
    _ = ∑ c, ENNReal.ofReal (h * f c) := by simp only [tsum_fintype,hvol]
    _ = ENNReal.ofReal (h * rightInclusiveWindow S (2*S) σ) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg hh (hf c)), ← Finset.mul_sum,hsum]

/-- One bound for all sliding widths and for every threshold above the
calibrated floor. Dividing by S-h gives the outer probability of an alarm
under a uniform choice of starting height when 0 < h < S. -/
theorem continuous_scan_oneLog (H : DyadicInghamOneLog) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ S : ℝ in atTop, ∀ g : ℝ, 0 < g → g < Real.log S →
      ∀ h : ℝ, 0 ≤ h → ∀ edge : ℝ → ℝ,
        (∀ t ∈ Icc S (2*S-h), 1/2+inghamDisplacement S g ≤ edge t) →
        volume (alarmStarts S h edge) ≤ ENNReal.ofReal (h * (C*S*Real.log S*Real.exp (-g))) := by
  obtain ⟨C,A,hC,hA,hbound⟩ := H
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop A] with S hS g hg hgl h hh edge hedge
  have hd := inghamDisplacement_calibration (hA.trans_le hS) hg hgl
  have hσ : 1/2+inghamDisplacement S g ∈ Ico (1/2 : ℝ) 1 :=
    ⟨by linarith [hd.1], by linarith [hd.2.1]⟩
  have hb := hbound S hS _ hσ
  rw [hd.2.2] at hb
  exact (volume_alarmStarts_le hh edge hedge).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hb.trans_eq (by ring)) hh))

/-- The dyadic upper envelope itself stays above C log S across its entire
allowed range of thresholds. A certificate for a specific empty rectangle
uses the actual contour reading. -/
theorem oneLog_envelope_floor {C S g : ℝ} (hC : 0 < C) (hS : 1 < S)
    (hg : g < Real.log S) : C * Real.log S < C*S*Real.log S*Real.exp (-g) := by
  have hgain : 1 < S * Real.exp (-g) := by
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (Real.log S - g) := Real.exp_lt_exp.mpr (sub_pos.mpr hg)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (zero_lt_one.trans hS)]
  have hp := mul_lt_mul_of_pos_left hgain (mul_pos hC (Real.log_pos hS))
  linarith only [hp]

/-- info: 'RiemannResearch.Analysis.SignedPrimeRadialCount.continuous_scan_oneLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_scan_oneLog

end RiemannResearch.Analysis.SignedPrimeRadialCount
