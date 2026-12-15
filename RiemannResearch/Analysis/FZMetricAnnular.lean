import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.FZAbsoluteContinuity
import RiemannResearch.Analysis.FZActualPrimitive
import RiemannResearch.Analysis.FZActualSmoothing
import RiemannResearch.Analysis.FZAnnularAverage
import RiemannResearch.Analysis.FZAnnularEquivalence
import RiemannResearch.Analysis.FZAnnularTransfer
import RiemannResearch.Analysis.FZAnnularWindow
import RiemannResearch.Analysis.FZCircleWindows
import RiemannResearch.Analysis.FZExteriorMass
import RiemannResearch.Analysis.FZFejerWindow
import RiemannResearch.Analysis.FZMetricBand
import RiemannResearch.Analysis.FZSmoothedEndpoints
import RiemannResearch.Analysis.FZWeakLimits
import Mathlib.Tactic

/-!
# Local mass and the annular comparison for almost every frequency

Interpolate using positivity and inclusion of the actual height cutoffs.
The width for the smaller height is used throughout. A countable family
of tilts supplies one exceptional set for the whole subcritical interval.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def tiltedCell (α T c L z : ℝ) :=
  ∑ i : Copies T, cell L (point α T i) z (tilt T c i)

theorem tiltedCell_mono {T U c : ℝ} (ht : 0 < T) (htu : T ≤ U) (hc : 0 ≤ c)
    (α L z : ℝ) : tiltedCell α T c L z ≤ tiltedCell α U c L z := by
  let f (V : ℝ) (u : ℂ) := cell L (Int.fract (α * u.im)) z
    (Real.exp (c * Real.log V * |u.re - 1 / 2|))
  change (∑ i : Copies T, f T i.1.1) ≤ ∑ i : Copies U, f U i.1.1
  rw [← realSum_eq_copies T (f T), ← realSum_eq_copies U (f U), realSum, realSum]
  apply le_trans (b := ∑ ρ ∈ cutoff T, (zeroMult ρ : ℝ) * f U ρ)
  · refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold f cell
    split
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log ht htu) hc) (abs_nonneg _))
    · exact le_rfl
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hρ
      obtain ⟨h, h₁, h₂⟩ := mem_cutoff.mp hρ
      exact mem_cutoff.mpr ⟨h, h₁, h₂.trans htu⟩
    · exact fun ρ _ _ => mul_nonneg (by positivity) (cell_nonneg _ _ _ (Real.exp_nonneg _))

theorem gridCells {α c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hb : ∀ᶠ n : ℕ in atTop, GoodBand α c n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℝ,
      tiltedCell α T c (Real.log T) z ≤ D * T := by
  obtain ⟨A, hA, hm⟩ := total_tilt_linear_log hc hc'
  have hu := gridHeight_tendsto.eventually hm
  let index := fun T : ℝ => ⌈Real.log T / 8⌉₊
  have hi : Tendsto index atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  refine ⟨4 * (8*A+1) * Real.exp 8, by positivity, ?_⟩
  filter_upwards [hi.eventually hb, hi.eventually hu, hi.eventually (eventually_gt_atTop 0),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8 : ℝ)), eventually_gt_atTop (1 : ℝ)]
    with T hB hM hn hL ht
  have ht₀ := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  let n := index T
  have h₁ : Real.log T / 8 ≤ (n : ℝ) := Nat.le_ceil _
  have h₂ : (n : ℝ) < Real.log T / 8 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ : T ≤ gridHeight n := by
    exact (Real.exp_log ht₀).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have h₄ : gridHeight n ≤ Real.exp 8 * T := by
    calc
      _ ≤ Real.exp (8 + Real.log T) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log ht₀]
  have h₅ : 3 * (n : ℝ) ≤ Real.log T := by linarith
  intro z
  refine (tiltedCell_mono ht₀ h₃ hc α _ z).trans ((goodBand_cells hn h₅ hB hM z).trans ?_)
  rw [mul_assoc (4 * (8*A+1))]
  exact mul_le_mul_of_nonneg_left h₄ (by positivity)

theorem localMass_of_goodBand {α c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hb : ∀ᶠ n : ℕ in atTop, GoodBand α c n) : ∃ H : ℝ, LocalMass α c H := by
  obtain ⟨D, hD, hd⟩ := gridCells hc hc' hb
  refine ⟨4 * D, ?_⟩
  filter_upwards [hd, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with T hT hl ht
  intro z _
  rw [mul_assoc]
  exact soft_of_cells (point α T) (tilt T c) hl (fun _ => Real.exp_nonneg _)
    (mul_nonneg hD.le ht.le) hT z

theorem localMass_decrease {α c b H : ℝ} (h : LocalMass α b H) (hcb : c ≤ b) :
    LocalMass α c H := by
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T ht ht'
  intro z hz
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (ht z hz)
  unfold softWeight
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcb (Real.log_pos ht').le) (abs_nonneg _))

theorem localMass_ae :
    ∀ᵐ α : ℝ, ∀ c : ℝ, 0 ≤ c → c < 1 → ∃ H : ℝ, LocalMass α c H := by
  have h : ∀ᵐ α : ℝ, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) < 1 →
      ∃ H : ℝ, LocalMass α q H := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1
    · filter_upwards [goodBand_ae hq.1 hq.2] with α hα
      exact fun _ _ => localMass_of_goodBand hq.1 hq.2 hα
    · exact Eventually.of_forall fun _ ha hb => (hq ⟨ha, hb⟩).elim
  filter_upwards [h] with α hα
  intro c hc hc'
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hc'
  obtain ⟨H, hh⟩ := hα q (hc.trans h₁.le) h₂
  exact ⟨H, localMass_decrease hh h₁.le⟩

theorem annularComparison_ae :
    ∀ᵐ α : ℝ, 0 < α → ∀ c : ℝ, 0 ≤ c → c < 1 →
      AnnularComparison α c ∧ AllStackBound α c ∧ FullAnnularBound α c := by
  filter_upwards [localMass_ae] with α hα
  intro ha c hc hc'
  obtain ⟨H, hH⟩ := hα c hc hc'
  have h := annularComparison_of_localMass ha hc hH
  exact ⟨h, (annularComparison_iff_allStacks ha hc).mp h, full_of_localMass ha hc hH⟩

theorem logarithmic_discrepancy_ae :
    ∀ᵐ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      starD α T ≤ C / Real.log T := by
  filter_upwards [localMass_ae] with α hα
  intro ha
  obtain ⟨H, hH⟩ := hα (1/2) (by norm_num) (by norm_num)
  exact log_of_localMass ha (by norm_num) hH

/-- Weighted short-arc mass above a scaled horizontal cutoff. The arc
and horizontal tests both include their boundaries. -/
def phaseTiltTail (α c T z W s : ℝ) :=
  ∑ i : Copies T, if Real.log T * |offset (point α T i) z| ≤ W ∧
      s ≤ Real.log T * copyDisplacement T i then tilt T c i else 0

theorem phaseTiltTail_le {c b T W : ℝ} (ht : 1 < T) (hw : 0 ≤ W) (hc : c ≤ b)
    (α z s : ℝ) :
    phaseTiltTail α c T z W s ≤ Real.exp (-(b-c)*s) * ((1+W)^2 *
      ∑ i, softWeight α b T z i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (phaseWindow_le_soft ht hw α b z)
    (Real.exp_nonneg _))
  rw [phaseTiltTail, phaseWindow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i h
    rw [if_pos h.1, tilt, tilt, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hc)]
  · split
    · unfold tilt
      positivity
    · rw [mul_zero]

/-- One threshold for all horizontal cutoffs, widths, phases and lower tilts. -/
theorem phaseTiltTail_ae :
    ∀ᵐ α : ℝ, ∀ b : ℝ, 0 ≤ b → b < 1 → ∃ H : ℝ, 0 < H ∧
      ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ W : ℝ, 0 ≤ W → ∀ s c : ℝ, c ≤ b →
        phaseTiltTail α c T z W s ≤ Real.exp (-(b-c)*s) * ((1+W)^2 * (H*T)) := by
  filter_upwards [localMass_ae] with α hα
  intro b hb hb'
  obtain ⟨H, hH⟩ := hα b hb hb'
  refine ⟨|H|+1, by positivity, ?_⟩
  filter_upwards [hH, eventually_gt_atTop (1 : ℝ)] with T h ht
  intro z hz W hw s c hc
  refine (phaseTiltTail_le ht hw hc α z s).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((h z hz).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self H]) (zero_lt_one.trans ht).le))
      (sq_nonneg _)) (Real.exp_nonneg _)

theorem ac_reading_ae :
    ∀ᵐ α : ℝ, 0 < α → ∀ G : ℝ → ℝ, Profile α G →
      AbsolutelyContinuousOnInterval G 0 1 → G 0 = 0 → G 1 = 0 →
      ∀ f : ℝ → ℂ, AbsolutelyContinuousOnInterval f 0 1 → f 1 = f 0 →
      Tendsto (fun T => reading α T f) atTop
        (𝓝 (∫ x, (↑(deriv G x : ℝ) : ℂ) * f x ∂unitMeasure)) := by
  filter_upwards [localMass_ae] with α hα
  intro ha G h hG h0 h1 f hf he
  obtain ⟨H, hH⟩ := hα (1/2) (by norm_num) (by norm_num)
  exact ac_of_localMass ha (by norm_num) hH h hG h0 h1 hf he

/-- info: 'RiemannResearch.Analysis.FZInterval.localMass_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localMass_ae

/-- info: 'RiemannResearch.Analysis.FZInterval.annularComparison_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms annularComparison_ae

/-- info: 'RiemannResearch.Analysis.FZInterval.logarithmic_discrepancy_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logarithmic_discrepancy_ae

/-- info: 'RiemannResearch.Analysis.FZInterval.phaseTiltTail_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseTiltTail_ae

/-- info: 'RiemannResearch.Analysis.FZInterval.ac_reading_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ac_reading_ae

end RiemannResearch.Analysis.FZInterval
