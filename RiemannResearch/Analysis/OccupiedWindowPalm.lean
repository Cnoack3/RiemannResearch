import RiemannResearch.Analysis.OccupiedWindowParity
import RiemannResearch.Analysis.FixedRankContour
import RiemannResearch.Analysis.FixedRankPalmLimit
import RiemannResearch.Analysis.SignedCoverageDensity
import RiemannResearch.Analysis.SinePalmCoverageLoss
import RiemannResearch.Analysis.SinePalmFirstGapFredholm

/-!
# The occupied-window comparison and critical-line parity

All rational widths are used in the converse, since refinement moves q
to q/2^n. The open lower estimate still has to be proved on the actual
zeros. The single moving-width criterion for density is separate.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FixedRankContour
open ActualZeroOrdinate SignedOccurrenceSlidingDetector MontgomeryPositiveGap
open SinePalmGapBlockSieve ActualZeroCollisionCertificate

/-- The occupied-window comparison, only the j = 0 component. -/
def OccupiedLower (q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, q - model 0 q - ε ≤ occupiedMass T q

theorem occupiedLower_of_lowerAt {q : ℝ} (h : LowerAt 1 q) : OccupiedLower q :=
  h 0

theorem occupiedLower_iff {q : ℝ} (hq : 0 ≤ q) :
    OccupiedLower q ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, potential 1 T 1 q ≤ model 0 q + ε := by
  have hz : ∀ᶠ T : ℝ in atTop, potential 1 T 0 q = q := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), DyadicAnchoredSinePairs.block_mass_pos]
      with T ht hm
    rw [DyadicAnchoredSinePairs.block_mass (zero_lt_one.trans ht).le] at hm
    exact potential_zeroStrike zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ht hm hq
  constructor <;> intro h ε hε <;> filter_upwards [hz, h ε hε] with T he hu
  · unfold occupiedMass at hu
    linarith
  · unfold occupiedMass
    linarith

theorem model_eq_coverage {q : ℝ} (hq : 0 < q) :
    model 0 q = q * palmCoverageLoss q := by
  rw [model, palmCoverageLoss, mul_div_cancel₀ _ hq.ne']
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hq.le] at hx
  change rankCDF 0 (max x 0) = palmFirstGapCDF x
  rw [max_eq_left hx.1]
  exact first_palmBlockSeries_eq_fredholm hx.1

/-- Lower bound using only changes of critical-line prefix parity on
a fixed dyadic grid chosen before taking the height limit. -/
def ParityLower (q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ᶠ T : ℝ in atTop, q - model 0 q - ε ≤ parityMass T q n

theorem occupiedLower_of_parity {q : ℝ} (hq : 0 ≤ q) (h : ParityLower q) :
    OccupiedLower q := by
  intro ε hε
  obtain ⟨n,hn⟩ := h ε hε
  filter_upwards [hn, eventually_gt_atTop (1 : ℝ)] with T hT ht
  exact hT.trans (parity_sandwich ht hq n).1

theorem miss_of_lower {q : ℝ} (hq : 0 < q) (n : ℕ)
    (hu : OccupiedLower (q / 2 ^ n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, occupiedMass T q - parityMass T q n ≤
      q * palmCoverageLoss (q / 2 ^ n) + ε := by
  have hp : (0 : ℝ) < 2^n := by positivity
  have h := (occupiedLower_iff (div_pos hq hp).le).mp hu (ε/2^n) (div_pos hε hp)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T ht ht'
  refine (parity_sandwich ht' hq.le n).2.trans
    ((mul_le_mul_of_nonneg_left ht hp.le).trans_eq ?_)
  rw [model_eq_coverage (div_pos hq hp)]
  field_simp

/-- For all positive rational widths the critical-line grid tests are
necessary and sufficient. The converse uses small widths in the same family. -/
theorem occupied_family_iff_parity :
    (∀ q : ℚ, 0 < q → OccupiedLower q) ↔ (∀ q : ℚ, 0 < q → ParityLower q) := by
  refine ⟨?_,fun h q hq => occupiedLower_of_parity (by exact_mod_cast hq.le) (h q hq)⟩
  intro h q hq ε hε
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht : Tendsto (fun n : ℕ => (q : ℝ) / 2^n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    · exact Eventually.of_forall fun n => show 0 < (q : ℝ) / 2^n by positivity
  have hm := (palmCoverageLoss_tendsto_zero.comp ht).const_mul (q : ℝ)
  rw [mul_zero] at hm
  obtain ⟨n,hn⟩ := (hm.eventually_lt_const (show 0 < ε / 3 by linarith)).exists
  have hl : OccupiedLower ((q : ℝ) / 2^n) := by
    simpa using h (q / 2^n) (by positivity)
  refine ⟨n,?_⟩
  filter_upwards [h q hq (ε / 3) (by linarith),
    miss_of_lower hq' n hl (ε := ε/3) (by linarith)] with T ha hb
  change (q : ℝ) * palmCoverageLoss ((q : ℝ) / 2^n) < ε / 3 at hn
  linarith

theorem simpleCritical_of_occupied
    (h : ∀ q : ℚ, 0 < q → OccupiedLower q) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply SignedCoverageRanks.simpleCriticalDensity_of_smallRationalPalmUpper
    zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty
  intro δ hδ
  obtain ⟨q,hq,hδ'⟩ := exists_rat_btwn hδ
  refine ⟨q,hq,hδ',?_⟩
  intro ε hε
  have hu := (occupiedLower_iff hq.le).mp (h q (by exact_mod_cast hq)) (q * ε) (mul_pos hq hε)
  filter_upwards [hu, eventually_gt_atTop (1 : ℝ)] with T ht ht'
  have hs := DyadicAnchoredSinePairs.scale_pos ht'
  have he : coverageLoss 1 T (2 * T) (q/unfoldingScale T) / (Ncount T (2 * T) : ℝ) =
      potential 1 T 1 q / q := by
    rw [coverageLoss, potential, Nat.cast_one, div_div_eq_mul_div]
    ring
  rw [he, div_le_iff₀ hq]
  rw [model_eq_coverage hq] at ht
  linarith

/-- Fraction of the first moment seen by the single parity pulse at
physical width h, with the same dyadic clipping as coverageLoss. -/
def parityRatio (T h : ℝ) : ℝ :=
  parityMass T (h * unfoldingScale T) 0 / (h * unfoldingScale T)

theorem parity_loss_bounds {T h : ℝ} (ht : 1 < T)
    (hm : 0 < (Ncount T (2 * T) : ℝ)) (hh : 0 < h) :
    let loss := coverageLoss 1 T (2 * T) h / (Ncount T (2 * T) : ℝ)
    0 ≤ loss ∧ loss ≤ 1 - parityRatio T h ∧ 1 - parityRatio T h ≤ 2 * loss := by
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  have hp := mul_pos hh hs
  have hz := potential_zeroStrike zero_lt_one
      ActualZeroReciprocalConstant.cutoff_one_empty ht hm hp.le
  have hw := parity_sandwich ht hp.le 0
  rw [occupiedMass, hz, pow_zero, div_one, one_mul] at hw
  have hl : coverageLoss 1 T (2 * T) h / (Ncount T (2 * T) : ℝ) =
      potential 1 T 1 (h * unfoldingScale T) / (h * unfoldingScale T) := by
    rw [coverageLoss, potential, Nat.cast_one, mul_div_cancel_right₀ _ hs.ne']
    field_simp
  dsimp only [parityRatio]
  rw [hl]
  refine ⟨div_nonneg (potential_nonneg _ _ _ _ ht) hp.le, ?_, ?_⟩
  · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hp]
    linarith [hw.1]
  · rw [sub_le_iff_le_add, ← mul_div_assoc, ← add_div, le_div_iff₀ hp]
    linarith [hw.2]

/-- A single phase on a moving width characterizes density one.
No moment assumption or pre-existing spacing law enters either direction. -/
theorem simpleCritical_iff_parity :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      ∃ w : ℝ → ℝ, (∀ᶠ T in atTop, 0 < w T) ∧
        Tendsto (fun T => parityRatio T (w T)) atTop (𝓝 1) := by
  rw [SignedCoverageRanks.simpleCriticalDensity_iff_signedCoverage zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty]
  have bounds (w : ℝ → ℝ) (hw : ∀ᶠ T in atTop, 0 < w T) :
      ∀ᶠ T : ℝ in atTop,
        let d := coverageLoss 1 T (2 * T) (w T) / (Ncount T (2 * T) : ℝ)
        0 ≤ d ∧ d ≤ 1 - parityRatio T (w T) ∧ 1 - parityRatio T (w T) ≤ 2*d := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), DyadicAnchoredSinePairs.block_mass_pos, hw]
      with T ht hm hh
    rw [DyadicAnchoredSinePairs.block_mass (zero_lt_one.trans ht).le] at hm
    exact parity_loss_bounds ht hm hh
  constructor
  · rintro ⟨w,hw,hl⟩
    refine ⟨w,hw,?_⟩
    have hu := hl.const_mul 2
    rw [mul_zero] at hu
    have hz : Tendsto (fun T => 1 - parityRatio T (w T)) atTop (𝓝 0) :=
      squeeze_zero' ((bounds w hw).mono fun T h => h.1.trans h.2.1)
        ((bounds w hw).mono fun T h => h.2.2) hu
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  · rintro ⟨w,hw,hp⟩
    refine ⟨w,hw,?_⟩
    have hu := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    rw [sub_self] at hu
    exact squeeze_zero' ((bounds w hw).mono fun T h => h.1)
      ((bounds w hw).mono fun T h => h.2.1) hu

/-- info: 'RiemannResearch.Analysis.FixedRankContour.occupied_family_iff_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occupied_family_iff_parity

/-- info: 'RiemannResearch.Analysis.FixedRankContour.simpleCritical_of_occupied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simpleCritical_of_occupied

/-- info: 'RiemannResearch.Analysis.FixedRankContour.simpleCritical_iff_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simpleCritical_iff_parity

end RiemannResearch.Analysis.FixedRankContour
