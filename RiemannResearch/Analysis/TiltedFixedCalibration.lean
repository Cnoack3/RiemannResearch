import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwoPrimeTailEnergy
import RiemannResearch.Analysis.TiltedSilentSeparation
import RiemannResearch.Analysis.TiltedOneSign
import RiemannResearch.Analysis.TiltedJointCriteria
import RiemannResearch.Analysis.TiltedConverse
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedBandwidth
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.PrimeTupleCountLaws
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A fixed calibration block for the two-prime interpolation test

Source: *Tilted Energy and the Five Goals*, revised edition, p. 9, (B) and (P)
for the target. The tail fit uses the 2 and 3 phases in TwoPrimeTailEnergy.
The only calibration window for rooted probes is (2,4], with prime 3.
The exact finite minimum and the transfer at this window are unconditional.
Passage for the actual ordinates remains an open hypothesis.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.FixedCalibration
open ActualZeroOrdinate ActualZeroCollisionCertificate
open OrdinateCollisionCertificate UnifiedPrimeOrdinate
open PrimeTupleCountLaws TwoPrimeTail

theorem calibration : rate {1} 2 = Real.log 2 / 2 := by
  have h : (actual {1} 2).card = 1 := by decide
  simp [rate, scale, h]

/-- Uniform over every rooted probe, even one depending on T. The denominator
is the observed mass, so this does not assert convergence of that mass. -/
theorem quotient_uniform (D : Finset ℕ) {X : ℕ} (hx : 1 ≤ X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ p : Probe,
      |moment D X p T / (1 + bulk p T) - rate D X| < ε := by
  filter_upwards [eventually_count_pos, uniform_signal D hx (half_pos he)] with T hn hs
  intro p
  have hB : 0 ≤ bulk p T :=
    div_nonneg (sum_nonneg fun _ _ => p.positive _) (Nat.cast_nonneg _)
  have hpos : 0 < 1 + bulk p T := by linarith only [hB]
  have h := (transfer_error p hn hs).trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hpos)
  rw [abs_lt] at h ⊢
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos, add_mul, neg_mul]
    linarith only [h.1]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos, add_mul]
    linarith only [h.2]

/-- The response at this one fixed block detects the entire limit for p.
No assumption of a uniform bound on the tuple counts is needed. -/
theorem calibrated_iff (p : Probe) :
    Tendsto (moment {1} 2 p) atTop (𝓝 (Real.log 2 / 2 * (1 + target p))) ↔
      Tendsto (bulk p) atTop (𝓝 (target p)) := by
  rw [← calibration]
  refine ⟨?_, fun h => moment_limit {1} (by norm_num : 1 ≤ (2 : ℕ)) h⟩
  intro h
  have hc : 0 < rate {1} 2 := by
    rw [calibration]
    exact half_pos (Real.log_pos (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd := tolerance_pos (I := target p) hc he
  filter_upwards [eventually_count_pos, uniform_signal {1} (by norm_num : 1 ≤ (2 : ℕ)) hd,
    Metric.tendsto_nhds.mp h _ hd] with T hn hs hm
  rw [Real.dist_eq] at hm ⊢
  have hB : 0 ≤ bulk p T :=
    div_nonneg (sum_nonneg fun _ _ => p.positive _) (Nat.cast_nonneg _)
  exact absorb hc le_rfl he hB (by simpa only [sub_self, abs_zero] using hd)
    hm (transfer_error p hn hs)

def error (D : Finset ℕ) (X : ℕ) (p : Probe) (T : ℝ) : ℝ :=
  |moment D X silent T - tupleSingularSeries D| +
  |moment {1} 2 p T - Real.log 2 / 2 * (1 + target p)|

def score {H : ℝ} (f : Fit H) (D : Finset ℕ) (X : ℕ) (p : Probe) (T : ℝ) :=
  f.cost (copyOrdinate T) 0 - (Ncount 0 T : ℝ) + error D X p T

/-- A single fit at T attains the exact minimum for every pattern, window
and probe at once. The remaining tie mass includes all ordered copies. -/
theorem fit_minimum (H T : ℝ) :
    ∃ f : Fit H, ∀ (D : Finset ℕ) (X : ℕ) (p : Probe),
      score f D X p T = tieMass (copyOrdinate T) 0 - (Ncount 0 T : ℝ) + error D X p T ∧
      ∀ g : Fit H, score f D X p T ≤ score g D X p T := by
  obtain ⟨f,hf⟩ := attained H (copyOrdinate T)
  refine ⟨f, fun D X p => ?_⟩
  unfold score
  rw [hf]
  refine ⟨rfl, fun g => ?_⟩
  linarith only [g.tieMass_le (copyOrdinate T) 0]

private theorem neutral {T : ℝ} (hi : Function.Injective (copyOrdinate T)) :
    tieMass (copyOrdinate T) 0 = (Ncount 0 T : ℝ) := by
  simp only [tieMass_inj hi, Pi.zero_apply, Real.exp_zero, sum_const, card_univ,
    card_copies, nsmul_eq_mul, mul_one]

/-- The sharp strict endpoint excludes even one pair of equal labels. -/
theorem score_lt_iff (H T : ℝ) (D : Finset ℕ) (X : ℕ) (p : Probe) {ε : ℝ} (he : ε ≤ 2) :
    (∃ f : Fit H, score f D X p T < ε) ↔
      Function.Injective (copyOrdinate T) ∧ error D X p T < ε := by
  obtain ⟨f,hf⟩ := fit_minimum H T
  obtain ⟨eq, best⟩ := hf D X p
  constructor
  · rintro ⟨g,hg⟩
    have h := (best g).trans_lt hg
    have hn : 0 ≤ error D X p T := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hi : Function.Injective (copyOrdinate T) := by
      apply (Silent.neutral_iff H T).mp
      refine ⟨g, ?_⟩
      unfold score at hg
      linarith only [hg, he, hn]
    rw [eq, neutral hi, sub_self, zero_add] at h
    exact ⟨hi,h⟩
  · rintro ⟨hi,h⟩
    exact ⟨f, by rwa [eq, neutral hi, sub_self, zero_add]⟩

/-- A relation with two projections. A block needs only cofinal witnesses.
A late height needs just one block, which can vary freely with the height. -/
def Covers (cut : ℝ → ℝ) : Prop :=
  ∀ (D : Finset ℕ), 1 ∈ D → 0 ∉ D → ∀ (p : Probe) (ε : ℝ), 0 < ε →
    (∀ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, ∃ f : Fit (cut T), score f D X p T < ε) ∧
    (∀ᶠ T : ℝ in atTop, ∃ (X : ℕ) (f : Fit (cut T)), score f D X p T < ε)

variable {cut : ℝ → ℝ}

theorem rates (h : Covers cut) (D : Finset ℕ) (h₁ : 1 ∈ D) (h₀ : 0 ∉ D) :
    HardyLittlewood D := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := min (ε / 2) 2
  have hd : 0 < δ := lt_min (half_pos he) (by norm_num)
  have hd' : δ ≤ 2 := min_le_right _ _
  filter_upwards [(h D h₁ h₀ silent δ hd).1, eventually_ge_atTop (1 : ℕ)] with X hX hx
  obtain ⟨T, ht, hn, hs⟩ := (hX.and_eventually
    (eventually_count_pos.and (uniform_signal D hx (half_pos he)))).exists
  have hm := ((score_lt_iff (cut T) T D X silent hd').mp ht).2
  unfold error at hm
  have ha : |moment D X silent T - tupleSingularSeries D| < δ :=
    lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hm
  have hb := transfer_error silent hn hs
  rw [silent_bulk, add_zero, mul_one, mul_one] at hb
  rw [Real.dist_eq]
  have ht' := abs_sub_le (rate D X) (moment D X silent T) (tupleSingularSeries D)
  rw [abs_sub_comm (rate D X) (moment D X silent T)] at ht'
  linarith only [ht', hb, ha, show δ ≤ ε / 2 from min_le_left _ _]

theorem correlations (h : Covers cut) : GUE := by
  intro p
  apply (calibrated_iff p).mp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd : 0 < min ε 2 := lt_min he (by norm_num)
  filter_upwards [(h {1} (by simp) (by simp) p _ hd).2] with T ht
  obtain ⟨X, f, hf⟩ := ht
  have hm := ((score_lt_iff (cut T) T {1} X p (min_le_right ε 2)).mp ⟨f,hf⟩).2
  unfold error at hm
  rw [Real.dist_eq]
  apply lt_of_lt_of_le _ (min_le_left ε 2)
  exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hm

theorem critical_simple (h : Covers cut) : RiemannHypothesis ∧ Silent.SimpleZeros := by
  apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
  intro H ρ hρ
  obtain ⟨T, ⟨X, f, hf⟩, ht⟩ := ((h {1} (by simp) (by simp) silent 2
    (by norm_num)).2.and (eventually_ge_atTop H)).exists
  have hi := ((score_lt_iff (cut T) T {1} X silent (le_refl 2)).mp ⟨f,hf⟩).1
  obtain ⟨hz, hp, hH⟩ := mem_cutoff.mp hρ
  exact (copyOrdinate_injective_iff T).mp hi ρ
    (mem_cutoff.mpr ⟨hz, hp, hH.trans ht⟩)

/-- Conditional reduction. The open estimate is Covers. -/
theorem bound_of_covers (h : Covers cut) (D : Finset ℕ) (h₁ : 1 ∈ D) (h₀ : 0 ∉ D) :
    Bound D := by
  obtain ⟨rh, hs⟩ := critical_simple h
  exact bound_of_conclusions rh hs (correlations h) (rates h D h₁ h₀)

/-- The two projections actually yield a common fit at each height,
chosen before the pattern, block, probe and tolerance. -/
theorem uniform_fits (h : OneSign.Criterion) (cut : ℝ → ℝ) :
    ∃ f : ∀ T, Fit (cut T), ∀ (D : Finset ℕ), 1 ∈ D → 0 ∉ D →
      ∀ (p : Probe) (ε : ℝ), 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
        score (f T) D X p T < ε := by
  obtain ⟨rh,hs,hg,hl⟩ := pattern_bounds_iff.mp (OneSign.criterion_iff_full.mp h)
  let f := fun T => Classical.choose (fit_minimum (cut T) T)
  refine ⟨f, ?_⟩
  intro D h₁ h₀ p ε he
  have hr : Tendsto (rate D) atTop (𝓝 (tupleSingularSeries D)) := hl D h₁ h₀
  have hp := (calibrated_iff p).mpr (hg p)
  have hd : 0 < ε / 3 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hr _ hd, eventually_ge_atTop (1 : ℕ)] with X hx hX
  filter_upwards [Metric.tendsto_nhds.mp hp _ hd, eventually_count_pos, uniform_signal D hX hd]
    with T ht hn hu
  have hi : Function.Injective (copyOrdinate T) := by
    apply (copyOrdinate_injective_iff T).mpr
    intro ρ hρ
    exact ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1, hs _ (mem_cutoff.mp hρ).1⟩
  have hm := transfer_error silent hn hu
  rw [silent_bulk, add_zero, mul_one, mul_one] at hm
  rw [Real.dist_eq] at hx ht
  have eq := (Classical.choose_spec (fit_minimum (cut T) T) D X p).1
  exact lt_of_eq_of_lt eq (by
    rw [neutral hi, sub_self, zero_add]
    unfold error
    linarith only [hm, hx, ht, abs_sub_le (moment D X silent T) (rate D X)
      (tupleSingularSeries D)])

theorem covers_iff (cut : ℝ → ℝ) : Covers cut ↔ OneSign.Criterion := by
  refine ⟨fun h => OneSign.criterion_iff_full.mpr (bound_of_covers h), ?_⟩
  intro h
  obtain ⟨f,hf⟩ := uniform_fits h cut
  intro D h₁ h₀ p ε he
  have hu := hf D h₁ h₀ p ε he
  obtain ⟨X,hX⟩ := hu.exists
  constructor
  · filter_upwards [hu] with Y hY
    apply Eventually.frequently
    filter_upwards [hY] with T ht
    exact ⟨f T,ht⟩
  · filter_upwards [hX] with T ht
    exact ⟨X,f T,ht⟩

end RiemannResearch.Analysis.TiltedPrimeOrdinate.FixedCalibration

open RiemannResearch.Analysis.TiltedPrimeOrdinate.FixedCalibration

run_cmd do
  for decl in [``quotient_uniform, ``calibrated_iff, ``fit_minimum,
      ``score_lt_iff, ``uniform_fits,
      ``covers_iff, ``bound_of_covers] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
