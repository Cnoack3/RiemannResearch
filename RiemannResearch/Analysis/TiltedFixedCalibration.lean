import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwoPrimeTailEnergy
import RiemannResearch.Analysis.TiltedSilentSeparation
import RiemannResearch.Analysis.TiltedOneSign
import RiemannResearch.Analysis.TiltedOneSignArithmetic
import RiemannResearch.Analysis.GallagherEulerTail
import Mathlib.Tactic.Ring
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

/-! ## A common sequence of height intervals

The endpoints below use only finite recovery with the *actual* rates.
They are chosen independently of the singular series, rooted limits and fits. -/

def Clock (t : ℕ → ℝ) : Prop :=
  StrictMono t ∧ (∀ n : ℕ, (n : ℝ) ≤ t n) ∧
    ∀ D : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T →
      ∀ p : Probe, |moment D X p T / (1 + bulk p T) - rate D X| < ε

private def endpoints (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 0 (a 0)
  | n + 1 => max (endpoints a n + 1) (a (n+1))

theorem clock_exists : ∃ t, Clock t := by
  have finite (X : ℕ) (hx : 1 ≤ X) (S : Finset (Finset ℕ)) :
      ∀ᶠ T : ℝ in atTop, ∀ D ∈ S, ∀ p : Probe,
        |moment D X p T / (1 + bulk p T) - rate D X| < 1 / ((X : ℝ) + 1) := by
    induction S using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ D hd => by simp at hd
    | @insert D S _ ih =>
      filter_upwards [ih, quotient_uniform D hx
        (show 0 < 1 / ((X : ℝ) + 1) by positivity)] with T h hD E he
      rcases mem_insert.mp he with rfl | hs
      · exact hD
      · exact h E hs
  have allX (X : ℕ) : ∃ A : ℝ, ∀ T ≥ A, 1 ≤ X →
      ∀ D ∈ (range X).powerset, ∀ p : Probe,
        |moment D X p T / (1 + bulk p T) - rate D X| < 1 / ((X : ℝ) + 1) := by
    by_cases hx : 1 ≤ X
    · obtain ⟨A,hA⟩ := eventually_atTop.1 (finite X hx (range X).powerset)
      exact ⟨A, fun T hT _ => hA T hT⟩
    · exact ⟨0, fun _ _ h => (hx h).elim⟩
  choose a ha using allX
  have step (n : ℕ) : endpoints a n + 1 ≤ endpoints a (n+1) := by
    rw [endpoints]
    exact le_max_left _ _
  have low (n : ℕ) : a n ≤ endpoints a n := by
    cases n <;> rw [endpoints] <;> exact le_max_right _ _
  refine ⟨endpoints a, strictMono_nat_of_lt_succ (fun n =>
    lt_of_lt_of_le (lt_add_one _) (step n)), ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp [endpoints]
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih, step n]
  intro D ε he
  filter_upwards [eventually_gt_atTop (D.sup id), eventually_ge_atTop (1 : ℕ),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with X hX hx hε T hT p
  have hd : D ⊆ range X := fun d h => mem_range.mpr
    (lt_of_le_of_lt (show d ≤ D.sup id from Finset.le_sup (f := id) h) hX)
  exact lt_trans (ha X T ((low X).trans hT) hx D (mem_powerset.mpr hd) p) hε

theorem Clock.window {t : ℕ → ℝ} (h : Clock t) {k : ℕ} {T : ℝ} (hk : t k ≤ T) :
    ∃ X ≥ k, t X ≤ T ∧ T < t (X+1) := by
  classical
  have ex : ∃ n, T < t n := by
    obtain ⟨n,hn⟩ := exists_nat_gt T
    exact ⟨n,hn.trans_le (h.2.1 n)⟩
  have hi := Nat.find_spec ex
  have gt : k < Nat.find ex := h.1.lt_iff_lt.mp (hk.trans_lt hi)
  refine ⟨Nat.find ex - 1, by omega, le_of_not_gt (Nat.find_min ex (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find ex by omega)]

/-- Just one block at each height, common to all patterns and probes. -/
def WindowTest (t : ℕ → ℝ) (cut : ℝ → ℝ) : Prop :=
  ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → ∀ p : Probe, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T → T < t (X+1) →
      ∃ f : Fit (cut T), score f D X p T < ε

theorem window_iff {t : ℕ → ℝ} (ht : Clock t) (cut : ℝ → ℝ) :
    WindowTest t cut ↔ Covers cut := by
  have recover (D : Finset ℕ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T →
        |moment D X silent T - rate D X| < ε := by
    filter_upwards [ht.2.2 D ε he] with X hX T hT
    simpa only [silent_bulk, add_zero, div_one] using hX T hT silent
  have move (D : Finset ℕ) (X : ℕ) (p : Probe) (T U : ℝ) :
      error D X p T ≤ |moment D X silent T - rate D X| +
        |moment D X silent U - rate D X| + error D X p U +
        |moment {1} 2 p T - Real.log 2 / 2 * (1 + target p)| := by
    unfold error
    have h₁ := abs_sub_le (moment D X silent T) (rate D X) (tupleSingularSeries D)
    have h₂ := abs_sub_le (rate D X) (moment D X silent U) (tupleSingularSeries D)
    rw [abs_sub_comm (rate D X) (moment D X silent U)] at h₂
    linarith only [h₁,h₂,abs_nonneg (moment {1} 2 p U - Real.log 2 / 2 * (1 + target p))]
  constructor
  · intro h D h₁ h₀ p ε he
    have late (δ : ℝ) (hd : 0 < δ) :
        ∀ᶠ T : ℝ in atTop, ∃ X : ℕ, ∃ f : Fit (cut T), score f D X p T < δ := by
      obtain ⟨k,hk⟩ := eventually_atTop.1 (h D h₁ h₀ p δ hd)
      filter_upwards [eventually_ge_atTop (t k)] with T hT
      obtain ⟨X,hX,lo,hi⟩ := ht.window hT
      exact ⟨X,hk X hX T lo hi⟩
    refine ⟨?_, late ε he⟩
    let δ := min (ε / 4) (2 / 4)
    have hd : 0 < δ := lt_min (by positivity) (by norm_num)
    have hd' : δ ≤ 2 := (min_le_right _ _).trans (by norm_num)
    filter_upwards [h D h₁ h₀ p δ hd, recover D δ hd] with X hx hr
    have hu := ((score_lt_iff _ _ _ _ _ hd').mp
      (hx (t X) le_rfl (ht.1 (Nat.lt_succ_self X)))).2
    apply Eventually.frequently
    filter_upwards [late δ hd, eventually_ge_atTop (t X)] with T hw hT
    obtain ⟨Y,hy⟩ := hw
    obtain ⟨hi,hm⟩ := (score_lt_iff _ _ _ _ _ hd').mp hy
    unfold error at hm
    have hp := lt_of_le_of_lt (le_add_of_nonneg_left
      (abs_nonneg (moment D Y silent T - tupleSingularSeries D))) hm
    refine ((score_lt_iff (cut T) T D X p (show min ε 2 ≤ 2 from min_le_right _ _)).mpr
      (And.intro hi (show error D X p T < min ε 2 from ?_))).imp
      (fun f hf => lt_of_lt_of_le hf (min_le_left _ _))
    apply lt_min <;> linarith only [show δ ≤ 2 / 4 from min_le_right _ _,move D X p T (t X),hr T hT,hr (t X) le_rfl,hu,hp,
      show δ ≤ ε / 4 from min_le_left _ _]
  · intro h D h₁ h₀ p ε he
    obtain ⟨rh,hs⟩ := critical_simple h
    have hh : Tendsto (rate D) atTop (𝓝 (tupleSingularSeries D)) := rates h D h₁ h₀
    have hp := (calibrated_iff p).mpr (correlations h p)
    have hd : 0 < ε / 3 := by positivity
    obtain ⟨A,hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hp _ hd)
    obtain ⟨k,hk⟩ := exists_nat_gt A
    filter_upwards [recover D _ hd, Metric.tendsto_nhds.mp hh _ hd,
      eventually_ge_atTop k] with X hr hx hX T hT _
    have hm := hA T (hk.le.trans ((ht.2.1 k).trans ((ht.1.monotone hX).trans hT)))
    rw [Real.dist_eq] at hx hm
    obtain ⟨f,hf⟩ := fit_minimum (cut T) T
    have hi : Function.Injective (copyOrdinate T) := by
      apply (copyOrdinate_injective_iff T).mpr
      intro ρ hρ
      exact ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1, hs _ (mem_cutoff.mp hρ).1⟩
    refine ⟨f, ?_⟩
    rw [(hf D X p).1, neutral hi, sub_self, zero_add]
    unfold error
    linarith only [hr T hT,hx,hm,
      abs_sub_le (moment D X silent T) (rate D X) (tupleSingularSeries D)]

/-! ## Quantitative comparison of the minimum with the actual discrepancies

Keep the label multiplicities. Only the two signed recovery remainders
are estimated. No a priori upper bound on bulk or on the prime rate is used. -/

def collisions (T : ℝ) := tieMass (copyOrdinate T) 0 - (Ncount 0 T : ℝ)

def discrepancy (D : Finset ℕ) (X : ℕ) (p : Probe) (T : ℝ) :=
  |rate D X - tupleSingularSeries D| +
    Real.log 2 / 2 * |bulk p T - target p|

theorem signed_minimum (H T : ℝ) :
    ∃ f : Fit H, ∀ (D : Finset ℕ) (X : ℕ) (p : Probe),
      score f D X p T = collisions T +
        (|(rate D X - tupleSingularSeries D) +
          (moment D X silent T - rate D X)| +
         |Real.log 2 / 2 * (bulk p T - target p) +
          (moment {1} 2 p T - Real.log 2 / 2 * (1 + bulk p T))|) ∧
      ∀ g : Fit H, score f D X p T ≤ score g D X p T := by
  obtain ⟨f,hf⟩ := fit_minimum H T
  refine ⟨f, fun D X p => ⟨?_, (hf D X p).2⟩⟩
  rw [(hf D X p).1]
  unfold collisions error
  congr 2 <;> congr 1 <;> ring

private theorem compare_error (D : Finset ℕ) (X : ℕ) (p : Probe) (T : ℝ) :
    |error D X p T - discrepancy D X p T| ≤
      |moment D X silent T - rate D X| +
      |moment {1} 2 p T - Real.log 2 / 2 * (1 + bulk p T)| := by
  have hc : 0 < Real.log 2 / 2 := half_pos (Real.log_pos (by norm_num))
  unfold error discrepancy
  have hab : Real.log 2 / 2 * |bulk p T - target p| =
      |Real.log 2 / 2 * (bulk p T - target p)| := by rw [abs_mul, abs_of_pos hc]
  rw [hab, add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_right])
  · apply (abs_abs_sub_abs_le _ _).trans
    exact le_of_eq (congrArg (fun x : ℝ => |x|) (by ring))

/-- Uniform over all heights after the lower endpoint and even probes varying
with height. The error allowance depends on the target and discrepancy only. -/
theorem minimum_profile {t : ℕ → ℝ} (ht : Clock t) (D : Finset ℕ)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T → ∀ H : ℝ, ∃ f : Fit H, ∀ p : Probe,
      (∀ g : Fit H, score f D X p T ≤ score g D X p T) ∧
      |score f D X p T - (collisions T + discrepancy D X p T)| ≤
        η * (1 + Real.log 2 / 2 * (1 + |target p|) + discrepancy D X p T) := by
  let c := Real.log 2 / 2
  have hc : 0 < c := half_pos (Real.log_pos (by norm_num))
  obtain ⟨A,hA⟩ := eventually_atTop.1 (eventually_count_pos.and
    (uniform_signal {1} (by norm_num : 1 ≤ (2 : ℕ)) (mul_pos he hc)))
  obtain ⟨k,hk⟩ := exists_nat_gt A
  filter_upwards [ht.2.2 D η he,eventually_ge_atTop k] with X hX hx T hT H
  have hs := hX T hT silent
  rw [silent_bulk,add_zero,div_one] at hs
  obtain ⟨hn,hu⟩ := hA T (hk.le.trans ((ht.2.1 k).trans ((ht.1.monotone hx).trans hT)))
  obtain ⟨f,hf⟩ := fit_minimum H T
  refine ⟨f, fun p => ⟨(hf D X p).2, ?_⟩⟩
  rw [(hf D X p).1, collisions, add_sub_add_left_eq_sub]
  have hb := transfer_error p hn hu
  rw [calibration] at hb
  apply (compare_error D X p T).trans
  apply (add_le_add hs.le hb).trans
  have htarg : bulk p T ≤ |target p| + |bulk p T - target p| := by
    linarith only [le_abs_self (target p), le_abs_self (bulk p T - target p)]
  unfold discrepancy
  change η + η * c * (1 + bulk p T) ≤
    η * (1 + c * (1 + |target p|) + (|rate D X - tupleSingularSeries D| +
      c * |bulk p T - target p|))
  linarith only [mul_le_mul_of_nonneg_left htarg (mul_pos he hc).le,
    mul_nonneg he.le (abs_nonneg (rate D X - tupleSingularSeries D))]

/-- For silent singleton and locally obstructed tests the unnormalised
minimum is the exact collision count plus a uniformly vanishing error.
The minimizer at a height can be used for every block and every pattern. -/
theorem silent_profile {t : ℕ → ℝ} (ht : Clock t) (cut : ℝ → ℝ) :
    ∃ f : ∀ T, Fit (cut T), ∀ D : Finset ℕ,
      D = {1} ∨ (0 ∉ D ∧ ¬ Gallagher.Admissible D) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ T : ℝ, t X ≤ T →
        (∀ g : Fit (cut T), score (f T) D X silent T ≤ score g D X silent T) ∧
        collisions T ≤ score (f T) D X silent T ∧
        score (f T) D X silent T < collisions T + ε := by
  let f := fun T => Classical.choose (fit_minimum (cut T) T)
  refine ⟨f, ?_⟩
  intro D hd ε he
  have hr : Tendsto (rate D) atTop (𝓝 (tupleSingularSeries D)) := by
    rcases hd with rfl | ⟨h₀,hn⟩
    · exact OneSign.singleton_rate
    · exact OneSign.hl_obstructed h₀ hn
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨A,hA⟩ := eventually_atTop.1
    (quotient_uniform {1} (by norm_num : 1 ≤ (2 : ℕ)) hδ)
  obtain ⟨k,hk⟩ := exists_nat_gt A
  filter_upwards [ht.2.2 D _ hδ, Metric.tendsto_nhds.mp hr _ hδ,
    eventually_ge_atTop k] with X hX hx hXk T hT
  obtain ⟨eq,best⟩ := Classical.choose_spec (fit_minimum (cut T) T) D X silent
  refine ⟨best, ?_⟩
  have hu := hX T hT silent
  have hv := hA T (hk.le.trans ((ht.2.1 k).trans ((ht.1.monotone hXk).trans hT))) silent
  rw [silent_bulk,add_zero,div_one] at hu hv
  rw [calibration] at hv
  rw [Real.dist_eq] at hx
  unfold f collisions
  rw [eq]
  unfold error
  rw [silent_target,add_zero,mul_one]
  constructor
  · exact le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · linarith only [hu,hv,hx,abs_sub_le (moment D X silent T) (rate D X)
      (tupleSingularSeries D)]

end RiemannResearch.Analysis.TiltedPrimeOrdinate.FixedCalibration

open RiemannResearch.Analysis.TiltedPrimeOrdinate.FixedCalibration

run_cmd do
  for decl in [``quotient_uniform, ``calibrated_iff, ``fit_minimum,
      ``score_lt_iff, ``uniform_fits,
      ``signed_minimum, ``minimum_profile, ``silent_profile,
      ``clock_exists, ``window_iff, ``covers_iff, ``bound_of_covers] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
