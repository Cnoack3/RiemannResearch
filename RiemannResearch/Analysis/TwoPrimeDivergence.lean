import RiemannResearch.Analysis.TwoPrimeDyadicLoss
import RiemannResearch.Analysis.TwoPrimeDyadicBudget
import RiemannResearch.Analysis.TwoPrimeDyadicSamples
import RiemannResearch.Analysis.TwoPrimeUnitLimit
import RiemannResearch.Analysis.TwoPrimeExpansion
import RiemannResearch.Analysis.TwoPrimeMellinBlocks
import RiemannResearch.Analysis.TwoPrimeArithmetic
import RiemannResearch.Analysis.MellinSampleUniqueness
import RiemannResearch.Analysis.MellinSampleSmall
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import Mathlib.MeasureTheory.Measure.Prokhorov
import RiemannResearch.Analysis.TwoPrimeMellinLaw
import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.Analysis.FixedWidthPoisson
import RiemannResearch.Analysis.XiPoissonSinePalm
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Probability.SineProcessExistence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The dyadic divergence criterion

Equation (22) in *Page12_Positive_Samples*, p. 5. The actual-ordinate formulation
uses RH. Transferring to the arithmetic family on p. 12 of
*UnitLimit_Two_Prime_Rigidity* requires the stated height approximation.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.TwoPrime
open MellinSampling MellinSamplePositive ActualZeroOrdinate AriasRodgersHeight PoissonWindow
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm

/-- The actual observations, with a redundant block argument. -/
def ordinateFamily : Family := fun s _ T u => vGap (actualLaw s T) (target s) u

theorem ordinate_approx : Approximation ordinateFamily observations := by
  intro s _
  filter_upwards with R j _
  filter_upwards with T
  simp only [ordinateFamily, observations, sub_self, abs_zero]
  positivity

theorem positiveSum_nonneg (A : Family) (s : Finset Center) (R : ℝ) :
    0 ≤ positiveSum A s R :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Take the height limit at each fixed label before using any block estimate. -/
theorem cluster_upper {A : Family} (ha : Approximation A observations)
    {s : Finset Center} (he : s.Nonempty) {P : Law} {φ : ℕ → ℝ}
    (ht : Tendsto φ atTop atTop) (hP : Tendsto (actualLaw s ∘ φ) atTop (𝓝 P)) :
    ∀ᶠ R : ℝ in atTop, ∀ j ∈ labels R, vGap P (target s) (ordinate j) ≤
      positiveSum A s R + 4 * Real.exp (-4 * R) := by
  filter_upwards [ha s he] with R hR j hj
  let E := 4 * Real.exp (-4 * R)
  let L := vGap P (target s) (ordinate j)
  let B := positiveSum A s R
  have hb : ∀ᶠ T in atTop, A s R T (ordinate j) ≤ 2 + E := by
    filter_upwards [hR j hj] with T hT
    have hc := (abs_le.mp hT).2
    have hd : observations s T j ≤ 2 :=
      (le_abs_self _).trans (vGap_bound (actualLaw s T) (target s) (ordinate j))
    unfold E
    linarith only [hc, hd]
  change L ≤ B + E
  by_contra! hf
  let m := (L + B-E) / 2
  have hm : B < m := by unfold m; linarith
  have hu := eventually_lt_of_limsup_lt
    ((single_bound (A := A) (s := s) hj).trans_lt hm) (isBoundedUnder_of_eventually_le hb)
  have hl := ((continuous_vGap (target s) (ordinate j)).tendsto P).comp hP
  have hl' : m + E < L := by unfold m; linarith
  obtain ⟨n, hn, hn', hn''⟩ := ((ht.eventually hu).and
    ((ht.eventually (hR j hj)).and (hl.eventually (lt_mem_nhds hl')))).exists
  change m + E < observations s (φ n) j at hn''
  change |A s R (φ n) (ordinate j) - observations s (φ n) j| ≤ E at hn'
  linarith only [hn, (abs_le.mp hn').1, hn'']

/-- No nonzero difference of laws admits a one-sided majorant on the
actual labels with divergent logarithmic sum. The slack is the error in (17). -/
theorem majorant_summable (rh : RiemannHypothesis) {P Q : Law} (hn : P ≠ Q)
    {p : ℝ → ℝ} (hp : ∀ R, 0 ≤ p R)
    (h : ∀ᶠ R : ℝ in atTop, ∀ j ∈ labels R,
      vGap P Q (ordinate j) ≤ p R + 4 * Real.exp (-4 * R)) :
    Summable (logTerm p) := by
  obtain ⟨d, hd, hs⟩ := inner_samples rh P Q hp h
  have hε : ∀ R, 0 < threshold d p R := fun _ => Real.exp_pos _
  have hlim := threshold_limit hd p
  have hv := sublevel_volume rh hn (fun R => (hε R).le) hlim
    (Good := fun R => Real.sqrt R ≤ loss (p R) R) hs
  obtain ⟨M, v, hM, hv', hi⟩ := vGap_log_integral hn
  apply sum_logTerm hd
  exact budget_sum hM hv' (continuous_real_vGap P Q).measurable
    (vGap_ae (vGap_nonzero hn)) hi hε hlim
    (Good := fun R => Real.sqrt R ≤ loss (p R) R) hv

/-- Positive parts for two fixed laws, evaluated on the true zeta spectrum. -/
def lawSum (P Q : Law) (R : ℝ) : ℝ :=
  ∑ j ∈ labels R, max (vGap P Q (ordinate j)) 0

/-- The same signed Gaussian estimate applies to every pair of laws.
Divergence of the positive-part series distinguishes equality exactly. -/
theorem law_sum_iff (rh : RiemannHypothesis) (P Q : Law) :
    ¬ Summable (logTerm (lawSum P Q)) ↔ P = Q := by
  have hp (R : ℝ) : 0 ≤ lawSum P Q R :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  constructor
  · intro h
    by_contra hn
    apply h
    refine majorant_summable rh hn hp ?_
    filter_upwards with R j hj
    have hu : vGap P Q (ordinate j) ≤ lawSum P Q R :=
      (le_max_left _ 0).trans (Finset.single_le_sum
        (f := fun i => max (vGap P Q (ordinate i)) 0) (fun _ _ => le_max_right _ _) hj)
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  · intro he
    apply not_sum_logTerm hp
    filter_upwards with R
    rw [he]
    have hz (u : ℝ) : vGap Q Q u = 0 := sub_self _
    simpa [lawSum, hz] using (Real.exp_pos (-1 * R)).le

/-- A single wrong cluster law forces summability of the entire series. -/
theorem cluster_summable (rh : RiemannHypothesis) {A : Family}
    (ha : Approximation A observations) {s : Finset Center} (he : s.Nonempty)
    {P : Law} {φ : ℕ → ℝ} (hn : P ≠ target s)
    (ht : Tendsto φ atTop atTop) (hP : Tendsto (actualLaw s ∘ φ) atTop (𝓝 P)) :
    Summable (logTerm (positiveSum A s)) :=
  majorant_summable rh hn (positiveSum_nonneg A s) (cluster_upper ha he ht hP)

/-- Equation (22) with the first radius equal to 2. -/
def Divergence (A : Family) : Prop :=
  ∀ s : Finset Center, s.Nonempty →
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, logTerm (positiveSum A s) (j + 1)) atTop atTop

theorem divergence_iff_not_summable (A : Family) :
    Divergence A ↔ ∀ s : Finset Center, s.Nonempty → ¬ Summable (logTerm (positiveSum A s)) := by
  unfold Divergence
  refine forall_congr' (fun s => forall_congr' (fun _ => ?_))
  have hn (j : ℕ) : 0 ≤ logTerm (positiveSum A s) (j + 1) :=
    div_nonneg (loss_nonneg _ _) (by positivity)
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg hn, summable_nat_add_iff]


/-- The explicit sufficient estimate on p. 5, with the height limit taken
separately for each fixed dyadic block. -/
theorem divergence_of_log_rate {A : Family} (h : ∀ s : Finset Center, s.Nonempty →
    ∀ᶠ j : ℕ in atTop, positiveSum A s (2 ^ j) ≤ Real.exp (-(2 ^ j) / (j * Real.log j))) :
    Divergence A :=
  (divergence_iff_not_summable A).mpr fun s he =>
    not_sum_of_log_rate (positiveSum_nonneg A s) (h s he)

/-- The one-sided dyadic divergence criterion is necessary and sufficient. -/
theorem divergence_iff_unit (rh : RiemannHypothesis) {A : Family}
    (ha : Approximation A observations) : Divergence A ↔ UnitLimit ordinarySine := by
  rw [divergence_iff_not_summable]
  constructor
  · intro h
    apply unit_of_laws rh
    intro s
    by_cases he : s.Nonempty
    · by_contra hf
      obtain ⟨P, φ, hn, ht, hP⟩ := bad_limit hf
      exact h s he (cluster_summable rh ha he hn ht hP)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      have h₀ : actualLaw ∅ = fun _ => target ∅ := by
        funext T
        exact law_eq_of_gap_zero (fun u => empty_discrepancy T u)
      rw [h₀]
      exact tendsto_const_nhds
  · intro hu s he
    exact not_sum_logTerm (positiveSum_nonneg A s) (block_of_tendsto ha
      (fun s j => vGap_tendsto rh hu s (ordinate j)) s he)

/-- For the ordinates themselves there is no arithmetic approximation hypothesis. -/
theorem ordinate_divergence_iff_unit (rh : RiemannHypothesis) :
    Divergence ordinateFamily ↔ UnitLimit ordinarySine :=
  divergence_iff_unit rh ordinate_approx

/-- The actual and arithmetic series diverge together under (17), and each
is equivalent to the original arithmetic condition (D). -/
theorem divergence_iff_page12 (rh : RiemannHypothesis)
    (ha : Approximation arithmetic observations) :
    (Divergence ordinateFamily ↔ Page12D) ∧ (Divergence arithmetic ↔ Page12D) :=
  ⟨(ordinate_divergence_iff_unit rh).trans (page12_iff_unit rh ha).symm,
   (divergence_iff_unit rh ha).trans (page12_iff_unit rh ha).symm⟩

/-- The chain from either form of (22) through the page 12 comparison. -/
theorem page12_of_divergence (rh : RiemannHypothesis) (h₁ : UnrestrictedLimit)
    (h₃ : DiscardBound)
    (h : Divergence ordinateFamily ∨ Divergence arithmetic) :
    Page12D ∧ UnitLimit ordinarySine ∧ JointLaplace ordinarySine := by
  have ha := approximation_of_three h₁ expansion_bound h₃
  have he := divergence_iff_page12 rh ha
  have hD := h.elim he.1.mp he.2.mp
  exact ⟨hD, page12_joint rh ha hD⟩

#print axioms law_sum_iff
#print axioms divergence_of_log_rate
#print axioms ordinate_divergence_iff_unit
#print axioms divergence_iff_page12
#print axioms page12_of_divergence

end RiemannResearch.Analysis.UnitProbe.TwoPrime
