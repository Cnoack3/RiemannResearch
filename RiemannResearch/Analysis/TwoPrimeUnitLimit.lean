import RiemannResearch.Analysis.TwoPrimeArithmetic
import RiemannResearch.Analysis.TwoPrimeMellinLaw
import RiemannResearch.Analysis.TwoPrimeMellinGaussian
import RiemannResearch.Analysis.TwoPrimeMellinBlocks
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleUniqueness
import RiemannResearch.Analysis.FixedWidthPoisson
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Analysis.XiPoissonSinePalm
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.Probability.SineProcessExistence
import RiemannResearch.Probability.OrderedPalmPositions

/-!
# The two-prime criterion for the ordinary sine law

Source for the tests and sample normalization: UnitLimit_Two_Prime_Rigidity, pp. 1 and 12.
The arithmetic criterion requires the explicit approximation estimates stated below.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.TwoPrime
open MellinSampling MellinSamplePositive ActualZeroOrdinate AriasRodgersHeight PoissonWindow
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm

/-- The actual label samples before any replacement by a Dirichlet polynomial. -/
def observations (s : Finset Center) (T : ℝ) (j : ℕ) : ℝ :=
  vGap (actualLaw s T) (target s) (ordinate j)

theorem block_iff_unit (rh : RiemannHypothesis) {A : Family}
    (ha : Approximation A observations) :
    BlockD A ↔ UnitLimit ordinarySine := by
  constructor
  · intro hD
    apply unit_of_laws rh
    intro s
    by_cases hne : s.Nonempty
    · have hlarge (P : Law) (hne' : P ≠ target s) :
          LargeSamples ordinate (fun j => vGap P (target s) (ordinate j)) := by
        refine largeSamples_of_density (N := Ncount 0) ?_
          (count_atTop.eventually (eventually_gt_atTop 0)) mass_ratio ?_ ?_
        · intro R _ j
          rw [ordinate_le_iff_count]
        · intro ε _ hε
          exact count_ratio (by linarith)
        · intro ε hε
          let p := fun u => |vGap P (target s) u| ≤ Real.exp (-ε * u)
          exact ⟨hits p, vSmall rh hne' ε hε,
            fun R _ j hj hv => (mem_hits p R j).mpr ⟨hj, hv⟩⟩
      exact (law_limit_iff_cofinal_bound
        (G := fun Z j => vGap Z (target s) (ordinate j)) (P := actualLaw s) (Q := target s)
        weight_sum (fun j => continuous_vGap (target s) (ordinate j)) (fun _ => sub_self _)
        (fun Z j => vGap_bound Z (target s) (ordinate j)) (vSigned rh s) hlarge).mpr
        (cofinal_bound ha hD s hne (fun T j => vGap_bound _ _ _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      have h : actualLaw ∅ = fun _ => target ∅ := by
        funext T
        exact law_eq_of_gap_zero (fun u => empty_discrepancy T u)
      rw [h]
      exact tendsto_const_nhds
  · intro hu s hne
    exact ⟨1, one_pos, (block_of_tendsto ha
      (fun s j => vGap_tendsto rh hu s (ordinate j)) s hne).frequently⟩

/-- A failure of the limit forces violations on every sufficiently high
block for at least one fixed set of centers, for every exponential rate. -/
theorem block_alternative (rh : RiemannHypothesis) {A : Family}
    (ha : Approximation A observations) :
    (UnitLimit ordinarySine ∧ ∀ s : Finset Center, s.Nonempty →
      ∀ᶠ R : ℝ in atTop, positiveSum A s R ≤ Real.exp (-1 * R)) ∨
    (¬ UnitLimit ordinarySine) ∧ ∃ s : Finset Center, s.Nonempty ∧
      ∀ κ : ℝ, 0 < κ → ∀ᶠ R : ℝ in atTop, Real.exp (-κ * R) < positiveSum A s R := by
  by_cases hu : UnitLimit ordinarySine
  · exact Or.inl ⟨hu, block_of_tendsto ha
      (fun s j => vGap_tendsto rh hu s (ordinate j))⟩
  refine Or.inr ⟨hu, ?_⟩
  have hn : ¬ BlockD A := fun h => hu ((block_iff_unit rh ha).mp h)
  unfold BlockD at hn
  obtain ⟨s,hs⟩ := not_forall.mp hn
  have he : s.Nonempty := by
    by_contra h
    exact hs (fun hx => (h hx).elim)
  refine ⟨s,he,fun κ hκ => ?_⟩
  by_contra h
  apply hs
  intro _
  refine ⟨κ,hκ,?_⟩
  intro hf
  exact h (hf.mono fun _ ht => lt_of_not_ge ht)

/-- The actual-ordinate version (A) of page 1, assuming RH alone. -/
theorem ordinate_iff_unit (rh : RiemannHypothesis) :
    BlockD (fun s _ T u => vGap (actualLaw s T) (target s) u) ↔ UnitLimit ordinarySine := by
  apply block_iff_unit rh
  intro s _
  filter_upwards with R j _
  filter_upwards with T
  simp only [observations, sub_self, abs_zero]
  positivity

/-- Equation (D) on page 12. All coefficients of the arithmetic sum are fixed. -/
def Page12D : Prop := BlockD arithmetic

/-- The eventual arithmetic approximation is an independent input here. -/
theorem page12_iff_unit (rh : RiemannHypothesis)
    (ha : Approximation arithmetic observations) :
    Page12D ↔ UnitLimit ordinarySine :=
  block_iff_unit rh ha

theorem page12_joint (rh : RiemannHypothesis)
    (ha : Approximation arithmetic observations) (hD : Page12D) :
    UnitLimit ordinarySine ∧ JointLaplace ordinarySine := by
  have hu := (page12_iff_unit rh ha).mp hD
  exact ⟨hu, (FixedWidth.fixed_width_sine_palm rh (.inl hu)).1⟩

/-!
# Error terms in the arithmetic sample

Source for (14)--(17) and the approximation parameters:
UnitLimit_Two_Prime_Rigidity, pp. 10--12. The three inputs are separate
analytic obligations. All powers and both prime moduli are fixed first.
-/

/-- A fractional moment of a law on the compact reading interval. -/
def fractional (P : Law) (τ : ℝ) : ℝ := ∫ x : unitInterval, (x : ℝ) ^ τ ∂(P : Measure unitInterval)

/-- Equation (14) for the unrestricted sum. -/
def UnrestrictedLimit : Prop :=
  ∀ s : Finset Center, s.Nonempty → ∀ τ : ℝ, 0 < τ → (s.card : ℝ) * τ ≤ 1 →
    Tendsto (fun T => (pairSum s T τ (fun _ _ => True) + diagonalGap s τ) -
      (fractional (actualLaw s T) τ - fractional (target s) τ)) atTop (𝓝 0)

/-- The error estimate of (16), in eventual form with one unit of slack. -/
def DiscardBound : Prop :=
  ∀ s : Finset Center, s.Nonempty → ∀ R : ℝ, 1 ≤ R →
    ∀ τ : ℝ, 0 < τ → (s.card : ℝ) * τ ≤ 1 →
      ∀ᶠ T in atTop, |pairSum s T τ (fun _ _ => True) - remainingPairs s R T τ| ≤
        7 * Real.exp (-2 * Real.pi * blockDegree s R)

/-- Uniform approximation (15) tested against probability laws, including point masses. -/
def ExpansionBound : Prop :=
  ∀ s : Finset Center, s.Nonempty → ∀ R : ℝ, 1 ≤ R → ∀ u : ℝ, R ≤ u → u ≤ 2*R →
    (∑ k ∈ Finset.Icc 1 (blockDegree s R), |blockCoeff s R u k|) ≤
        Real.exp (0.27 * R) * 7 ^ blockDegree s R ∧
    ∀ P : Law, |vSample u P - (blockCoeff s R u 0 +
      ∑ k ∈ Finset.Icc 1 (blockDegree s R),
        blockCoeff s R u k * fractional P (smallPower s R k))| ≤ Real.exp (-4 * R)

theorem degree_lower {s : Finset Center} (hs : s.Nonempty) {R : ℝ} (hR : 1 ≤ R) :
    8 * R ≤ (blockDegree s R : ℝ) := by
  have hm : (1:ℝ) ≤ s.card := by exact_mod_cast (Finset.one_le_card.mpr hs)
  have hJ : (1:ℝ) ≤ binomialOrder R := (show (1:ℝ) ≤ 8*R by linarith).trans (Nat.le_ceil _)
  apply le_trans _ (Nat.le_ceil _)
  exact (show 8 * R ≤ 8 * (s.card : ℝ) * R by nlinarith).trans
    (le_mul_of_one_le_right (by nlinarith) hJ)

theorem exponent_range {s : Finset Center} (hs : s.Nonempty) {R : ℝ}
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (blockDegree s R)) :
    0 < smallPower s R k ∧ (s.card : ℝ) * smallPower s R k ≤ 1 := by
  obtain ⟨hk₀,hk₁⟩ := Finset.mem_Icc.mp hk
  have h₁ : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk₀)
  have h₂ : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have h₃ : (k:ℝ) ≤ blockDegree s R := by exact_mod_cast hk₁
  have h₄ := h₁.trans_le h₃
  unfold smallPower
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_left h₃ h₂.le

private theorem absorb_coeff {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (hn : 8 * R ≤ n) :
    Real.exp (0.27 * R) * 7 ^ n * (8 * Real.exp (-2 * Real.pi * n)) ≤
      Real.exp (-4 * R) := by
  have h₃ : (8:ℝ) ≤ Real.exp 3 := by
    have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [show (3:ℝ) = 1+1+1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [mul_le_mul h h (by norm_num) (by positivity),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.exp 1 * Real.exp 1 by positivity)]
  have hp : (7:ℝ)^n ≤ Real.exp (n * (3:ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le) (by positivity) (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right (show 3 ≤ Real.pi by linarith [Real.pi_gt_d6])
    (Nat.cast_nonneg (α := ℝ) n)]

/-- Derive the height comparison, retaining each term in the arithmetic sum. -/
theorem approximation_of_three (h₁ : UnrestrictedLimit) (h₂ : ExpansionBound)
    (h₃ : DiscardBound) : Approximation arithmetic observations := by
  intro s hs
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR j hj
  obtain ⟨hlo,hhi⟩ := (mem_labels R j).mp hj
  obtain ⟨hB, hP⟩ := h₂ s hs R hR (ordinate j) hlo hhi
  let I := Finset.Icc 1 (blockDegree s R)
  let b := blockCoeff s R (ordinate j)
  let τ := smallPower s R
  let D := Real.exp (-2 * Real.pi * blockDegree s R)
  let E := Real.exp (-4 * R)
  let f := fun (T : ℝ) (k : ℕ) => (remainingPairs s R T (τ k) + diagonalGap s (τ k)) -
    (fractional (actualLaw s T) (τ k) - fractional (target s) (τ k))
  have hD : 0 < D := Real.exp_pos _
  have h : ∀ᶠ T in atTop, ∀ k ∈ I, |f T k| ≤ 8 * D := by
    apply (eventually_all_finset I).mpr
    intro k hk
    obtain ⟨hτ,hτ'⟩ := exponent_range hs hk
    have ht := h₁ s hs (τ k) hτ hτ'
    filter_upwards [h₃ s hs R hR (τ k) hτ hτ', ht.eventually (gt_mem_nhds hD),
      ht.eventually (lt_mem_nhds (neg_neg_of_pos hD))] with T hd ht₁ ht₂
    change |pairSum s T (τ k) _ - remainingPairs s R T (τ k)| ≤ 7 * D at hd
    unfold f
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2])
  filter_upwards [h] with T hT
  have hw : |∑ k ∈ I, b k * f T k| ≤ E := by
    calc
      _ ≤ ∑ k ∈ I, |b k * f T k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ I, |b k| * (8*D) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hT k hk) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 8*D)).trans
          (absorb_coeff hR (degree_lower hs hR))
  let p := fun P : Law => b 0 + ∑ k ∈ I, b k * fractional P (τ k)
  have hh : (∑ k ∈ I, b k * f T k) = arithmetic s R T (ordinate j) -
      (p (actualLaw s T) - p (target s)) := by
    unfold p
    rw [add_sub_add_left_eq_sub]
    unfold arithmetic
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold b f τ
    ring
  rw [hh] at hw
  have ha : |vSample (ordinate j) (actualLaw s T) - p (actualLaw s T)| ≤ E :=
    hP (actualLaw s T)
  have hb : |vSample (ordinate j) (target s) - p (target s)| ≤ E := hP (target s)
  change |arithmetic s R T (ordinate j) -
    (vSample (ordinate j) (actualLaw s T) - vSample (ordinate j) (target s))| ≤ 4 * E
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hw).1,(abs_le.mp hw).2,
    (abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2])

theorem page12_reduction (rh : RiemannHypothesis) (h₁ : UnrestrictedLimit)
    (h₂ : ExpansionBound) (h₃ : DiscardBound) :
    Page12D ↔ UnitLimit ordinarySine :=
  page12_iff_unit rh (approximation_of_three h₁ h₂ h₃)

#print axioms ordinate_iff_unit
#print axioms page12_iff_unit
#print axioms page12_joint
#print axioms page12_reduction

end RiemannResearch.Analysis.UnitProbe.TwoPrime
