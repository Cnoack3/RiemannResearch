import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.ShiftedXiZeroCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Closed dyadic gap intervals at the zero mode of two prime phases

A single unfolding is used for both ordinates. We count ordered occurrence labels in
the dyadic block and delete just the anchor itself. The upper endpoint uses the signed
Landau prefix and the lower endpoint its left limit. All three non-Euler edges remain
in the prefix. The formula determines the finite count, including ties. The asymptotic
sine comparison for the resulting sum of prefix differences is open.

Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441, Conjecture 1 at order
two, gives the bulk sine target. The dyadic signed endpoint formula below uses the
project's occurrence-rank inversion. -/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode
open ActualZeroOrdinate PrimeCountingWindow

/-- Slope of the smooth zero count at the dyadic lower height. -/
def scale (T : ℝ) := Real.log (T / (2 * Real.pi)) / (2 * Real.pi)

theorem scale_pos {T : ℝ} (hT : 2 * Real.pi < T) : 0 < scale T := by
  have hp : 0 < 2 * Real.pi := by positivity
  exact div_pos (Real.log_pos ((lt_div_iff₀ hp).mpr (by simpa using hT))) hp

/-- Zero-based occurrence ranks in the block, with the lower cutoff excluded. -/
def ranks (T : ℝ) := Finset.Ico (Ncount 0 T) (Ncount 0 (2 * T))

theorem mem_ranks_iff {T : ℝ} (hT : 0 ≤ T) {j : ℕ} :
    j ∈ ranks T ↔ j < Ncount 0 (2 * T) ∧ T < cutoffOrdinate (2 * T) j := by
  simp only [ranks, Finset.mem_Ico]
  have hm : min (2 * T) T = T := min_eq_right (by linarith)
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨hhi, lt_of_not_ge ?_⟩
    intro h
    have h' := (cutoffOrdinate_le_iff_lt_Ncount (b := T) hhi).mp h
    rw [hm] at h'
    omega
  · rintro ⟨hhi, ht⟩
    refine ⟨le_of_not_gt ?_, hhi⟩
    intro h
    apply (not_le.mpr ht)
    apply (cutoffOrdinate_le_iff_lt_Ncount (b := T) hhi).mpr
    rwa [hm]

private theorem baseEmpty : cutoff 1 = ∅ :=
  ShiftedXiZeroCount.cutoff_empty_through_twelve (by norm_num)

private theorem prefix_count (y : ℝ) : primePrefix 1 y = (Ncount 0 y : ℝ) :=
  primePrefix_eq_count (by norm_num) baseEmpty y

/-- Dyadic ranks and the inclusive block prefix computed from the signed rectangle. -/
def signedRanks (T : ℝ) := Finset.Ico ⌊primePrefix 1 T⌋₊ ⌊primePrefix 1 (2 * T)⌋₊

def signedCDF (T y : ℝ) : ℝ :=
  (⌊primePrefix 1 (min (2 * T) y)⌋₊ - ⌊primePrefix 1 T⌋₊ : ℕ)

/-- The left limit is essential when the lower endpoint is another zero ordinate. -/
def signedBefore (T y : ℝ) : ℝ := limUnder (𝓝[<] y) (signedCDF T)

theorem signedRanks_eq (T : ℝ) : signedRanks T = ranks T := by
  simp [signedRanks, ranks, prefix_count]

private def heightCDF (s : Finset ℕ) (h : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ j ∈ s, if h j ≤ y then 1 else 0

theorem signedCDF_eq (T y : ℝ) :
    signedCDF T y = ∑ j ∈ ranks T, if cutoffOrdinate (2 * T) j ≤ y then (1:ℝ) else 0 := by
  classical
  have hcap : Ncount 0 (min (2 * T) y) ≤ Ncount 0 (2 * T) := by
    rw [← cutoffPrefixCount_eq (2 * T) y]
    simpa using Finset.card_le_card (Finset.filter_subset
      (fun j => cutoffOrdinate (2 * T) j ≤ y) (Finset.range (Ncount 0 (2 * T))))
  have hs : (ranks T).filter (fun j => cutoffOrdinate (2 * T) j ≤ y) =
      Finset.Ico (Ncount 0 T) (Ncount 0 (min (2 * T) y)) := by
    ext j
    simp only [Finset.mem_filter, ranks, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hlo,hhi⟩,hy⟩
      exact ⟨hlo,(cutoffOrdinate_le_iff_lt_Ncount (b := y) hhi).mp hy⟩
    · rintro ⟨hlo,hy⟩
      have hhi := hy.trans_le hcap
      exact ⟨⟨hlo,hhi⟩,(cutoffOrdinate_le_iff_lt_Ncount (b := y) hhi).mpr hy⟩
  calc
    signedCDF T y = ((Finset.Ico (Ncount 0 T) (Ncount 0 (min (2 * T) y))).card : ℝ) := by
      simp [signedCDF, prefix_count]
    _ = (((ranks T).filter (fun j => cutoffOrdinate (2 * T) j ≤ y)).card : ℝ) := by rw [hs]
    _ = _ := by rw [← Finset.sum_filter]; simp

private theorem eventually_left_CDF (s : Finset ℕ) (h : ℕ → ℝ) (y : ℝ) :
    ∀ᶠ v in 𝓝[<] y, heightCDF s h v = ∑ j ∈ s, if h j < y then (1:ℝ) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [heightCDF]
  | @insert j s hj ih =>
    have he : ∀ᶠ v in 𝓝[<] y, (if h j ≤ v then (1:ℝ) else 0) =
        (if h j < y then 1 else 0) := by
      by_cases hy : h j < y
      · filter_upwards [(eventually_gt_nhds hy).filter_mono nhdsWithin_le_nhds] with v hv
        simp [hy, hv.le]
      · filter_upwards [self_mem_nhdsWithin] with v hv
        have hv' : v < y := hv
        simp [hy, not_le.mpr (hv'.trans_le (le_of_not_gt hy))]
    filter_upwards [he, ih] with v hv hs
    simp only [heightCDF, Finset.sum_insert hj] at hs ⊢
    rw [hv,hs]

theorem signedBefore_eq (T y : ℝ) :
    signedBefore T y = ∑ j ∈ ranks T, if cutoffOrdinate (2 * T) j < y then (1:ℝ) else 0 := by
  have he := eventually_left_CDF (ranks T) (cutoffOrdinate (2 * T)) y
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with v hv
  rw [signedCDF_eq]
  exact hv.symm

theorem signedCDF_eventually_left (T y : ℝ) :
    ∀ᶠ v in 𝓝[<] y, signedCDF T v = signedBefore T y := by
  filter_upwards [eventually_left_CDF (ranks T) (cutoffOrdinate (2 * T)) y] with v hv
  simpa only [signedCDF_eq, signedBefore_eq, heightCDF] using hv

/-- Indicator of the requested closed interval for the signed partner-minus-anchor gap. -/
def weight (T l r : ℝ) (i j : ℕ) : ℝ :=
  if l ≤ scale T * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i) ∧
      scale T * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i) ≤ r then 1 else 0

def ratio (p : ℕ) (T : ℝ) (i j : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((Real.log p *
    (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i) : ℝ) : ℂ))

/-- Mixed phase moment per dyadic occurrence. Ordered labels may share an ordinate. -/
def phaseMoment (p q : ℕ) (m n : ℤ) (T l r : ℝ) : ℂ :=
  (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, (weight T l r i j : ℂ) *
    ratio p T i j ^ m * ratio q T i j ^ n) / ((ranks T).card : ℂ)

def actualIntervalMean (T l r : ℝ) : ℝ :=
  (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, weight T l r i j) / ((ranks T).card : ℝ)

theorem phaseMoment_zero (p q : ℕ) (T l r : ℝ) :
    phaseMoment p q 0 0 T l r = (actualIntervalMean T l r : ℂ) := by
  simp [phaseMoment, actualIntervalMean]

private theorem window_iff {L : ℝ} (hL : 0 < L) (l r x y : ℝ) :
    (l ≤ L * (y - x) ∧ L * (y - x) ≤ r) ↔ (x + l / L ≤ y ∧ y ≤ x + r / L) := by
  rw [mul_comm L (y - x), ← div_le_iff₀ hL, ← le_div_iff₀ hL]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem closed_sum (s : Finset ℕ) (h : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ j ∈ s, if a ≤ h j ∧ h j ≤ b then (1:ℝ) else 0) =
      heightCDF s h b - ∑ j ∈ s, if h j < a then (1:ℝ) else 0 := by
  rw [heightCDF, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hlo : h j < a
  · simp [hlo, not_le.mpr hlo, hlo.le.trans hab]
  · simp [hlo, le_of_not_gt hlo]

private theorem partners_eq {T l r : ℝ} (hL : 0 < scale T) (hlr : l ≤ r)
    {i : ℕ} (hi : i ∈ ranks T) :
    (∑ j ∈ (ranks T).erase i, weight T l r i j) =
      signedCDF T (cutoffOrdinate (2 * T) i + r / scale T) -
      signedBefore T (cutoffOrdinate (2 * T) i + l / scale T) -
        (if l ≤ 0 ∧ 0 ≤ r then 1 else 0) := by
  let h := cutoffOrdinate (2 * T)
  have hclosed := closed_sum (ranks T) h
    (add_le_add_right (div_le_div_of_nonneg_right hlr hL.le) (h i))
  have hall : (∑ j ∈ ranks T, weight T l r i j) =
      signedCDF T (h i + r / scale T) - signedBefore T (h i + l / scale T) := by
    rw [signedCDF_eq, signedBefore_eq]
    simpa only [weight, window_iff hL, heightCDF, h, add_comm] using hclosed
  have hself : weight T l r i i = (if l ≤ 0 ∧ 0 ≤ r then (1:ℝ) else 0) := by simp [weight]
  have he := Finset.sum_erase_add (ranks T) (weight T l r i) hi
  dsimp only [h] at hall
  linarith only [he, hall, hself]

/-- A single sum of signed endpoint differences, with clipping at both dyadic ends. -/
def signedIntervalMean (T l r : ℝ) : ℝ :=
  (∑ i ∈ signedRanks T, (
    signedCDF T (primeLabelHeight 1 (2 * T) i + r / scale T) -
    signedBefore T (primeLabelHeight 1 (2 * T) i + l / scale T) -
      (if l ≤ 0 ∧ 0 ≤ r then 1 else 0))) / ((signedRanks T).card : ℝ)

/-- Exact signed contour evaluation on every closed gap interval, including singletons. -/
theorem actualIntervalMean_eq_signed {T l r : ℝ} (hT : 2 * Real.pi < T) (hlr : l ≤ r) :
    actualIntervalMean T l r = signedIntervalMean T l r := by
  unfold actualIntervalMean signedIntervalMean
  rw [signedRanks_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (Finset.mem_Ico.mp hi).2
  rw [primeLabelHeight_eq_cutoffOrdinate (by norm_num) baseEmpty hi']
  exact partners_eq (scale_pos hT) hlr hi

/-- Both prime frequencies disappear at the zero mode, for every growth schedule. -/
theorem zeroMode_eq_signed (p q : ℕ) {T l r : ℝ} (hT : 2 * Real.pi < T) (hlr : l ≤ r) :
    phaseMoment p q 0 0 T l r = (signedIntervalMean T l r : ℂ) := by
  rw [phaseMoment_zero, actualIntervalMean_eq_signed hT hlr]

/-- A singleton at zero counts the other occurrences at the anchor's own ordinate. -/
theorem zeroMode_ties (p q : ℕ) {T : ℝ} (hT : 2 * Real.pi < T) :
    phaseMoment p q 0 0 T 0 0 = (((∑ i ∈ signedRanks T, (
      signedCDF T (primeLabelHeight 1 (2 * T) i) -
      signedBefore T (primeLabelHeight 1 (2 * T) i) - 1)) /
      ((signedRanks T).card : ℝ) : ℝ) : ℂ) := by
  simpa [signedIntervalMean] using zeroMode_eq_signed p q hT (l := 0) (r := 0) le_rfl

/-- Exact equivalence for the requested sine limit. Neither side is an input theorem. -/
theorem closed_zeroMode_sine_iff_signed (p q : ℝ → ℕ) {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => phaseMoment (p T) (q T) 0 0 T l r) atTop
      (𝓝 ((∫ u in l..r, DyadicAnchoredSinePairs.sineDensity u : ℝ) : ℂ)) ↔
    Tendsto (fun T => signedIntervalMean T l r) atTop
      (𝓝 (∫ u in l..r, DyadicAnchoredSinePairs.sineDensity u)) := by
  have he : (fun T => phaseMoment (p T) (q T) 0 0 T l r) =ᶠ[atTop]
      (fun T => (signedIntervalMean T l r : ℂ)) := by
    filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
    exact zeroMode_eq_signed (p T) (q T) hT hlr
  rw [tendsto_congr' he]
  constructor
  · intro h
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp h
  · intro h
    exact (Complex.continuous_ofReal.tendsto _).comp h

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.zeroMode_eq_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroMode_eq_signed

end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
