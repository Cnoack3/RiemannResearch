import RiemannResearch.Analysis.ZeroDPPPrimeVacancyPenalty
import Mathlib.Analysis.MeanInequalities

/-! Quantitative deletion bounds for the actual occurrence-label projection.
Lamzouri, *The distribution of small gaps between zeros of the Riemann zeta
function* (2026), Lemma 2.3, bounds the sum of powers of the Cauchy row
degrees by a constant times the number of occurrences, for each fixed positive
integer power. The analytic degree-moment bound and vacancy decay are separate
inputs to the limiting statement below. Multiplicities are retained throughout. -/

noncomputable section
open MeasureTheory Set Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualTriangleOmissionHolder
open ActualZeroOrdinate ActualZeroCollisionCertificate ProjectedDistinctSpacing
open ZeroDPPCollisionLoss RiemannResearch.Probability.DPP.ZeroOrdinateInfinite

/-- Cauchy kernel in the unfolded coordinate. In physical coordinates its
denominator is exactly one plus the square of the ordinate difference times log T. -/
def crowdKernel (u : ℝ) : ℝ := 1 / (1 + (2 * Real.pi * u)^2)

def crowdDegree {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, crowdKernel (x i - x j)

def radiusConstant (b : ℝ) : ℝ :=
  if Real.pi * b ≤ 1 then b else b + 16 * Real.pi^2 * b^3 / 27

private theorem crowdKernel_nonneg (u : ℝ) : 0 ≤ crowdKernel u := by
  unfold crowdKernel; positivity

private theorem radiusConstant_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ radiusConstant b := by
  unfold radiusConstant
  split_ifs <;> positivity

/-- At b ≤ 1/π the constant is b, attained at zero distance. For larger
widths the cubic majorant uses the maximum 4 b³/27 of x²(b−x). -/
theorem triangle_le_crowdKernel {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    max (b - |u|) 0 ≤ radiusConstant b * crowdKernel u := by
  have hd : 0 < 1 + (2 * Real.pi * u)^2 := by positivity
  rw [crowdKernel, ← div_eq_mul_one_div, le_div_iff₀ hd]
  rcases le_total |u| b with hu | hu
  · rw [max_eq_left (sub_nonneg.mpr hu)]
    have habs : |u|^2 = u^2 := sq_abs u
    let x := |u|
    have hx : 0 ≤ x := abs_nonneg _
    have hsq : x^2 = u^2 := habs
    change (b-x)*(1+(2*Real.pi*u)^2) ≤ _
    have he : (b-x)*(1+(2*Real.pi*u)^2) = b - x + 4*Real.pi^2*x^2*(b-x) := by
      calc
        _ = (b-x)*(1+4*Real.pi^2*u^2) := by ring
        _ = _ := by rw [← hsq]; ring
    rw [he, radiusConstant]
    split_ifs with hsmall
    · have hpb : 0 ≤ Real.pi*b := mul_nonneg Real.pi_pos.le hb
      have h1 : (Real.pi*b)^2 ≤ 1 := by nlinarith [mul_nonneg hpb (sub_nonneg.mpr hsmall)]
      have h2 : 4*x*(b-x) ≤ b^2 := by nlinarith [sq_nonneg (b-2*x)]
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg Real.pi)
      have h4 : 4*Real.pi^2*x*(b-x) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hx]
    · have hpoly := mul_nonneg (sq_nonneg (2*b-3*x)) (show 0 ≤ b+3*x by positivity)
      have hbound : 27*x^2*(b-x) ≤ 4*b^3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg Real.pi)]
  · rw [max_eq_right (sub_nonpos.mpr hu), zero_mul]
    exact radiusConstant_nonneg hb

private theorem intTriangle_le {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (u : ℝ) :
    integratedTriangle a b u ≤ ((b-a)*radiusConstant b)*crowdKernel u := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    (f := fun r : ℝ => max (r-|u|) 0) (g := fun _ => radiusConstant b*crowdKernel u)
    ((by fun_prop : Continuous (fun r : ℝ => max (r-|u|) 0)).intervalIntegrable a b)
    intervalIntegrable_const (fun r hr =>
      (max_le_max_right 0 (sub_le_sub_right hr.2 _)).trans (triangle_le_crowdKernel hb u))
  simpa only [integratedTriangle, intervalIntegral.integral_const, smul_eq_mul, mul_assoc] using h

private theorem weighted_holder {ι : Type*} [Fintype ι] {v d : ι → ℝ} {M p : ℝ}
    (hM : 0 < M) (hp : 1 ≤ p) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (hd : ∀ i, 0 ≤ d i) :
    (∑ i, v i * d i) / M ≤ ((∑ i, v i) / M)^(1-p⁻¹) * ((∑ i, (d i)^p) / M)^p⁻¹ := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp (fun i => v i / M) d
    (fun i => div_nonneg (hv i).1 hM.le) hd
  have he (i : ι) : v i / M * d i = v i * d i / M := by ring
  simp_rw [he] at h
  rw [← Finset.sum_div, ← Finset.sum_div] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => (hv i).1) hM.le) _))
  apply Real.rpow_le_rpow
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (hv i).1 hM.le) (Real.rpow_nonneg (hd i) _)
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hvi : v i / M ≤ 1 / M := div_le_div_of_nonneg_right (hv i).2 hM.le
    calc
      _ ≤ (1 / M) * (d i)^p := mul_le_mul_of_nonneg_right hvi (Real.rpow_nonneg (hd i) p)
      _ = _ := by ring
  · positivity

/-- A finite weighted pair-deletion bound with arbitrary marginal deletion
weights. For deterministic deletions one takes v to be the indicator of the
deleted occurrence set. No injectivity of x is required. -/
theorem pairLoss_le_crowding_holder {ι : Type*} [Fintype ι] (x v : ι → ℝ)
    (loss : ι → ι → ℝ) {M a b p : ℝ} (hM : 0 < M) (hab : a ≤ b) (hb : 0 ≤ b)
    (hp : 1 ≤ p) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (hl : ∀ i j, loss i j ≤ v i + v j) :
    (∑ i, ∑ j, integratedTriangle a b (x i - x j) * loss i j) / M ≤
      2*((b-a)*radiusConstant b) * (((∑ i, v i)/M)^(1-p⁻¹) *
        ((∑ i, (crowdDegree x i)^p)/M)^p⁻¹) := by
  classical
  let c := (b-a)*radiusConstant b
  let k := fun i j : ι => crowdKernel (x i-x j)
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr hab) (radiusConstant_nonneg hb)
  have hs (i j : ι) : k i j = k j i := by
    dsimp [k, crowdKernel]
    rw [show (2*Real.pi*(x i-x j))^2 = (2*Real.pi*(x j-x i))^2 by ring]
  have hswap : (∑ i, ∑ j, v j*k i j) = ∑ i, ∑ j, v i*k i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ (hs j i)
  have he (i j : ι) : c*k i j*(v i+v j) = c*(v i*k i j+v j*k i j) := by ring
  have htot : (∑ i, ∑ j, c*k i j*(v i+v j)) = 2*c*(∑ i, v i*crowdDegree x i) := by
    calc
      _ = c*((∑ i, ∑ j, v i*k i j) + (∑ i, ∑ j, v j*k i j)) := by
        simp only [he, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ = _ := by
        have hrows : (∑ i, ∑ j, v i*k i j) = ∑ i, v i*crowdDegree x i := by
          apply Finset.sum_congr rfl
          intro i _
          exact (Finset.mul_sum Finset.univ (fun j => k i j) (v i)).symm
        rw [hswap, hrows]
        ring
  have hpair : (∑ i, ∑ j, integratedTriangle a b (x i-x j)*loss i j) ≤
      2*c*(∑ i, v i*crowdDegree x i) := by
    rw [← htot]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (hl i j)
      (intervalIntegral.integral_nonneg hab fun _ _ => le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_right (intTriangle_le hab hb _) (add_nonneg (hv i).1 (hv j).1))
  have h := weighted_holder (d := crowdDegree x) hM hp hv (fun i => Finset.sum_nonneg fun j _ =>
    crowdKernel_nonneg (x i-x j))
  exact (div_le_div_of_nonneg_right hpair hM.le).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity))

open Classical in
/-- Deterministic endpoint deletions, with all self-labels retained even if
their occurrence belongs to E. Distinct labels at coincident heights remain
in the numerator. -/
theorem deletedSet_triangleLoss_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (E : Finset ι)
    {M a b p : ℝ} (hM : 0 < M) (hab : a ≤ b) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (∑ i, ∑ j, integratedTriangle a b (x i-x j) *
        (if i ≠ j ∧ (i ∈ E ∨ j ∈ E) then (1:ℝ) else 0)) / M ≤
      2*((b-a)*radiusConstant b) * (((E.card:ℝ)/M)^(1-p⁻¹) *
        ((∑ i, (crowdDegree x i)^p)/M)^p⁻¹) := by
  classical
  let v := fun i : ι => if i ∈ E then (1:ℝ) else 0
  have hv (i : ι) : 0 ≤ v i ∧ v i ≤ 1 := by dsimp [v]; split_ifs <;> norm_num
  have hl (i j : ι) :
      (if i ≠ j ∧ (i ∈ E ∨ j ∈ E) then (1:ℝ) else 0) ≤ v i + v j := by
    by_cases hi : i ∈ E <;> by_cases hj : j ∈ E <;> by_cases he : i = j <;>
      simp [v, hi, hj, he]
  simpa [v] using pairLoss_le_crowding_holder x v _ hM hab hb hp hv hl

def unfoldedHeight (T : ℝ) (i : Copies T) : ℝ :=
  (Real.log T / (2*Real.pi)) * copyOrdinate T i

def crowdingMoment (T p : ℝ) : ℝ :=
  (∑ i : Copies T, (crowdDegree (unfoldedHeight T) i)^p) / normalizer T

/-- Physical-coordinate form of the actual row in Lamzouri's Lemma 2.3. -/
theorem crowdDegree_actual (T : ℝ) (i : Copies T) :
    crowdDegree (unfoldedHeight T) i =
      ∑ j : Copies T, 1 / (1 + ((copyOrdinate T i - copyOrdinate T j)*Real.log T)^2) := by
  apply Finset.sum_congr rfl
  intro j _
  dsimp [crowdKernel, unfoldedHeight]
  rw [show 2*Real.pi * (Real.log T/(2*Real.pi)*copyOrdinate T i -
    Real.log T/(2*Real.pi)*copyOrdinate T j) =
      (copyOrdinate T i-copyOrdinate T j)*Real.log T by field_simp [Real.pi_ne_zero]]

/-- Convert the count-normalized literature hypothesis to the exact repository
normalizer M(T), using N(T)/M(T) → 1. Every factor 1+ε is admissible. -/
theorem crowdingMoment_eventually_le {p C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (h : ∀ᶠ T : ℝ in atTop, (∑ i : Copies T, (crowdDegree (unfoldedHeight T) i)^p) ≤
      C * (Ncount 0 T : ℝ)) :
    ∀ᶠ T : ℝ in atTop, crowdingMoment T p ≤ C*(1+ε) := by
  have hn := tendsto_count_div_mainTerm.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith))
  filter_upwards [eventually_gt_atTop (1:ℝ), h, hn] with T hT hrow hcount
  have hM : 0 < normalizer T := by
    have h₁ := Real.log_pos hT
    have h₂ := zero_lt_one.trans hT
    unfold normalizer; positivity
  exact (div_le_div_of_nonneg_right hrow hM.le).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcount.le hC)

theorem triangleLoss_le_crowding_holder (q : ℕ → ℝ) {T a b p : ℝ} (hT : 1 < T)
    (hab : a ≤ b) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    triangleLoss q T a b ≤ 2*((b-a)*radiusConstant b) *
      ((cutoffVacancy q T / normalizer T)^(1-p⁻¹) * (crowdingMoment T p)^p⁻¹) := by
  classical
  have hM : 0 < normalizer T := by
    have h₁ := Real.log_pos hT
    have h₂ := zero_lt_one.trans hT
    unfold normalizer; positivity
  let v := labelVacancy q T
  have hv (i : Copies T) : 0 ≤ v i ∧ v i ≤ 1 := by
    have h := (limitingLaw_isDPP q).diagonal_bounds (liftCopy T i)
    change 0 ≤ 1 - _ ∧ 1 - _ ≤ 1
    constructor <;> linarith [h.1, h.2]
  let loss := fun i j : Copies T => if i = j then 0 else v i + v j
  have hl (i j : Copies T) : loss i j ≤ v i + v j := by
    dsimp [loss]; split_ifs
    · exact add_nonneg (hv i).1 (hv j).1
    · exact le_rfl
  refine (triangleLoss_budget_sandwich q hT hab).1.trans ?_
  have h := pairLoss_le_crowding_holder (unfoldedHeight T) v loss hM hab hb hp hv hl
  unfold triangleVacancyBudget offDiagonalTriangle
  simpa only [loss, v, unfoldedHeight, ← mul_sub, mul_ite, mul_zero, cutoffVacancy,
    labelVacancy, crowdingMoment] using h

theorem prime_cutoffVacancy_normalized (T : ℝ) :
    cutoffVacancy primeFrequencies T / normalizer T = primeMissingDensity T := by
  have he : cutoffVacancy primeFrequencies T =
      cutoffVacancy (fun k => Real.log ((k:ℝ)+1)) T := by
    simp only [cutoffVacancy, primeFrequencies_limitingKernel, logarithmic_limitingKernel]
  rw [he, logarithmic_cutoff_vacancy]
  rfl

/-- The prime-frequency projection's missing mass is the count of occurrences
minus the count of distinct ordinates, divided by the repository normalizer. -/
theorem prime_triangleLoss_le_crowding_holder {T a b p : ℝ} (hT : 1 < T)
    (hab : a ≤ b) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    triangleLoss primeFrequencies T a b ≤ 2*((b-a)*radiusConstant b) *
      ((primeMissingDensity T)^(1-p⁻¹) * (crowdingMoment T p)^p⁻¹) := by
  simpa only [prime_cutoffVacancy_normalized] using
    triangleLoss_le_crowding_holder primeFrequencies hT hab hb hp

/-- Vanishing normalized marginal vacancy suffices at every fixed interval
under a single normalized crowding moment of real order strictly above one. -/
theorem triangleLoss_tendsto_of_vacancy_and_crowding (q : ℕ → ℝ) {a b p C : ℝ}
    (hab : a ≤ b) (hb : 0 ≤ b) (hp : 1 < p)
    (hm : ∀ᶠ T : ℝ in atTop, crowdingMoment T p ≤ C)
    (hv : Tendsto (fun T => cutoffVacancy q T / normalizer T) atTop (𝓝 0)) :
    Tendsto (fun T => triangleLoss q T a b) atTop (𝓝 0) := by
  have hpos : 0 < p := zero_lt_one.trans hp
  have hpow : 0 < 1-p⁻¹ := by
    rw [sub_pos, ← one_div, div_lt_iff₀ hpos]; linarith
  let K := 2*((b-a)*radiusConstant b)
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (sub_nonneg.mpr hab) (radiusConstant_nonneg hb))
  have hlim : Tendsto (fun T => K*((cutoffVacancy q T / normalizer T)^(1-p⁻¹)*C^p⁻¹))
      atTop (𝓝 0) := by
    simpa using ((hv.rpow_const_nhds_zero hpow).mul_const (C^p⁻¹)).const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (1:ℝ), hm] with T hT hC
  have hM : 0 < normalizer T := by
    have h₁ := Real.log_pos hT
    have h₂ := zero_lt_one.trans hT
    unfold normalizer; positivity
  have hsum : 0 ≤ cutoffVacancy q T := Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr ((limitingLaw_isDPP q).diagonal_bounds (liftCopy T i)).2
  have hd : 0 ≤ crowdingMoment T p := div_nonneg
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Finset.sum_nonneg fun j _ =>
      crowdKernel_nonneg _) _) hM.le
  obtain ⟨hl, hu⟩ := triangleLoss_budget_sandwich q hT hab
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ triangleLoss q T a b)]
  exact (triangleLoss_le_crowding_holder q hT hab hb hp.le).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hC (inv_nonneg.mpr hpos.le))
      (Real.rpow_nonneg (div_nonneg hsum hM.le) _)) hK)

/-- For the actual prime-frequency projection, at every positive fixed width
interval, the lost pair mass vanishes exactly when simple critical-line zero
occurrences have density one, under a single normalized crowding moment. -/
theorem prime_triangleLoss_tendsto_iff_simple_density {a b p C : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : 1 < p)
    (hm : ∀ᶠ T : ℝ in atTop, crowdingMoment T p ≤ C) :
    Tendsto (fun T => triangleLoss primeFrequencies T a b) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
        atTop (𝓝 1) := by
  refine ⟨fun h => (density_one_of_triangleLoss primeFrequencies ha hab h).1, ?_⟩
  intro hs
  have hv := ZeroDPPCorrelation.logarithmic_relativeVacancy_tendsto_zero_iff.mpr hs
  have hn := tendsto_count_div_mainTerm
  have hnpos := hn.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  apply triangleLoss_tendsto_of_vacancy_and_crowding primeFrequencies hab.le
    (ha.trans hab).le hp hm
  have hprod := hv.mul hn
  rw [zero_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), hnpos] with T hT hratio
  have hc : (Ncount 0 T : ℝ) ≠ 0 := by
    intro hz
    change 0 < (Ncount 0 T : ℝ) / _ at hratio
    rw [hz, zero_div] at hratio
    exact hratio.false
  change cutoffVacancy _ T / (Ncount 0 T : ℝ) *
    ((Ncount 0 T : ℝ) / normalizer T) = cutoffVacancy primeFrequencies T / normalizer T
  rw [prime_cutoffVacancy_normalized, logarithmic_cutoff_vacancy]
  unfold primeMissingDensity normalizer
  field_simp [hc]

/--
info: 'RiemannResearch.Analysis.ActualTriangleOmissionHolder.prime_triangleLoss_le_crowding_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_triangleLoss_le_crowding_holder

/--
info: 'RiemannResearch.Analysis.ActualTriangleOmissionHolder.triangleLoss_tendsto_of_vacancy_and_crowding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangleLoss_tendsto_of_vacancy_and_crowding

end RiemannResearch.Analysis.ActualTriangleOmissionHolder
