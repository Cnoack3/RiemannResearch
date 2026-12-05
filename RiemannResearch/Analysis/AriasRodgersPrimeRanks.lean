import RiemannResearch.Analysis.AriasRodgersFirstGapDensity
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.CriticalPrimeGapEnergy
import RiemannResearch.Analysis.ClippedCountReconstruction
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Prime count readings for the actual indexed spacing hypothesis

Theorem 2(iv) of Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441,
uses the unfolded forward positions of every occurrence at a uniform index.
The inverse of the complete signed prime contour at frequency zero gives
these ranks exactly. Errors below half an occurrence at two test heights
certify a bracket, including at ties. We give the corresponding joint
Fourier criterion and its integrated count variant. Powers much smaller
than log T lose even the first gap statistic. The limiting arithmetic
evaluations remain open.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AriasRodgersPrimeRanks
open ThreePrimeFirstGap AriasRodgersSpacing ActualZeroOrdinate ActualZeroDiscrepancy
open ActualInfinitePrimeTorus PrimeCountingWindow

/-- An absolute prefix error below half a count certifies exactly which
zero-based ranks have been reached, even across a multiple jump. -/
theorem rank_le_iff_approximate_prefix {A t w : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (j : ℕ) (hw : |w - primePrefix A t| < 1 / 2) :
    ordinate j ≤ t ↔ (j : ℝ) + 1 / 2 < w := by
  rw [primePrefix_eq_count hA hb] at hw
  rw [AriasRodgersHeight.ordinate_le_iff_count]
  have h := abs_lt.mp hw
  constructor
  · intro hj
    have hcount : (j : ℝ) + 1 ≤ (Ncount 0 t : ℝ) := by exact_mod_cast hj
    linarith
  · intro hj
    by_contra! hle
    have hcount : (Ncount 0 t : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
    linarith

/-- Two certified prefix readings give an open-left, closed-right bracket. -/
theorem bracket_from_prefix {A a b l r : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (j : ℕ) (hl : |l - primePrefix A a| < 1 / 2) (hr : |r - primePrefix A b| < 1 / 2)
    (hlo : l ≤ (j : ℝ) + 1 / 2) (hhi : (j : ℝ) + 1 / 2 < r) :
    a < ordinate j ∧ ordinate j ≤ b :=
  ⟨lt_of_not_ge (fun h => (not_lt_of_ge hlo) ((rank_le_iff_approximate_prefix hA hb j hl).mp h)),
    (rank_le_iff_approximate_prefix hA hb j hr).mpr hhi⟩

/-- Exact, inclusive inverse ranks in the complete signed contour. -/
def contourBlock (A : ℝ) (d j : ℕ) (i : Fin (d + 1)) : ℝ :=
  smoothCount (contourOrdinate A (j + i.val + 1)) - smoothCount (contourOrdinate A j)

theorem contourBlock_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (d j : ℕ) :
    contourBlock A d j = fun i => positions j i.val := by
  funext i
  simp only [contourBlock, contourOrdinate_eq hA hb, positions]

/-- View the finite coordinate vector in its Euclidean norm for characteristic functions. -/
def asEuclidean (d : ℕ) : (Fin (d + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) :=
  (PiLp.homeomorph 2 (fun _ : Fin (d + 1) => ℝ)).symm

private theorem continuousCoordinate_iff {d : ℕ} (V : ℕ → ProbabilityMeasure (Fin (d + 1) → ℝ))
    (Q : ProbabilityMeasure (Fin (d + 1) → ℝ)) :
    Tendsto (fun N => (V N).map (asEuclidean d).continuous.measurable.aemeasurable) atTop
      (𝓝 (Q.map (asEuclidean d).continuous.measurable.aemeasurable)) ↔
        Tendsto V atTop (𝓝 Q) := by
  let e := asEuclidean d
  have hback (v : ProbabilityMeasure (Fin (d + 1) → ℝ)) :
      (v.map e.continuous.measurable.aemeasurable).map e.symm.continuous.measurable.aemeasurable =
      v := by
    apply Subtype.ext
    change Measure.map e.symm (Measure.map e (v : Measure _)) = _
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp [Function.comp_def]
  constructor
  · intro h
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h e.symm.continuous
    simpa only [hback] using h'
  · intro h
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h e.continuous

def euclideanLaw (d : ℕ) (V : ProbabilityMeasure (Fin (d + 1) → ℝ)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 1))) :=
  V.map (asEuclidean d).continuous.measurable.aemeasurable

/-- Exact equivalence with all finite-dimensional characteristic functions
read at uniformly sampled inverse-count ranks. No limiting values for the
actual contour are assumed or asserted here. -/
theorem conditionIV_iff_contour_charFun {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔ ∀ d (ξ : EuclideanSpace ℝ (Fin (d + 1))),
      let Q := P.map (continuous_projectBlock d).measurable.aemeasurable
      Tendsto (fun N => charFun (euclideanLaw d (labelLaw N (contourBlock A d)) : Measure _) ξ)
        atTop (𝓝 (charFun (euclideanLaw d Q : Measure _) ξ)) := by
  rw [conditionIV_iff_blocks]
  apply forall_congr'
  intro d
  have he : contourBlock A d = fun j i => positions j i.val := funext (contourBlock_eq hA hb d)
  rw [he]
  let V : ℕ → ProbabilityMeasure (Fin (d + 1) → ℝ) :=
    fun N => labelLaw N (fun j i => positions j i.val)
  let Q : ProbabilityMeasure (Fin (d + 1) → ℝ) :=
    P.map (continuous_projectBlock d).measurable.aemeasurable
  have h₁ : Tendsto V atTop (𝓝 Q) ↔
      Tendsto (fun N => euclideanLaw d (V N)) atTop (𝓝 (euclideanLaw d Q)) :=
    (continuousCoordinate_iff V Q).symm
  have h₂ := ProbabilityMeasure.tendsto_iff_tendsto_charFun
    (μ := fun N => euclideanLaw d (V N)) (μ₀ := euclideanLaw d Q)
  exact h₁.trans h₂

/-- Rank-dependent approximations to unfolded locations preserve every finite
block law if their uniform error through all required successors tends to zero. -/
theorem conditionIV_iff_approximate_blocks {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (P : ProbabilityMeasure (ℕ → ℝ)) (Y : ℕ → ℕ → ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hpos : ∀ n, 0 ≤ ε n)
    (hY : ∀ d : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j, j ≤ N + d + 1 →
      |Y N j - smoothCount (contourOrdinate A j)| ≤ ε N) :
    ConditionIV P ↔ ∀ d, Tendsto (fun N =>
      labelLaw N (fun j (i : Fin (d + 1)) => Y N (j + i.val + 1) - Y N j))
      atTop (𝓝 (P.map (continuous_projectBlock d).measurable.aemeasurable)) := by
  rw [conditionIV_iff_blocks]
  apply forall_congr'
  intro d
  let X := fun (_ j : ℕ) (i : Fin (d + 1)) => positions j i.val
  let B := fun N j (i : Fin (d + 1)) => Y N (j + i.val + 1) - Y N j
  have herr : Tendsto (fun N : ℕ => (∑ j ∈ Finset.range (N + 1), dist (B N j) (X N j)) /
      ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun N => 2 * ε N) atTop (𝓝 0) by
      simpa using hε.const_mul 2)
    · filter_upwards with N; positivity
    · filter_upwards [hY d] with N hN
      apply (div_le_iff₀ (by positivity : 0 < ((N + 1 : ℕ) : ℝ))).mpr
      calc
        _ ≤ ∑ _j ∈ Finset.range (N + 1), 2 * ε N := by
          apply Finset.sum_le_sum
          intro j hj
          apply (dist_pi_le_iff (mul_nonneg (by norm_num) (hpos N))).mpr
          intro i
          have hj' := Finset.mem_range.mp hj
          have hi := i.isLt
          have h₁ := hN (j + i.val + 1) (by omega)
          have h₂ := hN j (by omega)
          simp only [contourOrdinate_eq hA hb] at h₁ h₂
          rw [Real.dist_eq, abs_le]
          dsimp [B, X, positions]
          constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
            (abs_le.mp h₂).1, (abs_le.mp h₂).2]
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hM : ∀ᶠ N : ℕ in atTop, 0 < N + 1 := .of_forall Nat.zero_lt_succ
  constructor
  · intro h
    simpa [UniformLabels.law, B] using UniformLabels.transfer B X hM herr
      (by simpa [UniformLabels.law, X] using h :
        Tendsto (fun N => UniformLabels.law (N + 1) (X N)) atTop _)
  · intro h
    simpa [UniformLabels.law, X] using UniformLabels.transfer X B hM
      (by simpa only [dist_comm] using herr)
      (by simpa [UniformLabels.law, B] using h :
        Tendsto (fun N => UniformLabels.law (N + 1) (B N)) atTop _)

/-- Positions relative to the root, retaining every forward occurrence. -/
def rankBlock (d : ℕ) (x : ℕ → ℝ) (j : ℕ) (i : Fin (d + 1)) : ℝ :=
  x (j + i.val + 1) - x j

/-- With parameter `N`, the sample consists of ranks zero through `N`. -/
def rankCharFun (d N : ℕ) (x : ℕ → ℝ) (ξ : EuclideanSpace ℝ (Fin (d + 1))) : ℂ :=
  charFun (euclideanLaw d (labelLaw N (rankBlock d x)) : Measure _) ξ

open OrdinateLagPhase

theorem rankCharFun_eq_sum (d N : ℕ) (x : ℕ → ℝ) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    rankCharFun d N x ξ =
      (∑ j ∈ Finset.range (N + 1), phase 1 (∑ i, ξ i * rankBlock d x j i)) / (↑(N + 1) : ℂ) := by
  let g := fun j : Fin (N + 1) => asEuclidean d (rankBlock d x j.val)
  let f := fun v : EuclideanSpace ℝ (Fin (d + 1)) => Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I)
  have hg : Measurable g := Measurable.of_discrete
  have hf : Continuous f := by unfold f; fun_prop
  have he (j : Fin (N + 1)) : f (g j) = phase 1 (∑ i, ξ i * rankBlock d x j.val i) := by
    simp only [f, PiLp.inner_apply, Real.inner_apply, phase, one_mul]
    change Complex.exp ((↑(∑ i, rankBlock d x j.val i * ξ i) : ℂ) * Complex.I) = _
    simp only [mul_comm]
  unfold rankCharFun euclideanLaw
  rw [labelLaw_map N (rankBlock d x) (asEuclidean d) (asEuclidean d).continuous.measurable,
    charFun_apply]
  change (∫ v, f v ∂((PMF.uniformOfFintype (Fin (N + 1))).map g).toMeasure) = _
  rw [← PMF.toMeasure_map g _ hg, integral_map hg.aemeasurable hf.aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, he, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.mul_sum, div_eq_inv_mul]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem shift_sum_le {n k M : ℕ} (h : n + k ≤ M) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ Finset.range n, f (j + k) ≤ ∑ j ∈ Finset.range M, f j := by
  calc
    _ ≤ ∑ j ∈ Finset.range (k + n), f j := by
      rw [Finset.sum_range_add]
      simp only [Nat.add_comm k]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => hf j))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun j _ _ => hf j)

/-- Both the root and each shifted set of labels are subsets of the same prefix.
The largest used label is `N+d+1`, even when it shares its ordinate with later labels. -/
theorem rankCharFun_sub_le {d N M : ℕ} (hM : N + d + 2 ≤ M) (y x : ℕ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖rankCharFun d N y ξ - rankCharFun d N x ξ‖ ≤
      2 * (∑ i, |ξ i|) * (∑ j ∈ Finset.range M, |y j - x j|) / (↑(N + 1) : ℝ) := by
  let e := fun j => |y j - x j|
  let S := ∑ j ∈ Finset.range M, e j
  have hshift (k : ℕ) (hk : k ≤ d + 1) : ∑ j ∈ Finset.range (N + 1), e (j + k) ≤ S :=
    shift_sum_le (by omega) e (fun _ => abs_nonneg _)
  have hb (i : Fin (d + 1)) :
      ∑ j ∈ Finset.range (N + 1), (e (j + i.val + 1) + e j) ≤ 2 * S := by
    rw [Finset.sum_add_distrib, two_mul]
    simp only [Nat.add_assoc]
    exact add_le_add (hshift (i.val + 1) i.isLt) (hshift 0 (by omega))
  let p := fun (v : ℕ → ℝ) j => phase 1 (∑ i, ξ i * rankBlock d v j i)
  have hr (j : ℕ) : ‖p y j - p x j‖ ≤ ∑ i, |ξ i| * (e (j + i.val + 1) + e j) := by
    have h := phase_norm_sub_le 1 (∑ i, ξ i * rankBlock d y j i) (∑ i, ξ i * rankBlock d x j i)
    simp only [abs_one, one_mul, ← Finset.sum_sub_distrib, ← mul_sub] at h
    refine h.trans ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_))
    intro i _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold rankBlock
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  rw [rankCharFun_eq_sum, rankCharFun_eq_sum, ← sub_div, ← Finset.sum_sub_distrib,
    norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range (N + 1), ∑ i, |ξ i| * (e (j + i.val + 1) + e j) :=
      (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hr j))
    _ = ∑ i, |ξ i| * (∑ j ∈ Finset.range (N + 1), (e (j + i.val + 1) + e j)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ i, |ξ i| * (2 * S) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [S, e]; ring

/-- The exact unfolded location of the zero-based chronological label. -/
def location (j : ℕ) : ℝ := smoothCount (ordinate j)

theorem location_eq_unfolded (j : ℕ) : location j = unfoldedOrdinate (j + 1) := by
  simp [location, unfoldedOrdinate, RiemannSiegelUnfolding.theta_div_pi_eq_smoothCount]

/-- The joint Fourier target for an arbitrary specified law. -/
def blockTarget (P : ProbabilityMeasure (ℕ → ℝ)) (d : ℕ) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ℂ := charFun (euclideanLaw d (P.map (continuous_projectBlock d).measurable.aemeasurable)
      : Measure _) ξ

/-- Finite-dimensional Fourier comparisons with the specified forward law. -/
def BlockComparison (P : ProbabilityMeasure (ℕ → ℝ)) (Y : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ d (ξ : EuclideanSpace ℝ (Fin (d + 1))),
    Tendsto (fun N => rankCharFun d N (Y d N) ξ) atTop (𝓝 (blockTarget P d ξ))

theorem conditionIV_iff_rankCharFun (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔ BlockComparison P (fun _ _ => location) := by
  obtain ⟨L, hL, _, hbase⟩ := exists_empty_lower_landau_cutoff
  have he (d : ℕ) : contourBlock L d = rankBlock d location :=
    funext (contourBlock_eq hL hbase d)
  simpa only [he, BlockComparison, rankCharFun, blockTarget] using
    conditionIV_iff_contour_charFun hL hbase P

open ClippedCount

/-- The finite prefix of the unfolded counting function after retaining `r` initial labels. -/
def tailCount (r M : ℕ) (s : ℝ) : ℝ := ClippedCount.count M (fun j => location (r + j)) s

/-- The last root is `N` and the last successor is `N+d+1`.
Setting `r = 0` gives the bound for the entire reconstructed prefix. -/
theorem clipped_charFun_error {r M N d : ℕ} {a b : ℝ} {A : ℝ → ℝ}
    (hM : N + d + 2 ≤ r + M) (hord : ∀ i j, i ≤ j → j < M → location (r + i) ≤ location (r + j))
    (hmem : ∀ j < M, location (r + j) ∈ Set.Icc a b) (hA : IntegrableOn A (Set.Icc a b))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖rankCharFun d N (splice location r a b A) ξ - rankCharFun d N location ξ‖ ≤
      2 * (∑ i, |ξ i|) * error a b A (tailCount r M) / (↑(N + 1) : ℝ) := by
  refine (rankCharFun_sub_le hM _ _ ξ).trans ?_
  rw [splice_error_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (integrated_rank_error (x := fun j => location (r + j)) hord hmem hA) (by positivity))
    (Nat.cast_nonneg _)

/-- Use a different reading and endpoint at each dimension and sample size.
Only the normalized integral needs to vanish. No monotonicity of the readings
or uniform approximation of individual ranks is imposed. -/
theorem conditionIV_iff_integrated_count (P : ProbabilityMeasure (ℕ → ℝ)) (r : ℕ)
    (M : ℕ → ℕ → ℕ) (a b : ℕ → ℕ → ℝ) (A : ℕ → ℕ → ℝ → ℝ)
    (hdata : ∀ d, ∀ᶠ N : ℕ in atTop, N + d + 2 ≤ r + M d N ∧
      (∀ i j, i ≤ j → j < M d N → location (r + i) ≤ location (r + j)) ∧
      (∀ j < M d N, location (r + j) ∈ Set.Icc (a d N) (b d N)) ∧
      IntegrableOn (A d N) (Set.Icc (a d N) (b d N)))
    (herr : ∀ d, Tendsto (fun N =>
      error (a d N) (b d N) (A d N) (tailCount r (M d N)) / (↑(N + 1) : ℝ)) atTop (𝓝 0)) :
    ConditionIV P ↔ BlockComparison P (fun d N => splice location r (a d N) (b d N) (A d N)) := by
  rw [conditionIV_iff_rankCharFun]
  unfold BlockComparison
  apply forall_congr'
  intro d
  apply forall_congr'
  intro ξ
  let Y N := splice location r (a d N) (b d N) (A d N)
  have hd : Tendsto (fun N => rankCharFun d N (Y N) ξ - rankCharFun d N location ξ)
      atTop (𝓝 0) := by
    have hz := (herr d).const_mul (2 * ∑ i, |ξ i|)
    simp only [mul_zero, ← mul_div_assoc] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hdata d] with N h
    exact clipped_charFun_error h.1 h.2.1 h.2.2.1 h.2.2.2 ξ
  constructor
  · intro h
    simpa only [sub_add_cancel, zero_add] using hd.add h
  · intro h
    change Tendsto (fun N => rankCharFun d N (Y N) ξ) _ _ at h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd

/-- A sublogarithmic total order collapses every raw consecutive prime-gap
character to the trivial value, even for integer orders varying with height. -/
theorem primeGapBlock_subcritical_bound {T : ℝ} (hT : 0 ≤ T) (p : Nat.Primes)
    {d : ℕ} (k : Fin d → ℤ) :
    ‖primeGapBlock T p k - (validFraction T d : ℂ)‖ ≤
      (∑ r : Fin d, |(k r : ℝ)|) * Real.log (p : ℕ) * (T / (Ncount 0 T : ℝ)) := by
  have hp : 0 ≤ Real.log (p : ℕ) :=
    (Real.log_pos (by exact_mod_cast p.property.one_lt)).le
  have hz : gapBlockTransform T (fun _ : Fin d => (0 : ℝ)) = (validFraction T d : ℂ) := by
    simp [gapBlockTransform, OrdinateLagPhase.phase, validFraction, Complex.ofReal_div]
  rw [primeGapBlock_eq, ← hz]
  simpa only [sub_zero, abs_mul, abs_of_nonneg hp, ← Finset.sum_mul] using
    (gapBlockTransform_lipschitz hT (fun r : Fin d => (k r : ℝ) * Real.log (p : ℕ))
      (fun _ : Fin d => (0 : ℝ)))

theorem primeGapBlock_tendsto_one_of_subcritical (p : Nat.Primes) {d : ℕ}
    (k : ℝ → Fin d → ℤ)
    (hk : Tendsto (fun T : ℝ => (∑ r : Fin d, |(k T r : ℝ)|) / Real.log T)
      atTop (𝓝 0)) : Tendsto (fun T => primeGapBlock T p (k T)) atTop (𝓝 1) := by
  have hb := ((hk.div tendsto_count_div_mainTerm (by norm_num : (1 : ℝ) ≠ 0)).mul_const
    (2 * Real.pi * Real.log (p : ℕ)))
  simp only [zero_div, zero_mul] at hb
  have hdiff : Tendsto (fun T : ℝ => primeGapBlock T p (k T) - (validFraction T d : ℂ))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
    have h0 : 0 < T := lt_trans zero_lt_one hT
    have hlog : 0 < Real.log T := Real.log_pos hT
    have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
    apply (primeGapBlock_subcritical_bound h0.le p (k T)).trans_eq
    dsimp only [Pi.div_apply, Pi.mul_apply]
    field_simp [h0.ne', hlog.ne', hn.ne', Real.pi_ne_zero]
  have hv := validFraction_tendsto (fun _ : ℝ => d)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hc : Tendsto (fun T : ℝ => (validFraction T d : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hv
  simpa only [sub_add_cancel, zero_add] using hdiff.add hc

/-- Some frequency distinguishes the sine Palm first gap from a gap that
is identically zero. Hence the preceding subcritical limits miss this law. -/
theorem exists_firstPalm_frequency_ne_one {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) :
    ∃ ξ : ℝ, charFun (firstPalmLaw P : Measure ℝ) ξ ≠ 1 := by
  have hsub : ({0} : Set ℝ) ⊆ Set.Iic (0 : ℝ) := by simp
  have h0 := measure_mono_null hsub (firstPalmLaw_Iic_zero hP)
  by_contra! h
  have he : (firstPalmLaw P : Measure ℝ) = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext ξ
    simp [h ξ]
  rw [he] at h0
  simp at h0

#print axioms conditionIV_iff_contour_charFun
#print axioms conditionIV_iff_approximate_blocks
#print axioms primeGapBlock_tendsto_one_of_subcritical
end RiemannResearch.Analysis.AriasRodgersPrimeRanks
