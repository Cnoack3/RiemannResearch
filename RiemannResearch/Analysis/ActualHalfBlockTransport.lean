import RiemannResearch.Analysis.HalfBlockMatching
import RiemannResearch.Analysis.SortedPhaseMatching
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroBandCount
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Chronological half-turns of actual zero occurrences

Source: ActualHalfPeriodOrdinateMatching.md, "Proof of matching".
Ranks enumerate multiplicity labels in adjacent physical half-blocks.
Fujii's increment estimate (GLSS, arXiv:2503.15449, Proposition 2)
and Tsang's high moments (Trudgian, Theorem 5.1) are the analytic inputs.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open Classical
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open HalfBlockMatching SortedPhaseMatching ZeroOrdinate

/-- The half-open physical window retains the distinct occurrence labels. -/
def halfBlockCopies (T a h : ℝ) : Finset (Copies T) :=
  Finset.univ.filter fun i => copyOrdinate T i ∈ Ioc a (a + h)

private def ranked (T a h : ℝ) :
    Fin (halfBlockCopies T a h).card ≃ ↥(halfBlockCopies T a h) :=
  sortedLabels (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    (fun i => copyOrdinate T i.val)

/-- Distance from the left endpoint, in chronological rank order. -/
def halfBlockPositions (T a h : ℝ) (i : Fin (halfBlockCopies T a h).card) : ℝ :=
  copyOrdinate T (ranked T a h i).val - a

theorem halfBlockPositions_monotone (T a h : ℝ) : Monotone (halfBlockPositions T a h) := by
  intro i j hij
  unfold halfBlockPositions ranked
  exact sub_le_sub_right (monotone_sortedLabels
    (Fintype.equivFinOfCardEq (Fintype.card_coe (halfBlockCopies T a h))).symm
    (fun i : ↥(halfBlockCopies T a h) => copyOrdinate T i.val) hij) a

private theorem position_mem (T a h : ℝ) (i : Fin (halfBlockCopies T a h).card) :
    halfBlockPositions T a h i ∈ Icc (0 : ℝ) h := by
  have hm : copyOrdinate T (ranked T a h i).val ∈ Ioc a (a + h) :=
    (Finset.mem_filter.mp (ranked T a h i).property).2
  exact ⟨sub_nonneg.mpr hm.1.le, (sub_le_iff_le_add).mpr (hm.2.trans_eq (add_comm a h))⟩

abbrev halfBlockPairCount (T a h : ℝ) :=
  min (halfBlockCopies T a h).card (halfBlockCopies T (a + h) h).card

def blockLower (T a h : ℝ) (i : Fin (halfBlockPairCount T a h)) : Copies T :=
  (ranked T a h (Fin.castLE (min_le_left ..) i)).val

def blockUpper (T a h : ℝ) (i : Fin (halfBlockPairCount T a h)) : Copies T :=
  (ranked T (a + h) h (Fin.castLE (min_le_right ..) i)).val

theorem blockLower_injective (T a h : ℝ) : Function.Injective (blockLower T a h) := by
  intro i j he
  have h' := (ranked T a h).injective (Subtype.ext he)
  exact Fin.ext (congrArg (fun k : Fin (halfBlockCopies T a h).card => k.val) h')

theorem blockUpper_injective (T a h : ℝ) : Function.Injective (blockUpper T a h) := by
  intro i j h'
  have e := (ranked T (a + h) h).injective (Subtype.ext h')
  exact Fin.ext (congrArg (fun k : Fin (halfBlockCopies T (a + h) h).card => k.val) e)

theorem block_ordered (T a h : ℝ) (i j : Fin (halfBlockPairCount T a h)) :
    copyOrdinate T (blockLower T a h i) ≤ a + h ∧ a + h < copyOrdinate T (blockUpper T a h j) := by
  have h₁ := (ranked T a h (Fin.castLE (min_le_left ..) i)).property
  have h₂ := (ranked T (a + h) h (Fin.castLE (min_le_right ..) j)).property
  simp only [halfBlockCopies, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioc] at h₁ h₂
  exact ⟨h₁.2, h₂.1⟩

/-- Removing the dummy partners from the sorted transport can only reduce
its cost. This bound is in physical height and includes possible ties within
each half-block. -/
theorem block_gap_cost_le (T a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∑ i : Fin (halfBlockPairCount T a h), |copyOrdinate T (blockUpper T a h i) -
      copyOrdinate T (blockLower T a h i) - h| ≤
      ∫ v in (0 : ℝ)..h, |count (halfBlockPositions T a h) v -
        count (halfBlockPositions T (a + h) h) v| := by
  let x := halfBlockPositions T a h
  let y := halfBlockPositions T (a + h) h
  let m := (halfBlockCopies T a h).card
  let n := (halfBlockCopies T (a + h) h).card
  have he (i : Fin (min m n)) :
      |copyOrdinate T (blockUpper T a h i) - copyOrdinate T (blockLower T a h i) - h| =
        |pad x h i.val - pad y h i.val| := by
    have hi := i.isLt
    have hl : i.val < m := lt_of_lt_of_le hi (min_le_left ..)
    have hr : i.val < n := lt_of_lt_of_le hi (min_le_right ..)
    change i.val < (halfBlockCopies T a h).card at hl
    change i.val < (halfBlockCopies T (a + h) h).card at hr
    simp only [pad, dif_pos hl, dif_pos hr]
    rw [← abs_neg]
    congr 1
    dsimp [x, y, halfBlockPositions, blockLower, blockUpper, Fin.castLE]
    ring
  rw [← padded_cost_eq_count_integral hh.le (halfBlockPositions_monotone T a h)
    (halfBlockPositions_monotone T (a+h) h) (position_mem T a h) (position_mem T (a+h) h)]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => |pad x h k - pad y h k|)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
    ((min_le_left m n).trans (le_max_left m n))) (fun _ _ _ => abs_nonneg _)

/-- The number of occurrences left over inside one complete block. -/
theorem block_unpaired_count (T a h : ℝ) :
    (halfBlockCopies T a h).card + (halfBlockCopies T (a + h) h).card - 2 * halfBlockPairCount T a h =
      Nat.dist (halfBlockCopies T a h).card (halfBlockCopies T (a + h) h).card := by
  unfold halfBlockPairCount Nat.dist
  omega

private theorem ranked_count_eq (T a h v : ℝ) :
    count (halfBlockPositions T a h) v =
      ∑ i ∈ halfBlockCopies T a h, hit (copyOrdinate T i - a) v := by
  unfold count halfBlockPositions
  calc
    _ = ∑ i : ↥(halfBlockCopies T a h), hit (copyOrdinate T i.val - a) v :=
      Equiv.sum_comp (ranked T a h) (fun i => hit (copyOrdinate T i.val - a) v)
    _ = _ := Finset.sum_coe_sort (halfBlockCopies T a h) (fun i => hit (copyOrdinate T i - a) v)

/-- Away from the finitely many endpoint ties the prefix is the ordinary
multiplicity-counted window, with the same half-open convention as N(t). -/
theorem halfBlock_count_ae (T a h : ℝ) :
    ∀ᵐ v : ℝ, v ∈ Icc (0 : ℝ) h →
      count (halfBlockPositions T a h) v = ((halfBlockCopies T a v).card : ℝ) := by
  have ha : ∀ᵐ v : ℝ, ∀ i : Copies T, v ≠ copyOrdinate T i - a :=
    ae_all_iff.2 fun i => by rw [ae_iff]; simp
  filter_upwards [ha] with v hv hvh
  rw [ranked_count_eq]
  have he : (halfBlockCopies T a h).filter (fun i => copyOrdinate T i - a < v) =
      halfBlockCopies T a v := by
    ext i
    have hne := hv i
    simp only [halfBlockCopies, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioc]
    constructor
    · rintro ⟨⟨ha, _⟩, hw⟩
      exact ⟨ha, by linarith⟩
    · rintro ⟨ha, hw⟩
      have hs : copyOrdinate T i - a < v := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      exact ⟨⟨ha, by linarith [hvh.2]⟩, hs⟩
  rw [← he]
  exact Finset.sum_boole _ _

/-- Boundary loss plus the sum of the half-block count imbalances and
integrated count differences. The two terms depend only on physical counts. -/
def blockBudget (T h a : ℝ) : ℝ :=
  |((halfBlockCopies T a h).card : ℝ) - ((halfBlockCopies T (a + h) h).card : ℝ)| +
    (∫ v in (0 : ℝ)..h, |count (halfBlockPositions T a h) v -
      count (halfBlockPositions T (a + h) h) v|) / h

/-- The transport budget expressed exclusively through ordinary physical
window counts. -/
theorem blockBudget_eq_windows (T a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    blockBudget T h a =
      |((halfBlockCopies T a h).card : ℝ) - ((halfBlockCopies T (a + h) h).card : ℝ)| +
      (∫ v in (0 : ℝ)..h, |((halfBlockCopies T a v).card : ℝ) -
        ((halfBlockCopies T (a + h) v).card : ℝ)|) / h := by
  unfold blockBudget
  congr 2
  rw [intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh]
  apply setIntegral_congr_ae measurableSet_Ioc
  filter_upwards [halfBlock_count_ae T a h, halfBlock_count_ae T (a + h) h] with v hv hv' hvm
  have him : v ∈ Icc (0 : ℝ) h := ⟨hvm.1.le, hvm.2⟩
  rw [hv him, hv' him]

def windowImbalance (T h a v : ℝ) : ℝ :=
  |((halfBlockCopies T a v).card : ℝ) - ((halfBlockCopies T (a + h) v).card : ℝ)|

private theorem windowCount_measurable (T : ℝ) :
    Measurable (fun p : ℝ × ℝ => ((halfBlockCopies T p.1 p.2).card : ℝ)) := by
  have he (p : ℝ × ℝ) : ((halfBlockCopies T p.1 p.2).card : ℝ) =
      ∑ i : Copies T, if p.1 < copyOrdinate T i ∧ copyOrdinate T i ≤ p.1 + p.2 then (1 : ℝ) else 0 := by
    symm
    exact Finset.sum_boole _ _
  simp_rw [he]
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))

private theorem imbalance_measurable (T h : ℝ) :
    Measurable (fun p : ℝ × ℝ => windowImbalance T h p.1 p.2) := by
  exact ((windowCount_measurable T).sub ((windowCount_measurable T).comp
    ((measurable_fst.add measurable_const).prodMk measurable_snd))).abs

private theorem imbalance_le (T h a v : ℝ) : windowImbalance T h a v ≤ Zeta23.Ncount 0 T := by
  have hc (y : ℝ) : (halfBlockCopies T y v).card ≤ Zeta23.Ncount 0 T := by
    rw [← card_copies]; exact Finset.card_le_univ _
  unfold windowImbalance
  rw [abs_le]
  have h₁ : ((halfBlockCopies T a v).card : ℝ) ≤ Zeta23.Ncount 0 T := by exact_mod_cast hc a
  have h₂ : ((halfBlockCopies T (a + h) v).card : ℝ) ≤ Zeta23.Ncount 0 T := by exact_mod_cast hc (a + h)
  constructor <;> linarith [Nat.cast_nonneg (halfBlockCopies T a v).card (α := ℝ),
    Nat.cast_nonneg (halfBlockCopies T (a + h) v).card (α := ℝ)]

private theorem imbalance_nonneg (T h a v : ℝ) : 0 ≤ windowImbalance T h a v := abs_nonneg _

private theorem imbalance_integrable_prod (T h : ℝ) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (windowImbalance T h)) (μ.prod ν) := by
  apply (integrable_const (μ := μ.prod ν) (Zeta23.Ncount 0 T : ℝ)).mono'
    (imbalance_measurable T h).aestronglyMeasurable
  filter_upwards with p
  exact (abs_of_nonneg (imbalance_nonneg T h p.1 p.2)).le.trans (imbalance_le ..)

private theorem imbalance_integrable_slice (T h v : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun a => windowImbalance T h a v) μ := by
  apply (integrable_const (μ := μ) (Zeta23.Ncount 0 T : ℝ)).mono'
    ((imbalance_measurable T h).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards with a
  exact (abs_of_nonneg (imbalance_nonneg T h a v)).le.trans (imbalance_le ..)

/-- Centered count variance at one physical width bounds the adjacent
half-blocks by Cauchy--Schwarz. The translated interval stays within the
original cutoff. -/
theorem imbalance_integral_of_count_variance {T d h v m D : ℝ} (hd : 0 ≤ d)
    (hh : 0 ≤ h) (hfit : d + h ≤ T) (hD : 0 < D)
    (hvar : (∫ a in (0 : ℝ)..T, (((halfBlockCopies T a v).card : ℝ) - m) ^ 2) ≤ T * D ^ 2) :
    (∫ a in (0 : ℝ)..d, windowImbalance T h a v) ≤ 2 * T * D := by
  let F := fun a : ℝ => (((halfBlockCopies T a v).card : ℝ) - m) ^ 2
  have hF (b c : ℝ) : IntervalIntegrable F volume b c := by
    have hin (l r : ℝ) : IntegrableOn F (Ioc l r) := by
      let μ := volume.restrict (Ioc l r)
      have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      have hm := (windowCount_measurable T).comp (measurable_id.prodMk (measurable_const (a := v)))
      apply (integrable_const (μ := μ) (((Zeta23.Ncount 0 T : ℝ) + |m|) ^ 2)).mono'
        ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable
      filter_upwards with a
      have hcard : (halfBlockCopies T a v).card ≤ Zeta23.Ncount 0 T := by
        rw [← card_copies]; exact Finset.card_le_univ _
      have hb : |((halfBlockCopies T a v).card : ℝ) - m| ≤ (Zeta23.Ncount 0 T : ℝ) + |m| := by
        apply (abs_sub _ _).trans
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (halfBlockCopies T a v).card)]
        exact add_le_add (Nat.cast_le.mpr hcard) le_rfl
      change |(((halfBlockCopies T a v).card : ℝ) - m) ^ 2| ≤ _
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    exact ⟨hin b c, hin c b⟩
  have hFd : IntervalIntegrable (fun a => F (a + h)) volume 0 d := by
    simpa using (hF (0 + h) (d + h)).comp_add_right h
  have hi : IntervalIntegrable (fun a => windowImbalance T h a v) volume 0 d := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).2
    let μ := volume.restrict (Ioc (0 : ℝ) d)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    exact imbalance_integrable_slice T h v μ
  have hpt (a : ℝ) : 2 * D * windowImbalance T h a v ≤ 2 * D ^ 2 + (F a + F (a + h)) := by
    let x := ((halfBlockCopies T a v).card : ℝ) - m
    let y := ((halfBlockCopies T (a + h) v).card : ℝ) - m
    have he : windowImbalance T h a v = |x - y| := by
      unfold windowImbalance; dsimp [x, y]; congr 1; ring
    rw [he]
    change _ ≤ 2 * D ^ 2 + (x ^ 2 + y ^ 2)
    calc
      _ ≤ 2 * D * (|x|+|y|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (|x|-D), sq_nonneg (|y|-D), sq_abs x, sq_abs y]
  have integ := intervalIntegral.integral_mono_on hd (hi.const_mul (2 * D))
    (intervalIntegrable_const.add ((hF 0 d).add hFd)) (fun a _ => hpt a)
  change (∫ a in (0 : ℝ)..d, (2 * D) * windowImbalance T h a v) ≤
    ∫ a in (0 : ℝ)..d, 2 * D ^ 2 + (F a + F (a + h)) at integ
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    ((hF 0 d).add hFd), intervalIntegral.integral_add (hF 0 d) hFd, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_add_right, zero_add, sub_zero, smul_eq_mul] at integ
  have hp : ∀ᵐ x ∂volume.restrict (Ioc 0 T), 0 ≤ F x := Eventually.of_forall (fun _ => sq_nonneg _)
  have h₁ := intervalIntegral.integral_mono_interval (a := (0 : ℝ)) le_rfl hd
    (show d ≤ T by linarith) hp (hF 0 T)
  have h₂ := intervalIntegral.integral_mono_interval hh (show h ≤ d + h by linarith) hfit hp (hF 0 T)
  change (∫ a in (0 : ℝ)..T, F a) ≤ T * D ^ 2 at hvar
  apply (le_of_mul_le_mul_left _ (show 0 < 2 * D by positivity))
  nlinarith only [integ, h₁, h₂, hvar, mul_le_mul_of_nonneg_right (show d ≤ T by linarith) (sq_nonneg D)]

theorem blockBudget_intervalIntegrable (T : ℝ) {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    IntervalIntegrable (blockBudget T h) volume a b := by
  have hi (l r : ℝ) : IntegrableOn (blockBudget T h) (Ioc l r) := by
    let μ := volume.restrict (Ioc l r)
    let ν := volume.restrict (Ioc (0 : ℝ) h)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    have hp := imbalance_integrable_prod T h μ ν
    have hi := imbalance_integrable_slice T h h μ
    apply (hi.add (hp.integral_prod_left.div_const h)).congr
    filter_upwards with a
    rw [blockBudget_eq_windows T a hh.le, intervalIntegral.integral_of_le hh.le]; rfl
  exact ⟨hi a b, hi b a⟩

/-- Ordinary mean absolute imbalance, uniform through all prefixes, controls
the mean sorted-pair cost including the count imbalance at the endpoint. -/
theorem integral_blockBudget_le (T : ℝ) {d h B : ℝ} (hd : 0 ≤ d) (hh : 0 < h)
    (hb : ∀ v ∈ Icc (0 : ℝ) h, (∫ a in (0 : ℝ)..d, windowImbalance T h a v) ≤ B) :
    (∫ a in (0 : ℝ)..d, blockBudget T h a) ≤ 2 * B := by
  let μ := volume.restrict (Ioc (0 : ℝ) d)
  let ν := volume.restrict (Ioc (0 : ℝ) h)
  let f := windowImbalance T h
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hprod := imbalance_integrable_prod T h μ ν
  have hi := imbalance_integrable_slice T h h μ
  have hfun (a : ℝ) : blockBudget T h a = f a h + (∫ v, f a v ∂ν) / h := by
    rw [blockBudget_eq_windows T a hh.le, intervalIntegral.integral_of_le hh.le]; rfl
  have hbin (v : ℝ) (hv : v ∈ Icc (0 : ℝ) h) : (∫ a, f a v ∂μ) ≤ B := by
    simpa only [intervalIntegral.integral_of_le hd, μ, f] using hb v hv
  have swap := integral_integral_swap (f := f) hprod
  have houter : (∫ v, (∫ a, f a v ∂μ) ∂ν) ≤ (∫ v, B ∂ν) := by
    apply integral_mono_ae hprod.integral_prod_right (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact hbin v ⟨hv.1.le, hv.2⟩
  have hvol : (∫ _v : ℝ, B ∂ν) = h * B := by
    simp [ν, setIntegral_const, Real.volume_real_Ioc, hh.le, smul_eq_mul]
  rw [hvol] at houter
  rw [intervalIntegral.integral_of_le hd]
  simp_rw [hfun]
  change (∫ a, f a h + (∫ v, f a v ∂ν) / h ∂μ) ≤ _
  have hi₁ : Integrable (fun a => f a h) μ := hi
  have hi₂ : Integrable (fun a => (∫ v, f a v ∂ν) / h) μ :=
    hprod.integral_prod_left.div_const h
  rw [integral_add hi₁ hi₂, integral_div, swap]
  have bound := (div_le_iff₀ hh).mpr (by linarith only [houter] : (∫ v, (∫ a, f a v ∂μ) ∂ν) ≤ B * h)
  linarith [hbin h ⟨hh.le, le_rfl⟩]

def blockCost (T h a : ℝ) : ℝ :=
  ((halfBlockCopies T a h).card : ℝ) + ((halfBlockCopies T (a + h) h).card : ℝ) -
    2 * (halfBlockPairCount T a h : ℝ) +
    (∑ i : Fin (halfBlockPairCount T a h), |copyOrdinate T (blockUpper T a h i) -
      copyOrdinate T (blockLower T a h i) - h|) / h

theorem blockCost_le (T a : ℝ) {h : ℝ} (hh : 0 < h) : blockCost T h a ≤ blockBudget T h a := by
  have he (m n : ℕ) : (m : ℝ) + (n : ℝ) - 2 * (min m n : ℕ) = |(m : ℝ) - (n : ℝ)| := by
    rcases le_total m n with hmn | hnm
    · rw [min_eq_left hmn, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hmn))]
      ring
    · rw [min_eq_right hnm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]
      ring
  unfold blockCost blockBudget halfBlockPairCount
  rw [he]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (block_gap_cost_le T a hh) hh.le)

/-- One origin works for every retained block. The analytic premise is a
single integral of ordinary count imbalances. No partners are assumed. -/
theorem exists_chronological_block_matching (T : ℝ) (M : ℕ) {h C : ℝ} (hh : 0 < h)
    (hC : 0 < C) (hi : ∀ a b, IntervalIntegrable (blockBudget T h) volume a b)
    (hF : (∫ a in (0 : ℝ)..(M : ℝ) * (2 * h), blockBudget T h a) ≤ C * (2 * h)) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * h), ∑ k ∈ Finset.range M, blockCost T h (θ + k * (2 * h)) ≤ 2 * C := by
  obtain ⟨θ, hθ, hb⟩ := exists_period_origin M (by positivity : 0 < 2 * h) hC
    (blockBudget T h) hi hF
  exact ⟨θ, hθ, (Finset.sum_le_sum (fun k _ => blockCost_le T _ hh)).trans hb⟩

/-- Unpaired count at the full cutoff plus the sum of relative errors.
Injectivity and strict separation of the blocks justify the factor two. -/
def cutoffMatchingCost (T h θ : ℝ) (M : ℕ) : ℝ :=
  (Zeta23.Ncount 0 T : ℝ) - ∑ k ∈ Finset.range M, 2 * (halfBlockPairCount T (θ + k * (2 * h)) h : ℝ) +
  ∑ k ∈ Finset.range M, (∑ i : Fin (halfBlockPairCount T (θ + k * (2 * h)) h),
    |copyOrdinate T (blockUpper T (θ + k * (2 * h)) h i) -
     copyOrdinate T (blockLower T (θ + k * (2 * h)) h i) - h|) / h

def boundaryLoss (T h θ : ℝ) (M : ℕ) : ℝ :=
  (Zeta23.Ncount 0 T : ℝ) - ∑ k ∈ Finset.range M,
    (((halfBlockCopies T (θ + k * (2 * h)) h).card : ℝ) +
     ((halfBlockCopies T ((θ + k * (2 * h)) + h) h).card : ℝ))

private theorem adjacent_counts (T a : ℝ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    (halfBlockCopies T a d).card + (halfBlockCopies T (a + d) e).card =
      (halfBlockCopies T a (d + e)).card := by
  have hu : halfBlockCopies T a d ∪ halfBlockCopies T (a + d) e =
      halfBlockCopies T a (d + e) := by
    ext i
    simp only [Finset.mem_union, halfBlockCopies, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_Ioc]
    constructor
    · rintro (⟨h₁, h₂⟩|⟨h₁, h₂⟩) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      rcases le_or_gt (copyOrdinate T i) (a + d) with h|h
      · exact Or.inl ⟨h₁, h⟩
      · exact Or.inr ⟨h, by linarith⟩
  have hj : Disjoint (halfBlockCopies T a d) (halfBlockCopies T (a + d) e) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ((Finset.mem_filter.mp hj).2.1).not_ge (Finset.mem_filter.mp hi).2.2
  rw [← Finset.card_union_of_disjoint hj, hu]

private theorem complete_half_counts (T θ : ℝ) {h : ℝ} (hh : 0 ≤ h) (M : ℕ) :
    ∑ k ∈ Finset.range M, ((halfBlockCopies T (θ + k * (2 * h)) h).card +
      (halfBlockCopies T ((θ + k * (2 * h)) + h) h).card) =
      (halfBlockCopies T θ ((M : ℝ) * (2 * h))).card := by
  induction M with
  | zero => simp [halfBlockCopies]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, adjacent_counts T _ hh hh,
      show h + h = 2 * h by ring, adjacent_counts T _ (by positivity) (by positivity)]
    push_cast
    congr 2
    ring

/-- The boundary loss is exactly the two incomplete intervals. -/
theorem boundaryLoss_eq_end_counts {T h θ : ℝ} (hh : 0 ≤ h) (hθ : 0 ≤ θ)
    (M : ℕ) (hfit : θ + (M : ℝ) * (2 * h) ≤ T) :
    boundaryLoss T h θ M = ((halfBlockCopies T 0 θ).card : ℝ) +
      ((halfBlockCopies T (θ + (M : ℝ) * (2 * h)) (T - (θ + (M : ℝ) * (2 * h)))).card : ℝ) := by
  have hu : halfBlockCopies T 0 T = Finset.univ := by
    ext i
    simpa [halfBlockCopies, copyOrdinate] using (mem_cutoff.mp i.1.property).2
  have h₁ := adjacent_counts T 0 hθ (show 0 ≤ (M : ℝ) * (2 * h) by positivity)
  simp only [zero_add] at h₁
  have h₂ := adjacent_counts T 0 (show 0 ≤ θ + (M : ℝ) * (2 * h) by positivity) (sub_nonneg.mpr hfit)
  simp only [zero_add, add_sub_cancel, hu, Finset.card_univ, card_copies] at h₂
  have hs : (∑ k ∈ Finset.range M, (((halfBlockCopies T (θ + k * (2 * h)) h).card : ℝ) +
      ((halfBlockCopies T ((θ + k * (2 * h)) + h) h).card : ℝ))) =
      ((halfBlockCopies T θ ((M : ℝ) * (2 * h))).card : ℝ) := by exact_mod_cast complete_half_counts T θ hh M
  rw [boundaryLoss, hs]
  exact_mod_cast (show (Zeta23.Ncount 0 T : ℤ) - ((halfBlockCopies T θ ((M : ℝ) * (2 * h))).card : ℤ) =
      ((halfBlockCopies T 0 θ).card : ℤ) +
      ((halfBlockCopies T (θ + (M : ℝ) * (2 * h)) (T - (θ + (M : ℝ) * (2 * h)))).card : ℤ) by omega)

private theorem halfBlock_card_le_count (T a v : ℝ) :
    (halfBlockCopies T a v).card ≤ Zeta23.Ncount a (a + v) := by
  let f : ↥(halfBlockCopies T a v) → MontgomeryLocalMass.WindowCopies a (a + v) := fun i =>
    ⟨⟨i.val.1.val, by
      rw [Set.Finite.mem_toFinset]
      exact ⟨(mem_cutoff.mp i.val.1.property).1, (Finset.mem_filter.mp i.property).2⟩⟩, i.val.2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨⟨ρ, hρ⟩, k⟩, hi⟩ ⟨⟨⟨σ, hσ⟩, l⟩, hj⟩ he
    have hv : ρ = σ := congrArg (fun w => w.1.val) he
    subst σ
    have hk : k = l := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    subst l
    rfl
  simpa only [Fintype.card_coe, MontgomeryLocalMass.card_windowCopies] using
    Fintype.card_le_of_injective f inj

/-- If at most two half-blocks are lost at either end, the checked local
zero-count theorem bounds their total by O(log T), uniformly in the origin. -/
theorem exists_boundary_log_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ T h θ : ℝ, ∀ M : ℕ, 9 ≤ T → 0 ≤ h → h ≤ 1 →
      θ ∈ Icc (0 : ℝ) (2 * h) → θ + (M : ℝ) * (2 * h) ≤ T → T - (θ + (M : ℝ) * (2 * h)) ≤ 4 * h →
      boundaryLoss T h θ M ≤ K * Real.log T := by
  obtain ⟨C, hC, hband⟩ := ActualZeroBandCount.exists_band_count_bound
  refine ⟨(Zeta23.Ncount 0 2 : ℝ) + 5 * C, by positivity, ?_⟩
  intro T h θ M hT hh hh' hθ hfit hend
  let a := θ + (M : ℝ) * (2 * h)
  have ha : 0 ≤ a := add_nonneg hθ.1 (by positivity)
  have hΔ : 0 ≤ T - a := sub_nonneg.mpr hfit
  have he := hband T (T - a) hT hΔ (by linarith)
  rw [show T - (T - a) = a by ring] at he
  have hlo : (halfBlockCopies T 0 θ).card ≤ Zeta23.Ncount 0 2 :=
    (halfBlock_card_le_count ..).trans (Zeta23.Ncount_mono le_rfl (by linarith [hθ.2]))
  have hhi : (halfBlockCopies T a (T - a)).card ≤ Zeta23.Ncount a T := by
    simpa using halfBlock_card_le_count T a (T - a)
  have hl : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have low : ((halfBlockCopies T 0 θ).card : ℝ) ≤ (Zeta23.Ncount 0 2 : ℝ) * Real.log T :=
    (Nat.cast_le.mpr hlo).trans (le_mul_of_one_le_right (by positivity) hl)
  have hhΔ : T - a + 1 ≤ 5 := by dsimp [a]; linarith
  have high : ((halfBlockCopies T a (T - a)).card : ℝ) ≤ 5 * C * Real.log T :=
    (Nat.cast_le.mpr hhi).trans (he.trans (by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left hhΔ hC.le]))
  rw [boundaryLoss_eq_end_counts hh hθ.1 M hfit, add_mul]
  exact add_le_add low high

theorem cutoffMatchingCost_eq (T h θ : ℝ) (M : ℕ) :
    cutoffMatchingCost T h θ M =
      boundaryLoss T h θ M + ∑ k ∈ Finset.range M, blockCost T h (θ + k * (2 * h)) := by
  simp only [cutoffMatchingCost, boundaryLoss, blockCost, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

theorem chronological_matching_of_count_budget (T : ℝ) (M : ℕ) {h q A B : ℝ}
    (hh : 0 < h) (hq : 2 ≤ q) (hN : 0 < (Zeta23.Ncount 0 T : ℝ)) (hA : 0 < A)
    (hmean : (∫ a in (0 : ℝ)..(M : ℝ) * (2 * h), blockBudget T h a) ≤
      (A * (Zeta23.Ncount 0 T : ℝ) * (Real.sqrt (Real.log (2 + q)) / q)) * (2 * h))
    (hend : ∀ θ ∈ Icc (0 : ℝ) (2 * h), boundaryLoss T h θ M ≤
      B * (Zeta23.Ncount 0 T : ℝ) * (Real.sqrt (Real.log (2 + q)) / q)) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * h), cutoffMatchingCost T h θ M / (Zeta23.Ncount 0 T : ℝ) ≤
      (B + 2 * A) * (Real.sqrt (Real.log (2 + q)) / q) := by
  have hlog : 0 < Real.log (2 + q) := Real.log_pos (by linarith)
  have hq' : 0 < q := by linarith
  obtain ⟨θ, hθ, hb⟩ := exists_chronological_block_matching T M hh
    (mul_pos (mul_pos hA hN) (div_pos (Real.sqrt_pos.mpr hlog) hq')) (blockBudget_intervalIntegrable T hh) hmean
  refine ⟨θ, hθ, (div_le_iff₀ hN).mpr ?_⟩
  rw [cutoffMatchingCost_eq]
  linear_combination hb + hend θ hθ

/-- From the Fujii mean-absolute count bound for each prefix and the two
boundary counts to a disjoint chronological matching of the entire cutoff. -/
theorem chronological_matching_of_window_imbalance (T : ℝ) (M : ℕ) {h q A B : ℝ}
    (hh : 0 < h) (hq : 2 ≤ q) (hN : 0 < (Zeta23.Ncount 0 T : ℝ)) (hA : 0 < A)
    (hwin : ∀ v ∈ Icc (0 : ℝ) h,
      (∫ a in (0 : ℝ)..(M : ℝ) * (2 * h), windowImbalance T h a v) ≤
        A * (Zeta23.Ncount 0 T : ℝ) * h * (Real.sqrt (Real.log (2 + q)) / q))
    (hend : ∀ θ ∈ Icc (0 : ℝ) (2 * h), boundaryLoss T h θ M ≤
      B * (Zeta23.Ncount 0 T : ℝ) * (Real.sqrt (Real.log (2 + q)) / q)) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * h), cutoffMatchingCost T h θ M / (Zeta23.Ncount 0 T : ℝ) ≤
      (B + 2 * A) * (Real.sqrt (Real.log (2 + q)) / q) := by
  apply chronological_matching_of_count_budget T M hh hq hN hA _ hend
  exact (integral_blockBudget_le T (by positivity) hh hwin).trans_eq (by ring)

/-- Endpoint labels from different complete blocks have strictly ordered ordinates. -/
theorem distinct_blocks_ordered (T θ : ℝ) {h : ℝ} (hh : 0 < h) {k l : ℕ} (hkl : k < l)
    (i : Fin (halfBlockPairCount T (θ + k * (2 * h)) h)) (j : Fin (halfBlockPairCount T (θ + l * (2 * h)) h)) :
    copyOrdinate T (blockUpper T (θ + k * (2 * h)) h i) <
      copyOrdinate T (blockLower T (θ + l * (2 * h)) h j) := by
  have hi := (ranked T ((θ + k * (2 * h)) + h) h (Fin.castLE (min_le_right ..) i)).property
  have hj := (ranked T (θ + l * (2 * h)) h (Fin.castLE (min_le_left ..) j)).property
  simp only [halfBlockCopies, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioc] at hi hj
  have hk : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkl
  exact hi.2.trans_lt (lt_of_le_of_lt (by
    nlinarith only [mul_le_mul_of_nonneg_right hk hh.le]) hj.1)

/-- All ranks in the chosen complete blocks. Each rank names one real pair. -/
abbrev ChronologicalPairs (T h θ : ℝ) (M : ℕ) :=
  (k : Fin M) × Fin (halfBlockPairCount T (θ + k.val * (2 * h)) h)

def chronologicalLower (T h θ : ℝ) {M : ℕ} (p : ChronologicalPairs T h θ M) :=
  blockLower T (θ + p.1.val * (2 * h)) h p.2

def chronologicalUpper (T h θ : ℝ) {M : ℕ} (p : ChronologicalPairs T h θ M) :=
  blockUpper T (θ + p.1.val * (2 * h)) h p.2

/-- Tags distinguish lower and upper endpoints. Injectivity says that each
actual occurrence can be used at most once over the whole collection. -/
def chronologicalEndpoint (T h θ : ℝ) {M : ℕ} (p : ChronologicalPairs T h θ M × Bool) :=
  if p.2 then chronologicalUpper T h θ p.1 else chronologicalLower T h θ p.1

theorem chronologicalEndpoint_injective (T θ : ℝ) {h : ℝ} (hh : 0 < h) (M : ℕ) :
    Function.Injective (chronologicalEndpoint T h θ (M := M)) := by
  have sep (p q : ChronologicalPairs T h θ M) (hpq : p.1 < q.1) (b c : Bool) :
      copyOrdinate T (chronologicalEndpoint T h θ (p, b)) <
        copyOrdinate T (chronologicalEndpoint T h θ (q, c)) := by
    have hmid := distinct_blocks_ordered T θ hh hpq p.2 q.2
    have hp := block_ordered T (θ + p.1.val * (2 * h)) h p.2 p.2
    have hq := block_ordered T (θ + q.1.val * (2 * h)) h q.2 q.2
    cases b <;> cases c <;> dsimp [chronologicalEndpoint, chronologicalLower, chronologicalUpper]
    · exact (hp.1.trans_lt hp.2).trans hmid
    · exact ((hp.1.trans_lt hp.2).trans hmid).trans (hq.1.trans_lt hq.2)
    · exact hmid
    · exact hmid.trans (hq.1.trans_lt hq.2)
  rintro ⟨⟨k, i⟩, b⟩ ⟨⟨l, j⟩, c⟩ he
  rcases lt_trichotomy k l with hk | hk | hk
  · exact False.elim ((sep ⟨k, i⟩ ⟨l, j⟩ hk b c).ne (congrArg (copyOrdinate T) he))
  · subst l
    cases b <;> cases c <;> dsimp [chronologicalEndpoint, chronologicalLower, chronologicalUpper] at he
    · cases blockLower_injective _ _ _ he; rfl
    · exact False.elim (((block_ordered _ _ _ i j).1.trans_lt
        (block_ordered _ _ _ i j).2).ne (congrArg (copyOrdinate T) he))
    · exact False.elim (((block_ordered _ _ _ j i).1.trans_lt
        (block_ordered _ _ _ j i).2).ne (congrArg (copyOrdinate T) he.symm))
    · cases blockUpper_injective _ _ _ he; rfl
  · exact False.elim ((sep ⟨l, j⟩ ⟨k, i⟩ hk c b).ne (congrArg (copyOrdinate T) he.symm))

def chronologicalUnused (T h θ : ℝ) (M : ℕ) : Finset (Copies T) :=
  Finset.univ \ Finset.univ.image (chronologicalEndpoint T h θ (M := M))

def relativeGapError (T h θ : ℝ) {M : ℕ} (p : ChronologicalPairs T h θ M) : ℝ :=
  |copyOrdinate T (chronologicalUpper T h θ p) - copyOrdinate T (chronologicalLower T h θ p) - h|/h

theorem cutoffMatchingCost_eq_unused_add_errors (T θ : ℝ) {h : ℝ} (hh : 0 < h) (M : ℕ) :
    cutoffMatchingCost T h θ M = ((chronologicalUnused T h θ M).card : ℝ) +
      ∑ p : ChronologicalPairs T h θ M, relativeGapError T h θ p := by
  have he := chronologicalEndpoint_injective T θ hh M
  have hc : (chronologicalUnused T h θ M).card +
      Fintype.card (ChronologicalPairs T h θ M × Bool) = Zeta23.Ncount 0 T := by
    have H := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
      (Finset.univ.image (chronologicalEndpoint T h θ (M := M))))
    simpa only [chronologicalUnused, Finset.card_image_of_injective _ he, Finset.card_univ,
      card_copies] using H
  have hcard : ((chronologicalUnused T h θ M).card : ℝ) +
      ∑ k ∈ Finset.range M, 2 * (halfBlockPairCount T (θ + k * (2 * h)) h : ℝ) = Zeta23.Ncount 0 T := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma] at hc
    simp only [Fintype.card_fin] at hc
    have H : ((chronologicalUnused T h θ M).card : ℝ) +
        (∑ k : Fin M, (halfBlockPairCount T (θ + k.val * (2 * h)) h : ℝ)) * 2 = Zeta23.Ncount 0 T := by
      exact_mod_cast hc
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (halfBlockPairCount T (θ + k * (2 * h)) h : ℝ)),
      Finset.sum_mul] at H
    simpa only [mul_comm _ (2 : ℝ)] using H
  rw [cutoffMatchingCost, Fintype.sum_sigma]
  simp only [relativeGapError, chronologicalUpper, chronologicalLower, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ i : Fin (halfBlockPairCount T (θ + k * (2 * h)) h),
      |copyOrdinate T (blockUpper T (θ + k * (2 * h)) h i) -
        copyOrdinate T (blockLower T (θ + k * (2 * h)) h i) - h|)]
  linarith only [hcard]

end RiemannResearch.Analysis.ActualZeroOrdinate
