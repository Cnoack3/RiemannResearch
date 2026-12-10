import RiemannResearch.Probability.BernoulliFiniteSelection
import RiemannResearch.Probability.ContinuousProjectionFredholm
import RiemannResearch.RH.MellinOccupationKernel
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Summable Pareto occupations on the continuum

All ranks map into the same measurable space of measures on the frequency
line. The supported samples are finite simple counting measures. A configuration
is observed through the measurable evaluations on Borel windows.

The count test is total on the ambient space of measures. On every finite
sample it evaluates to the integer label count. Code prepared against
RiemannResearch 9d11c58f6af362a98f01c485b04ec790de1fc0fe.

Source: Hough, Krishnapur, Peres and Virág, Probab. Surv. 3 (2006), Theorem 7.
-/

noncomputable section
open MeasureTheory Matrix Filter
open scoped BigOperators ENNReal ComplexConjugate

namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency PositiveOccupations
open RiemannResearch.Probability.FiniteSelection
open RiemannResearch.Probability.DPP (diagonalLaw)
open ProbabilityTheory.ContinuousProjectionDPP

def atoms {n : ℕ} (x : Fin n → ℝ) : Measure ℝ := ∑ i, Measure.dirac (x i)

theorem measurable_atoms {n : ℕ} : Measurable (atoms (n := n)) :=
  Finset.measurable_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)

def count (B : Set ℝ) (c : Measure ℝ) : ℕ := ⌊(c B).toReal⌋₊

theorem measurable_count {B : Set ℝ} (hB : MeasurableSet B) : Measurable (count B) :=
  ((Measure.measurable_coe hB).ennreal_toReal).nat_floor

theorem atoms_apply {B : Set ℝ} (hB : MeasurableSet B) {n : ℕ} (x : Fin n → ℝ) :
    atoms x B = (windowCount B x : ℝ≥0∞) := by
  classical
  calc
    _ = ∑ i, if x i ∈ B then (1 : ℝ≥0∞) else 0 := by
      simp [atoms, Measure.finsetSum_apply, Measure.dirac_apply' _ hB, Set.indicator_apply]
    _ = ∑ _i ∈ (Finset.univ.filter (fun i => x i ∈ B)), (1 : ℝ≥0∞) := by rw [Finset.sum_filter]
    _ = _ := by simp [ProbabilityTheory.ContinuousProjectionDPP.windowCount]

@[simp] theorem count_atoms {B : Set ℝ} (hB : MeasurableSet B) {n : ℕ} (x : Fin n → ℝ) :
    count B (atoms x) = windowCount B x := by
  simp [count, atoms_apply hB]

def family (s : Finset ℕ) (i : Fin s.card) := modeFeature (s.orderEmbOfFin rfl i)

theorem family_memLp (s : Finset ℕ) (i : Fin s.card) :
    MemLp (family s i) 2 frequencyMeasure := modeFeature_memLp _

theorem family_gram (s : Finset ℕ) (i j : Fin s.card) :
    (∫ t, conj (family s i t) * family s j t ∂frequencyMeasure) =
      if i = j then 1 else 0 := by
  simpa only [family, starRingEnd_apply, (s.orderEmbOfFin rfl).injective.eq_iff] using
    frequencyMeasure_gram (s.orderEmbOfFin rfl i) (s.orderEmbOfFin rfl j)

def labelled (s : Finset ℕ) :=
  ProbabilityTheory.ContinuousProjectionDPP.law frequencyMeasure (family s)

instance labelled_probability (s : Finset ℕ) : IsProbabilityMeasure (labelled s) :=
  isProbabilityMeasure_law_of_orthonormal (family s) (family_memLp s) (family_gram s)

def component (s : Finset ℕ) : Measure (Measure ℝ) := (labelled s).map atoms

instance component_probability (s : Finset ℕ) : IsProbabilityMeasure (component s) :=
  Measure.isProbabilityMeasure_map measurable_atoms.aemeasurable

def continuum (b : Schedule) : Measure (Measure ℝ) := mix (modes b) component

instance continuum_probability (b : Schedule) : IsProbabilityMeasure (continuum b) :=
  mix_probability _ _

/-- The rank cutoff uses the first N Boolean coordinates even for harmonic weights. -/
def truncation (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    Measure (Measure ℝ) := mix ((diagonalLaw p hp).map (prefixSelection N)) component

instance truncation_probability (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    IsProbabilityMeasure (truncation p hp N) := by
  let := Measure.isProbabilityMeasure_map (μ := diagonalLaw p hp)
    (measurable_prefix N).aemeasurable
  exact mix_probability _ _

theorem totalVariation_le (b : Schedule) (N : ℕ) :
    eventTV (continuum b) (truncation b.weight b.bounds N) ≤
      ENNReal.ofReal (∑' k, b.weight (k + N)) :=
  (mix_tv_le_tailHit b.weight b.bounds component N).trans (tailHit_le b N)

/-- Every measurable event containing all finite simple counting measures has mass one. -/
theorem continuum_support (b : Schedule) {A : Set (Measure ℝ)} (hA : MeasurableSet A)
    (h : ∀ (n : ℕ) (x : Fin n → ℝ), Function.Injective x → atoms x ∈ A) :
    continuum b A = 1 := by
  have hc (s : Finset ℕ) : component s A = 1 := by
    rw [component, Measure.map_apply measurable_atoms hA]
    apply (mem_ae_iff_prob_eq_one (measurable_atoms hA)).mp
    filter_upwards [ae_injective_law (integrable_squaredDet (family s) (family_memLp s))] with x hx
    simpa using h _ x hx
  rw [continuum, mix, Measure.bind_apply hA (measurable_of_countable component).aemeasurable]
  simp [hc]

def gram (B : Set ℝ) (s : Finset ℕ) := windowCompression frequencyMeasure (family s) B

theorem component_pgf {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) (s : Finset ℕ) :
    (∫ c, z ^ count B c ∂component s) = (1 + (z - 1) • gram B s).det := by
  have hm : Measurable (fun c : Measure ℝ => z ^ count B c) :=
    (measurable_of_countable (fun n : ℕ => z ^ n)).comp (measurable_count hB)
  rw [component, integral_map measurable_atoms.aemeasurable hm.aestronglyMeasurable]
  simpa only [count_atoms hB, labelled, gram] using
    windowCount_generating_det (family s) (family_memLp s) (family_gram s) hB z

theorem component_rank_bound {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) (s : Finset ℕ) :
    ∀ᵐ c ∂component s, ‖z ^ count B c‖ ≤ (max 1 ‖z‖) ^ s.card := by
  have hm : Measurable (fun c : Measure ℝ => z ^ count B c) :=
    (measurable_of_countable (fun n : ℕ => z ^ n)).comp (measurable_count hB)
  apply (ae_map_iff measurable_atoms.aemeasurable (measurableSet_le hm.norm measurable_const)).mpr
  filter_upwards [] with x
  rw [count_atoms hB, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (windowCount_le B x))

theorem test_integrable (b : Schedule) (f : Measure ℝ → ℂ) (hf : Measurable f)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ s, ∀ᵐ c ∂component s, ‖f c‖ ≤ r ^ s.card) :
    Integrable f (continuum b) := by
  have hi (s : Finset ℕ) : Integrable f (component s) :=
    (integrable_const (r ^ s.card)).mono' hf.aestronglyMeasurable (h s)
  rw [continuum, mix_eq_sum]
  apply integrable_sum_measure (fun s => (hi s).smul_measure (measure_ne_top _ _))
  apply Summable.of_nonneg_of_le (fun s => integral_nonneg fun _ => norm_nonneg _)
    (f := fun s : Finset ℕ => (modes b).real {s} * r ^ s.card)
  · intro s
    rw [integral_smul_measure, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    calc
      _ ≤ ∫ _ : Measure ℝ, r ^ s.card ∂component s :=
        integral_mono_ae (hi s).norm (integrable_const _) (h s)
      _ = _ := by simp
  · exact summable_rank_majorant b hr

theorem integral_components (b : Schedule) (f : Measure ℝ → ℂ) (hf : Measurable f)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ s, ∀ᵐ c ∂component s, ‖f c‖ ≤ r ^ s.card) :
    (∫ c, f c ∂continuum b) = ∫ s, (∫ c, f c ∂component s) ∂modes b := by
  have hi := test_integrable b f hf hr h
  have houter : Integrable (fun s => ∫ c, f c ∂component s) (modes b) := by
    apply (rank_integrable b hr).mono' (measurable_of_countable _).aestronglyMeasurable
    exact ae_of_all _ fun s => by simpa using norm_integral_le_of_norm_le_const (h s)
  rw [continuum, mix_eq_sum] at hi ⊢
  rw [integral_sum_measure hi, integral_countable houter]
  apply tsum_congr
  intro s
  exact integral_smul_measure f _

theorem pgf_integrable (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) :
    Integrable (fun c => z ^ count B c) (continuum b) :=
  test_integrable b _ ((measurable_of_countable (fun n : ℕ => z ^ n)).comp (measurable_count hB))
    ((norm_nonneg z).trans (le_max_right _ _)) (component_rank_bound hB z)

/-- All complex parameters, including z = 0. Each summand uses the same spatial window. -/
theorem pgf_mixture (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (z : ℂ) :
    (∫ c, z ^ count B c ∂continuum b) =
      ∑' s : Finset ℕ, (modes b).real {s} • (1 + (z - 1) • gram B s).det := by
  have hi := pgf_integrable b hB z
  rw [continuum, mix_eq_sum] at hi ⊢
  rw [integral_sum_measure hi]
  apply tsum_congr
  intro s
  simp only [integral_smul_measure, component_pgf hB z, Measure.real]

def geometric (m : ℕ) : Schedule where
  weight := prefixGeometricOccupation m
  bounds j := ⟨(prefixGeometricOccupation_pos m j).le, prefixGeometricOccupation_le_one m j⟩
  summable := prefixGeometricOccupation_summable m

def budget : Schedule where
  weight := budgetOccupation
  bounds j := ⟨(budgetOccupation_pos j).le, budgetOccupation_le_one j⟩
  summable := budgetOccupation_summable

def prefixBudget (m : ℕ) : Schedule where
  weight := prefixBudgetOccupation m
  bounds j := ⟨(prefixBudgetOccupation_pos m j).le, prefixBudgetOccupation_le_one m j⟩
  summable := prefixBudgetOccupation_summable m

theorem geometric_tv (m r : ℕ) :
    eventTV (continuum (geometric m))
      (truncation (geometric m).weight (geometric m).bounds (r + m)) ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r) := by
  have h := totalVariation_le (geometric m) (r + m)
  have he : (∑' k : ℕ, (geometric m).weight (k + (r + m))) =
      2 * (1 / 2 : ℝ) ^ r := by
    simpa only [geometric, prefixGeometricOccupation, ← Nat.add_assoc, Nat.add_sub_cancel,
      pow_add] using (hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ r)).tsum_eq
  simpa only [he] using h

private theorem envelope_mono : Monotone modeEnvelopeBound := by
  intro i j hij
  unfold modeEnvelopeBound
  have hlog : Real.log ((i : ℝ) + 2) ≤ Real.log ((j : ℝ) + 2) := by
    apply Real.log_le_log (by positivity)
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  linarith

theorem prefixBudget_tv (m r : ℕ) :
    eventTV (continuum (prefixBudget m))
      (truncation (prefixBudget m).weight (prefixBudget m).bounds (r + m)) ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r / modeEnvelopeBound (r + m)) := by
  apply (totalVariation_le (prefixBudget m) (r + m)).trans
  apply ENNReal.ofReal_le_ofReal
  have bound (k : ℕ) : (prefixBudget m).weight (k + (r + m)) ≤
      (1 / 2 : ℝ) ^ (k + r) * (1 / modeEnvelopeBound (r + m)) := by
    change prefixBudgetOccupation m (k + (r + m)) ≤ _
    rw [← Nat.add_assoc, prefixBudgetOccupation_tail]
    calc
      _ ≤ (1 / 2 : ℝ) ^ (k + r) / modeEnvelopeBound (r + m) :=
        div_le_div_of_nonneg_left (by positivity) (modeEnvelopeBound_pos _)
          (envelope_mono (by omega))
      _ = _ := by simp [div_eq_mul_inv]
  have hg := (hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ r)).mul_right
    (1 / modeEnvelopeBound (r + m))
  have hg' : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + r) * (1 / modeEnvelopeBound (r + m)))
      (2 * (1 / 2 : ℝ) ^ r / modeEnvelopeBound (r + m)) := by
    simpa [pow_add, div_eq_mul_inv] using hg
  exact (((summable_nat_add_iff (r + m)).mpr (prefixBudget m).summable).tsum_le_tsum
    bound hg'.summable).trans_eq hg'.tsum_eq

theorem budget_tv (r : ℕ) :
    eventTV (continuum budget) (truncation budget.weight budget.bounds r) ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ r / modeEnvelopeBound r) := by
  have he : budget = prefixBudget 0 := by
    unfold budget prefixBudget
    congr 1
  simpa only [he, Nat.add_zero] using prefixBudget_tv 0 r

end RiemannResearch.RH.Pareto.OccupationLaw
