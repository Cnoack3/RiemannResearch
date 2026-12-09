import RiemannResearch.Analysis.ReciprocalWeightedZeroSums
import RiemannResearch.Analysis.MarkedPalmHorizontalSupport
import RiemannResearch.RH.RealZetaNonvanishing
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The reciprocal-square law on positive zeta-zero occurrences

The sample space is the disjoint union of the analytic multiplicity fibers.
Its sigma algebra contains every subset. Heights and horizontal marks are
observables of the same sampled copy. Source: the supplied reciprocal-weighting argument.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.ReciprocalWeightedZeros
open ActualZeroOrdinate StationaryMarkedPalmSequence

scoped instance copiesMeasurable : MeasurableSpace PositiveCopies := ⊤
scoped instance copiesDiscrete : DiscreteMeasurableSpace PositiveCopies := ⟨fun _ => trivial⟩

theorem W_pos : 0 < W := by
  obtain ⟨T, hT⟩ := eventually_count_pos.exists
  obtain ⟨c, _⟩ := Finset.card_pos.mp ((card_through T).symm ▸ hT)
  have h := weight_summable.sum_le_tsum {c} (fun i _ => (weight_pos i).le)
  exact (weight_pos c).trans_le (by simpa [W] using h)

/-- Every occurrence, including each copy at a multiple zero, gets its own atom. -/
def pmf : PMF PositiveCopies := by
  let p := fun c => weight c / W
  have hn c : 0 ≤ p c := div_nonneg (weight_pos c).le W_pos.le
  have hs : Summable p := weight_summable.div_const W
  refine ⟨fun c => ENNReal.ofReal (p c), ?_⟩
  apply ENNReal.summable.hasSum_iff.mpr
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
  have he : (∑' c, p c) = W / W := by simp only [p, W, tsum_div_const]
  rw [he, div_self W_pos.ne', ENNReal.ofReal_one]

theorem pmf_apply (c : PositiveCopies) : pmf c = ENNReal.ofReal (weight c / W) := rfl

theorem atom_mass (c : PositiveCopies) :
    pmf.toMeasure {c} = ENNReal.ofReal (weight c / W) :=
  pmf.toMeasure_apply_singleton c (MeasurableSet.singleton _)

theorem atom_pos (c : PositiveCopies) : 0 < pmf.toMeasure {c} := by
  rw [atom_mass, ENNReal.ofReal_pos]
  exact div_pos (weight_pos c) W_pos

theorem pmf_support : pmf.support = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro c
  exact (pmf.apply_pos_iff c).mp (ENNReal.ofReal_pos.mpr (div_pos (weight_pos c) W_pos))

/-- The joint law in coordinates (positive ordinate, real part). -/
def markedLaw : PMF (ℝ × ℝ) := pmf.map fun c => (height c, c.1.1.re)

def mark (c : PositiveCopies) : ℝ := |c.1.1.re - 1 / 2|
def charge (c : PositiveCopies) : ℝ := (c.1.1.re - 1 / 2) ^ 2

theorem charge_nonneg (c : PositiveCopies) : 0 ≤ charge c := sq_nonneg _

theorem charge_le_quarter (c : PositiveCopies) : charge c ≤ 1 / 4 := by
  have h := displacement_lt_half (mem_cutoff_iff_zeta.mpr
    ⟨c.1.property.1, height_pos c, le_rfl⟩)
  unfold charge
  nlinarith [sq_abs (c.1.1.re - 1 / 2), abs_nonneg (c.1.1.re - 1 / 2)]

private theorem exists_mark {z : ℂ} (hz : riemannZeta z = 0) (h₀ : 0 < z.re) (h₁ : z.re < 1) :
    ∃ c : PositiveCopies, mark c = |z.re - 1 / 2| := by
  have lift (s : ℂ) (hs : riemannZeta s = 0) (hi : 0 < s.im) :
      ∃ c : PositiveCopies, mark c = |s.re - 1 / 2| := by
    have hm := multiplicity_pos (mem_cutoff_iff_zeta.mpr ⟨hs, hi, le_rfl⟩)
    exact ⟨⟨⟨s, hs, hi⟩, ⟨0, hm⟩⟩, rfl⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · have hn : z ≠ 1 := fun e => h₁.ne (by simp [e])
    have hconj : riemannZeta (conj z) = 0 := by rw [riemannZeta_conj hn, hz, map_zero]
    simpa using lift (conj z) hconj (by simpa using neg_pos.mpr h)
  · have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using h.symm)
    exact (RiemannResearch.RH.riemannZeta_ofReal_ne_zero _ h₀ h₁.ne (he.symm ▸ hz)).elim
  · exact lift z hz h

theorem covers_actual_horizontal_marks : CoversActualHorizontalMarks pmf.toMeasure mark := by
  intro z hz h₀ h₁ U _ hU
  obtain ⟨c, hc⟩ := exists_mark hz h₀ h₁
  have hm : c ∈ mark ⁻¹' U := by change mark c ∈ U; rwa [hc]
  exact (atom_pos c).trans_le (measure_mono (Set.singleton_subset_iff.mpr hm))

theorem ae_iff_every_copy (p : PositiveCopies → Prop) :
    (∀ᵐ c ∂pmf.toMeasure, p c) ↔ ∀ c, p c := by
  constructor
  · intro h c
    by_contra hn
    have hm := (atom_pos c).trans_le (measure_mono (μ := pmf.toMeasure)
      (show {c} ⊆ {x | ¬ p x} from Set.singleton_subset_iff.mpr hn))
    exact hm.ne' (ae_iff.mp h)
  · exact fun h => ae_of_all _ h

theorem tail_probability (T : ℝ) :
    pmf.toMeasure {c | T < height c} = ENNReal.ofReal (tailMass T / W) := by
  classical
  rw [pmf.toMeasure_apply MeasurableSet.of_discrete]
  have hs := (weight_summable.indicator {c | T < height c}).div_const W
  have hn c : 0 ≤ (({c | T < height c} : Set PositiveCopies).indicator weight c) / W :=
    div_nonneg (Set.indicator_nonneg (fun c _ => (weight_pos c).le) _) W_pos.le
  rw [show tailMass T = ∑' c, ({c | T < height c} : Set PositiveCopies).indicator weight c by rfl,
    ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg hn hs]
  apply tsum_congr
  intro c
  by_cases h : T < height c <;> simp [Set.indicator, h, pmf_apply]

theorem charge_summable : Summable (fun c => charge c * weight c) :=
  .of_nonneg_of_le (fun c => mul_nonneg (charge_nonneg c) (weight_pos c).le)
    (fun c => mul_le_mul_of_nonneg_right (charge_le_quarter c) (weight_pos c).le)
    (weight_summable.mul_left (1 / 4))

theorem charge_integrable : Integrable charge pmf.toMeasure :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (1 / 4)
    (ae_of_all _ fun c => by simpa [Real.norm_eq_abs, abs_of_nonneg (charge_nonneg c)]
      using charge_le_quarter c)

def energy : ℝ := ∫ c, charge c ∂pmf.toMeasure

theorem energy_eq_tsum : energy = (∑' c, charge c * weight c) / W := by
  rw [energy, pmf.integral_eq_tsum _ charge_integrable, ← tsum_div_const]
  apply tsum_congr
  intro c
  rw [pmf_apply, ENNReal.toReal_ofReal (div_nonneg (weight_pos _).le W_pos.le), smul_eq_mul]
  ring

/-- A fixed off-line occurrence gives a strictly positive lower bound independent of the cutoff. -/
theorem atom_charge_le_energy (c : PositiveCopies) : charge c * weight c / W ≤ energy := by
  rw [energy_eq_tsum]
  apply div_le_div_of_nonneg_right _ W_pos.le
  simpa using charge_summable.sum_le_tsum {c}
    (fun b _ => mul_nonneg (charge_nonneg b) (weight_pos b).le)

theorem energy_zero_iff_all : energy = 0 ↔ ∀ c, charge c = 0 := by
  rw [energy, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ charge_nonneg) charge_integrable]
  exact ae_iff_every_copy _

theorem energy_zero_iff_RH : energy = 0 ↔ RiemannHypothesis := by
  constructor
  · intro h
    have hm : ∀ᵐ c ∂pmf.toMeasure, mark c = 0 := ae_of_all _ fun c => by
      have hc := energy_zero_iff_all.mp h c
      simpa [charge, mark, sq_eq_zero_iff, abs_eq_zero] using hc
    exact (coversActualHorizontalMarks_iff_RH_of_ae_zero _ _ hm).mp covers_actual_horizontal_marks
  · intro h
    apply energy_zero_iff_all.mpr
    intro c
    have hz := positive_zero_in_strip c.1.property.1 (height_pos c)
    have he := RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mp h
      c.1.1 hz.1 hz.2.1 hz.2.2
    simp [charge, he]

def prefixEnergy (T : ℝ) : ℝ := ∑ c ∈ through T, charge c * weight c

/-- The normalization here is the fixed infinite W. -/
theorem energy_truncation (T : ℝ) :
    0 ≤ energy - prefixEnergy T / W ∧
      energy - prefixEnergy T / W ≤ tailMass T / (4 * W) := by
  classical
  let E := fun c : PositiveCopies => if T < height c then charge c * weight c else 0
  have he : energy - prefixEnergy T / W = (∑' c, E c) / W := by
    rw [energy_eq_tsum, partition_sum charge_summable T, add_div]
    unfold prefixEnergy
    ring
  have hE : Summable E := charge_summable.indicator {c | T < height c}
  have hw := (weight_summable.indicator {c | T < height c}).mul_left (1 / 4)
  have hle : (∑' c, E c) ≤ (1 / 4) * tailMass T := by
    rw [tailMass, ← tsum_mul_left]
    apply hE.tsum_le_tsum _ hw
    intro c
    by_cases h : T < height c
    · simpa [Set.indicator, E, h] using
        mul_le_mul_of_nonneg_right (charge_le_quarter c) (weight_pos c).le
    · simp [Set.indicator, E, h]
  rw [he]
  refine ⟨div_nonneg (tsum_nonneg (fun c => by
    dsimp [E]; split <;> first | exact mul_nonneg (charge_nonneg c) (weight_pos c).le | exact le_rfl))
    W_pos.le, ?_⟩
  calc
    _ ≤ ((1 / 4) * tailMass T) / W := div_le_div_of_nonneg_right hle W_pos.le
    _ = _ := by ring

/-- A successor map omitting the initial occurrence cannot preserve this law. -/
theorem shift_loses_initial_atom (s : PositiveCopies → PositiveCopies) (c : PositiveCopies)
    (h : ∀ x, s x ≠ c) : pmf.toMeasure.map s ≠ pmf.toMeasure := by
  intro he
  have hm := congrArg (fun μ : Measure PositiveCopies => μ {c}) he
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _)] at hm
  have hempty : s ⁻¹' ({c} : Set PositiveCopies) = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  rw [hempty, measure_empty] at hm
  exact (atom_pos c).ne hm

theorem successor_not_stationary (e : ℕ ≃ PositiveCopies) :
    pmf.toMeasure.map (fun c => e (e.symm c + 1)) ≠ pmf.toMeasure := by
  apply shift_loses_initial_atom _ (e 0)
  intro c h
  exact Nat.succ_ne_zero _ (e.injective h)

/-- A relabeling by a bijection preserves the entire law precisely when it preserves ordinates. -/
theorem permutes_law_iff (e : PositiveCopies ≃ PositiveCopies) :
    pmf.map e = pmf ↔ ∀ c, height (e c) = height c := by
  classical
  have hm c : (pmf.map e) (e c) = pmf c := by
    rw [PMF.map_apply]
    simp
  constructor
  · intro he c
    rw [he] at hm
    have hp := congrArg ENNReal.toReal (hm c)
    simp only [pmf_apply, ENNReal.toReal_ofReal (div_nonneg (weight_pos _).le W_pos.le)] at hp
    have hw : weight (e c) = weight c := (div_left_inj' W_pos.ne').mp hp
    have hs : height (e c) ^ 2 = height c ^ 2 := by
      simpa [weight, one_div] using hw
    nlinarith [height_pos (e c), height_pos c]
  · intro he
    apply PMF.ext
    intro b
    obtain ⟨c, rfl⟩ := e.surjective b
    rw [hm, pmf_apply, pmf_apply]
    simp [weight, he]

/-- Once the nonnegative second moment vanishes, any actual re-rooting has zero marks. -/
theorem zero_after_rerooting {ι : Type*} (r : ι → PositiveCopies → PositiveCopies)
    (h : energy = 0) : ∀ c i, charge (r i c) = 0 :=
  fun c i => energy_zero_iff_all.mp h (r i c)

end RiemannResearch.Analysis.ReciprocalWeightedZeros
