import RiemannResearch.Probability.PalmWindowErgodicity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unit-window Palm positions of an ordered point field

We use the labeling of Arias de Reyna and Rodgers, Proposition 6 and
Definition 19, https://arxiv.org/html/2311.13441v2. Translating the time
origin by one crosses the points in (0,1]. Each of these points contributes
its full rooted position sequence to the Campbell measure.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace RiemannResearch.Probability.OrderedPalm

/-- Two-sided ordered configurations with the last nonpositive point labeled zero.
Unboundedness at both ends and strict order imply local finiteness. -/
def Config := {z : ℤ → ℝ // StrictMono z ∧ z 0 ≤ 0 ∧ 0 < z 1 ∧
  (∀ t : ℝ, ∃ k, t < z k) ∧ (∀ t : ℝ, ∃ k, z k < t)}

instance : MeasurableSpace Config := inferInstanceAs (MeasurableSpace (Subtype _))

def pos (x : Config) (k : ℤ) : ℝ := x.val k

theorem measurable_pos (k : ℤ) : Measurable (fun x : Config => pos x k) :=
  (measurable_pi_apply k).comp measurable_subtype_coe

private theorem eventually_past_one (x : Config) : ∃ n : ℕ, 1 < pos x ((n : ℤ) + 1) := by
  obtain ⟨k, hk⟩ := x.property.2.2.2.1 1
  exact ⟨k.toNat, hk.trans_le (x.property.1.monotone (by omega))⟩

/-- Number of points in the physical window (0,1]. -/
def count (x : Config) : ℕ := Nat.find (eventually_past_one x)

theorem measurable_count : Measurable count :=
  measurable_find eventually_past_one (fun n =>
    measurableSet_lt measurable_const (measurable_pos ((n : ℤ) + 1)))

theorem count_spec (x : Config) :
    pos x (count x) ≤ 1 ∧ 1 < pos x ((count x : ℤ) + 1) := by
  refine ⟨?_, Nat.find_spec (eventually_past_one x)⟩
  cases hn : count x with
  | zero => simpa [pos] using (x.property.2.1.trans (by norm_num : (0:ℝ) ≤ 1))
  | succ n =>
    have hn' : n < Nat.find (eventually_past_one x) := by change n < count x; omega
    exact_mod_cast le_of_not_gt (Nat.find_min (eventually_past_one x) hn')

/-- Exactly the terms indexed by the Campbell sum are the points in (0,1]. -/
theorem mem_window_iff (x : Config) (j : ℕ) :
    pos x ((j : ℤ)+1) ∈ Ioc 0 1 ↔ j < count x := by
  constructor
  · intro h
    by_contra! hj
    have hh := x.property.1.monotone (show (count x : ℤ)+1 ≤ (j : ℤ)+1 by omega)
    exact (not_lt_of_ge h.2) ((count_spec x).2.trans_le hh)
  · intro h
    exact ⟨x.property.2.2.1.trans_le (x.property.1.monotone (show 1 ≤ (j : ℤ)+1 by omega)),
      (x.property.1.monotone (show (j : ℤ)+1 ≤ (count x : ℤ) by omega)).trans (count_spec x).1⟩

/-- Change the ordinary time origin from zero to one and relabel. -/
def advance (x : Config) : Config := by
  refine ⟨fun k => pos x ((count x : ℤ) + k) - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact sub_lt_sub_right (x.property.1 (show (count x : ℤ) + i < (count x : ℤ) + j by omega)) 1
  · simpa using sub_nonpos.mpr (count_spec x).1
  · exact sub_pos.mpr (count_spec x).2
  · intro t
    obtain ⟨j, hj⟩ := x.property.2.2.2.1 (t + 1)
    refine ⟨j - count x, ?_⟩
    simpa [add_sub_cancel_left, add_sub_cancel_right, add_sub_cancel, add_comm] using
      (lt_sub_iff_add_lt.mpr hj : t < pos x j - 1)
  · intro t
    obtain ⟨j, hj⟩ := x.property.2.2.2.2 (t + 1)
    refine ⟨j - count x, ?_⟩
    simpa [add_comm] using (sub_lt_iff_lt_add.mpr hj : pos x j - 1 < t)

theorem measurable_advance : Measurable advance := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro k
  have h : Measurable (fun p : Config × ℕ => pos p.1 ((p.2 : ℤ) + k) - 1) :=
    measurable_from_prod_countable_left fun n => (measurable_pos ((n : ℤ) + k)).sub
      (measurable_const (a := (1 : ℝ)))
  exact h.comp (measurable_id.prodMk measurable_count)

/-- Positions measured from the point with label j. -/
def rootAt (x : Config) (j : ℕ) (k : ℤ) : ℝ := pos x ((j : ℤ) + k) - pos x j

theorem measurable_rootAt (j : ℕ) : Measurable (fun x : Config => rootAt x j) :=
  measurable_pi_lambda _ fun k => (measurable_pos ((j : ℤ) + k)).sub (measurable_pos j)

theorem rootAt_advance (x : Config) : rootAt (advance x) 0 = rootAt x (count x) := by
  funext k
  simp [rootAt, advance, pos]

/-- Each summand is the law seen from the j+1-st point, restricted to the
ordinary configurations in which that point lies in the unit window. -/
def campbellMeasure (P : Measure Config) : Measure (ℤ → ℝ) :=
  Measure.sum fun j : ℕ =>
    (P.restrict {x | j < count x}).map (fun x => rootAt x (j+1))

theorem campbell_apply (P : Measure Config) (A : Set (ℤ → ℝ)) (hA : MeasurableSet A) :
    campbellMeasure P A = ∫⁻ x, ∑ j ∈ Finset.range (count x),
      A.indicator (fun _ => (1 : ℝ≥0∞)) (rootAt x (j+1)) ∂P := by
  classical
  let term (j : ℕ) (x : Config) : ℝ≥0∞ :=
    if j < count x then A.indicator (fun _ => 1) (rootAt x (j+1)) else 0
  have ht (j : ℕ) : Measurable (term j) :=
    ((measurable_const.indicator hA).comp (measurable_rootAt _)).ite
      (measurableSet_lt measurable_const measurable_count) measurable_const
  rw [campbellMeasure, Measure.sum_apply _ hA]
  calc
    _ = ∑' j, ∫⁻ x, term j x ∂P := by
      congr 1
      funext j
      have hm := measurable_rootAt (j+1) hA
      rw [Measure.map_apply (measurable_rootAt _) hA, Measure.restrict_apply hm,
        ← lintegral_indicator_one (hm.inter (measurableSet_lt measurable_const measurable_count))]
      apply lintegral_congr
      intro x
      by_cases hj : j < count x <;> by_cases hx : rootAt x (j+1) ∈ A <;>
        simp [term, Set.indicator, hx, hj]
    _ = ∫⁻ x, ∑' j, term j x ∂P := (lintegral_tsum fun j => (ht j).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      have hz (j : ℕ) (hj : j ∉ Finset.range (count x)) : term j x = 0 :=
        if_neg (by simpa using hj)
      rw [tsum_eq_sum hz]
      exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)

/-- All nonnegative measurable position tests satisfy the unit-window Campbell identity. -/
theorem lintegral_campbell (P : Measure Config) (f : (ℤ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂campbellMeasure P = ∫⁻ x, ∑ j ∈ Finset.range (count x), f (rootAt x (j+1)) ∂P := by
  classical
  let term (j : ℕ) (x : Config) := if j < count x then f (rootAt x (j+1)) else 0
  have ht (j : ℕ) : Measurable (term j) := (hf.comp (measurable_rootAt _)).ite
    (measurableSet_lt measurable_const measurable_count) measurable_const
  rw [campbellMeasure, lintegral_sum_measure]
  calc
    _ = ∑' j, ∫⁻ x, term j x ∂P := by
      congr 1
      funext j
      rw [lintegral_map hf (measurable_rootAt _), ← lintegral_indicator
        (measurableSet_lt measurable_const measurable_count)]
      apply lintegral_congr
      intro x
      by_cases hj : j < count x <;> simp [term, Set.indicator, hj]
    _ = ∫⁻ x, ∑' j, term j x ∂P := (lintegral_tsum fun j => (ht j).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [tsum_eq_sum (s := Finset.range (count x)) (fun j hj => if_neg (by simpa using hj))]
      exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)

theorem campbell_mass (P : Measure Config) :
    campbellMeasure P univ = ∫⁻ x, (count x : ℝ≥0∞) ∂P := by
  simp [campbell_apply P univ MeasurableSet.univ]

/-- The Palm probability at unit intensity. -/
def positionLaw (P : Measure Config) (h : (∫⁻ x, (count x : ℝ≥0∞) ∂P) = 1) :
    ProbabilityMeasure (ℤ → ℝ) := ⟨campbellMeasure P, ⟨(campbell_mass P).trans h⟩⟩

/-- Integer-time two-event mixing, the specialization of Soshnikov's
Theorem 7 obtained by taking translations t = n. -/
def UnitMixing (P : Measure Config) : Prop :=
  ∀ A B : Set Config, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => P.real (A ∩ advance^[n] ⁻¹' B)) atTop
      (𝓝 (P.real A * P.real B))

/-- The mixing limit gives ordinary stationarity by shifting n to n+1.
Applied to the self-intersection of an invariant event it gives the zero-one law. -/
theorem unitTranslation_ergodic_of_mixing (P : Measure Config) [IsProbabilityMeasure P]
    (hm : UnitMixing P) : Ergodic advance P := by
  have hlim (B : Set Config) (hB : MeasurableSet B) :
      Tendsto (fun n : ℕ => P.real (advance^[n] ⁻¹' B)) atTop (𝓝 (P.real B)) := by
    simpa using hm univ B MeasurableSet.univ hB
  have hp : MeasurePreserving advance P P := by
    refine ⟨measurable_advance, Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply measurable_advance hB, ← measureReal_eq_measureReal_iff]
    apply tendsto_nhds_unique (hlim _ (measurable_advance hB))
    have hs := (hlim B hB).comp (tendsto_add_atTop_nat 1)
    exact hs.congr fun n => by
      change P.real (advance^[n+1] ⁻¹' B) = P.real (advance^[n] ⁻¹' (advance ⁻¹' B))
      rw [Function.iterate_succ', Set.preimage_comp]
  refine ⟨hp, ⟨?_⟩⟩
  intro A hA hfix
  have hi (n : ℕ) : advance^[n] ⁻¹' A = A := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ', Set.preimage_comp, hfix, ih]
  have h := hm A A hA hA
  simp only [hi, inter_self] at h
  have e : P.real A = P.real A * P.real A := tendsto_nhds_unique tendsto_const_nhds h
  have dich : P.real A = 0 ∨ P.real A = 1 := by
    have : P.real A * (P.real A - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with z | z
    · exact Or.inl z
    · exact Or.inr (sub_eq_zero.mp z)
  apply eventuallyConst_set.mpr
  rcases dich with h0 | h1
  · right
    rw [ae_iff]
    simpa using ((measureReal_eq_zero_iff (μ := P)).mp h0)
  · left
    rw [ae_iff]
    have hc : P.real Aᶜ = 0 := by rw [probReal_compl_eq_one_sub hA, h1, sub_self]
    exact (measureReal_eq_zero_iff (μ := P)).mp hc

end RiemannResearch.Probability.OrderedPalm
