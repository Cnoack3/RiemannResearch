import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.Analysis.PrimePhaseDirectedPassage

/-!
# One sampled ordinate and deterministic stability of the lattice mark

Source: C. Noack, Prime phases and the Airy sheet, (2), Theorem 2,
Corollaries 5a and 8. The sublinear random-row bound is separate from
the deterministic maximum argument. The probability statements record their
precise hypotheses.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open RiemannResearch.Analysis.PrimePhasePassage

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

def latticeMax (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Finset.range (n+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩ f

theorem latticeMax_le {n : ℕ} {f : ℕ → ℝ} {b : ℝ} :
    latticeMax n f ≤ b ↔ ∀ j ≤ n, f j ≤ b := by
  constructor
  · intro h j hj
    exact (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans h
  intro h
  apply (Finset.sup'_le_iff _ _).mpr
  intro j hj
  exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem le_latticeMax {n j : ℕ} (f : ℕ → ℝ) (hj : j ≤ n) : f j ≤ latticeMax n f :=
  Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem lattice_stability {n : ℕ} {f g : ℕ → ℝ} {r : ℝ}
    (h : ∀ j ≤ n, |f j - g j| ≤ r) :
    |latticeMax n f - latticeMax n g| ≤ r := by
  have hu : latticeMax n f ≤ r + latticeMax n g := by
    apply latticeMax_le.mpr
    intro j hj
    linarith only [(abs_le.mp (h j hj)).2,le_latticeMax g hj]
  have hl : latticeMax n g ≤ r + latticeMax n f := by
    apply latticeMax_le.mpr
    intro j hj
    linarith only [(abs_le.mp (h j hj)).1,le_latticeMax f hj]
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

/-- Exact common shift for a whole observation set. The condition
restricts the maximum to the patch of coinciding increments. -/
theorem lattice_common_shift (S : ℕ → ℝ → ℝ) (h : ℕ → ℝ) (I : Set ℝ)
    (f : ℕ → ℝ) (m n : ℕ) (hm : m ≤ n)
    (patch : ∀ y ∈ I, ∀ j ≤ m, S j y - S 0 y = f j)
    (localize : ∀ y ∈ I, ∀ j ≤ n, m < j → S j y + h j ≤ S 0 y + h 0) :
    ∀ y ∈ I, latticeMax n (fun j => S j y + h j) - S 0 y =
      latticeMax m (fun j => f j + h j) := by
  intro y hy
  let F := fun j => S j y + h j
  let G := fun j => f j + h j
  apply le_antisymm
  · apply sub_le_iff_le_add.mpr
    apply latticeMax_le.mpr
    intro j hj
    by_cases hj' : j ≤ m
    · have hl := le_latticeMax G hj'
      unfold G at hl
      linarith only [hl,patch y hy j hj']
    · have hl := le_latticeMax G (Nat.zero_le m)
      unfold G at hl
      linarith only [hl,patch y hy 0 (Nat.zero_le m),localize y hy j hj (not_le.mp hj')]
  · apply latticeMax_le.mpr
    intro j hj
    have hu := le_latticeMax F (hj.trans hm)
    unfold F at hu
    linarith only [hu,patch y hy j hj]

/-- Positive index constraints are kept weak, including equality at zero. -/
theorem lattice_zero_iff {n : ℕ} {f : ℕ → ℝ} (hf : f 0 = 0) :
    latticeMax n f = 0 ↔ ∀ j ≤ n, 0 < j → f j ≤ 0 := by
  constructor
  · intro hz j hj _
    exact (le_latticeMax f hj).trans hz.le
  intro h
  refine le_antisymm (latticeMax_le.mpr ?_) (hf.ge.trans (le_latticeMax f (Nat.zero_le n)))
  intro j hj
  rcases Nat.eq_zero_or_pos j with he|hp
  · exact he.symm ▸ hf.le
  exact h j hj hp

/-- A difference of two atom masses is the probability of changing the winner. -/
theorem atom_switch {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U V : Ω → ℝ) (hv : Measurable V)
    (h : ∀ ω, 0 ≤ U ω ∧ U ω ≤ V ω) :
    μ.real {ω | U ω = 0 ∧ 0 < V ω} =
      μ.real {ω | U ω = 0} - μ.real {ω | V ω = 0} := by
  have sub : {ω | V ω = 0} ⊆ {ω | U ω = 0} := by
    intro ω hw
    exact le_antisymm ((h ω).2.trans (show V ω = 0 from hw).le) (h ω).1
  have he : {ω | U ω = 0 ∧ 0 < V ω} =
      {ω | U ω = 0} \ {ω | V ω = 0} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    have hn := (h ω).1.trans (h ω).2
    exact and_congr_right fun _ => ⟨fun hp => hp.ne',fun hne => lt_of_le_of_ne hn (Ne.symm hne)⟩
  rw [he, measureReal_sdiff sub (measurableSet_eq_fun hv measurable_const)]

def rowMark (n : ℕ) (γ : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt 2 * ∑ i ∈ Finset.range n,
    (primeRow (n^3) γ i (j / (n:ℝ)) - primeRow (n^3) γ i 0)

def observedMark (s n : ℕ) (γ : ℝ) : ℝ :=
  latticeMax n (fun j => rowMark n γ j + height s j)

theorem barrier_as_max (s n : ℕ) (hn : 0 < n) :
    barrier s n * Real.sqrt n = latticeMax n (height s) := by
  have hp : 0 < Real.sqrt n := by positivity
  change latticeMax n (fun j => height s j / Real.sqrt n) * Real.sqrt n = _
  apply le_antisymm
  · rw [← le_div_iff₀ hp]
    exact latticeMax_le.mpr fun j hj => div_le_div_of_nonneg_right (le_latticeMax _ hj) hp.le
  · refine latticeMax_le.mpr fun j hj => (div_le_iff₀ hp).mp ?_
    exact le_latticeMax (fun i => height s i / Real.sqrt n) hj

theorem observation_error (s n : ℕ) (hn : 0 < n) (γ : ℝ) {r : ℝ}
    (h : ∀ j ≤ n, |rowMark n γ j| ≤ r) :
    |observedMark s n γ - barrier s n * Real.sqrt n| ≤ r := by
  rw [barrier_as_max s n hn]
  exact lattice_stability fun j hj => by simpa using h j hj


/-- Convergence in probability under changing sampling measures. This
takes the sublinear row maximum as input, not a limit law for the mark. -/
theorem observedMark_rate {s : ℕ} (hs : 3 ≤ s)
    (ν : ℝ → ProbabilityMeasure ℝ) (n : ℝ → ℕ) (hn : Tendsto n atTop atTop)
    (rows : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T => (ν T : Measure ℝ).real
        {γ | ∃ j ≤ n T, ε * (n T : ℝ) < |rowMark (n T) γ j|}) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun T => (ν T : Measure ℝ).real
        {γ | ε < |observedMark s (n T) γ / n T - Real.log (growth s)|}) atTop (𝓝 0) := by
  have hhalf : 0 < ε / 2 := half_pos he
  have hlim := (barrier_rate hs).comp hn
  have hevt := (Metric.tendsto_nhds.mp hlim) (ε/2) hhalf
  refine squeeze_zero' (Eventually.of_forall fun T => measureReal_nonneg) ?_ (rows _ hhalf)
  filter_upwards [hevt,hn.eventually (eventually_gt_atTop 0)] with T ht ht'
  refine measureReal_mono ?_
  intro γ hγ
  change ε < |observedMark s (n T) γ / n T - Real.log (growth s)| at hγ
  simp only [Function.comp_apply,Real.dist_eq] at ht
  by_contra hbad
  simp only [Set.mem_ofPred_eq] at hbad
  push Not at hbad
  have hi := observation_error s (n T) ht' γ hbad
  have hp : 0 < (n T:ℝ) := by positivity
  have hq : 0 < Real.sqrt (n T) := by positivity
  have hdiff : |observedMark s (n T) γ / n T - barrier s (n T) / Real.sqrt (n T)| ≤ ε / 2 := by
    have hdiv : barrier s (n T) / Real.sqrt (n T) =
        barrier s (n T) * Real.sqrt (n T) / (n T:ℝ) := by
      rw [div_eq_div_iff hq.ne' hp.ne',mul_assoc,Real.mul_self_sqrt hp.le]
    rw [hdiv,← sub_div,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hi
  have htri := abs_sub_le (observedMark s (n T) γ / n T)
    (barrier s (n T) / Real.sqrt (n T)) (Real.log (growth s))
  linarith only [htri,hγ,ht,hdiff]

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.latticeMax_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms latticeMax_le
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.le_latticeMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_latticeMax
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.lattice_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lattice_stability
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.lattice_common_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lattice_common_shift
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.lattice_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lattice_zero_iff
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.atom_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms atom_switch
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.barrier_as_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms barrier_as_max
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.observation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observation_error
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.observedMark_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observedMark_rate

end RiemannResearch.RH.Burnol.PrimeAiryGrid
