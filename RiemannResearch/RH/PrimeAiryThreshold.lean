import RiemannResearch.RH.PrimeAiryClocks
import RiemannResearch.RH.PrimeAiryDisplacement
import RiemannResearch.RH.PrimeAiryCost
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.Analysis.ReflectedPassageGrowth

/-!
# The exact probability threshold in the prime-grid test

Source: C. Noack, A Conditional Proof of the Riemann Hypothesis via
the Airy Sheet, equations (13) and (14). This module derives the
strict threshold and both quantifier versions directly from the rate.
An independent arithmetic lower bound is a separate question.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open RiemannResearch.RH.Burnol RiemannResearch.RH.Pareto.PrimePowerSchur
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

def TailLimit (F : ℝ → ℝ) : Prop :=
  Tendsto (fun x : ℝ => -12 * Real.log (F (-x)) / x^3) atTop (𝓝 1)

def HasGridRates (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ s : ℕ, 3 ≤ s → (∀ᶠ n : ℕ in atTop, 0 < p s n) ∧
    Tendsto (fun n : ℕ => normalizedCost n (p s n)) atTop (𝓝 (Real.log (growth s)^3))

def Clears (p : ℕ → ℕ → ℝ) (ε : ℝ) (s n : ℕ) : Prop :=
  Real.exp (-((ε / (s : ℝ)^3) * (Real.sqrt n)^3)) < p s n

def CoarseTest (p : ℕ → ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ ∃ᶠ n in atTop, Clears p ε s n

def StableTest (p : ℕ → ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Clears p ε s n

variable {p : ℕ → ℕ → ℝ} {ε : ℝ}

theorem clears_iff {s n : ℕ} (hs : 3 ≤ s) (hn : 0 < n) (hp : 0 < p s n) :
    Clears p ε s n ↔ (s : ℝ)^3 * normalizedCost n (p s n) < 12 * ε := by
  have h : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hk : 0 < Real.sqrt n := by positivity
  unfold Clears normalizedCost
  rw [← Real.lt_log_iff_exp_lt hp, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, ← neg_div, div_lt_iff₀ (by positivity)]
  constructor <;> intro h' <;> linarith only [h']

theorem stable_of_above (h : HasGridRates p)
    (he : maximalDisplacement ^ 3 < 12 * ε) : StableTest p ε := by
  filter_upwards [cubic_outer_limit.eventually (gt_mem_nhds he),
    eventually_ge_atTop 3] with s hs hs3
  obtain ⟨hp,hr⟩ := h s hs3
  filter_upwards [hp, eventually_gt_atTop 0,
    (hr.const_mul ((s : ℝ)^3)).eventually (gt_mem_nhds hs)] with n hn hn' ht
  exact (clears_iff hs3 hn' hn).mpr ht

theorem coarse_of_stable (h : StableTest p ε) : CoarseTest p ε := by
  intro M
  obtain ⟨s,h1,h2,h3⟩ := (h.and ((eventually_ge_atTop M).and
    (eventually_ge_atTop 3))).exists
  exact ⟨s,h2,h3,h1.frequently⟩

theorem necessary_cost (h : HasGridRates p) (hc : CoarseTest p ε) :
    maximalDisplacement ^ 3 ≤ 12 * ε := by
  by_contra! he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (cubic_outer_limit.eventually (lt_mem_nhds he))
  obtain ⟨s,hs,hs3,hf⟩ := hc M
  obtain ⟨hp,hr⟩ := h s hs3
  obtain ⟨n,hn,hp',hn',ht⟩ := (hf.and_eventually
    (hp.and ((eventually_gt_atTop 0).and
      ((hr.const_mul ((s : ℝ)^3)).eventually (lt_mem_nhds (hM s hs)))))).exists
  exact (not_lt_of_ge (le_of_lt ht)) ((clears_iff hs3 hn' hp').mp hn)

theorem strict_cost_iff (h : HasGridRates p) (r : ℝ) :
    maximalDisplacement ^ 3 < r ↔ ∃ ε : ℝ, 0 < ε ∧ 12 * ε < r ∧ CoarseTest p ε := by
  constructor
  · intro hr
    obtain ⟨c,hc,hcr⟩ := exists_between hr
    have hc0 := (pow_nonneg maximalDisplacement_nonneg 3).trans_lt hc
    exact ⟨c/12, by positivity, by linarith only [hcr],
      coarse_of_stable (stable_of_above h (by linarith only [hc]))⟩
  · rintro ⟨ε,_,hr,hc⟩
    exact (necessary_cost h hc).trans_lt hr

theorem all_costs_iff (h : HasGridRates p) :
    (∀ ε : ℝ, 0 < ε → CoarseTest p ε) ↔ RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  constructor
  · intro H
    by_contra hn
    have hp := lt_of_le_of_ne maximalDisplacement_nonneg (Ne.symm hn)
    have hb := necessary_cost h (H (maximalDisplacement ^ 3/24) (by positivity))
    linarith only [hb,pow_pos hp 3]
  · intro hh ε he
    exact coarse_of_stable (stable_of_above h (by rw [hh]; norm_num; positivity))

theorem stable_costs_iff (h : HasGridRates p) :
    (∀ ε : ℝ, 0 < ε → StableTest p ε) ↔ RiemannHypothesis := by
  constructor
  · intro H
    exact (all_costs_iff h).mp (fun ε he => coarse_of_stable (H ε he))
  · intro hR ε he
    have hz := maximalDisplacement_eq_zero_iff_RH.mpr hR
    exact stable_of_above h (by rw [hz]; norm_num; positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → ℝ → ℝ} {F : ℝ → ℝ}

theorem sharpLeft_of_marginal (ext : LandscapeData μ A F) (ht : TailLimit F) :
    SharpLeft F := by
  obtain ⟨_,_,_,hm,_,_⟩ := ext 1 zero_lt_one 1 zero_lt_one
  have hF : ∀ x : ℝ, μ.real {ω | A ω 0 ≤ x} = F x := by
    intro x
    simpa using hm 0 (by decide) x
  have mon : Monotone F := by
    intro a b hab
    rw [← hF a, ← hF b]
    refine measureReal_mono ?_
    exact fun _ hw => le_trans hw hab
  refine ⟨?_,mon,ht⟩
  intro a
  unfold TailLimit at ht
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (-a)).and
    (ht.eventually (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)))).exists
  have hn : F (-x) ≠ 0 := by
    intro hz
    simp [hz] at hx'
  have hnn : 0 ≤ F (-x) := by rw [← hF]; exact measureReal_nonneg
  exact lt_of_lt_of_le (lt_of_le_of_ne hnn (Ne.symm hn)) (mon (show -x ≤ a by linarith))

theorem data_rates (ext : LandscapeData μ A F) (ht : TailLimit F) :
    HasGridRates (fun s n => cdf μ A s n 0) :=
  fun _ hs => landscape_rate μ A (sharpLeft_of_marginal ext ht) ext hs

theorem scaledCost_of_rates_iff (ext : LandscapeData μ A F) (ht : TailLimit F) :
    ScaledCost μ A ↔ RiemannHypothesis :=
  all_costs_iff (data_rates ext ht)

theorem scaledCost_iff_runs (ext : LandscapeData μ A F) (ht : TailLimit F)
    {S : ℕ → ℕ} (hS : Tendsto S atTop atTop) :
    ScaledCost μ A ↔ ∀ d : ℝ, 0 < d → ∃ b : ℝ, 0 < b ∧ b < d ∧
      ∃ᶠ n in atTop, MomentRuns (S n) (b / ((S n : ℝ) - 1)) :=
  (scaledCost_of_rates_iff ext ht).trans (moment_runs_iff_RH hS).symm

theorem scaledCost_iff_capacity (ext : LandscapeData μ A F) (ht : TailLimit F) :
    ScaledCost μ A ↔ (⨆ K, normalizedLegalTailMeanCapacity K) = 1 := by
  rw [scaledCost_of_rates_iff ext ht, Volterra.NymanRange.capacity_eq_product,
    productSq_eq_one_iff_rh]

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.clears_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clears_iff
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.stable_of_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stable_of_above
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.coarse_of_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coarse_of_stable
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.necessary_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms necessary_cost
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.strict_cost_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_cost_iff
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.all_costs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_costs_iff
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.stable_costs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stable_costs_iff
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.sharpLeft_of_marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharpLeft_of_marginal
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.data_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms data_rates
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.scaledCost_of_rates_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaledCost_of_rates_iff
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.scaledCost_iff_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaledCost_iff_runs
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.scaledCost_iff_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaledCost_iff_capacity

end RiemannResearch.RH.Burnol.PrimeAiryGrid
