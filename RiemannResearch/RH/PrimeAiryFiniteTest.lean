import RiemannResearch.RH.PrimeAiryBrownianLimit
import RiemannResearch.RH.PrimeAiryThreshold

/-!
# Tests using the finite-rank probabilities themselves

A failure along arbitrarily large ranks has a convergent subsequence of
probabilities. Its limit violates the strict barrier test. Selecting one
such witness per mesh removes the cluster arrays from the final criterion.
Rank is sent to infinity inside the mesh limit, which is inside the center
limit. This argument supplies no uniform diagonal speed.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
open RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open RiemannResearch.RH.Burnol RiemannResearch.RH.Pareto.PrimePowerSchur
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

def price (ε : ℝ) (s n : ℕ) := Real.exp (-((ε / (s : ℝ)^3) * (Real.sqrt n)^3))

def FiniteStable (ε : ℝ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ r : ℕ in atTop, price ε s n < finiteCDF s n r

def FiniteCoarse (ε : ℝ) : Prop :=
  ∀ M : ℕ, ∃ s ≥ M, 3 ≤ s ∧ ∃ᶠ n in atTop,
    ∃ᶠ r in atTop, price ε s n < finiteCDF s n r

private theorem witness (s n : ℕ) (S : Set ℝ) (hs : IsClosed S) :
    ∃ p, GridCluster s n p ∧ ((∃ᶠ r in atTop, finiteCDF s n r ∈ S) → p ∈ S) := by
  by_cases hp : ∃ᶠ r in atTop, finiteCDF s n r ∈ S
  · obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop hp
    obtain ⟨p,_,ψ,hψ,hu⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).tendsto_subseq
      (x := finiteCDF s n ∘ φ) (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    exact ⟨p, ⟨φ ∘ ψ, hφ.comp hψ, hu⟩, fun _ =>
      hs.mem_of_tendsto hu (Eventually.of_forall fun k => he (ψ k))⟩
  · obtain ⟨p,_,h⟩ := exists_grid_cluster s n
    exact ⟨p,h,fun h' => (hp h').elim⟩

theorem coarse_of_finite_stable {ε : ℝ} (h : FiniteStable ε) : FiniteCoarse ε := by
  intro M
  obtain ⟨s,hs,hm,h3⟩ := (h.and ((eventually_ge_atTop M).and
    (eventually_ge_atTop 3))).exists
  exact ⟨s,hm,h3,(hs.mono fun _ h' => h'.frequently).frequently⟩

variable {F : ℝ → ℝ}

/-- Every sufficiently large center, then mesh, then rank. -/
theorem finite_stable_of_rh (h : OnePoint F) (hf : Continuous F) (ht : TailLimit F)
    (hr : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) : FiniteStable ε := by
  choose p hp using fun s n => witness s n (Iic (price ε s n)) isClosed_Iic
  have ht' := (stable_costs_iff (cluster_rates h hf ht (fun s n => (hp s n).1))).mpr hr ε he
  unfold StableTest at ht'
  filter_upwards [ht'] with s hs
  filter_upwards [hs] with n hn
  by_contra hb
  have hh : ∃ᶠ r in atTop, finiteCDF s n r ∈ Iic (price ε s n) := by
    intro h'
    exact hb (h'.mono fun _ hr' => lt_of_not_ge hr')
  exact (not_le_of_gt hn) ((hp s n).2 hh)

private theorem price_strict {s n : ℕ} (hs : 3 ≤ s) (hn : 0 < n) {a b : ℝ} (h : a < b) :
    price b s n < price a s n := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right h (by positivity)) (by positivity)))

theorem finite_coarse_iff (h : OnePoint F) (hf : Continuous F) (ht : TailLimit F) :
    (∀ ε : ℝ, 0 < ε → FiniteCoarse ε) ↔ RiemannHypothesis := by
  refine ⟨?_, fun hr _ he => coarse_of_finite_stable (finite_stable_of_rh h hf ht hr he)⟩
  intro hc
  by_contra hnR
  have hpos := lt_of_le_of_ne maximalDisplacement_nonneg
    (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hnR))
  let ε := maximalDisplacement^3 / 24
  have he : 0 < ε := by unfold ε; positivity
  choose p hp using fun s n => witness s n (Ici (price (ε / 2) s n)) isClosed_Ici
  have hcost := necessary_cost (cluster_rates h hf ht (fun s n => (hp s n).1)) (ε := ε)
  suffices hh : CoarseTest p ε by
    have hb := hcost hh
    unfold ε at hb
    linarith only [hb, pow_pos hpos 3]
  intro M
  obtain ⟨s,hm,hs,hn⟩ := hc (ε/2) (by positivity) M
  refine ⟨s,hm,hs,?_⟩
  refine (hn.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro n ⟨hr,hn'⟩
  exact (price_strict hs hn' (half_lt_self he)).trans_le
    ((hp s n).2 (hr.mono fun _ h' => h'.le))

theorem finite_stable_iff (h : OnePoint F) (hf : Continuous F) (ht : TailLimit F) :
    (∀ ε : ℝ, 0 < ε → FiniteStable ε) ↔ RiemannHypothesis :=
  ⟨fun hs => (finite_coarse_iff h hf ht).mp fun ε he => coarse_of_finite_stable (hs ε he),
    fun hr _ he => finite_stable_of_rh h hf ht hr he⟩

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.finite_coarse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_coarse_iff
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.finite_stable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_stable_iff
end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
