import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwinEndpointMasks
import RiemannResearch.Analysis.TwinEndpointOrdinate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Image
import RiemannResearch.RH.ParetoPrimePair
import RiemannResearch.RH.ParetoTwinQuotient
import RiemannResearch.RH.ParetoTwinDeterminant
import RiemannResearch.RH.MobiusCoefficientStabilization
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-!
# Complementary deletions in the Pareto prime span

Source: user-provided comparison of masking the start or the end of a
twin, following Pareto Prime Atoms and Fredholm Holes, p. 5.
For arbitrary prime sets the omitted classes are linearly independent,
even for infinite masks. The finite-dimensional converse uses finite
deletion only, with no infinite expansion in the atom family.
-/

namespace RiemannResearch.RH.ParetoTwinQuotient
noncomputable section

open Pareto.CoefficientStabilization Filter
open scoped Topology

def masked (S : Set ℕ) : Submodule ℝ V :=
  (Submodule.span ℝ (atom '' {p : ℕ | p.Prime ∧ p ∉ S})).topologicalClosure.comap V.subtype

theorem mask_vanish {S : Set ℕ} {p : ℕ} (hp : p.Prime) (hin : p ∈ S)
    {x : V} (hx : x ∈ masked S) : coefficientCLM p x.val = 0 := by
  have h : (Submodule.span ℝ (atom '' {q : ℕ | q.Prime ∧ q ∉ S})).topologicalClosure ≤
      (coefficientCLM p).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (coefficientCLM p).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    change q.Prime ∧ q ∉ S at hq
    change coefficientCLM p (atom q) = 0
    rw [actual_coordinate p hp.one_lt q hq.1, if_neg (show p ≠ q from fun e => hq.2 (e ▸ hin))]
  exact h hx

theorem mask_independent {S : Set ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    LinearIndependent ℝ (fun i : S => (masked S).mkQ (gen i.val (hs _ i.property))) := by
  classical
  apply linearIndependent_iff'.2
  intro u c hc i hi
  let g : S → V := fun j => gen j.val (hs _ j.property)
  have hx : (∑ j ∈ u, c j • g j) ∈ masked S := by
    rw [← Submodule.ker_mkQ (masked S), LinearMap.mem_ker, map_sum]
    simp only [map_smul]
    exact hc
  let L := (coefficientCLM i.val).comp V.subtypeL
  have he : L (∑ j ∈ u, c j • g j) = 0 := mask_vanish (hs _ i.property) i.property hx
  have hbi (j : S) : L (g j) = if i = j then 1 else 0 := by
    change coefficientCLM i.val (atom j.val) = _
    rw [actual_coordinate _ (hs _ i.property).one_lt _ (hs _ j.property)]
    by_cases hij : i = j
    · subst j
      simp
    rw [if_neg (fun he => hij (Subtype.ext he)), if_neg hij]
  simpa [map_sum, map_smul, hbi, hi] using he

theorem masked_finite_iff {S : Set ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    FiniteDimensional ℝ (V ⧸ masked S) ↔ S.Finite := by
  constructor
  · intro h
    exact (mask_independent hs).finite
  · intro h
    have he : masked S = deleted atom h.toFinset := by
      change masked S = masked (↑h.toFinset : Set ℕ)
      rw [Set.Finite.coe_toFinset]
    rw [he, ← labelMap_ker atom coefficientCLM actual_coordinate h.toFinset]
    let e := (labelMap atom coefficientCLM h.toFinset).quotKerEquivOfSurjective
      (labelMap_surjective atom coefficientCLM actual_coordinate h.toFinset)
    exact FiniteDimensional.of_injective e.toLinearMap e.injective

def twinLabels (d : ℕ) : Set ℕ :=
  {n | ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ n = p + d}

theorem gap_iff_infinite_mask {d : ℕ} (hd : d = 0 ∨ d = 2) :
    Tendsto gap atTop (𝓝 0) ↔ ¬ FiniteDimensional ℝ (V ⧸ masked (twinLabels d)) := by
  have hp : ∀ n ∈ twinLabels d, Nat.Prime n := by
    rintro n ⟨p,h₁,h₂,rfl⟩
    rcases hd with rfl | rfl
    · exact h₁
    · exact h₂
  rw [gap_zero_iff, masked_finite_iff hp]
  constructor
  · intro ht hf
    obtain ⟨N,hN⟩ := Set.Finite.bddAbove hf
    obtain ⟨p,hgt,h₁,h₂⟩ := ht N
    have hh : p + d ≤ N := hN (show p + d ∈ twinLabels d from ⟨p,h₁,h₂,rfl⟩)
    omega
  · intro h N
    obtain ⟨n,⟨p,h₁,h₂,hp'⟩,hn⟩ := Set.Infinite.exists_gt h (N + d)
    exact ⟨p, by omega, h₁, h₂⟩


open RiemannResearch.Analysis.TwinEndpointMasks

theorem retained_start (n : ℕ) : A n = 1 ↔ n.Prime ∧ n ∉ twinLabels 0 := by
  rw [A_support]
  split
  next h =>
    refine iff_of_true rfl ⟨h.1, ?_⟩
    rintro ⟨p,hp,hq,rfl⟩
    exact h.2 hq
  next h =>
    refine iff_of_false zero_ne_one ?_
    rintro ⟨hp,hr⟩
    exact h ⟨hp,fun hq => hr ⟨n,hp,hq,rfl⟩⟩

theorem retained_end (n : ℕ) : B n = 1 ↔ n.Prime ∧ n ∉ twinLabels 2 := by
  rw [B_support]
  split
  next h =>
    refine iff_of_true rfl ⟨h.1, ?_⟩
    rintro ⟨p,hp,hq,rfl⟩
    exact h.2 (by rwa [Nat.add_sub_cancel])
  next h =>
    refine iff_of_false zero_ne_one ?_
    rintro ⟨hp,hr⟩
    have he := Nat.sub_add_cancel hp.two_le
    exact h ⟨hp, fun hm => hr ⟨n - 2,hm,by rwa [he],he.symm⟩⟩

theorem overlap_labels : twinLabels 0 ∩ twinLabels 2 = ({5} : Set ℕ) := by
  ext n
  constructor
  · rintro ⟨⟨p,hp,hp',ep⟩,⟨q,hq,hq',eq⟩⟩
    change n = 5
    have he : q + 2 = p := by omega
    have hq₂ := hq.two_le
    by_cases h : 3 < q
    · have hl := (residue h hq hq').2
      have hr := (residue (by omega : 3 < p) hp hp').1
      omega
    have h2 : q ≠ 2 := by
      intro htwo
      subst q
      norm_num at hq'
    omega
  · intro hn
    change n = 5 at hn
    subst n
    exact ⟨⟨5, by decide, by decide, rfl⟩, ⟨3, by decide, by decide, rfl⟩⟩

/-- Generators available in at least one of the two dictionaries. -/
def combined : Submodule ℝ V :=
  (Submodule.span ℝ (atom '' ({p : ℕ | p.Prime ∧ p ∉ twinLabels 0} ∪
    {p : ℕ | p.Prime ∧ p ∉ twinLabels 2}))).topologicalClosure.comap V.subtype

theorem combined_eq : combined = deleted atom {5} := by
  have he : {p : ℕ | p.Prime ∧ p ∉ twinLabels 0} ∪
      {p : ℕ | p.Prime ∧ p ∉ twinLabels 2} =
      {p : ℕ | p.Prime ∧ p ∉ ({5} : Finset ℕ)} := by
    ext p
    have hi : (p ∈ twinLabels 0 ∧ p ∈ twinLabels 2) ↔ p = 5 := by
      rw [← Set.mem_inter_iff, overlap_labels, Set.mem_singleton_iff]
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_singleton]
    tauto
  unfold combined
  rw [he]
  rfl

theorem combined_codim : Module.finrank ℝ (V ⧸ combined) = 1 := by
  rw [combined_eq, prime_quotient_dim]
  decide

theorem deleted_iff (s : Finset ℕ) (x : V) :
    x ∈ deleted atom s ↔ ∀ i ∈ s, Nat.Prime i → coefficientCLM i x.val = 0 := by
  rw [← labelMap_ker atom coefficientCLM actual_coordinate s, LinearMap.mem_ker]
  constructor
  · intro h i hi hp
    exact congrFun h ⟨i, Finset.mem_filter.mpr ⟨hi,hp⟩⟩
  · intro h
    funext i
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp i.property
    exact h _ hi hp

theorem deleted_inf (s t : Finset ℕ) :
    deleted atom s ⊓ deleted atom t = deleted atom (s ∪ t) := by
  ext x
  rw [Submodule.mem_inf, deleted_iff, deleted_iff, deleted_iff]
  constructor
  · rintro ⟨hs,ht⟩ i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hs i h
    · exact ht i h
  · intro h
    exact ⟨fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)),
      fun i hi => h i (Finset.mem_union.mpr (Or.inr hi))⟩

open RiemannResearch.Analysis

/-- The labels deleted strictly below N, with d = 0 for starts and d = 2 for ends. -/
def windowLabels (N d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun n => n ∈ twinLabels d)

theorem window_mem {n N d : ℕ} :
    n ∈ windowLabels N d ↔ n < N ∧ n ∈ twinLabels d := by
  classical
  rw [windowLabels, Finset.mem_filter, Finset.mem_range]

theorem window_prime {n N d : ℕ} (hd : d = 0 ∨ d = 2)
    (hn : n ∈ windowLabels N d) : n.Prime := by
  obtain ⟨p,hp,hq,rfl⟩ := (window_mem.mp hn).2
  rcases hd with rfl | rfl
  · exact hp
  · exact hq

theorem starts_card (N : ℕ) :
    (windowLabels N 0).card = CalibratedTwins.count (Finset.range N) := by
  unfold CalibratedTwins.count
  congr 1
  ext n
  rw [window_mem, Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,hp,hq,rfl⟩
    exact ⟨hp,hq⟩
  · rintro ⟨hp,hq⟩
    exact ⟨n,hp,hq,rfl⟩

theorem ends_shift (N : ℕ) :
    windowLabels (N + 2) 2 = (windowLabels N 0).image (fun p => p + 2) := by
  ext n
  rw [window_mem, Finset.mem_image]
  constructor
  · rintro ⟨hn,p,hp,hq,rfl⟩
    exact ⟨p,window_mem.mpr ⟨by omega,p,hp,hq,rfl⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hl,q,hq,hq',he⟩ := window_mem.mp hp
    exact ⟨by omega,q,hq,hq',by omega⟩

theorem ends_card (N : ℕ) :
    (windowLabels (N + 2) 2).card = CalibratedTwins.count (Finset.range N) := by
  rw [ends_shift, Finset.card_image_of_injective _ (by intro i j hij; exact Nat.add_right_cancel hij), starts_card]

theorem window_overlap {N : ℕ} (h : 6 ≤ N) :
    windowLabels N 0 ∩ windowLabels N 2 = ({5} : Finset ℕ) := by
  ext n
  rw [Finset.mem_inter, window_mem, window_mem, Finset.mem_singleton]
  have he : (n ∈ twinLabels 0 ∧ n ∈ twinLabels 2) ↔ n = 5 := by
    rw [← Set.mem_inter_iff, overlap_labels, Set.mem_singleton_iff]
  constructor
  · exact fun a => he.mp ⟨a.1.2,a.2.2⟩
  · intro hn
    exact ⟨⟨by omega,(he.mpr hn).1⟩,by omega,(he.mpr hn).2⟩

/-- Retain the directions present after each deletion separately, then intersect. -/
def common (N : ℕ) : Submodule ℝ V :=
  deleted atom (windowLabels N 0) ⊓ deleted atom (windowLabels N 2)

theorem common_codim {N : ℕ} (h : 4 ≤ N) :
    Module.finrank ℝ (V ⧸ common (N + 2)) + 1 =
      CalibratedTwins.count (Finset.range (N + 2)) + CalibratedTwins.count (Finset.range N) := by
  rw [common, deleted_inf, prime_quotient_dim]
  have hu : Finset.filter Nat.Prime (windowLabels (N + 2) 0 ∪ windowLabels (N + 2) 2) =
      windowLabels (N + 2) 0 ∪ windowLabels (N + 2) 2 := by
    apply Finset.filter_true_of_mem
    intro i hi
    rcases Finset.mem_union.mp hi with hs | he
    · exact window_prime (Or.inl rfl) hs
    · exact window_prime (Or.inr rfl) he
  have hcard := Finset.card_union_add_card_inter (windowLabels (N + 2) 0)
    (windowLabels (N + 2) 2)
  rw [window_overlap (by omega), Finset.card_singleton, starts_card, ends_card] at hcard
  rw [hu]
  exact hcard

theorem contrast_rank {N : ℕ} (h : 4 ≤ N) :
    contrast (N + 2) + 2 = (Module.finrank ℝ (V ⧸ common (N + 2)) : ℝ) := by
  rw [contrast_eq h, total_eq, total_eq]
  have hr := congrArg (fun m : ℕ => (m : ℝ)) (common_codim h)
  simp only [Nat.cast_add, Nat.cast_one] at hr
  linarith only [hr]

theorem quadratic_rank_limit {N : ℕ} (h : 4 ≤ N) :
    Tendsto (fun T => quadratic (N + 2) T + 2) atTop
      (𝓝 (Module.finrank ℝ (V ⧸ common (N + 2)) : ℝ)) := by
  rw [← contrast_rank h]
  exact (quadratic_limit (N + 2)).add_const 2

theorem gap_iff_contrast :
    Tendsto gap atTop (𝓝 0) ↔ Tendsto contrast atTop atTop :=
  gap_zero_iff.trans contrast_top_iff.symm

theorem gap_iff_quadratic :
    Tendsto gap atTop (𝓝 0) ↔
      ∀ b : ℝ, ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℝ in atTop, b < quadratic N T :=
  gap_zero_iff.trans quadratic_iff.symm

end
end RiemannResearch.RH.ParetoTwinQuotient

run_cmd do
  for decl in [``RiemannResearch.RH.ParetoTwinQuotient.mask_vanish,
      ``RiemannResearch.RH.ParetoTwinQuotient.mask_independent,
      ``RiemannResearch.RH.ParetoTwinQuotient.masked_finite_iff,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_iff_infinite_mask,
      ``RiemannResearch.RH.ParetoTwinQuotient.retained_start,
      ``RiemannResearch.RH.ParetoTwinQuotient.retained_end,
      ``RiemannResearch.RH.ParetoTwinQuotient.overlap_labels,
      ``RiemannResearch.RH.ParetoTwinQuotient.combined_eq,
      ``RiemannResearch.RH.ParetoTwinQuotient.combined_codim,
      ``RiemannResearch.RH.ParetoTwinQuotient.deleted_iff,
      ``RiemannResearch.RH.ParetoTwinQuotient.deleted_inf,
      ``RiemannResearch.RH.ParetoTwinQuotient.window_mem,
      ``RiemannResearch.RH.ParetoTwinQuotient.window_prime,
      ``RiemannResearch.RH.ParetoTwinQuotient.starts_card,
      ``RiemannResearch.RH.ParetoTwinQuotient.ends_shift,
      ``RiemannResearch.RH.ParetoTwinQuotient.ends_card,
      ``RiemannResearch.RH.ParetoTwinQuotient.window_overlap,
      ``RiemannResearch.RH.ParetoTwinQuotient.common_codim,
      ``RiemannResearch.RH.ParetoTwinQuotient.contrast_rank,
      ``RiemannResearch.RH.ParetoTwinQuotient.quadratic_rank_limit,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_iff_contrast,
      ``RiemannResearch.RH.ParetoTwinQuotient.gap_iff_quadratic] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
