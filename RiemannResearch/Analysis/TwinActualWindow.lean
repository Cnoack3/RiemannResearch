/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinBlockCut
import RiemannResearch.Analysis.TwinOrdinateInterpolation
import RiemannResearch.Analysis.TwinKernelExcess
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# An actual-zero experiment on disjoint pairs

The site sets and the phase weights use only the candidate blocks and
actual ordinates. The mark certificate uses the site's own prime bit.
The recovered moment is the internal count. Positivity remains open.
-/
noncomputable section
open Filter Finset Real
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling

def pairReading (p : ℕ) (g w : ℝ) (hw : 0 < w) : Reading where
  sites := {p,p+2}
  gamma := g
  anchor := 2/(log ((p:ℝ)+2) - log p)
  weight := w
  row := 1
  other := 0
  before := primeBit
  after := fun _ => 0
  nonneg := hw.le
  win := fun _ => zero_lt_one
  cut := by
    intro s _
    by_cases h : s.Prime <;> simp [primeBit,h]

def actualSite (x : ℝ) (u : Reading) : Prop :=
  u.sites ⊆ window x ∧ 0 < u.weight ∧
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ u.gamma = ρ.im

theorem pairSite {x : ℝ} {p : ℕ} (hp : p ∈ pairStarts (window x))
    {T : ℝ} {g : ℂ} (hg : zeroBelow T g) {w : ℝ} (hw : 0 < w) :
    actualSite x (pairReading p g.im w hw) := by
  refine ⟨?_,hw,g,hg.1,hg.2.1,rfl⟩
  obtain ⟨ha,_,hb⟩ := mem_filter.mp hp
  intro s hs
  change s ∈ ({p,p+2} : Finset ℕ) at hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact ha
  · exact hb

theorem pair_edge_formula (p : ℕ) (g w : ℝ) (hw : 0 < w) (r s : ℕ) :
    (pairReading p g w hw).edgeCos r s =
      if (r = p ∨ r = p+2) ∧ (s = p ∨ s = p+2) then
        w * pairCos (log p) (log ((p:ℝ)+2)) g (log r) (log s) else 0 := by
  simp [Reading.edgeCos,Reading.angle,pairReading,pairCos]

def singleEdge (p r s : ℕ) : ℝ := if r = p ∧ s = p+2 then 1 else 0

theorem three_readings :
    ∀ᶠ x : ℝ in atTop, ∀ p ∈ pairStarts (window x), ∃ R : ℕ → Reading,
      (∀ i ∈ range 3, actualSite x (R i)) ∧
      ∀ r s : ℕ, (∑ i ∈ range 3, (R i).edgeCos r s) = singleEdge p r s := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (log_pair_scale.eventually actual_pair_edges)
  filter_upwards [eventually_ge_atTop M] with X hX
  intro p hp
  have hx : X < (p:ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  let u := log (p:ℝ)
  let v := log ((p:ℝ)+2)
  have he : v-u = 1/(1/(v-u)) := by simp [one_div]
  obtain ⟨g,h,k,hg,hh,hk,x,y,z,hx',hy,hz,_,hedge⟩ :=
    hM (p:ℝ) (hX.trans hx.le) u v he
  let R := fun i : ℕ => if i = 0 then pairReading p g.im x hx' else
    if i = 1 then pairReading p h.im y hy else pairReading p k.im z hz
  refine ⟨R,?_,?_⟩
  · intro i _
    unfold R
    split
    · exact pairSite hp hg hx'
    split
    · exact pairSite hp hh hy
    · exact pairSite hp hk hz
  intro r s
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  have h0 : R 0 = pairReading p g.im x hx' := rfl
  have h1 : R 1 = pairReading p h.im y hy := rfl
  have h2 : R 2 = pairReading p k.im z hz := rfl
  rw [h0,h1,h2,pair_edge_formula,pair_edge_formula,pair_edge_formula]
  dsimp only at hedge
  obtain ⟨huu,hvv,huv,hvu⟩ := hedge
  by_cases hm : (r = p ∨ r = p+2) ∧ (s = p ∨ s = p+2)
  · rw [if_pos hm,if_pos hm,if_pos hm]
    rcases hm with ⟨rfl|rfl,rfl|rfl⟩
    · simpa [singleEdge,u] using huu
    · simpa [singleEdge,u,v] using huv
    · simpa [singleEdge,u,v] using hvu
    · simpa [singleEdge,v] using hvv
  · have hn : ¬ (r = p ∧ s = p+2) := fun h' => hm ⟨Or.inl h'.1,Or.inr h'.2⟩
    simp [hm,singleEdge,hn]

/-- Flatten the pair index and the within-pair label into one natural number. -/
def packPair (a : ℕ × ℕ) := 3*a.1+a.2

theorem pack_sum (E : Finset ℕ) (R : ℕ → ℕ → Reading) (r s : ℕ) :
    (∑ i ∈ (E ×ˢ range 3).image packPair, (R (i/3) (i%3)).edgeCos r s) =
      ∑ p ∈ E, ∑ j ∈ range 3, (R p j).edgeCos r s := by
  have h (a : ℕ × ℕ) (ha : a ∈ E ×ˢ range 3) :
      packPair a / 3 = a.1 ∧ packPair a % 3 = a.2 := by
    have hb := mem_range.mp (mem_product.mp ha).2
    unfold packPair
    omega
  rw [sum_image,sum_product]
  · apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro j hj
    have he := h (p,j) (mem_product.mpr ⟨hp,hj⟩)
    rw [he.1,he.2]
  · intro a ha b hb he
    apply Prod.ext
    · rw [← (h a ha).1,← (h b hb).1,he]
    · rw [← (h a ha).2,← (h b hb).2,he]

/-- Existence in the unrestricted Reading interface, for every sufficiently
large window. No assumption on RH, simple zeros or positive twin counts. -/
theorem actual_window_experiment :
    ∀ᶠ x : ℝ in atTop, ∃ (b : Experiment) (labels : ℝ → Finset ℕ),
      (∀ i ∈ labels x, actualSite x (b x i)) ∧ oriented b labels x ∧
      cost x (readRow b labels x) = 0 ∧
      moment b labels x = ((pairStarts (primeRows x)).card : ℝ) := by
  classical
  filter_upwards [three_readings,eventually_ge_atTop (0:ℝ)] with x h hx
  let E := pairStarts (window x)
  let R := fun p : ℕ => if hp : p ∈ E then Classical.choose (h p hp)
    else fun _ : ℕ => pairReading 0 0 1 zero_lt_one
  have hR (p : ℕ) (hp : p ∈ E) : (∀ i ∈ range 3, actualSite x (R p i)) ∧
      ∀ r s : ℕ, (∑ i ∈ range 3, (R p i).edgeCos r s) = singleEdge p r s := by
    unfold R
    rw [dif_pos hp]
    exact Classical.choose_spec (h p hp)
  let b : Experiment := fun _ i => R (i/3) (i%3)
  let labels : ℝ → Finset ℕ := fun _ => (E ×ˢ range 3).image packPair
  have hs : ∀ i ∈ labels x, actualSite x (b x i) := by
    intro i hi
    obtain ⟨⟨p,j⟩,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hp',hj⟩ := mem_product.mp hp
    have hj' : j < 3 := mem_range.mp hj
    change actualSite x (R ((3*p+j)/3) ((3*p+j)%3))
    rw [show (3*p+j)/3 = p by omega,show (3*p+j)%3 = j by omega]
    exact (hR p hp').1 j hj
  have ho : oriented b labels x := by
    intro r hr s hs'
    change (∑ i ∈ (E ×ˢ range 3).image packPair, (R (i/3) (i%3)).edgeCos r s) = _
    rw [pack_sum]
    refine Eq.trans (sum_congr rfl (fun p hp => (hR p hp).2 r s)) ?_
    by_cases hsr : s = r+2
    · subst s
      have hm : r ∈ E ↔ r % 6 = 5 := by
        simp [E,pairStarts,(mem_filter.mp hr).1,hs']
      have he (p : ℕ) : singleEdge p r (r+2) = if r = p then 1 else 0 := by
        simp [singleEdge]
      simp_rw [he]
      simp [hm]
    · have he (p : ℕ) : singleEdge p r s = 0 := by
        unfold singleEdge
        exact if_neg fun hh => hsr (by rw [hh.1,hh.2])
      simp [he,hsr]
  exact ⟨b,labels,hs,ho,oriented_recovery b labels hx (fun i hi => (hs i hi).1) ho⟩

theorem oriented_screened_zero {x : ℝ} {b : Experiment} {labels : ℝ → Finset ℕ}
    (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x) (ho : oriented b labels x)
    (f : ℕ → ℕ → ℝ) (a : ℝ) :
    cost x (screened (readRow b labels x) f a) = 0 := by
  obtain ⟨S,hs,_,_,_,_,he⟩ := screened_witness b labels hw f a
  have hl : 0 ≤ clipLoss (readRow b labels x) S :=
    sum_nonneg fun _ _ => le_max_right _ _
  have hn : (∑ s ∈ primeRows x, columnScore b labels x S s) ≤ 0 :=
    sum_nonpos fun s h => sum_nonpos fun p hp =>
      oriented_nonpos b labels ho (mem_filter.mp (hs hp)).1 (mem_filter.mp h).1
  exact le_antisymm ((le_add_of_nonneg_right hl).trans (he.le.trans hn))
    (sum_nonneg fun _ _ => le_max_right _ _)

#print axioms oriented_screened_zero
#print axioms three_readings
#print axioms actual_window_experiment

end RiemannResearch.Analysis.OneOrdinate
