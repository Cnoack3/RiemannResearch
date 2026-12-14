import RiemannResearch.Analysis.RunDensityContrast
import RiemannResearch.Analysis.RunSingleMass
import RiemannResearch.Analysis.RunPairContrast
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A fixed reference cutoff detects a closed strip

The two tests can even be combined by taking their union. If the strip
fails, all sufficiently large passes belong to the common exceptional
set. On the strip both tests succeed at every admissible upper slope,
including when the displacement equals the cutoff exactly.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- The two prime-only criteria can differ away from the common
exceptional slopes only at the exact modal boundary. -/
def contrastDisagreement (B j : ℕ) : Prop :=
  ¬ (densityContrastPass B j ↔ singleContrastPass B j)

theorem contrastDisagreement.boundary {B j : ℕ} (h : contrastDisagreement B j)
    (hn : ¬ leaderException j) :
    max B 4 < j ∧ slopeRate j = contrastAllowance (max B 4) j := by
  have ho : densityContrastPass B j ∨ singleContrastPass B j := by
    by_contra! hb
    exact h ⟨fun hd => (hb.1 hd).elim,fun hs => (hb.2 hs).elim⟩
  have hj : max B 4 < j := by
    rcases ho with ⟨i,_,_,hi,h4,hij,_⟩ | ⟨i,_,_,hi,h4,hij,_⟩ <;> omega
  refine ⟨hj,le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · exact fun hgt => hn (contrastPass_leaderException hgt ho)
  · intro hlt
    obtain ⟨hd,hs⟩ := contrastPass_of_rate hj hlt
    exact h ⟨fun _ => hs,fun _ => hd⟩

theorem contrastDisagreement.unique {B j l : ℕ} (hj : contrastDisagreement B j)
    (hl : contrastDisagreement B l) (hn : ¬ leaderException j)
    (hn' : ¬ leaderException l) : j = l := by
  have impossible (a b : ℕ) (ha : contrastDisagreement B a) (hb : contrastDisagreement B b)
      (hna : ¬ leaderException a) (hnb : ¬ leaderException b) (hab : a < b) : False := by
    obtain ⟨hia,ea⟩ := ha.boundary hna
    obtain ⟨_,eb⟩ := hb.boundary hnb
    have h4 : 4 ≤ max B 4 := le_max_right _ _
    have hp := (contrastAllowance_pos h4 hia).trans_eq ea.symm
    have he : contrastAllowance a b < slopeRate b - slopeRate a :=
      slopeRate_secant_floor (h4.trans hia.le) hab hp
    have hi : 0 < max B 4 := by omega
    have ha' := hi.trans hia
    have hb' := ha'.trans hab
    rw [ea,eb,contrastAllowance_eq ha' hb',contrastAllowance_eq hi ha',
      contrastAllowance_eq hi hb'] at he
    linarith
  rcases lt_trichotomy j l with h|h|h
  · exact (impossible j l hj hl hn hn' h).elim
  · exact h
  · exact (impossible l j hl hj hn' hn h).elim

/-- A bound independent of both B and the truncation J for the weight
of the symmetric difference of the two arithmetic tests. -/
theorem contrastDisagreement_mass :
    ∃ C : ℝ, ∀ B J, slopeMass (contrastDisagreement B) (1/2) J ≤ C := by
  classical
  obtain ⟨C,hC⟩ := leaderException_mass
  refine ⟨C+1,fun B J => ?_⟩
  let S := (Finset.Icc 4 J).filter (contrastDisagreement B)
  let T := S.filter (fun j => ¬ leaderException j)
  have hc : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',hna⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',hnb⟩ := Finset.mem_filter.mp hb
    exact contrastDisagreement.unique (Finset.mem_filter.mp ha').2
      (Finset.mem_filter.mp hb').2 hna hnb
  refine le_trans ?_ (add_le_add (hC J) le_rfl)
  unfold slopeMass
  rw [← Finset.sum_filter_add_sum_filter_not S leaderException]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hj',he⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj').1,he⟩
  · refine le_trans (b := ∑ _j ∈ T, (1 : ℝ)) ?_ ?_
    · apply Finset.sum_le_sum
      intro j hj
      have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1
      have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      exact div_le_self zero_le_one (Real.one_le_rpow h1 (by norm_num))
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc

/-- A finite initial segment does not change the exceptional-mass bound. -/
theorem slopeMass_bound_of_eventually_leaderException {P : ℕ → Prop}
    (h : ∀ᶠ j : ℕ in atTop, P j → leaderException j) :
    ∃ C : ℝ, ∀ J, slopeMass P (1/2) J ≤ C := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨C,hC⟩ := leaderException_mass
  refine ⟨slopeMass P (1/2) N + C, fun J => ?_⟩
  refine le_trans ?_ (add_le_add le_rfl (hC J))
  unfold slopeMass
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 4 J).filter P) (fun j => j ≤ N)]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hj',hu⟩ := Finset.mem_filter.mp hj
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,hu⟩,hp⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro j hj
    obtain ⟨hj',hu⟩ := Finset.mem_filter.mp hj
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hj'
    exact Finset.mem_filter.mpr ⟨hi,hN j (by omega) hp⟩

theorem contrastPass_eventually_exception {B : ℕ}
    (hd : (1012174 / 10000) / ((max B 4 : ℕ) : ℝ) < maximalDisplacement) :
    ∀ᶠ j : ℕ in atTop, densityContrastPass B j ∨ singleContrastPass B j →
      leaderException j := by
  filter_upwards [slopeRate_tendsto.eventually_const_lt hd,
    eventually_gt_atTop (0 : ℕ)] with j hj hpos
  apply contrastPass_leaderException
  rw [contrastAllowance_eq (by omega : 0 < max B 4) hpos]
  exact (sub_le_self _ (by positivity)).trans_lt hj

/-- Any rule between requiring both observations and allowing either one
has the same fixed-cutoff mass criterion. -/
theorem contrastMass_strip {B : ℕ} {P : ℕ → Prop}
    (h₁ : ∀ j, densityContrastPass B j ∧ singleContrastPass B j → P j)
    (h₂ : ∀ j, P j → densityContrastPass B j ∨ singleContrastPass B j) :
    (∀ C : ℝ, ∃ J, C < slopeMass P (1/2) J) ↔
      maximalDisplacement ≤ (1012174 / 10000) / ((max B 4 : ℕ) : ℝ) := by
  constructor
  · intro h
    by_contra! hd
    have hu : ∀ᶠ j : ℕ in atTop, P j → leaderException j := by
      filter_upwards [contrastPass_eventually_exception hd] with j hj
      exact fun hp => hj (h₂ j hp)
    obtain ⟨C,hC⟩ := slopeMass_bound_of_eventually_leaderException hu
    obtain ⟨J,hJ⟩ := h C
    exact hJ.not_ge (hC J)
  · intro hd
    apply slopeMass_unbounded_of_eventually (by norm_num) le_rfl
    filter_upwards [eventually_gt_atTop (max B 4)] with j hj
    exact h₁ j (contrastPass_of_strip hj hd)

theorem densityContrastMass_iff_strip (B : ℕ) :
    (∀ C : ℝ, ∃ J, C < slopeMass (densityContrastPass B) (1/2) J) ↔
      maximalDisplacement ≤ (1012174 / 10000) / ((max B 4 : ℕ) : ℝ) :=
  contrastMass_strip (B := B) (fun _ h => h.1) (fun _ h => Or.inl h)

theorem singleContrastMass_iff_strip (B : ℕ) :
    (∀ C : ℝ, ∃ J, C < slopeMass (singleContrastPass B) (1/2) J) ↔
      maximalDisplacement ≤ (1012174 / 10000) / ((max B 4 : ℕ) : ℝ) :=
  contrastMass_strip (B := B) (fun _ h => h.2) (fun _ h => Or.inr h)

theorem densityContrastMass_iff_RH :
    (∀ B : ℕ, ∀ C : ℝ, ∃ J, C < slopeMass (densityContrastPass B) (1/2) J) ↔
      RiemannHypothesis :=
  (forall_congr' fun B => (densityContrastMass_iff_strip B).trans
    (singleContrastMass_iff_strip B).symm).trans singleContrastMass_iff_RH

#print axioms contrastDisagreement.unique
#print axioms contrastDisagreement_mass
#print axioms contrastMass_strip
#print axioms densityContrastMass_iff_strip
#print axioms singleContrastMass_iff_strip
#print axioms densityContrastMass_iff_RH
end RiemannResearch.Analysis.PrimeRuns
