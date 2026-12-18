import RiemannResearch.Analysis.GramDeletion
import RiemannResearch.Analysis.VandermondeParity
import RiemannResearch.Analysis.SignedAndreief
import RiemannResearch.RH.ParetoSineDistinct
import RiemannResearch.RH.ParetoGramParity
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Data.Finset.Sort

/-! # Vandermonde and Gram parity on actual zeta blocks

Source: user discussion of the modulo-two sign observable. RH and
simplicity enter at the count-to-ordinate step. The residue cutoff
eventuality below concerns one fixed finite configuration.
-/

noncomputable section
open Matrix Finset Zeta23 Zeta23.RvM
open RiemannResearch.Analysis.VandermondeParity
namespace RiemannResearch.RH.Pareto

/-- Distinct ordinates of nontrivial zeros in the larger observation window. -/
def ordinates (L U : ℝ) : Finset ℝ :=
  ((zerosIn_finite L U).toFinset.image Complex.im)

theorem mem_ordinates {L U x : ℝ} :
    x ∈ ordinates L U ↔ ∃ ρ ∈ zerosIn L U, ρ.im = x := by
  simp [ordinates]

/-- No sampling assumption. RH makes the projection to the imaginary part
injective, and simplicity removes the multiplicity weights. -/
theorem actual_card (rh : RiemannHypothesis)
    (hs : ∀ ρ, IsNontrivialZero ρ → zeroMult ρ = 1)
    {L U a b : ℝ} (hl : L ≤ a) (hu : b ≤ U) :
    ((ordinates L U).filter (fun x => a < x ∧ x ≤ b)).card = Ncount a b := by
  classical
  have he : (ordinates L U).filter (fun x => a < x ∧ x ≤ b) = ordinates a b := by
    ext x
    rw [mem_filter, mem_ordinates, mem_ordinates]
    constructor
    · rintro ⟨⟨ρ, hρ, rfl⟩, hx⟩
      exact ⟨ρ, ⟨hρ.1, hx⟩, rfl⟩
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨⟨ρ, ⟨hρ.1, hl.trans_lt hρ.2.1, hρ.2.2.trans hu⟩, rfl⟩, hρ.2⟩
  have hi : Set.InjOn Complex.im ↑(zerosIn_finite a b).toFinset := by
    intro ρ hρ τ hτ h
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hρ hτ
    exact Complex.ext ((RH_implies_on_line rh hρ.1).trans
      (RH_implies_on_line rh hτ.1).symm) h
  rw [he, ordinates, card_image_of_injOn hi, Ncount,
    finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b)]
  exact (calc
    _ = ∑ _ρ ∈ (zerosIn_finite a b).toFinset, 1 := by simp
    _ = _ := Finset.sum_congr rfl fun ρ hρ =>
      (hs ρ ((Set.Finite.mem_toFinset _).mp hρ).1).symm)

theorem ordered_ne {L U y : ℝ} (h : GoodHeight y) (j : Fin (ordinates L U).card) :
    ordered (ordinates L U) j ≠ y := by
  obtain ⟨ρ, hρ, he⟩ := mem_ordinates.mp (show ordered (ordinates L U) j ∈ ordinates L U from
    orderEmbOfFin_mem _ _ _)
  rw [← he]
  exact h ρ hρ.1

/-- The signed determinant actually uses the ordered zeta ordinates.
The outer window may extend beyond all of the test intervals. -/
theorem twoSign_vandermonde (rh : RiemannHypothesis)
    (hs : ∀ ρ, IsNontrivialZero ρ → zeroMult ρ = 1)
    {L U : ℝ} {m : ℕ} {A : Fin (m * 2) → ℝ}
    (ha : StrictMono A) (hg : ∀ i, GoodHeight (A i))
    (hw : ∀ i, 1 ≤ leftEnd A i ∧ L ≤ leftEnd A i ∧ rightEnd A i ≤ U) :
    (∏ i, twoSign (leftEnd A i) (rightEnd A i)) =
      Real.sign (vandermonde (Fin.append A (ordered (ordinates L U)))).det := by
  have hx : StrictMono (ordered (ordinates L U)) :=
    ((ordinates L U).orderEmbOfFin rfl).strictMono
  have hne (j : Fin (ordinates L U).card) (i) : ordered (ordinates L U) j ≠ A i :=
    ordered_ne (hg i) j
  rw [sign_append ha hx hne, twoSign_joint univ (leftEnd A) (rightEnd A)
    (fun i _ => ⟨(hw i).1, ends_lt ha i, hg _, hg _⟩)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [ordered_card, actual_card rh hs (hw i).2.1 (hw i).2.2]

open ResidueMellin Filter
open scoped Matrix

/-- The actual list may be unfolded by any injective chart. For each fixed
block the unrestricted residue Gram eventually has full rank. Once it does,
the normalized determinant is constant in the auxiliary cutoff. -/
theorem twoSign_residue_ratio (rh : RiemannHypothesis)
    (hs : ∀ ρ, IsNontrivialZero ρ → zeroMult ρ = 1)
    {L U : ℝ} {m : ℕ} {A : Fin (m * 2) → ℝ}
    (ha : StrictMono A) (hg : ∀ i, GoodHeight (A i))
    (hw : ∀ i, 1 ≤ leftEnd A i ∧ L ≤ leftEnd A i ∧ rightEnd A i ≤ U)
    (c : ℝ) (g : ℝ → ℝ) (hin : Function.Injective g) :
    let X := ordered (ordinates L U)
    let z := g ∘ X
    ∀ᶠ k : ℕ in atTop,
      let B := sample (centeredGram k c) z z
      B.det ≠ 0 ∧
      (B * diagonal (fun j => (weight A (X j) : ℂ)) * Bᴴ).det / (B * Bᴴ).det =
        ((∏ i, twoSign (leftEnd A i) (rightEnd A i) : ℝ) : ℂ) := by
  intro X z
  have hx : StrictMono X := ((ordinates L U).orderEmbOfFin rfl).strictMono
  have hne (j : Fin (ordinates L U).card) (i) : X j ≠ A i :=
    ordered_ne (hg i) j
  filter_upwards [(distinct_multiPalm id tendsto_id c (z := z) (hin.comp hx.injective)).1]
    with k hk
  refine ⟨hk, ?_⟩
  rw [twoSign_vandermonde rh hs ha hg hw]
  exact signed_ratio ha hx hne _ hk

open MeasureTheory

/-- Common rows on actual ordinates. Only the interval endpoints move.
The bound c controls twice the measure of positions seeing a given site. -/
theorem twoSign_deletion (rh : RiemannHypothesis)
    (hs : ∀ ρ, IsNontrivialZero ρ → zeroMult ρ = 1)
    {L U : ℝ} {m r : ℕ} {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (A : ι → Fin (m * 2) → ℝ)
    (ha : ∀ᵐ t ∂μ, StrictMono (A t) ∧ (∀ i, GoodHeight (A t i)) ∧
      ∀ i, 1 ≤ leftEnd (A t) i ∧ L ≤ leftEnd (A t) i ∧ rightEnd (A t) i ≤ U)
    (f : Fin r → Fin (ordinates L U).card → ℂ) (hf : 0 < totalMass f)
    (hi : ∀ j, Integrable (fun t => |weight (A t) (ordered (ordinates L U) j) - 1|) μ)
    {c : ℝ} (hc : ∀ j, (∫ t, |weight (A t) (ordered (ordinates L U) j) - 1| ∂μ) ≤ c) :
    (∫ t, |(∏ i, twoSign (leftEnd (A t) i) (rightEnd (A t) i)) -
      ((atomGram f (fun j => weight (A t) (ordered (ordinates L U) j))).det /
        (atomGram f 1).det).re| ∂μ) ≤ (((ordinates L U).card - r : ℕ) : ℝ) * c := by
  let X := ordered (ordinates L U)
  let w := fun t j => weight (A t) (X j)
  have hsign (t : ι) (j) : |w t j| = 1 := by
    unfold w weight
    rw [Finset.abs_prod]
    refine prod_eq_one fun i _ => ?_
    split <;> norm_num
  refine le_trans (le_of_eq ?_) (gram_deletion μ f hf w hsign hi hc)
  apply integral_congr_ae
  filter_upwards [ha] with t ht
  obtain ⟨ht, hg, hw⟩ := ht
  have hx : StrictMono X := ((ordinates L U).orderEmbOfFin rfl).strictMono
  have hn (j : Fin (ordinates L U).card) (i) : X j ≠ A t i :=
    ordered_ne (L := L) (U := U) (hg i) j
  rw [twoSign_vandermonde rh hs ht hg hw, orientation ht hx hn]
  <;> rfl

end RiemannResearch.RH.Pareto
