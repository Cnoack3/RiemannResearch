import RiemannResearch.RH.ParetoVandermonde
import RiemannResearch.RH.ParetoGramParity
import RiemannResearch.Analysis.ParityJump
import RiemannResearch.Analysis.GapTransfer
import RiemannResearch.Analysis.RankedParity
import RiemannResearch.Analysis.AlternatingRanks

/-! # Actual zeta counting from the anchored modulo-two sign

Source: user discussion of simplicity and the signed gap statistic.
The anchor fixes an overall sign. The normalized signed measure
has exactly the required variation independently of this choice.
-/

noncomputable section
open MeasureTheory Finset Zeta23 Zeta23.RvM
open RiemannResearch.Analysis.AlternatingGaps
namespace RiemannResearch.RH.Pareto

variable (rh : RiemannHypothesis) (hs : ∀ ρ, IsNontrivialZero ρ → zeroMult ρ = 1)

include rh hs in
theorem actual_path {L U t : ℝ} (hl : 1 ≤ L) (hg : GoodHeight L)
    (ht : GoodHeight t) (hlt : L < t) (htu : t ≤ U) :
    path (ordinates L U) t = twoSign L t := by
  have he : (ordinates L U).filter (· ≤ t) =
      (ordinates L U).filter (fun x => L < x ∧ x ≤ t) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hxt⟩
      obtain ⟨ρ, hρ, rfl⟩ := mem_ordinates.mp hx
      exact ⟨hx, hρ.2.1, hxt⟩
    · exact fun h => ⟨h.1,h.2.2⟩
  rw [path, he, actual_card rh hs le_rfl htu, twoSign_count hl hlt hg ht]

include rh hs in
theorem actual_increment {L U a b : ℝ} (hl : 1 ≤ L) (hg : GoodHeight L)
    (ha : GoodHeight a) (hb : GoodHeight b) (hla : L < a) (hab : a ≤ b) (hbu : b ≤ U) :
    twoSign L b - twoSign L a = 2 * halfJump (ordinates L U) (Set.Ioc a b) := by
  rw [← actual_path rh hs hl hg hb (hla.trans_le hab) hbu,
    ← actual_path rh hs hl hg ha hla (hab.trans hbu), increment _ hab]

include rh hs in
theorem actual_variation {L U a b : ℝ} (hl : L ≤ a) (hu : b ≤ U) :
    (halfJump (ordinates L U)).totalVariation (Set.Ioc a b) = (Ncount a b : ENNReal) := by
  rw [variation, atoms_apply]
  exact congrArg (fun n : ℕ => (n : ENNReal)) (actual_card rh hs hl hu)

theorem actual_gram (L U : ℝ) (f g : ℝ → ℂ) :
    (∫ x, f x * starRingEnd ℂ (g x) ∂(halfJump (ordinates L U)).totalVariation) =
      ∑ x ∈ ordinates L U, f x * starRingEnd ℂ (g x) := by
  rw [variation, atoms_integral]

include rh hs in
/-- The integral runs over all origins. Only sites of the block are
counted, so this includes both edges without any endpoint convention
for a Gram entry at a zero. -/
theorem actual_triangle (L U : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (∫ t, parity (ordinates L U) (slide h) t - 1) =
      -2 * (Ncount L U : ℝ) * h + 4 * score (ordinates L U) h := by
  have hc : (ordinates L U).card = Ncount L U := by
    have he : (ordinates L U).filter (fun x => L < x ∧ x ≤ U) = ordinates L U := by
      ext x
      rw [mem_filter]
      refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
      obtain ⟨ρ,hρ,rfl⟩ := mem_ordinates.mp hx
      exact hρ.2
    have hcount := actual_card rh hs (le_refl L) (le_refl U)
    rw [he] at hcount
    exact hcount
  rw [triangle _ hh, hc, score]

/-- A finite union of moving half-open intervals seen from a site x. -/
def seen {ι Ω : Type*} (q : Finset ι) (a b : ι → Ω → ℝ) (x : ℝ) : Set Ω :=
  {t | ∃ i ∈ q, a i t < x ∧ x ≤ b i t}

theorem measurable_seen {ι Ω : Type*} [MeasurableSpace Ω] (q : Finset ι)
    {a b : ι → Ω → ℝ} (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i)) (x : ℝ) :
    MeasurableSet (seen q a b x) := by
  have he : seen q a b x = ⋃ i ∈ q, {t | a i t < x} ∩ {t | x ≤ b i t} := by
    ext t
    simp [seen, and_left_comm]
  rw [he]
  exact MeasurableSet.biUnion q.countable_toSet fun i _ =>
    (measurableSet_lt (ha i) measurable_const).inter (measurableSet_le measurable_const (hb i))

theorem seen_bit {ι Ω : Type*} (q : Finset ι) (a b : ι → Ω → ℝ) (t : Ω)
    (hd : ∀ i ∈ q, ∀ j ∈ q, ∀ x, a i t < x ∧ x ≤ b i t → a j t < x ∧ x ≤ b j t → i = j)
    (x : ℝ) :
    bit (seen q a b) t x = ∏ i ∈ q, if a i t < x ∧ x ≤ b i t then (-1 : ℝ) else 1 := by
  classical
  rw [bit_eq]
  by_cases h : t ∈ seen q a b x
  · rw [if_pos h]
    obtain ⟨i, hi, hx⟩ := h
    rw [prod_eq_single_of_mem i hi, if_pos hx]
    intro j hj hn
    exact if_neg fun hxj => hn (hd j hj i hi x hxj hx)
  · rw [if_neg h]
    exact (prod_eq_one fun i hi => if_neg fun hx => h ⟨i,hi,hx⟩).symm

include rh hs in
theorem actual_joint {ι Ω : Type*} (q : Finset ι) (a b : ι → Ω → ℝ) (t : Ω)
    {L U : ℝ}
    (hg : ∀ i ∈ q, 1 ≤ a i t ∧ a i t < b i t ∧ GoodHeight (a i t) ∧
      GoodHeight (b i t) ∧ L ≤ a i t ∧ b i t ≤ U)
    (hd : ∀ i ∈ q, ∀ j ∈ q, ∀ x, a i t < x ∧ x ≤ b i t → a j t < x ∧ x ≤ b j t → i = j) :
    (∏ i ∈ q, twoSign (a i t) (b i t)) = parity (ordinates L U) (seen q a b) t := by
  unfold parity
  simp_rw [seen_bit q a b t hd]
  rw [prod_comm (s := ordinates L U)]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨hl,hab,ha,hb,hL,hU⟩ := hg i hi
  rw [← prod_filter, prod_const, actual_card rh hs hL hU, twoSign_count hl hab ha hb]

include rh hs in
theorem actual_ranks {ι Ω : Type*} (q : Finset ι) (a b : ι → Ω → ℝ) (t : Ω)
    {L U : ℝ}
    (hg : ∀ i ∈ q, 1 ≤ a i t ∧ a i t < b i t ∧ GoodHeight (a i t) ∧
      GoodHeight (b i t) ∧ L ≤ a i t ∧ b i t ≤ U)
    (hd : ∀ i ∈ q, ∀ j ∈ q, ∀ x, a i t < x ∧ x ≤ b i t → a j t < x ∧ x ≤ b j t → i = j)
    [DecidablePred (fun x => t ∈ seen q a b x)] (K : ℕ) :
    let m := ((ordinates L U).filter (fun x => t ∈ seen q a b x)).card
    (∏ i ∈ q, twoSign (a i t) (b i t)) - 1 =
      -2 * (m : ℝ) + 4 * (rankSum m K + (-1 : ℝ)^K * rankDebt m K) := by
  dsimp only
  rw [actual_joint rh hs q a b t hg hd, parity_eq, parity_series _ K]

include rh hs in
/-- Signed pair identity for joint modulo-two observations. All clipping
and all correlations with the intermediate selected sites are exact. -/
theorem actual_test {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (q : Finset ι) {a b : ι → Ω → ℝ} (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    {L U : ℝ}
    (hg : ∀ᵐ t ∂μ, ∀ i ∈ q, 1 ≤ a i t ∧ a i t < b i t ∧ GoodHeight (a i t) ∧
      GoodHeight (b i t) ∧ L ≤ a i t ∧ b i t ≤ U)
    (hd : ∀ᵐ t ∂μ, ∀ i ∈ q, ∀ j ∈ q, ∀ x,
      a i t < x ∧ x ≤ b i t → a j t < x ∧ x ≤ b j t → i = j) :
    (∫ t, (∏ i ∈ q, twoSign (a i t) (b i t)) - 1 ∂μ) =
      -2 * (∑ x ∈ ordinates L U, μ.real (seen q a b x)) +
      4 * ∑ x ∈ ordinates L U, ∑ y ∈ ordinates L U with x < y,
        ∫ t, pairTerm (ordinates L U) (seen q a b) x y t ∂μ := by
  refine Eq.trans ?_ (moving_pairs (μ := μ) (ordinates L U) (measurable_seen q ha hb)
    (fun _ => measure_ne_top _ _))
  apply integral_congr_ae
  filter_upwards [hg, hd] with t ht hdt
  exact congrArg (fun z : ℝ => z-1) (actual_joint rh hs q a b t ht hdt)

end RiemannResearch.RH.Pareto
