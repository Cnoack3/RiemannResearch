/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Parseval with collisions on the prime diagonal

Source: the Compact Orbit question on coincident prime frequencies.
An index map m groups summands that share a restricted character.
The original family converges unconditionally even when its total absolute
mass diverges, provided the absolute masses within modes are square summable.
The norm identity retains complex cancellation within every mode.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw

local instance restrictedModeMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance restrictedModeBorel : BorelSpace PrimeTorus := ⟨rfl⟩
local instance restrictedModePairMeasurable : MeasurableSpace (PrimeTorus × PrimeTorus) := borel _
local instance restrictedModePairBorel : BorelSpace (PrimeTorus × PrimeTorus) := ⟨rfl⟩

/-- The coefficient in mode i contributed by summand j. -/
def inMode {α ι : Type*} [DecidableEq ι] (m : α → ι) (c : α → ℂ) (i : ι) (j : α) : ℂ :=
  if m j = i then c j else 0

/-- Regroup a finite partial sum over all its modes. -/
private theorem finite_mode_sum {α ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (m : α → ι) (c : α → ℂ) (v : ι → E) (F : Finset α) :
    ∑ j ∈ F, c j • v (m j) = ∑' i, (∑ j ∈ F, inMode m c i j) • v i := by
  classical
  rw [tsum_eq_sum (s := F.image m) (fun i hi => by
    have hz : ∀ j ∈ F, inMode m c i j = 0 := fun j hj =>
      if_neg fun he => hi (Finset.mem_image.mpr ⟨j, hj, he⟩)
    rw [Finset.sum_eq_zero hz, zero_smul])]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single_of_mem (m j) (Finset.mem_image_of_mem m hj)]
  · simp [inMode]
  · intro i _ hi
    simp [inMode, Ne.symm hi]

/-- Parseval before and after collecting repeated modes. No injectivity of m
is needed, and the first sum is taken over the original index set. -/
theorem diagonalHaar_parseval_collisions {α ι : Type*} [DecidableEq ι]
    (s t : ι → PrimeWord) (hi : Function.Injective (fun i => wordFrequency (s i ++ t i)))
    (m : α → ι) (c : α → ℂ) (habs : ∀ i, Summable (fun j => ‖inMode m c i j‖))
    (hsq : Summable (fun i => (∑' j, ‖inMode m c i j‖) ^ 2)) :
    let v := fun i => pairWordL2 (s i) (t i)
    let b := fun i => ∑' j, inMode m c i j
    HasSum (fun j => c j • v (m j)) (∑' i, b i • v i) ∧
      ‖∑' j, c j • v (m j)‖ ^ 2 = ∑' i, ‖b i‖ ^ 2 := by
  intro v b
  let A := fun i => ∑' j, ‖inMode m c i j‖
  let u := fun (F : Finset α) i => ∑ j ∈ F, inMode m c i j
  have hb (i) : ‖b i‖ ≤ A i := norm_tsum_le_tsum_norm (habs i)
  have hu (F : Finset α) (i) : ‖u F i‖ ≤ A i :=
    (_root_.norm_sum_le _ _).trans ((habs i).sum_le_tsum F (fun _ _ => norm_nonneg _))
  have hs (d : ι → ℂ) (hd : ∀ i, ‖d i‖ ≤ A i) :
      Summable (fun i => ‖d i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) hsq
  obtain ⟨hbs, hbe⟩ := diagonalHaar_parseval s t hi b (hs b hb)
  have hdom (F : Finset α) (i) : ‖u F i - b i‖ ^ 2 ≤ 4 * A i ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hu F i) (hb i))) 2).trans_eq (by ring)
  have hlim : Tendsto (fun F : Finset α => ∑' i, ‖u F i - b i‖ ^ 2)
      atTop (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hsq.mul_left 4)
    · intro i
      have hc : Tendsto (fun F : Finset α => u F i) atTop (𝓝 (b i)) :=
        (habs i).of_norm.hasSum
      simpa using ((hc.sub_const (b i)).norm.pow 2)
    · exact Eventually.of_forall fun F i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hdom F i
  rw [tsum_zero] at hlim
  have he (F : Finset α) :
      ‖(∑ j ∈ F, c j • v (m j)) - ∑' i, b i • v i‖ ^ 2 =
        ∑' i, ‖u F i - b i‖ ^ 2 := by
    have hds := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hdom F) (hsq.mul_left 4)
    have hus : Summable (fun i => u F i • v i) :=
      (diagonalHaar_parseval s t hi (u F) (hs _ (hu F))).1
    rw [finite_mode_sum m c v F, ← hus.tsum_sub hbs]
    change ‖∑' i, (u F i • v i - b i • v i)‖ ^ 2 = _
    simp_rw [← sub_smul]
    exact (diagonalHaar_parseval s t hi (fun i => u F i - b i) hds).2
  have hsum : HasSum (fun j => c j • v (m j)) (∑' i, b i • v i) := by
    change Tendsto (fun F : Finset α => ∑ j ∈ F, c j • v (m j)) atTop (𝓝 (∑' i, b i • v i))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz := hlim.congr (fun F => (he F).symm)
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hz
  exact ⟨hsum, by rw [hsum.tsum_eq]; exact hbe⟩

/-- The Gram matrix tests equality of the restricted frequencies, even for
two completely different choices of the two input words. -/
theorem pairWordL2_gram (s t u v : PrimeWord) :
    inner ℂ (pairWordL2 s t) (pairWordL2 u v) =
      if wordFrequency (s ++ t) = wordFrequency (u ++ v) then 1 else 0 := by
  let w := (u ++ v) ++ (s ++ t).map fun a => (a.1, -a.2)
  let F := pairWord u v * star (pairWord s t)
  unfold pairWordL2
  rw [ContinuousMap.inner_toLp]
  change (∫ x, F x ∂diagonalHaar) = _
  rw [diagonalHaar_integral]
  have hp (z : PrimeTorus) : F (z, z) = character w z := by
    dsimp only [F, ContinuousMap.mul_apply, ContinuousMap.star_apply]
    rw [pairWord_diagonal, pairWord_diagonal]
    rw [show character w = character (u ++ v) * star (character (s ++ t)) by
      rw [star_character]; exact character_append _ _]
    rfl
  simp_rw [hp]
  rw [primeHaar_word, haarMoment_frequency]
  unfold w
  rw [wordFrequency_append, wordFrequency_neg, ← sub_eq_add_neg]
  by_cases he : wordFrequency (s ++ t) = wordFrequency (u ++ v)
  · rw [if_pos (sub_eq_zero.mpr he.symm), if_pos he]
  · rw [if_neg (fun h => he (sub_eq_zero.mp h).symm), if_neg he]

theorem pairWordL2_eq_iff (s t u v : PrimeWord) :
    pairWordL2 s t = pairWordL2 u v ↔ wordFrequency (s ++ t) = wordFrequency (u ++ v) := by
  constructor
  · intro h
    have hh := pairWordL2_gram s t u v
    rw [h, pairWordL2_gram, if_pos rfl] at hh
    by_contra hn
    rw [if_neg hn] at hh
    exact one_ne_zero hh
  · intro he
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [pairWordL2_gram, he, if_true, sub_self]

/-- Group an arbitrary family of word pairs by the actual frequency map.
Representatives are chosen inside the proof. -/
theorem diagonalHaar_parseval_by_frequency {ι : Type*} (s t : ι → PrimeWord) (c : ι → ℂ) :
    let m := Set.rangeFactorization (fun i => wordFrequency (s i ++ t i))
    (∀ z, Summable (fun i => ‖inMode m c z i‖)) →
    Summable (fun z => (∑' i, ‖inMode m c z i‖) ^ 2) →
    Summable (fun i => c i • pairWordL2 (s i) (t i)) ∧
      ‖∑' i, c i • pairWordL2 (s i) (t i)‖ ^ 2 = ∑' z, ‖∑' i, inMode m c z i‖ ^ 2 := by
  intro m habs hsq
  let f := fun i => wordFrequency (s i ++ t i)
  let g := fun z : Set.range f => z.property.choose
  have hg (z : Set.range f) : f (g z) = z.val := z.property.choose_spec
  have hi : Function.Injective (fun z => wordFrequency (s (g z) ++ t (g z))) := by
    intro z z' he
    exact Subtype.ext ((hg z).symm.trans (he.trans (hg z')))
  have he (i : ι) : pairWordL2 (s i) (t i) = pairWordL2 (s (g (m i))) (t (g (m i))) :=
    (pairWordL2_eq_iff ..).mpr (hg (m i)).symm
  obtain ⟨hs, hn⟩ := diagonalHaar_parseval_collisions (fun z => s (g z))
    (fun z => t (g z)) hi m c habs hsq
  have heq : (fun i => c i • pairWordL2 (s i) (t i)) =
      fun i => c i • pairWordL2 (s (g (m i))) (t (g (m i))) :=
    funext fun i => congrArg (fun x => c i • x) (he i)
  rw [heq]
  exact ⟨hs.summable, hn⟩

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.pairWordL2_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairWordL2_eq_iff

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.diagonalHaar_parseval_by_frequency'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagonalHaar_parseval_by_frequency

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.diagonalHaar_parseval_collisions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagonalHaar_parseval_collisions

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
