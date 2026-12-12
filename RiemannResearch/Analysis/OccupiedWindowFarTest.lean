import RiemannResearch.Analysis.OccupiedWindowFarContour
import RiemannResearch.Analysis.SignProjectionCost
import RiemannResearch.Analysis.OccupiedWindowCompression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lower tests for the separated energy using the unprojected kernel

Only the odd horizontal jumps and the unprojected kernel appear in the
test. A quadratic form bound controls the interaction with the projected
coordinates. Saturation by such tests is a sufficient arithmetic condition.
The proof does not assume that it is necessary.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FixedRankContour
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs SignCompression
open SignedOccurrenceSlidingDetector

/-- On repeated critical copies the unprojected entries and fitted vectors
come from the same functions of height. -/
def HeightData {T : ℝ} (F : LineFrame T) (k : ℝ → ℝ → ℝ) : Prop :=
  (∀ i j : LineCopy T, F.K i j = k (lineHeight i) (lineHeight j)) ∧
  ∃ v : ℝ → Fin F.m → ℝ, ∀ i : LineCopy T, F.u i = v (lineHeight i)

/-- An upper quadratic-form bound on the odd support. No absolute value
or lower spectral bound is needed. -/
def OddTestBound (T h κ : ℝ) (W : ℝ → ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, heightPairs T h (fun s t => W s t * (f s * f t)) oddJump ≤
    κ * ∑ s ∈ heights T (2 * T), oddJump s * (f s)^2

def oddScore (T h : ℝ) (k W : ℝ → ℝ → ℝ) : ℝ :=
  heightPairs T h (fun s t => 2 * W s t * k s t - (W s t)^2) oddJump

theorem oddScore_eq {m : ℕ} (T h : ℝ) (k W : ℝ → ℝ → ℝ) (v : ℝ → Fin m → ℝ) :
    oddScore T h k W =
      heightPairs T h (fun s t => (k s t - ∑ l, v s l * v t l)^2) oddJump -
      heightPairs T h (fun s t => (k s t - (∑ l, v s l * v t l) - W s t)^2) oddJump +
      2 * ∑ l, heightPairs T h (fun s t => W s t * (v s l * v t l)) oddJump := by
  have hsum : (∑ l, heightPairs T h (fun s t => W s t * (v s l * v t l)) oddJump) =
      heightPairs T h (fun s t => W s t * ∑ l, v s l * v t l) oddJump := by
    unfold heightPairs
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    by_cases he : h < |s - t| <;> simp [separated, he, Finset.mul_sum]
  rw [hsum]
  simp only [oddScore, heightPairs, Finset.mul_sum (a := (2 : ℝ)),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases he : h < |s - t| <;> simp only [separated, he, if_true, if_false] <;> ring

theorem oddScore_le {T h κ : ℝ} (ht : 1 < T) (hh : 0 ≤ h) {F : LineFrame T}
    {k W : ℝ → ℝ → ℝ} (hk : HeightData F k) (hκ : 0 ≤ κ) (hw : OddTestBound T h κ W) :
    oddScore T h k W ≤ F.far lineHeight h + 2 * κ * F.projectedMass := by
  obtain ⟨hk,v,hv⟩ := hk
  let G := fun s t => (k s t - ∑ l, v s l * v t l)^2
  have hg : Represents F G := by
    intro i j
    simp only [G, Frame.g, Frame.p, hk, hv]
  have ha : (∑ l, ∑ s ∈ heights T (2 * T), oddJump s * (v s l)^2) ≤ F.projectedMass := by
    have he : F.projectedMass = ∑ i : LineCopy T, ∑ l, (v (lineHeight i) l)^2 := by
      simp only [Frame.projectedMass, Frame.a, Frame.p, hv, sq]
    rw [he, sum_lineHeight T (fun s => ∑ l, (v s l)^2), Finset.sum_comm]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (oddJump_le ht hs)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hx := Finset.sum_le_sum (s := Finset.univ)
    (fun (l : Fin F.m) _ => hw (fun s => v s l))
  rw [← Finset.mul_sum] at hx
  have hb := hx.trans (mul_le_mul_of_nonneg_left ha hκ)
  rw [oddScore_eq T h k W v]
  refine add_le_add ((sub_le_self _ (heightPairs_nonneg (fun _ _ => sq_nonneg _)
    (fun t _ => oddJump_nonneg t))).trans (oddPairs_le_far ht hh (fun _ _ => sq_nonneg _) hg)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem sum_odd_le_line {T : ℝ} (ht : 1 < T) :
    (∑ t ∈ heights T (2 * T), oddJump t) ≤ (Fintype.card (LineCopy T) : ℝ) := by
  have h := sum_lineHeight T (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [h]
  exact Finset.sum_le_sum fun _ hs => oddJump_le ht hs

/-- A score with no fixed upper spectral threshold. The price is measured by
the number of occurrences minus the number of odd jumps in the block. -/
def adjustedScore (T h s : ℝ) (k W : ℝ → ℝ → ℝ) : ℝ :=
  oddScore T h k W - (s^2 / 2) *
    ((Ncount T (2 * T) : ℝ) - ∑ t ∈ heights T (2 * T), oddJump t)

theorem adjustedScore_le {T h s : ℝ} (ht : 1 < T) (hh : 0 ≤ h) {F : LineFrame T}
    {k W : ℝ → ℝ → ℝ} (hk : HeightData F k) (hs : 0 ≤ s)
    (hw : OddTestBound T h (1 + s) W) :
    adjustedScore T h s k W ≤ F.far lineHeight h + 2 * (1 + s) * F.projectedMass -
      (s^2 / 2) * ((Ncount T (2 * T) : ℝ) - Fintype.card (LineCopy T)) := by
  exact sub_le_sub (oddScore_le ht hh hk (by positivity) hw)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (sum_odd_le_line ht) _) (by positivity))

/-- Quantitative recovery including the frame remainder. All terms in the
score are read without access to fitted coordinates. -/
theorem adjustedScore_recovery {T h s δ : ℝ} (ht : 1 < T) (hh : 0 ≤ h) {F : LineFrame T}
    {k W : ℝ → ℝ → ℝ} (hk : HeightData F k) (hs : 0 ≤ s)
    (hw : OddTestBound T h (1 + s) W) (hδ : 0 ≤ δ)
    (he : F.energy - Ncount T (2 * T) - adjustedScore T h s k W ≤
      δ ^ 2 * Ncount T (2 * T)) :
    adjustedScore T h s k W - 2 * δ * Ncount T (2 * T) ≤
      F.far lineHeight h + F.remainder :=
  F.far_remainder_of_score (Nat.cast_nonneg _) hδ (adjustedScore_le ht hh hk hs hw) he

/-- The norm allowance can depend on the entire observed block. -/
def AdjustedScoreLower (k : ℝ → ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop,
    ∃ (s : ℝ) (W : ℝ → ℝ → ℝ), 0 ≤ s ∧ OddTestBound T (d / unfoldingScale T) (1 + s) W ∧
      B - ε ≤ adjustedScore T (d / unfoldingScale T) s (k T) W / (Ncount T (2 * T) : ℝ)

theorem farLower_of_adjustedScore {F : ∀ T : ℝ, LineFrame T}
    {k : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (hk : ∀ T, HeightData (F T) (k T))
    (hu : FrameUpper F B) (hl : AdjustedScoreLower k B) : FarLower F B := by
  intro ε hε
  let η := min (ε / 2) ((ε / 4)^2 / 2)
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ (ε / 4)^2 / 2 := min_le_right _ _
  obtain ⟨d,hd,hL⟩ := hl η hη
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos,hu η hη,hL]
    with T ht hm hU hTest
  rw [block_mass (zero_lt_one.trans ht).le] at hm
  obtain ⟨s,W,hs,hW,hS⟩ := hTest
  have hb := (le_div_iff₀ hm).mp hS
  have hu' := (div_le_iff₀ hm).mp hU
  have hfar := adjustedScore_recovery ht (div_pos hd (scale_pos ht)).le (hk T) hs hW
    (by positivity : 0 ≤ ε / 4) (by
      linarith only [hb,hu',mul_le_mul_of_nonneg_right hη2 hm.le])
  apply (le_div_iff₀ hm).mpr
  linarith only [hfar,hb,mul_le_mul_of_nonneg_right hη1 hm.le]

theorem sparseSignUpper_of_adjustedScore {F : ∀ T : ℝ, LineFrame T}
    {k : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (hf : LineKernelLocal F)
    (hk : ∀ T, HeightData (F T) (k T)) (hu : FrameUpper F B) (hl : AdjustedScoreLower k B) :
    SparseSignUpper :=
  sparseSignUpper_of_far hf hu (farLower_of_adjustedScore hk hu hl)

/-- One positive fixed separation per tolerance. The finite test may be
chosen for the observed block. The inequality involves neither fitted
coordinates nor the off-line span. -/
def OddScoreLower (k : ℝ → ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop,
    ∃ W : ℝ → ℝ → ℝ, OddTestBound T (d / unfoldingScale T) projectionRate W ∧
      B - ε ≤ oddScore T (d / unfoldingScale T) (k T) W / (Ncount T (2 * T) : ℝ)

/-- Recover the far hypothesis in the original comparison, even before
adding back the nonnegative frame remainder. -/
theorem farLower_of_oddScore {F : ∀ T : ℝ, LineFrame T}
    {k : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (hk : ∀ T, HeightData (F T) (k T))
    (hu : FrameUpper F B) (hl : OddScoreLower k B) : FarLower F B := by
  intro ε hε
  have hp := projectionRate_pos
  let δ := ε / (4 * projectionRate)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 2 * projectionRate * δ = ε / 2 := by
    unfold δ
    field_simp
    <;> ring
  let η := min (ε / 2) (δ^2 / 2)
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ δ^2 / 2 := min_le_right _ _
  obtain ⟨d,hd,hL⟩ := hl η hη
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),block_mass_pos,hu η hη,hL]
    with T ht hm hU hTest
  rw [block_mass (zero_lt_one.trans ht).le] at hm
  obtain ⟨W,hW,hS⟩ := hTest
  have hs := oddScore_le ht (div_pos hd (scale_pos ht)).le (hk T) hp.le hW
  have hb := (le_div_iff₀ hm).mp hS
  have hu' := (div_le_iff₀ hm).mp hU
  have hfar := (F T).far_of_score hm.le hδ.le hs (by
    linarith only [hb,hu',mul_le_mul_of_nonneg_right hη2 hm.le])
  rw [he] at hfar
  apply (le_div_iff₀ hm).mpr
  linarith only [hfar,hb,mul_le_mul_of_nonneg_right hη1 hm.le,(F T).remainder_nonneg]

theorem sparseSignUpper_of_oddScore {F : ∀ T : ℝ, LineFrame T}
    {k : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (hf : LineKernelLocal F)
    (hk : ∀ T, HeightData (F T) (k T)) (hu : FrameUpper F B) (hl : OddScoreLower k B) :
    SparseSignUpper :=
  sparseSignUpper_of_far hf hu (farLower_of_oddScore hk hu hl)

/-- The rank price can be paid without an energy hypothesis. The signed
polynomial moments count precisely the off-line copies to charge. -/
theorem signedScore_le_far {T h κ : ℝ} (ht : 1 < T) (hh : 0 ≤ h) {F : LineFrame T}
    {k W : ℝ → ℝ → ℝ} (hk : HeightData F k) (hκ : 0 ≤ κ)
    (hw : OddTestBound T h κ W) :
    oddScore T h k W - (κ^2 / 2) *
      ((Ncount T (2 * T) : ℝ) - ∑ t ∈ heights T (2 * T), contourLine t) ≤
        F.far lineHeight h + F.remainder := by
  have hsum := sum_lineHeight T (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  rw [← hsum]
  have hr := sub_nonneg.mpr F.rank
  have h₁ : 0 ≤ ∑ i, F.a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ ((κ + 2)^2 / 2) *
      ((Ncount T (2 * T) : ℝ) - Fintype.card (LineCopy T) - 2 * F.r) :=
    mul_nonneg (by positivity) hr
  have h₃ : 0 ≤ ∑ l, (F.b l - 2 - κ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [oddScore_le ht hh hk hκ hw, F.variable_completion κ, h₁, h₂, h₃]

/-- Using only the parity of each horizontal jump gives a larger price
and still a certified lower bound. -/
theorem horizontalScore_le_far {T h κ : ℝ} (ht : 1 < T) (hh : 0 ≤ h) {F : LineFrame T}
    {k W : ℝ → ℝ → ℝ} (hk : HeightData F k) (hκ : 0 ≤ κ)
    (hw : OddTestBound T h κ W) :
    adjustedScore T h κ k W ≤ F.far lineHeight h + F.remainder := by
  refine le_trans ?_ (signedScore_le_far ht hh hk hκ hw)
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (Finset.sum_le_sum fun _ hx => oddJump_le ht hx)) (by positivity))

/-- Twice the usual absolute row mass when the kernel is symmetric. -/
def oddRow (T h : ℝ) (k : ℝ → ℝ → ℝ) (x : ℝ) :=
  ∑ y ∈ heights T (2 * T), oddJump y * (|separated h k x y| + |separated h k y x|)

/-- Schur's bound on the observed finite set. It also works for asymmetric tests. -/
theorem oddTestBound_of_row {T h κ : ℝ} {W : ℝ → ℝ → ℝ}
    (hw : ∀ x ∈ heights T (2 * T), oddRow T h W x ≤ 2 * κ) :
    OddTestBound T h κ W := by
  intro f
  let S := heights T (2 * T)
  let a := fun x y => oddJump x * oddJump y * |separated h W x y| * (f x)^2
  have hpair (x y : ℝ) :
      2 * (oddJump x * oddJump y * separated h (fun s t => W s t * (f s * f t)) x y) ≤
        a x y + oddJump x * oddJump y * |separated h W x y| * (f y)^2 := by
    have he : separated h (fun s t => W s t * (f s * f t)) x y =
        separated h W x y * (f x * f y) := by
      unfold separated
      split <;> simp
    have hp : 2 * (separated h W x y * (f x * f y)) ≤
        |separated h W x y| * ((f x)^2 + (f y)^2) := by
      have hx := le_abs_self (separated h W x y * (f x * f y))
      rw [abs_mul,abs_mul] at hx
      have hy : 2 * (|f x| * |f y|) ≤ (f x)^2 + (f y)^2 := by
        nlinarith only [sq_nonneg (|f x| - |f y|), sq_abs (f x), sq_abs (f y)]
      linarith only [hx, mul_le_mul_of_nonneg_left hy (abs_nonneg (separated h W x y))]
    rw [he]
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg (oddJump_nonneg x) (oddJump_nonneg y))]
  have he : 2 * heightPairs T h (fun x y => W x y * (f x * f y)) oddJump ≤
      ∑ x ∈ S, oddJump x * (f x)^2 * oddRow T h W x := by
    unfold heightPairs
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair x y).trans_eq ?_
    simp only [Finset.sum_add_distrib]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, oddRow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by unfold a; ring
  have hu : (∑ x ∈ S, oddJump x * (f x)^2 * oddRow T h W x) ≤
      (∑ x ∈ S, oddJump x * (f x)^2) * (2 * κ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hw x hx)
      (mul_nonneg (oddJump_nonneg x) (sq_nonneg _))
  unfold S at he hu
  linarith only [he,hu]

/-- Retain the original kernel exactly when both rows pass the cutoff. -/
def clippedOddTest (T h κ : ℝ) (k : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if oddRow T h k x ≤ 2 * κ ∧ oddRow T h k y ≤ 2 * κ then k x y else 0

theorem clippedOddTest_bound (T h : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (k : ℝ → ℝ → ℝ) :
    OddTestBound T h κ (clippedOddTest T h κ k) := by
  apply oddTestBound_of_row
  intro x _
  by_cases hx : oddRow T h k x ≤ 2 * κ
  · refine le_trans ?_ hx
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (oddJump_nonneg y)
    by_cases hy : oddRow T h k y ≤ 2 * κ
    · simp [separated, clippedOddTest, hx, hy]
    · simp only [clippedOddTest, hx, hy, and_false, false_and, if_false, separated,
        ite_self, abs_zero, zero_add]
      positivity
  · have hz : oddRow T h (clippedOddTest T h κ k) x = 0 := by
      unfold oddRow
      exact Finset.sum_eq_zero fun y _ => by simp [separated, clippedOddTest, hx]
    rw [hz]
    positivity

theorem clippedOddTest_score (T h κ : ℝ) (k : ℝ → ℝ → ℝ) :
    oddScore T h k (clippedOddTest T h κ k) =
      heightPairs T h (fun x y => (clippedOddTest T h κ k x y)^2) oddJump := by
  unfold oddScore
  have he (x y : ℝ) : 2 * clippedOddTest T h κ k x y * k x y -
      (clippedOddTest T h κ k x y)^2 = (clippedOddTest T h κ k x y)^2 := by
    unfold clippedOddTest
    split <;> ring
  simp_rw [he]

/-- A single scalar computed from the horizontal jumps and the given kernel.
No eigenvalue estimate is an input. -/
def clippedEnergy (T h s : ℝ) (k : ℝ → ℝ → ℝ) : ℝ :=
  heightPairs T h (fun x y => (clippedOddTest T h (1 + s) k x y)^2) oddJump -
    (s^2 / 2) * ((Ncount T (2 * T) : ℝ) - ∑ t ∈ heights T (2 * T), oddJump t)

theorem clippedEnergy_recovery {T h s δ : ℝ} (ht : 1 < T) (hh : 0 ≤ h)
    {F : LineFrame T} {k : ℝ → ℝ → ℝ} (hk : HeightData F k) (hs : 0 ≤ s)
    (hδ : 0 ≤ δ)
    (he : F.energy - Ncount T (2 * T) - clippedEnergy T h s k ≤ δ ^ 2 * Ncount T (2 * T)) :
    clippedEnergy T h s k - 2 * δ * Ncount T (2 * T) ≤ F.far lineHeight h + F.remainder := by
  have eq : adjustedScore T h s k (clippedOddTest T h (1 + s) k) = clippedEnergy T h s k := by
    rw [adjustedScore,clippedOddTest_score,clippedEnergy]
  rw [← eq] at he ⊢
  exact adjustedScore_recovery ht hh hk hs (clippedOddTest_bound T h (by positivity) k) hδ he

theorem sparseSignUpper_of_clippedEnergy {F : ∀ T : ℝ, LineFrame T}
    {k : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (hf : LineKernelLocal F)
    (hk : ∀ T, HeightData (F T) (k T)) (hu : FrameUpper F B)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop,
      ∃ s : ℝ, 0 ≤ s ∧ B - ε ≤
        clippedEnergy T (d / unfoldingScale T) s (k T) / (Ncount T (2 * T) : ℝ)) :
    SparseSignUpper := by
  apply sparseSignUpper_of_adjustedScore hf hk hu
  intro ε hε
  obtain ⟨d,hd,hL⟩ := hl ε hε
  refine ⟨d,hd,?_⟩
  filter_upwards [hL] with T ht
  obtain ⟨s,hs,hS⟩ := ht
  refine ⟨s,_,hs,clippedOddTest_bound T _ (by positivity) (k T),?_⟩
  rw [adjustedScore,clippedOddTest_score]
  exact hS

/-- A lower bound for the target of sparseSignUpper_of_far from the horizontal
jumps alone, with no estimate for total energy or for the fitted coordinates.
It is valid for every positive height block and every physical cutoff h ≥ 0. -/
theorem horizontalRows_le_far {T h κ : ℝ} (ht : 1 < T) (hh : 0 ≤ h)
    {F : LineFrame T} {k : ℝ → ℝ → ℝ} (hk : HeightData F k) (hκ : 0 ≤ κ) :
    heightPairs T h (fun x y => (clippedOddTest T h κ k x y)^2) oddJump -
      (κ^2 / 2) * ((Ncount T (2 * T) : ℝ) - ∑ t ∈ heights T (2 * T), oddJump t) ≤
        F.far lineHeight h + F.remainder := by
  have he := horizontalScore_le_far ht hh hk hκ (clippedOddTest_bound T h hκ k)
  rw [adjustedScore,clippedOddTest_score] at he
  exact he

/-- The height-uniform lower estimate alone supplies the exact far input.
The row cutoff may be chosen separately in each block. -/
theorem farLower_of_horizontalRows {F : ∀ T : ℝ, LineFrame T}
    {k : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (hk : ∀ T, HeightData (F T) (k T))
    (hl : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop, ∃ κ : ℝ, 0 ≤ κ ∧
      B - ε ≤ (heightPairs T (d / unfoldingScale T)
        (fun x y => (clippedOddTest T (d / unfoldingScale T) κ (k T) x y)^2) oddJump -
          (κ^2 / 2) * ((Ncount T (2 * T) : ℝ) - ∑ t ∈ heights T (2 * T), oddJump t)) /
            (Ncount T (2 * T) : ℝ)) : FarLower F B := by
  intro ε hε
  obtain ⟨d,hd,hL⟩ := hl ε hε
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hL] with T ht h
  obtain ⟨κ,hκ,he⟩ := h
  exact he.trans (div_le_div_of_nonneg_right
    (horizontalRows_le_far ht (div_pos hd (scale_pos ht)).le (hk T) hκ) (Nat.cast_nonneg _))

/-- info: 'RiemannResearch.Analysis.FixedRankContour.oddScore_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oddScore_eq

/-- info: 'RiemannResearch.Analysis.FixedRankContour.adjustedScore_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms adjustedScore_recovery

/-- info: 'RiemannResearch.Analysis.FixedRankContour.sparseSignUpper_of_adjustedScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseSignUpper_of_adjustedScore

/-- info: 'RiemannResearch.Analysis.FixedRankContour.oddScore_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oddScore_le

/-- info: 'RiemannResearch.Analysis.FixedRankContour.farLower_of_oddScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farLower_of_oddScore

/-- info: 'RiemannResearch.Analysis.FixedRankContour.sparseSignUpper_of_oddScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseSignUpper_of_oddScore

/-- info: 'RiemannResearch.Analysis.FixedRankContour.clippedEnergy_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clippedEnergy_recovery

/-- info: 'RiemannResearch.Analysis.FixedRankContour.sparseSignUpper_of_clippedEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseSignUpper_of_clippedEnergy

/-- info: 'RiemannResearch.Analysis.FixedRankContour.signedScore_le_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedScore_le_far

/-- info: 'RiemannResearch.Analysis.FixedRankContour.horizontalRows_le_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontalRows_le_far

/-- info: 'RiemannResearch.Analysis.FixedRankContour.farLower_of_horizontalRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farLower_of_horizontalRows

end RiemannResearch.Analysis.FixedRankContour
