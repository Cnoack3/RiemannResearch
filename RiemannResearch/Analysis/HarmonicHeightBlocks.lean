import RiemannResearch.Analysis.HarmonicExponentialGram
import RiemannResearch.Analysis.HarmonicCentralDiagonal
import RiemannResearch.Analysis.HarmonicCellSquare
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Tactic

/-!
# Height blocks on actual occurrences

Rank a zero by the number of distinct zeros strictly below it. All copies
at a common ordinate enter the same slot. Empty slots cost nothing. Thus
every inclusive real height is represented exactly, without a separation
condition or an additional last-interval estimate.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.HorizontalBlocks
open ActualZeroOrdinate HorizontalGram HorizontalTransferDensity HorizontalCellSquare
open MontgomeryLocalMass MontgomeryPoisson

def rank (X : ℝ) (ρ : ℂ) : ℕ :=
  ((cutoff X).filter (fun w => w.im < ρ.im)).card

theorem rank_lt {X T : ℝ} (hTX : T ≤ X) {ρ : ℂ} (hρ : ρ ∈ cutoff X) :
    rank X ρ < (cutoff T).card ↔ ρ.im ≤ T := by
  constructor
  · intro h
    by_contra! hlt
    exact h.not_ge (Finset.card_le_card (show cutoff T ⊆
        (cutoff X).filter (fun w => w.im < ρ.im) from by
      intro w hw
      obtain ⟨hz,hp,ht⟩ := mem_cutoff.mp hw
      exact Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz,hp,ht.trans hTX⟩,ht.trans_lt hlt⟩))
  · intro h
    apply Finset.card_lt_card
    refine ⟨?_,fun hsub => ?_⟩
    · intro w hw
      obtain ⟨hw,hl⟩ := Finset.mem_filter.mp hw
      obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hw
      exact mem_cutoff.mpr ⟨hz,hp,hl.le.trans h⟩
    · obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hρ
      exact (lt_irrefl ρ.im) (Finset.mem_filter.mp (hsub
        (mem_cutoff.mpr ⟨hz,hp,h⟩))).2

variable (b : ℝ)

def slots (X : ℝ) (a n : ℕ) : Finset (Copies X) :=
  Finset.univ.filter fun i =>
    b ≤ radialCoordinate i.1.1 ∧ rank X i.1.1 ∈ Finset.Ico a (a+n)

def slotSum {A : Type*} [AddCommMonoid A] (X : ℝ) (f : ℂ → A) (m : ℕ) : A :=
  ∑ i : Copies X, if b ≤ radialCoordinate i.1.1 ∧ rank X i.1.1 = m then f i.1.1 else 0

theorem block_slots {A : Type*} [AddCommMonoid A] (X : ℝ) (f : ℂ → A) (a n : ℕ) :
    blockSum (slotSum b X f) a n = ∑ i ∈ slots b X a n, f i.1.1 := by
  classical
  have he := Finset.sum_Ico_eq_sum_range (slotSum b X f) a (a+n)
  rw [Nat.add_sub_cancel_left] at he
  rw [blockSum, ← he]
  simp only [slotSum, slots, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : b ≤ radialCoordinate i.1.1
  · simp [h,Finset.sum_ite_eq]
  · simp [h]

def central (T : ℝ) (z : ℂ → ℂ) (t : ℝ) : ℂ :=
  sum T fun ρ => if b ≤ radialCoordinate ρ then wave (z ρ) t else 0

def row (X : ℝ) (z c : ℂ → ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  slotSum b X (fun ρ => c ρ * wave (z ρ) t) m

def scale (X : ℝ) (_ : ℂ) : ℂ := (X : ℂ)⁻¹

def speed (X : ℝ) (z : ℂ → ℂ) (ρ : ℂ) := scale X ρ * z ρ

theorem prefix_exact {T X : ℝ} (hTX : T ≤ X) (z : ℂ → ℂ) (t : ℝ) :
    blockSum (fun m => row b X z (scale X) m t) 0 (cutoff T).card =
      central b T z t / (X : ℂ) := by
  classical
  let f := fun ρ => if b ≤ radialCoordinate ρ then wave (z ρ) t else 0
  have hc : (cutoff X).filter (fun ρ => ρ.im ≤ T) = cutoff T := by
    ext ρ
    simp only [Finset.mem_filter, mem_cutoff]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.trans hTX⟩,h.2.2⟩⟩
  have hs : central b T z t = sum X (fun ρ => if ρ.im ≤ T then f ρ else 0) := by
    change sum T f = _
    unfold sum
    simp only [mul_ite,mul_zero,← Finset.sum_filter,hc]
  unfold row
  rw [block_slots,hs,sum_eq_copies,div_eq_inv_mul,Finset.mul_sum,slots,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mem_Ico,zero_add,Nat.zero_le,true_and,rank_lt hTX i.1.2, f, scale]
  by_cases h : i.1.1.im ≤ T <;> simp [h, mul_ite]

theorem row_deriv (X : ℝ) (z : ℂ → ℂ) (m : ℕ) (t : ℝ) :
    HasDerivAt (row b X z (scale X) m) (row b X z (speed X z) m t) t := by
  unfold row slotSum
  apply HasDerivAt.fun_sum
  intro i _
  by_cases h : b ≤ radialCoordinate i.1.1 ∧ rank X i.1.1 = m
  · simp only [if_pos h,speed,mul_assoc]
    exact (wave_deriv _ _).const_mul _
  · simp only [if_neg h]
    exact hasDerivAt_const _ _

theorem row_cont (X : ℝ) (z c : ℂ → ℂ) (m : ℕ) : Continuous (row b X z c m) := by
  unfold row slotSum
  apply continuous_finsetSum
  intro i _
  by_cases h : b ≤ radialCoordinate i.1.1 ∧ rank X i.1.1 = m
  · simp only [if_pos h]
    exact continuous_const.mul (wave_cont _)
  · simp only [if_neg h]
    exact continuous_const

/-- Both the actual centered Landau exponent and its projection to the
imaginary axis satisfy these two pointwise conditions. -/
structure Admissible (z : ℂ → ℂ) : Prop where
  ordinate : ∀ ρ, (z ρ).im = ρ.im
  horizontal : ∀ ρ, |(z ρ).re| ≤ |ρ.re-1/2|

def diagonal (z : ℂ → ℂ) (X V : ℝ) := realSum X fun ρ =>
  if b ≤ radialCoordinate ρ then Real.exp (2*V*|(z ρ).re|) else 0

def weight (z : ℂ → ℂ) (V : ℝ) (ρ : ℂ) := Real.exp (2*(V+1)*|(z ρ).re|)

theorem block_diagonal (z : ℂ → ℂ) (X V : ℝ) (n : ℕ) :
    blockSum (slotSum b X (weight z V)) 0 n ≤ diagonal b z X (V+1) := by
  rw [block_slots,slots,Finset.sum_filter,diagonal,realSum_eq_copies]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold weight
  split_ifs <;> first | exact le_rfl | exact (Real.exp_pos _).le | tauto

theorem actual_block_square {z : ℂ → ℂ} (hz : Admissible z) (c : ℂ → ℂ)
    {V X R B : ℝ} (hV : 1 ≤ V)
    (hr : ∀ y : ℝ, (∑ i : Copies X, cauchyWeight (y-copyOrdinate X i)) ≤ R)
    (hc : ∀ ρ ∈ cutoff X, ‖c ρ‖ ≤ B) (a n : ℕ) :
    (∫ t in (0:ℝ)..V, ‖blockSum (fun m => row b X z c m t) a n‖^2) ≤
      (V+2)*R*B^2*blockSum (slotSum b X (weight z V)) a n := by
  classical
  have hrow (i : Copies X) (_ : i ∈ slots b X a n) :
      (∑ j ∈ slots b X a n, cauchyWeight ((z i.1.1).im-(z j.1.1).im)) ≤ R := by
    simp only [hz.ordinate]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => cauchyWeight_nonneg _)).trans (hr i.1.1.im)
  simp only [row,block_slots]
  exact block_bessel (slots b X a n) (fun i => z i.1.1) (fun i => c i.1.1)
    (fun i => |(z i.1.1).re|) hV (fun i _ => le_rfl) (fun i _ => hc _ i.1.2) hrow

/-- A single nonnegative continuous majorant controls all partial sums,
including the frequency derivative divided by the height scale. -/
theorem actual_maximal {z : ℂ → ℂ} (hz : Admissible z)
    {V X R r : ℝ} (hV : 1 ≤ V) (hX : 1 ≤ X) (hR : 0 ≤ R)
    (hr : ∀ y : ℝ, (∑ i : Copies X, cauchyWeight (y-copyOrdinate X i)) ≤ R)
    (he : r = 2/X) (k : ℕ) :
    ∃ W : ℝ → ℝ, Continuous W ∧ (∀ t, 0 ≤ W t) ∧
      (∀ m ≤ 2^k, ∀ t, ‖blockSum (fun i => row b X z (scale X) i t) 0 m‖^2 +
        r^2*‖blockSum (fun i => row b X z (speed X z) i t) 0 m‖^2 ≤ W t) ∧
      (∫ t in 0..V, W t) ≤ ((k:ℝ)+1)^2 * (V+2) * R * 17 *
        (diagonal b z X (V+1) / X^2) := by
  have hp : 0 < X := by linarith
  have h₁ (ρ : ℂ) (_ : ρ ∈ cutoff X) : ‖scale X ρ‖ ≤ X⁻¹ := by
    simp [scale,abs_of_pos hp]
  have h₂ (ρ : ℂ) (hρ : ρ ∈ cutoff X) : ‖speed X z ρ‖ ≤ 2 := by
    rw [speed,norm_mul,scale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    apply (inv_mul_le_iff₀ hp).mpr
    have h := (hz.horizontal ρ).trans_lt (displacement_lt_half hρ)
    have him := (mem_cutoff.mp hρ).2
    have ha := Complex.norm_le_abs_re_add_abs_im (z ρ)
    rw [hz.ordinate,abs_of_pos him.1] at ha
    linarith only [ha,him.2,h,hX]
  obtain ⟨W,hw,hn,hm,hb⟩ := maximal_square_of_block_bounds
    (row b X z (scale X)) (row b X z (speed X z)) (row_cont b _ _ _) (row_cont b _ _ _)
    (slotSum b X (weight z V)) _ _ r V k
    (fun a l => actual_block_square b hz _ hV hr h₁ a (2^l))
    (fun a l => actual_block_square b hz _ hV hr h₂ a (2^l))
  refine ⟨W,hw,hn,hm,hb.trans ?_⟩
  rw [he]
  refine (mul_le_mul_of_nonneg_left (block_diagonal b z X V (2^k)) (by positivity)).trans_eq ?_
  field_simp
  ring

end RiemannResearch.Analysis.HorizontalBlocks
