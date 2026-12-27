import RiemannResearch.Analysis.PrimeShiftProgressions
import RiemannResearch.Analysis.PrimeShiftRank
import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# From projected spectral estimates to rank increments

The increment counts starting sites in (X,2X], so the two sections actually
end at X + 2 and 2X + 2. The remaining cofinal strict inequality is explicit.
Source: the user's inverse Mellin and Fourier rigidity program.
-/
noncomputable section
open Finset Filter Zeta23
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeShift
open TwinPowerTransfer PrimorialProjection LogarithmicPrimePairs
open RiemannResearch.NumberTheory.GRHProgressions

def increment (X : ℕ) := (C (2 * X + 2)).rank - (C (X + 2)).rank

theorem increment_count (X : ℕ) :
    increment X = ((block X).filter Twin).card := by
  have he : starts (2 * X + 2) = starts (X + 2) ∪ (block X).filter Twin := by
    ext n
    simp only [mem_starts, mem_union, mem_filter, block, mem_Ioc]
    constructor
    · rintro ⟨ht,h⟩
      by_cases hn : n ≤ X
      · exact Or.inl ⟨ht,by omega⟩
      · exact Or.inr ⟨⟨by omega,by omega⟩,ht⟩
    · rintro (⟨ht,h⟩|⟨⟨_,h⟩,ht⟩) <;> exact ⟨ht,by omega⟩
  have hd : Disjoint (starts (X + 2)) ((block X).filter Twin) := by
    rw [disjoint_left]
    intro n hn hm
    have hsmall := ((mem_starts _ _).mp hn).2
    have := (mem_Ioc.mp (mem_filter.mp hm).1).1
    omega
  rw [increment, rank_commutator, rank_commutator, rank_shift, rank_shift, he,
    card_union_of_disjoint hd]
  omega

def low (X : ℕ) := (increment X : ℝ) * Real.log X ^ 2 / X
def high (X : ℕ) := (increment X : ℝ) * Real.log ((2 * X + 2 : ℕ) : ℝ) ^ 2 / X

theorem bracket {X : ℕ} (hX : 2 ≤ X) : low X ≤ W X ∧ W X ≤ high X := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0:ℝ) < X := by linarith
  let s := (block X).filter Twin
  have h (n : ℕ) (hn : n ∈ s) :
      Real.log X ^ 2 ≤ Λ n * Λ (n+2) ∧
        Λ n * Λ (n+2) ≤ Real.log ((2 * X + 2:ℕ):ℝ) ^ 2 := by
    obtain ⟨hi, hp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1,
      ArithmeticFunction.vonMangoldt_apply_prime hp.2, sq, sq]
    have ha : Real.log X ≤ Real.log n :=
      Real.log_le_log hx0 (by exact_mod_cast hl.le)
    have hb : Real.log n ≤ Real.log ((n+2:ℕ):ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hp.1.pos) (by exact_mod_cast (show n ≤ n+2 by omega))
    have hc : Real.log ((n+2:ℕ):ℝ) ≤ Real.log ((2 * X + 2:ℕ):ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show n+2 ≤ 2 * X + 2 by omega))
    have hd := Real.log_nonneg hx
    exact ⟨mul_le_mul ha (ha.trans hb) hd (hd.trans ha),
      mul_le_mul (hb.trans hc) hc (hd.trans (ha.trans hb)) (hd.trans (ha.trans (hb.trans hc)))⟩
  unfold low W high primeOnlyBlock
  rw [← sum_filter, increment_count]
  constructor
  · apply div_le_div_of_nonneg_right _ hx0.le
    simpa only [s, block, Twin, sum_const, nsmul_eq_mul] using! sum_le_sum (s := s) fun n hn => (h n hn).1
  · apply div_le_div_of_nonneg_right _ hx0.le
    simpa only [s, block, Twin, sum_const, nsmul_eq_mul] using! sum_le_sum (s := s) fun n hn => (h n hn).2

/-- A one-sided certificate with the negative square alone charged. -/
def lowerTest (A : ℝ) (X q : ℕ) [NeZero q] :=
  comparison A X q - squareCost X q (-1)

def Enclosure (A c : ℝ) (X q : ℕ) [NeZero q] : Prop :=
  comparison A X q - (tol c X q)^2 ≤ lowerTest A X q ∧
  lowerTest A X q ≤ high X ∧ low X ≤ lowerTest A X q + (tol c X q)^2

theorem enclosure (rh : RiemannHypothesis) (grh : Goldbach.GRH) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ (∀ᶠ Y : ℕ in atTop, Exact A Y) ∧
      ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], 2 * q ≤ X → Enclosure A c X q := by
  obtain ⟨A,hA,he⟩ := actual_fourier rh
  obtain ⟨c,hc,hg⟩ := grh_squares grh
  refine ⟨A,c,hA,hc,he,?_⟩
  obtain ⟨B,hB⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop (max B 2)] with X hX
  intro q inst hq
  have h : 2 ≤ X := by omega
  have ha := weighted_exact (hB (2 * X + 2) (by omega))
  rw [exact_split X q, remainder_squares] at ha
  change comparison A X q + (squareCost X q 1 - squareCost X q (-1)) = W X at ha
  obtain ⟨hn,hp⟩ := hg X q h hq 1 (by norm_num)
  have hm := (hg X q h hq (-1) (by norm_num)).2
  obtain ⟨hl,hu⟩ := bracket h
  unfold Enclosure lowerTest
  exact ⟨by linarith, by linarith, by linarith⟩

def Crossings (A : ℝ) : Prop :=
  ∀ B : ℕ, ∃ X > B, ∃ q : ℕ, ∃ inst : NeZero q, 2 * q ≤ X ∧ 0 < @lowerTest A X q inst

theorem ranks_of_crossings {A c : ℝ}
    (he : ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], 2 * q ≤ X → Enclosure A c X q)
    (h : Crossings A) : ∀ k : ℕ, ∃ X : ℕ, k < (T X).rank := by
  apply unbounded_iff.mpr
  intro N
  obtain ⟨B,hB⟩ := eventually_atTop.1 he
  obtain ⟨X,hX,q,inst,hq,ht⟩ := h (max B N)
  have hhi := lt_of_lt_of_le ht (hB X (by omega) q hq).2.1
  have hp : 0 < increment X := by
    by_contra! hn
    have h0 := Nat.eq_zero_of_le_zero hn
    simp [high,h0] at hhi
  rw [increment_count] at hp
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hw,htw⟩ := mem_filter.mp hp
  exact ⟨p,lt_trans (by omega : N < X) (mem_Ioc.mp hw).1,htw⟩

end RiemannResearch.Analysis.PrimeShift
