import RiemannResearch.Analysis.PrimeShiftFourier
import RiemannResearch.Analysis.PrimorialProjectionGRH
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Retaining the linear progression terms in a shift-two test

Source: the user's shifted prime Gram program. Use the repository's GRH
progression bound on both endpoints. Retaining the two linear corrections
leaves a product of mean errors. The two square terms are kept separately.
An estimate for the centered lag itself is still required.
-/

noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift
open TwinPrimorialResidual TwinPowerTransfer PrimorialProjection
open LogarithmicPrimePairs RiemannResearch.NumberTheory.GRHProgressions
local notation "Proj" => PrimorialProjection.P

variable (X q : ℕ) [NeZero q]

def err₀ (n : ℕ) := Proj X q left n - model₀ q n
def err₂ (n : ℕ) := Proj X q right n - model₂ q n

/-- In the application these offsets remove the class averages of higher
prime powers from the progression model for the two prime rows. -/
def ref₀ (a : ℕ → ℝ) (n : ℕ) := Proj X q a n - err₀ X q n
def ref₂ (b : ℕ → ℝ) (n : ℕ) := Proj X q b n - err₂ X q n

def linearPart (a b : ℕ → ℝ) : ℝ :=
  (∑ n ∈ block X, (Proj X q a n * ref₂ X q b n +
    ref₀ X q a n * Proj X q b n - ref₀ X q a n * ref₂ X q b n)) / X

def corrected (a b : ℕ → ℝ) : ℝ := residual X q a b + linearPart X q a b

def squareCost (s : ℝ) : ℝ :=
  (∑ n ∈ block X, (err₀ X q n + s * err₂ X q n)^2 / 4) / X

def remainder : ℝ := pair (block X) (err₀ X q) (err₂ X q) / X

theorem exact_split (a b : ℕ → ℝ) :
    pair (block X) a b / X = corrected X q a b + remainder X q := by
  have hv : pair (block X) (fun i => a i - Proj X q a i) (Proj X q b) = 0 := by
    simpa only [pair,mul_comm] using orthogonal X q b a
  have h := split_pair _ _ _ _ _ (orthogonal X q a b) hv
  rw [corrected, PrimorialProjection.residual, h]
  have he : linearPart X q a b + remainder X q =
      pair (block X) (Proj X q a) (Proj X q b) / X := by
    unfold linearPart remainder pair
    rw [← add_div, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl (fun n _ => ?_)
    unfold ref₀ ref₂
    ring
  rw [add_assoc, he]
  ring

theorem remainder_squares :
    remainder X q = squareCost X q 1 - squareCost X q (-1) := by
  unfold remainder squareCost pair
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

def tol (c : ℝ) (Y m : ℕ) := meanError Y m (progressionBudget c Y m)

theorem squareCap {δ : ℝ} (hX : 0 < X)
    (h₀ : ∀ n ∈ block X, |err₀ X q n| ≤ δ)
    (h₂ : ∀ n ∈ block X, |err₂ X q n| ≤ δ)
    {s : ℝ} (hs : |s| ≤ 1) :
    0 ≤ squareCost X q s ∧ squareCost X q s ≤ δ^2 := by
  have hx : (0:ℝ) < X := by positivity
  unfold squareCost
  refine ⟨by positivity, (div_le_iff₀ hx).mpr ?_⟩
  calc
    _ ≤ ∑ _n ∈ block X, δ^2 := by
      refine sum_le_sum fun n hn => ?_
      have h : |err₀ X q n + s * err₂ X q n| ≤ 2*δ := by
        apply (abs_add_le _ _).trans
        rw [abs_mul]
        have u := mul_le_mul_of_nonneg_right hs (abs_nonneg (err₂ X q n))
        linarith [h₀ n hn, h₂ n hn]
      have hh := mul_self_le_mul_self (abs_nonneg _) h
      rw [← sq, sq_abs] at hh
      nlinarith
    _ = _ := by rw [sum_const, card_block, nsmul_eq_mul, mul_comm]

theorem grh_squares (grh : Goldbach.GRH) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Y m : ℕ) [NeZero m], 2 ≤ Y → 2 * m ≤ Y →
      ∀ s : ℝ, |s| ≤ 1 →
        0 ≤ squareCost Y m s ∧ squareCost Y m s ≤ (tol c Y m)^2 := by
  obtain ⟨c,hc,h⟩ := both_AP_of_GRH grh
  refine ⟨c,hc,?_⟩
  intro Y m inst hY hm s hs
  obtain ⟨ha,hb⟩ := h Y m hY
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 3*Y by linarith)
  have hg : 0 ≤ progressionBudget c Y m := by unfold progressionBudget; positivity
  refine squareCap Y m (by omega) ?_ ?_ hs
  · intro n hn
    simpa only [err₀,model₀,add_zero,tol] using of_AP Y m hg hm ha n hn
  · exact of_AP Y m hg hm hb

/-- Logarithmic prime weights obtained from the zero list through one height. -/
def row (A : ℝ) (Y n : ℕ) := Real.log n * marks A (2 * Y + 2) n

def comparison (A : ℝ) (Y m : ℕ) [NeZero m] :=
  corrected Y m (row A Y) (fun n => row A Y (n+2))

theorem weighted_exact {A : ℝ} {Y : ℕ}
    (h : Exact A (2 * Y + 2)) :
    pair (block Y) (row A Y) (fun n => row A Y (n+2)) / Y = W Y := by
  let f := fun n : ℕ => if n ∈ block Y then Real.log n * Real.log (n+2:ℕ) else 0
  have hf := h f
  have hh : zeroLag A (2 * Y + 2) f =
      ((pair (block Y) (row A Y) (fun n => row A Y (n+2)) : ℝ) : ℂ) := by
    rw [zeroLag,cross_lag (Icc 2 (2 * Y + 2)) _ _ 2,FMZBands.lag_support_Icc,Nat.add_sub_cancel]
    apply congrArg Complex.ofReal
    rw [pair]
    have hu : block Y ⊆ Icc 2 (2*Y) := by
      intro n hn
      obtain ⟨a,b⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega,b⟩
    rw [← sum_subset hu (f := fun n => f n * marks A (2 * Y + 2) n *
      marks A (2 * Y + 2) (n+2)) (by intro n _ hn; simp [f,hn])]
    refine sum_congr rfl fun n hn => ?_
    simp only [f,hn,if_true,row]
    ring
  rw [hh] at hf
  have hf' := Complex.ofReal_injective hf
  rw [hf', W, primeOnlyBlock]
  congr 1
  have he : (starts (2 * Y + 2)).filter (fun n => n ∈ block Y) =
      (block Y).filter Twin := by
    ext n
    simp only [mem_filter, mem_starts, block, mem_Ioc]
    constructor
    · exact fun e => ⟨e.2,e.1.1⟩
    · exact fun e => ⟨⟨e.2,by omega⟩,e.1⟩
  unfold f
  rw [← sum_filter, he, ← sum_filter]
  exact sum_congr rfl fun n hn => by
    have ht : Twin n := (mem_filter.mp hn).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime ht.1,
      ArithmeticFunction.vonMangoldt_apply_prime ht.2]

end RiemannResearch.Analysis.PrimeShift
