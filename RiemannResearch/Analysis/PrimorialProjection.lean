import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.FMZShiftTwoLabels
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinCRTConstant
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Arithmetic side of the displaced triangular test in FMZShiftTwoLabels.md, §1. -/
noncomputable section
open ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.FMZShiftTwo

def tent (H : ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then 0 else
  max (1 - |H * (Real.log k - Real.log n) - (1 - (n : ℝ) / H)|) 0

private theorem log_step {x y : ℝ} (hx : 0 < x) (hy : x + 1 ≤ y) :
    1 / (x + 1) ≤ Real.log y - Real.log x := by
  have hy' : 0 < y := by linarith
  rw [← Real.log_div hy'.ne' hx.ne']
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy' hx)
  rw [inv_div] at h
  refine le_trans ?_ h
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hy hx.le]

private theorem neighbor_lower {x H : ℝ} (hx : 0 < x) (hH : x + 1 ≤ H) :
    1 - 1 / H ≤ H * (Real.log (x + 1) - Real.log x) - (1 - x / H) := by
  have hp : 0 < H := by linarith
  have h := mul_le_mul_of_nonneg_left (log_step hx (le_refl (x + 1))) hp.le
  suffices hl : 1 - 1 / H ≤ H * (1 / (x + 1)) - (1 - x / H) by linarith only [h, hl]
  field_simp
  nlinarith [sq_nonneg (H - (x + 1))]

variable {n k : ℕ} {H : ℝ}

theorem tent_center (hn : 1 ≤ n) (hH : (n : ℝ) + 1 ≤ H) :
    tent H n n = (n : ℝ) / H := by
  have hp : 0 < H := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h : (n : ℝ) / H ≤ 1 := (div_le_one hp).mpr (by linarith)
  rw [tent, if_neg (by omega), sub_self, mul_zero, zero_sub, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr h), sub_sub_cancel, max_eq_left (by positivity)]

theorem tent_neighbor (hn : 1 ≤ n) (hH : (n : ℝ) + 1 ≤ H) :
    tent H n (n + 1) ≤ 1 / H := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < H := by linarith
  rw [tent, if_neg (by omega), Nat.cast_add, Nat.cast_one]
  refine max_le ?_ (by positivity)
  linarith [(neighbor_lower hx hH).trans (le_abs_self _)]

theorem tent_zero (hn : 1 ≤ n) (hH : (n : ℝ) + 1 ≤ H)
    (hk : k ≠ n) (hk' : k ≠ n + 1) : tent H n k = 0 := by
  by_cases hz : k = 0
  · simp [tent, hz]
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < H := by linarith
  rw [tent, if_neg hz]
  apply max_eq_right
  apply sub_nonpos.mpr
  rcases lt_or_gt_of_ne hk with h | h
  · have hu : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
    have hu' : 1 ≤ H * (1 / ((k : ℝ) + 1)) := by
      rw [← mul_div_assoc, mul_one, one_le_div (by positivity)]
      linarith
    have hb := hu'.trans (mul_le_mul_of_nonneg_left
      (log_step (by exact_mod_cast (Nat.pos_of_ne_zero hz) : 0 < (k : ℝ)) hu) hp.le)
    have he : (n : ℝ) / H ≤ 1 := (div_le_one hp).mpr (by linarith)
    exact le_trans (by linarith only [hb, he]) (neg_le_abs _)
  · have hu : (n : ℝ) + 1 + 1 ≤ k := by
      exact_mod_cast (show n + 1 + 1 ≤ k by omega)
    have hu' : 1 / H ≤ H * (1 / ((n : ℝ) + 1 + 1)) := by
      field_simp
      nlinarith [sq_nonneg (H - 2)]
    have hb := hu'.trans (mul_le_mul_of_nonneg_left
      (log_step (by positivity : 0 < (n : ℝ) + 1) hu) hp.le)
    have he := neighbor_lower (by linarith : 0 < (n : ℝ)) hH
    exact le_trans (by linarith only [hb, he]) (le_abs_self _)

def tentTerm (H : ℝ) (n k : ℕ) : ℝ :=
  H * tent H n k * Λ k / (Real.sqrt n * Real.sqrt k)

def tentSum (H : ℝ) (n : ℕ) : ℝ := ∑' k : ℕ, tentTerm H n k

theorem tent_sum_exact (hn : 1 ≤ n) (hH : (n : ℝ) + 1 ≤ H) :
    tentSum H n = Λ n + tentTerm H n (n+1) := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < H := by linarith
  have hc : tentTerm H n n = Λ n := by
    rw [tentTerm, tent_center hn hH, Real.mul_self_sqrt hx.le]
    field_simp
  unfold tentSum
  rw [tsum_eq_sum (s := ({n, n+1} : Finset ℕ)) ?_, Finset.sum_pair (show n ≠ n + 1 by omega), hc]
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [tentTerm, tent_zero hn hH hk.1 hk.2]

theorem tent_sum_bound (hn : 1 ≤ n) (hH : (n : ℝ) + 1 ≤ H) :
    0 ≤ tentSum H n - Λ n ∧ tentSum H n - Λ n ≤ Real.log (n+1 : ℕ) / n := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < H := by linarith
  have ht : 0 ≤ tent H n (n+1) := by
    rw [tent, if_neg (by omega)]
    exact le_max_right _ _
  have hu : H * tent H n (n+1) ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hp]
    exact tent_neighbor hn hH
  have hs : (n : ℝ) ≤ Real.sqrt n * Real.sqrt (↑(n+1 : ℕ)) := by
    calc
      _ = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hx.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        exact_mod_cast (show n ≤ n+1 by omega))) (Real.sqrt_nonneg _)
  have hv : H * tent H n (n+1) * Λ (n+1) ≤ Λ (n+1) :=
    mul_le_of_le_one_left vonMangoldt_nonneg hu
  rw [tent_sum_exact hn hH, add_sub_cancel_left, tentTerm]
  refine ⟨by positivity, ?_⟩
  exact (div_le_div_of_nonneg_right hv (hx.le.trans hs)).trans
    ((div_le_div_of_nonneg_left vonMangoldt_nonneg hx hs).trans
      (div_le_div_of_nonneg_right vonMangoldt_le_log hx.le))

end RiemannResearch.Analysis.FMZShiftTwo

namespace RiemannResearch.Analysis.FMZShiftTwo

/-- Only the pole, gamma factor and high-zero tail remain after exact arithmetic localization. -/
theorem tent_uniform {X n : ℕ} (hX : 1 ≤ X) (hn : X < n) (hu : n ≤ 2 * X + 2)
    {b E : ℝ} (h : |b + tentSum (2 * (X : ℝ) + 3) n - 1| ≤ E) :
    |b - (1 - Λ n)| ≤ E + Real.log (2 * (X : ℝ) + 3) / X := by
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hj : (n : ℝ) + 1 ≤ 2 * (X : ℝ) + 3 := by
    exact_mod_cast (show n + 1 ≤ 2 * X + 3 by omega)
  obtain ⟨h0,h1⟩ := tent_sum_bound (by omega : 1 ≤ n) hj
  have hm : Real.log (n+1 : ℕ) ≤ Real.log (2 * (X : ℝ) + 3) := by
    apply Real.log_le_log (by positivity)
    simpa only [Nat.cast_add, Nat.cast_one] using hj
  have hp : 0 ≤ Real.log (2 * (X : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hxn : (X : ℝ) ≤ n := by exact_mod_cast hn.le
  have h2 := h1.trans ((div_le_div_of_nonneg_right hm (hx.le.trans hxn)).trans
    (div_le_div_of_nonneg_left hp hx hxn))
  rw [abs_le] at h ⊢
  constructor <;> linarith

end RiemannResearch.Analysis.FMZShiftTwo

end

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.PrimorialProjection
open TwinPowerTransfer TwinPrimorialResidual LogarithmicPrimePairs

/-! Empirical means use each actual class size in the block, including incomplete
periods. See TwinPrimorialResidual.md, Projection, and FMZ Multi-Prime Limits §25. -/

variable (X q : ℕ) [NeZero q]

def fiber (a : ZMod q) : Finset ℕ := (block X).filter fun n => (n : ZMod q) = a

def classMean (f : ℕ → ℝ) (a : ZMod q) : ℝ :=
  (∑ n ∈ fiber X q a, f n) / (fiber X q a).card

def P (X q : ℕ) [NeZero q] (f : ℕ → ℝ) (n : ℕ) : ℝ := classMean X q f (n : ZMod q)

def residual (X q : ℕ) [NeZero q] (b c : ℕ → ℝ) : ℝ :=
  pair (block X) (fun n => b n - P X q b n) (fun n => c n - P X q c n) / X

def complement (b : ℕ → ℝ) (n : ℕ) := 1 - b n

theorem total (f : ℕ → ℝ) :
    ∑ a : ZMod q, ∑ n ∈ fiber X q a, f n = ∑ n ∈ block X, f n := by
  exact sum_fiberwise (block X) (fun n => (n : ZMod q)) f

theorem sum_P (f : ℕ → ℝ) (a : ZMod q) :
    ∑ n ∈ fiber X q a, P X q f n = ∑ n ∈ fiber X q a, f n := by
  calc
    _ = ∑ _n ∈ fiber X q a, classMean X q f a :=
      sum_congr rfl fun n hn => by
        change P X q f n = classMean X q f a
        rw [P, (mem_filter.mp hn).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, classMean]
      by_cases he : fiber X q a = ∅
      · simp [he]
      have hz : ((fiber X q a).card : ℝ) ≠ 0 := by
        exact_mod_cast (card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he))
      field_simp

theorem projected_mass (f : ℕ → ℝ) :
    ∑ n ∈ block X, P X q f n = ∑ n ∈ block X, f n := by
  rw [← total X q (P X q f), ← total X q f]
  exact sum_congr rfl fun a _ => sum_P X q f a

theorem orthogonal (f g : ℕ → ℝ) :
    pair (block X) (P X q f) (fun n => g n - P X q g n) = 0 := by
  unfold pair
  rw [← total X q]
  refine sum_eq_zero fun a _ => ?_
  calc
    _ = ∑ n ∈ fiber X q a, classMean X q f a * (g n - P X q g n) := by
      refine sum_congr rfl fun n hn => ?_
      change P X q f n * (g n - P X q g n) = _
      rw [show P X q f n = classMean X q f a by rw [P, (mem_filter.mp hn).2]]
    _ = 0 := by rw [← mul_sum, sum_sub_distrib, sum_P, sub_self, mul_zero]

theorem P_complement (b : ℕ → ℝ) {n : ℕ} (hn : n ∈ block X) :
    P X q (complement b) n = 1 - P X q b n := by
  have hp : 0 < ((fiber X q n).card : ℝ) := by
    exact_mod_cast (show 0 < (fiber X q n).card from
      card_pos.mpr ⟨n, mem_filter.mpr ⟨hn,rfl⟩⟩)
  simp only [P, classMean, complement, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [sub_div, div_self hp.ne']

theorem projected_split (b c : ℕ → ℝ) :
    residual X q b c =
    (pair (block X) (complement b) (complement c) -
      pair (block X) (P X q (complement b)) (P X q (complement c))) / X := by
  have hv : pair (block X) (fun i => complement b i - P X q (complement b) i)
      (P X q (complement c)) = 0 := by
    simpa only [pair, mul_comm] using orthogonal X q (complement c) (complement b)
  rw [← split_pair _ _ _ _ _ (orthogonal X q (complement b) (complement c)) hv]
  unfold residual pair
  congr 1
  refine sum_congr rfl fun n hn => ?_
  dsimp only
  rw [P_complement X q b hn, P_complement X q c hn]
  unfold complement
  ring

def Close (f g : ℕ → ℝ) (d : ℝ) := ∀ n ∈ block X, |f n - g n| ≤ d

theorem contract {f g : ℕ → ℝ} {d : ℝ} (h : Close X f g d) :
    Close X (P X q f) (P X q g) d := by
  intro n hn
  have hp : 0 < ((fiber X q n).card : ℝ) := by
    exact_mod_cast (show 0 < (fiber X q n).card from
      card_pos.mpr ⟨n, mem_filter.mpr ⟨hn,rfl⟩⟩)
  rw [P, P, classMean, classMean, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hp,
    div_le_iff₀ hp, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => h i (mem_filter.mp hi).1)

theorem chain {f g h : ℕ → ℝ} {a b : ℝ} (hf : Close X f g a)
    (hg : Close X g h b) : Close X f h (a+b) := by
  intro n hn
  exact (abs_sub_le _ (g n) _).trans (add_le_add (hf n hn) (hg n hn))

theorem card_block : (block X).card = X := by
  rw [block, Nat.card_Ioc]
  omega

theorem mass {f g : ℕ → ℝ} {d : ℝ} (h : Close X (P X q f) g d) :
    ∑ n ∈ block X, f n ≤ (∑ n ∈ block X, g n) + X * d := by
  rw [← projected_mass X q f]
  calc
    _ ≤ ∑ n ∈ block X, (g n + d) := sum_le_sum fun n hn => by
      linarith only [(abs_le.mp (h n hn)).2]
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_block]

theorem pair_error {f g u v : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (hf : Close X f u d) (hg : Close X g v d) :
    |pair (block X) f g - pair (block X) u v| ≤
      d * ((∑ n ∈ block X, u n) + (∑ n ∈ block X, v n) + X * d) := by
  unfold pair
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ block X, (d * u n + d * v n + d * d) := by
      refine sum_le_sum fun n hn => ?_
      rw [show f n * g n - u n * v n = (g n - v n) * u n +
          (f n - u n) * v n + (f n - u n) * (g n - v n) by ring]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (hu n), abs_of_nonneg (hv n)]
        exact add_le_add (mul_le_mul_of_nonneg_right (hg n hn) (hu n))
          (mul_le_mul_of_nonneg_right (hf n hn) (hv n))
      · rw [abs_mul]
        exact mul_le_mul (hf n hn) (hg n hn) (abs_nonneg _) hd
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
        nsmul_eq_mul, card_block]
      ring

def left (n : ℕ) : ℝ := Λ n
def right (n : ℕ) : ℝ := Λ (n+2)
def W := primeOnlyBlock X (2 * X) 2 / X

/-- The three signed discrepancies are preserved before applying any bound. -/
theorem exact_error (b c U V : ℕ → ℝ) (S : ℝ) :
    residual X q b c - (W X - S) =
    (pair (block X) (complement b) (complement c) - pair (block X) left right) / X -
    (pair (block X) (P X q (complement b)) (P X q (complement c)) -
        pair (block X) U V) / X -
    (pair (block X) U V / X - S) + leakage X / X := by
  rw [projected_split, W, leakage]
  have h : pair (block X) left right = raw X := rfl
  rw [h]
  ring

/-- A uniform finite bound using only one-row and one-class estimates.
No hypothesis on a shifted product of Mangoldt values occurs. -/
theorem estimate {b c U V : ℕ → ℝ} {e d S t : ℝ} (hx : 0 < X)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hs : e + d ≤ 1)
    (hb : Close X (complement b) left e) (hc : Close X (complement c) right e)
    (ha : Close X (P X q left) U d) (hz : Close X (P X q right) V d)
    (hu : ∀ n, 0 ≤ U n) (hv : ∀ n, 0 ≤ V n)
    (hm : ∑ n ∈ block X, U n ≤ 2 * (X : ℝ))
    (hn : ∑ n ∈ block X, V n ≤ 2 * (X : ℝ))
    (ht : |pair (block X) U V / X - S| ≤ t) :
    |residual X q b c - (W X - S)| ≤
      12 * e + 5 * d + t + |leakage X / X| := by
  have hX : (0 : ℝ) < X := by exact_mod_cast hx
  have hr := pair_error X he (fun n => show 0 ≤ left n from vonMangoldt_nonneg)
    (fun n => show 0 ≤ right n from vonMangoldt_nonneg) hb hc
  have hp := pair_error X (add_nonneg he hd) hu hv
    (chain X (contract X q hb) ha) (chain X (contract X q hc) hz)
  have ht₁ : |(pair (block X) (complement b) (complement c) -
      pair (block X) left right) / X| ≤ 7 * e := by
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
    refine hr.trans ?_
    rw [show 7 * e * X = e * (7 * X) by ring]
    refine mul_le_mul_of_nonneg_left ?_ he
    linarith only [mass X q ha, mass X q hz, hm, hn,
      mul_le_mul_of_nonneg_left hs hX.le, mul_nonneg hX.le hd,
      mul_nonneg hX.le he, hX]
  have ht₂ : |(pair (block X) (P X q (complement b)) (P X q (complement c)) -
      pair (block X) U V) / X| ≤ 5 * (e+d) := by
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
    refine hp.trans ?_
    rw [show 5 * (e+d) * X = (e+d) * (5 * X) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg he hd)
    linarith only [hm, hn, mul_le_mul_of_nonneg_left hs hX.le]
  rw [exact_error X q b c U V S]
  rw [abs_le] at ht₁ ht₂ ht ⊢
  constructor <;> linarith only [ht₁, ht₂, ht, neg_le_abs (leakage X / X),
    le_abs_self (leakage X / X)]

open FMZShiftTwo ActualZeroOrdinate

/-- Original common-height row, with multiplicities. -/
def sincRow (n : ℕ) :=
  ∑ i : Copies (FMZShiftTwo.height X ^ 2), FMZShiftTwo.detector X n
    (copyOrdinate (FMZShiftTwo.height X ^ 2) i)

def RowError (b : ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ n : ℕ, X < n → n ≤ 2 * X + 2 → |b n - (1 - Λ n)| ≤ e

theorem sinc_row_error (hx : 1 ≤ X) {E : ℝ}
    (h : ∀ n : ℕ, X < n → n ≤ 2 * X + 2 →
      |sincRow X n + tentSum (FMZShiftTwo.height X) n - 1| ≤ E) :
    RowError X (sincRow X) (E + Real.log (FMZShiftTwo.height X) / X) :=
  fun n hn hu => tent_uniform hx hn hu (h n hn hu)

theorem from_rows {b U V : ℕ → ℝ} {e d S t : ℝ} (hx : 0 < X)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hs : e + d ≤ 1) (hb : RowError X b e)
    (ha : Close X (P X q left) U d) (hz : Close X (P X q right) V d)
    (hu : ∀ n, 0 ≤ U n) (hv : ∀ n, 0 ≤ V n)
    (hm : ∑ n ∈ block X, U n ≤ 2 * (X : ℝ))
    (hn : ∑ n ∈ block X, V n ≤ 2 * (X : ℝ))
    (ht : |pair (block X) U V / X - S| ≤ t) :
    |residual X q b (fun n => b (n+2)) - (W X - S)| ≤
      12 * e + 5 * d + t + |leakage X / X| := by
  have hh (i : ℕ) (hi : X < i) (hj : i ≤ 2 * X + 2) : |1 - b i - Λ i| ≤ e := by
    rw [show 1 - b i - Λ i = -(b i - (1 - Λ i)) by ring, abs_neg]
    exact hb i hi hj
  refine estimate X q hx he hd hs ?_ ?_ ha hz hu hv hm hn ht
  · intro n h
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact hh n hl (by omega)
  · intro n h
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact hh (n+2) (by omega) (by omega)

#print axioms projected_split
#print axioms exact_error
#print axioms from_rows
#print axioms sinc_row_error

/-- A different compactly supported test for which the project already has the
complete explicit formula, including its high-zero estimate. -/
def smoothRow (φ : ℝ → ℂ) (n : ℕ) : ℝ :=
  1 - ∑ i : Copies (2 * LocalizedTwins.height X),
    CalibratedTwins.wave (LocalizedTwins.height X) (LocalizedTwins.kernel φ X) n i

open scoped ContDiff in
open RiemannResearch.RH.WeilExplicitFormula RiemannResearch.RH.SignedWeilCorrelation in
theorem smooth_row_error {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 16 ≤ Y →
      RowError Y (smoothRow Y φ) (C / Y) := by
  obtain ⟨A, ha, hA⟩ := LocalizedTwins.sixth hf hs
  have hc : HasCompactSupport φ := by
    apply (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).of_isClosed_subset (isClosed_tsupport φ)
    exact closure_minimal (show Function.support φ ⊆ Set.Icc (-1) 1 from
      fun x hx => abs_le.mp (hs x hx)) isClosed_Icc
  obtain ⟨u, hb⟩ := hf.continuous.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  let B := (LocalizedTwins.mass + 2) * (10 ^ 10 * A) + 8 * ‖φ u‖
  refine ⟨|B| / 8, by positivity, ?_⟩
  intro Y hY n hn hu
  have h₂ : (2 : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
  have h := LocalizedTwins.unnormalized (hf.of_le h₂) hs
    (norm_nonneg (φ u)) hb h0 ha hA hY hn hu
  unfold smoothRow
  rw [show ∀ a b : ℝ, 1 - a - (1 - b) = -(a - b) from fun a b => by ring, abs_neg]
  refine h.trans ?_
  change B * (1 / (8 * (Y : ℝ))) ≤ |B| / 8 / Y
  exact (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity :
    0 ≤ 1 / (8 * (Y : ℝ)))).trans (le_of_eq (by ring))

#print axioms smooth_row_error

open scoped Classical in
def profile (a : ZMod q) : ℝ := if IsUnit a then (q : ℝ) / q.totient else 0

def period : ℝ := (∑ a : ZMod q, profile q a * profile q (a+2)) / q

theorem profile_bounds (a : ZMod q) :
    0 ≤ profile q a ∧ profile q a ≤ q := by
  have ht : (1 : ℝ) ≤ q.totient :=
    by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  unfold profile
  split
  · exact ⟨by positivity, div_le_self (by positivity) ht⟩
  · exact ⟨le_rfl, by positivity⟩

theorem profile_prod {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (a : ZMod (m * n)) :
    profile (m * n) a = profile m (ZMod.chineseRemainder h a).1 *
      profile n (ZMod.chineseRemainder h a).2 := by
  let e := ZMod.chineseRemainder h
  have hu : IsUnit a ↔ IsUnit (e a).1 ∧ IsUnit (e a).2 := by
    rw [← Prod.isUnit_iff]
    exact ⟨fun ha => ha.map e, fun ha => by simpa using ha.map e.symm⟩
  change profile (m * n) a = profile m (e a).1 * profile n (e a).2
  unfold profile
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul]
  by_cases hl : IsUnit (e a).1 <;> by_cases hr : IsUnit (e a).2 <;>
    simp [hu, hl, hr, div_eq_mul_inv]
  ring

theorem period_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    period (m * n) = period m * period n := by
  let f (a : ZMod m) := profile m a * profile m (a+2)
  let g (a : ZMod n) := profile n a * profile n (a+2)
  have hs : (∑ a : ZMod (m * n), profile (m * n) a * profile (m * n) (a+2)) =
      (∑ a, f a) * ∑ a, g a := by
    refine (Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _
      (fun x => f x.1 * g x.2) ?_).trans ?_
    · intro a
      rw [profile_prod h, profile_prod h]
      simp [f, g, map_ofNat]
      ring
    · rw [Fintype.sum_prod_type, sum_mul]
      exact sum_congr rfl fun a _ => (mul_sum univ g (f a)).symm
  unfold period
  rw [hs, Nat.cast_mul, div_mul_div_comm]

theorem period_prime (hp : q.Prime) : period q = TwinCRT.localRatio q := by
  let _ : Fact q.Prime := ⟨hp⟩
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs : (∑ a : ZMod q, profile q a * profile q (a+2)) =
      ∑ _a ∈ TwinCRT.allowed q, ((q : ℝ) / q.totient) ^ 2 := by
    have hh : TwinCRT.allowed q = univ.filter (fun a : ZMod q => a ∈ TwinCRT.allowed q) := by
      ext a
      simp
    conv => rhs; rw [hh, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    simp only [TwinCRT.mem_allowed_iff, profile]
    by_cases ha : IsUnit a <;> by_cases hb : IsUnit (a+2) <;>
      simp only [ha, hb] <;> simp [sq]
  unfold period TwinCRT.localRatio
  rw [hs, sum_const, nsmul_eq_mul]
  field_simp

open TwinCRT in
def wheel (s : Finset OddPrime) := (∏ p ∈ s, p.val) * 2

open TwinCRT in
instance (s : Finset OddPrime) : NeZero (wheel s) :=
  ⟨mul_ne_zero (prod_ne_zero_iff.mpr fun p _ => p.property.1.ne_zero) (by decide)⟩

theorem period_congr {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    period m = period n := by subst n; rfl

open TwinCRT in
theorem wheel_period (s : Finset OddPrime) :
    period (wheel s) = 2 * ∏ p ∈ s, oddFactor p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [period_congr (show wheel ∅ = 2 by simp [wheel]), period_prime 2 Nat.prime_two,
      localRatio_two, prod_empty, mul_one]
  | @insert p s hp hi =>
    let _ : NeZero p.val := ⟨p.property.1.ne_zero⟩
    have h : p.val.Coprime (wheel s) := by
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.prod_right
        intro r hr
        apply (Nat.coprime_primes p.property.1 r.property.1).mpr
        exact fun he => hp ((Subtype.ext he : p = r).symm ▸ hr)
      · exact (Nat.coprime_primes p.property.1 Nat.prime_two).mpr (ne_of_gt p.property.2)
    have he : wheel (insert p s) = p.val * wheel s := by
      rw [wheel, prod_insert hp, wheel, mul_assoc]
    rw [period_congr he, period_mul h, period_prime _ p.property.1, localRatio_odd p,
      hi, prod_insert hp]
    ring

open TwinCRT in
theorem wheel_limit :
    Tendsto (fun s : Finset OddPrime => period (wheel s)) atTop (𝓝 S) := by
  simp_rw [wheel_period]
  have hh : Tendsto (fun s : Finset OddPrime => ∏ p ∈ s, oddFactor p)
      atTop (𝓝 (∏' p, oddFactor p)) := oddFactor_hasProd
  exact hh.const_mul 2

theorem one_period (f : ZMod q → ℝ) (k : ℕ) :
    (∑ n ∈ Ioc k (k+q), f n) = ∑ a, f a := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft ((k : ZMod q)+1)) f)
  refine sum_bij' (fun n _ => ((n-k-1 : ℕ) : ZMod q))
    (fun a _ => k+1+a.val) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro a _
    exact mem_Ioc.mpr (by have := a.val_lt; omega)
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro a _
    rw [show k+1+a.val-k-1 = a.val by omega, ZMod.natCast_zmod_val]
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    change f n = f ((k : ZMod q)+1+↑(n-k-1 : ℕ))
    have e := congrArg (fun t : ℕ => (t : ZMod q)) (show k+1+(n-k-1) = n by omega)
    push_cast at e
    rw [e]

theorem partial_period (f : ZMod q → ℝ) (hf : ∀ a, 0 ≤ f a) (k Y : ℕ) :
    |(q : ℝ) * (∑ n ∈ Ioc k (k+Y), f n) - Y * ∑ a, f a| ≤
      q * ∑ a, f a := by
  have hq := NeZero.pos q
  have hpos : 0 ≤ ∑ a, f a := sum_nonneg fun a _ => hf a
  induction Y using Nat.strong_induction_on with
  | h Y ih =>
    by_cases h : q ≤ Y
    · have hrec := ih (Y-q) (by omega)
      have hsplit : (∑ n ∈ Ioc k (k+Y), f n) =
          (∑ n ∈ Ioc k (k+(Y-q)), f n) + ∑ a, f a := by
        rw [← one_period q f (k+(Y-q)), ← Ico_add_one_add_one_eq_Ioc,
          ← Ico_add_one_add_one_eq_Ioc, ← Ico_add_one_add_one_eq_Ioc,
          sum_Ico_consecutive _ (by omega) (by omega),
          show k+(Y-q)+q = k+Y by omega]
      rw [hsplit, show (q : ℝ) * ((∑ n ∈ Ioc k (k+(Y-q)), f n) + ∑ a, f a) -
           Y * ∑ a, f a = (q : ℝ) * (∑ n ∈ Ioc k (k+(Y-q)), f n) -
           ((Y-q : ℕ) : ℝ) * ∑ a, f a by rw [Nat.cast_sub h]; ring]
      exact hrec
    · have hsum : (∑ n ∈ Ioc k (k+Y), f n) ≤ ∑ a, f a := by
        rw [← one_period q f k]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hf n)
        intro n hn
        rw [mem_Ioc] at hn ⊢
        omega
      have hsub : (Y : ℝ) ≤ q := by exact_mod_cast (show Y ≤ q by omega)
      have hnon : 0 ≤ (∑ n ∈ Ioc k (k+Y), f n) := sum_nonneg fun n _ => hf n
      rw [abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_right hsub hpos,
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) q),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) Y) hpos,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hnon]

theorem block_period (f : ZMod q → ℝ) (hf : ∀ a, 0 ≤ f a) :
    |(∑ n ∈ block X, f n) - X * ((∑ a, f a) / q)| ≤ ∑ a, f a := by
  have h := partial_period q f hf X X
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [block, two_mul]
  apply le_of_mul_le_mul_left _ hq
  rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, mul_sub, show (q : ℝ) * (X * ((∑ a, f a) / q)) =
    X * ∑ a, f a by field_simp]
  exact h

theorem profile_mass : ∑ a : ZMod q, profile q a = (q : ℝ) := by
  classical
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : (univ.filter (fun a : ZMod q => IsUnit a)).card = q.totient := by
    rw [← ZMod.card_units_eq_totient q, ← card_univ]
    symm
    refine card_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_
    · exact fun u _ => mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
    · exact fun _ _ _ _ h => Units.ext h
    · intro a ha
      exact ⟨(mem_filter.mp ha).2.unit, mem_univ _, rfl⟩
  unfold profile
  rw [← sum_filter, sum_const, nsmul_eq_mul, hc]
  field_simp

theorem profile_block (a : ZMod q) (hq : q ≤ X) :
    ∑ n ∈ block X, profile q ((n : ZMod q)+a) ≤ 2 * (X : ℝ) := by
  have hz : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h := block_period X q (fun z => profile q (z+a))
    (fun z => (profile_bounds q (z+a)).1)
  have hm : (∑ z : ZMod q, profile q (z+a)) = (q : ℝ) :=
    (Equiv.sum_comp (Equiv.addRight a) (profile q)).trans (profile_mass q)
  rw [hm, div_self hz] at h
  linarith [(abs_le.mp h).2, show (q : ℝ) ≤ X by exact_mod_cast hq]

def model₀ (q : ℕ) [NeZero q] (n : ℕ) : ℝ := profile q (n : ZMod q)
def model₂ (q : ℕ) [NeZero q] (n : ℕ) : ℝ := profile q ((n : ZMod q)+2)

theorem period_error (hx : 0 < X) :
    |pair (block X) (model₀ q) (model₂ q) / X - period q| ≤
      q * period q / X := by
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h := block_period X q (fun a => profile q a * profile q (a+2))
    (fun a => mul_nonneg (profile_bounds q a).1 (profile_bounds q (a+2)).1)
  have he : (q : ℝ) * period q = ∑ a : ZMod q, profile q a * profile q (a+2) := by
    unfold period
    field_simp
  rw [show pair (block X) (model₀ q) (model₂ q) / X - period q =
      (pair (block X) (model₀ q) (model₂ q) - X * period q) / X by field_simp,
    abs_div, abs_of_pos hx', he]
  exact div_le_div_of_nonneg_right h hx'.le

/-- The only arithmetic input here is the uniform one-class mean estimate.
The period and the prime-power leakage are handled internally. -/
theorem residual_bound {b : ℕ → ℝ} {e d : ℝ} (hq : q ≤ X)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hs : e + d ≤ 1) (hb : RowError X b e)
    (ha : Close X (P X q left) (model₀ q) d)
    (hz : Close X (P X q right) (model₂ q) d) :
    |residual X q b (fun n => b (n+2)) - (W X - period q)| ≤
      12 * e + 5 * d + q * period q / X + |leakage X / X| := by
  have hx := lt_of_lt_of_le (NeZero.pos q) hq
  refine from_rows X q hx he hd hs hb ha hz
    (fun n => (profile_bounds q n).1) (fun n => (profile_bounds q ((n : ZMod q)+2)).1)
    ?_ (profile_block X q 2 hq) (period_error X q hx)
  simpa only [add_zero, model₀] using profile_block X q 0 hq

#print axioms wheel_period
#print axioms residual_bound

theorem size_error (a : ZMod q) :
    |((fiber X q a).card : ℝ) - (X : ℝ) / q| ≤ 1 := by
  have h := block_period X q (fun z => if z = a then 1 else 0)
    (fun z => by split <;> norm_num)
  have hc : (∑ n ∈ block X, if (n : ZMod q) = a then (1 : ℝ) else 0) =
      ((fiber X q a).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hh : (∑ z : ZMod q, if z = a then (1 : ℝ) else 0) = 1 := by simp
  rw [hc, hh, ← mul_div_assoc, mul_one] at h
  exact h

def AP (f : ℕ → ℝ) (shift : ZMod q) (G : ℝ) : Prop :=
  ∀ a : ZMod q, |(∑ n ∈ fiber X q a, f n) -
    ((X : ℝ) / q) * profile q (a+shift)| ≤ G

def meanError (X q : ℕ) (G : ℝ) : ℝ := 2 * (q : ℝ) * (G + q) / X

theorem of_AP {f : ℕ → ℝ} {s : ZMod q} {G : ℝ} (hG : 0 ≤ G)
    (hx : 2 * q ≤ X) (h : AP X q f s G) :
    Close X (P X q f) (fun n => profile q ((n : ZMod q)+s)) (meanError X q G) := by
  intro n hn
  let N : ℝ := (fiber X q n).card
  let F := profile q ((n : ZMod q)+s)
  let A := ∑ i ∈ fiber X q n, f i
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hx' : (2 : ℝ) * q ≤ X := by exact_mod_cast hx
  have hX : (0 : ℝ) < X := by linarith
  have hn' : 0 < N := by
    unfold N
    exact_mod_cast (show 0 < (fiber X q n).card from
      card_pos.mpr ⟨n, mem_filter.mpr ⟨hn,rfl⟩⟩)
  have hN : |N - (X : ℝ) / q| ≤ 1 := size_error X q n
  have hl : (X : ℝ) ≤ 2 * q * N := by
    have he : (X : ℝ) / q ≤ N + 1 := by linarith [(abs_le.mp hN).1]
    linarith [(div_le_iff₀ hq).mp he]
  have hm : |A - N * F| ≤ G + q := by
    have he : |A - (X : ℝ) / q * F| ≤ G := h n
    refine (abs_sub_le _ ((X : ℝ) / q * F) _).trans (add_le_add he ?_)
    have hF : 0 ≤ F := (profile_bounds q _).1
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg hF]
    exact (mul_le_of_le_one_left (profile_bounds q _).1 hN).trans (profile_bounds q _).2
  change |A / N - F| ≤ 2 * q * (G + q) / (X : ℝ)
  rw [show A / N - F = (A - N * F) / N by field_simp, abs_div, abs_of_pos hn',
    div_le_div_iff₀ hn' hX]
  exact (mul_le_mul_of_nonneg_right hm hX.le).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ G + q)).trans (le_of_eq (by ring)))

theorem analytic_approximation {b : ℕ → ℝ} {e G : ℝ} (hq : 2 * q ≤ X)
    (he : 0 ≤ e) (hG : 0 ≤ G) (hs : e + meanError X q G ≤ 1) (hb : RowError X b e)
    (ha : AP X q left 0 G) (hz : AP X q right 2 G) :
    |residual X q b (fun n => b (n+2)) - (W X - period q)| ≤
      12 * e + 5 * meanError X q G + q * period q / X + |leakage X / X| := by
  have hd : 0 ≤ meanError X q G := by unfold meanError; positivity
  have hz' : Close X (P X q right) (model₂ q) (meanError X q G) := of_AP X q hG hq hz
  refine residual_bound X q (by omega) he hd hs hb ?_ hz'
  intro n hn
  simpa only [add_zero, model₀] using of_AP X q hG hq ha n hn

#print axioms analytic_approximation

def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def band (X n : ℕ) : ℝ := smoothRow X (fun t => (bump t : ℂ)) n

/-- A concrete spectral row with no explicit formula or tail hypothesis.
Compare the construction of TwinLogFilter.profile in TwinLogOrdinate.lean. -/
theorem band_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 16 ≤ Y → RowError Y (band Y) (C / Y) := by
  apply smooth_row_error (φ := fun t => (bump t : ℂ))
  · exact Complex.ofRealCLM.contDiff.comp bump.contDiff
  · intro u hu
    by_contra! h
    have hz := bump.zero_of_le_dist (x := u) (by
      rw [Real.dist_eq, sub_zero]
      exact h.le)
    exact hu (by simp [hz])
  · have h := bump.one_of_mem_closedBall (x := 0)
      (Metric.mem_closedBall_self bump.rIn_pos.le)
    simp [h]

theorem band_residual :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 16 ≤ Y → ∀ (m : ℕ) [NeZero m], 2 * m ≤ Y →
      ∀ G : ℝ, 0 ≤ G → C / Y + meanError Y m G ≤ 1 →
      AP Y m left 0 G → AP Y m right 2 G →
      |residual Y m (band Y) (fun n => band Y (n+2)) - (W Y - period m)| ≤
        12 * (C / Y) + 5 * meanError Y m G + m * period m / Y + |leakage Y / Y| := by
  obtain ⟨C,hC,hb⟩ := band_error
  refine ⟨C,hC,?_⟩
  intro Y hY m inst hm G hG hs ha hz
  exact analytic_approximation Y m hm (by positivity) hG hs (hb Y hY) ha hz

#print axioms band_residual

open TwinCRT in
/-- The strict-margin equivalence now takes individual row and class
estimates as inputs. No asymptotic correlation estimate is assumed. -/
theorem sign_iff (s : ℕ → Finset OddPrime) (b : ℕ → ℕ → ℝ) (e G : ℕ → ℝ)
    (hs : Tendsto s atTop atTop)
    (hq : Tendsto (fun n => (wheel (s n) : ℝ) / n) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hd : Tendsto (fun n => meanError n (wheel (s n)) (G n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 2 * wheel (s n) ≤ n ∧ 0 ≤ e n ∧ 0 ≤ G n ∧
      RowError n (b n) (e n) ∧ AP n (wheel (s n)) left 0 (G n) ∧
      AP n (wheel (s n)) right 2 (G n)) :
    OftenAbove (fun n => residual n (wheel (s n)) (b n) (fun i => b n (i+2))) (-S) ↔
      OftenAbove W 0 := by
  have hp : Tendsto (fun n => period (wheel (s n))) atTop (𝓝 S) := wheel_limit.comp hs
  have hsum : Tendsto (fun n => e n + meanError n (wheel (s n)) (G n)) atTop (𝓝 0) :=
    by simpa using he.add hd
  have hsmall := (tendsto_order.1 hsum).2 1 zero_lt_one
  have hlim : Tendsto (fun n => 12 * e n + 5 * meanError n (wheel (s n)) (G n) +
      ((wheel (s n) : ℝ) / n) * period (wheel (s n)) + |leakage n / n| +
      |S - period (wheel (s n))|) atTop (𝓝 0) := by
    have hC : Tendsto (fun _ : ℕ => S) atTop (𝓝 S) := tendsto_const_nhds
    simpa only [mul_zero, zero_mul, sub_self, abs_zero, add_zero] using
      ((((he.const_mul 12).add (hd.const_mul 5)).add (hq.mul hp)).add
        leakage_zero.abs).add (hC.sub hp).abs
  apply TwinPrimorialResidual.strict_iff
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.and hsmall).and
    ((tendsto_order.1 hlim).2 ε hε))
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨⟨⟨hnq,hne,hnG,hr,ha,hz⟩,hdn⟩,hb⟩ := hN n hn
  have h₁ := analytic_approximation n (wheel (s n)) hnq hne hnG
    (le_of_lt hdn) hr ha hz
  rw [div_mul_eq_mul_div] at hb
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith only [h₁,hb,le_abs_self (S - period (wheel (s n))),
    neg_le_abs (S - period (wheel (s n)))]

#print axioms sign_iff

end RiemannResearch.Analysis.PrimorialProjection
