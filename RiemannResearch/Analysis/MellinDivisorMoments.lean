import RiemannResearch.Analysis.MellinTruncation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# All fixed divisor moments used in the truncation of Notes 458 and 493

Count a selected divisor first, bound the remaining divisor count by
submultiplicativity, then drop the hyperbolic constraint. This gives
a recurrence for every harmonic moment and needs no prime number theorem.
-/
noncomputable section

open Finset Real Filter
namespace RiemannResearch.Analysis.CompositeMellinTransfer

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

theorem tau_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tau (a * b) ≤ tau a * tau b := by
  have h : (a*b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun z => z.1 * z.2) := by
    intro k hk
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hk).1
    exact mem_image.mpr ⟨(u,v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hv,hb.ne'⟩⟩, he⟩
  have h' := (card_le_card h).trans card_image_le
  rw [card_product] at h'
  unfold tau
  exact_mod_cast h'

def harmMoment (X j : ℕ) : ℝ := ∑ n ∈ Icc 1 X, tau n ^ j / n

theorem moment_step (X j : ℕ) : harmMoment X (j+1) ≤ harmMoment X j ^ 2 := by
  let s := Icc 1 X
  let A (n : ℕ) := n.divisors.image fun d => (d,n/d)
  let f (z : ℕ × ℕ) := (tau z.1 ^ j / z.1) * (tau z.2 ^ j / z.2)
  have pair {n : ℕ} (hn : n ∈ s) {z : ℕ × ℕ} (hz : z ∈ A n) :
      z.1 * z.2 = n ∧ z ∈ s ×ˢ s := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨h0,hX⟩ := mem_Icc.mp hn
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hd1 := Nat.le_of_dvd h0 (Nat.mem_divisors.mp hd).1
    exact ⟨he, mem_product.mpr ⟨mem_Icc.mpr ⟨hd0,hd1.trans hX⟩,
      mem_Icc.mpr ⟨Nat.div_pos hd1 hd0, (Nat.div_le_self _ _).trans hX⟩⟩⟩
  have hd : (↑s : Set ℕ).PairwiseDisjoint A := by
    intro m hm n hn hne
    exact disjoint_left.mpr fun _ hx hy => hne ((pair hm hx).1.symm.trans (pair hn hy).1)
  have sub : s.biUnion A ⊆ s ×ˢ s := by
    intro z hz
    obtain ⟨n,hn,h⟩ := mem_biUnion.mp hz
    exact (pair hn h).2
  calc
    _ ≤ ∑ n ∈ s, ∑ z ∈ A n, f z := by
      refine sum_le_sum fun n hn => ?_
      have hcard : (A n).card = n.divisors.card := card_image_of_injective _
        (fun a b h => congrArg Prod.fst h)
      calc
        _ = ∑ _z ∈ A n, tau n ^ j / (n : ℝ) := by
          rw [sum_const, nsmul_eq_mul, hcard, pow_succ]
          unfold tau
          ring
        _ ≤ _ := by
          refine sum_le_sum fun z hz => ?_
          obtain ⟨he,hs⟩ := pair hn hz
          obtain ⟨h1,h2⟩ := mem_product.mp hs
          have hmul := tau_mul (a := z.1) (b := z.2) (mem_Icc.mp h1).1 (mem_Icc.mp h2).1
          rw [he] at hmul
          refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg n) hmul j)
            (Nat.cast_nonneg n)).trans_eq ?_
          unfold f
          rw [mul_pow, ← he, Nat.cast_mul]
          ring
    _ = ∑ z ∈ s.biUnion A, f z := (sum_biUnion hd).symm
    _ ≤ ∑ z ∈ s ×ˢ s, f z := sum_le_sum_of_subset_of_nonneg sub fun z _ _ => by
      unfold f tau
      positivity
    _ = harmMoment X j ^ 2 := by
      rw [sum_product, sq]
      unfold harmMoment f
      simp only [← mul_sum, ← sum_mul, s]


theorem harmonic_moments (X j : ℕ) :
    harmMoment X j ≤ (1 + Real.log X) ^ (2 ^ j) := by
  induction j with
  | zero =>
    have hh := harmonic_le_one_add_log X
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
    simpa only [harmMoment, pow_zero, pow_one, one_div] using hh
  | succ j ih =>
    rw [pow_succ, pow_mul]
    exact (moment_step X j).trans (pow_le_pow_left₀
      (by unfold harmMoment tau; positivity) ih 2)

theorem fixed_moments (X j : ℕ) :
    ∑ n ∈ Icc 1 X, tau n ^ j ≤ X * (1 + Real.log X) ^ (2 ^ j) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_moments X j) (Nat.cast_nonneg _))
  unfold harmMoment
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hn).2
  rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm]
  exact mul_le_mul_of_nonneg_right hnX (by unfold tau; positivity)


theorem shifted_moment {X : ℕ} (hx : 2 ≤ X) (j k : ℕ) (hk : k ≤ 2) :
    ∑ n ∈ Ioc X (2 * X), tau (n + k) ^ j ≤
      (3 * X : ℝ) * (1 + Real.log (3 * X)) ^ (2 ^ j) := by
  have sub : (Ioc X (2 * X)).image (fun n => n + k) ⊆ Icc 1 (3 * X) := by
    intro m h
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr (by omega)
  have inj : Set.InjOn (fun n : ℕ => n + k) ↑(Ioc X (2 * X)) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  rw [← sum_image (f := fun n => tau n ^ j) inj]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold tau; positivity)).trans ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using fixed_moments (3 * X) j


set_option maxHeartbeats 800000 in
/-- This includes the sixteenth moment needed to control two squared
divisor counts in a fourth power. The exponent is kept symbolic. -/
theorem fourth_majorant {X : ℕ} (hx : 2 ≤ X) {c : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ n ∈ Ioc X (2 * X), |c n| ≤ D * tau n ^ 2 * tau (n+2) ^ 2) :
    ∑ n ∈ Ioc X (2 * X), c n ^ 4 ≤
      D ^ 4 * (6 * X * (1 + Real.log (3 * X)) ^ (2 ^ 16 : ℕ)) := by
  calc
    _ ≤ ∑ n ∈ Ioc X (2 * X), D ^ 4 * (tau n ^ 16 + tau (n + 2) ^ 16) := by
      refine sum_le_sum fun n hn => ?_
      calc
        c n ^ 4 = |c n| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        _ ≤ _ := by
          apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (h n hn) 4)
          rw [show (D * tau n ^ 2 * tau (n + 2) ^ 2) ^ 4 =
            D ^ 4 * (tau n ^ 8 * tau (n + 2) ^ 8) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [sq_nonneg (tau n ^ 8 - tau (n + 2) ^ 8), sq_nonneg (tau n ^ 8),
            sq_nonneg (tau (n + 2) ^ 8)]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hyp (x t : ℝ) : 3*x*t + 3*x*t = 6*x*t := by ring
      exact (add_le_add (shifted_moment hx 16 0 (by decide))
        (shifted_moment hx 16 2 le_rfl)).trans_eq (hyp _ _)


theorem log_moment_bound {X : ℕ} (hX : 1 ≤ Real.log X)
    (hx : 0 < (X : ℝ)) (j : ℕ) (D : ℝ) :
    D ^ 4 * (6 * X * (1 + Real.log (3 * X)) ^ j) ≤
      (D ^ 4 * 6 * 4 ^ j) * X * |Real.log X| ^ j := by
  rw [Real.log_mul (by norm_num) hx.ne']
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  have hL : 0 ≤ Real.log X := by linarith
  have h : 1 + (Real.log 3 + Real.log X) ≤ 4 * |Real.log X| := by
    rw [abs_of_nonneg hL]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h j) (show 0 ≤ 6 * (X : ℝ) by positivity)) (show 0 ≤ D ^ 4 by positivity)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem rapid_tau_loss (c : ℕ → ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ᶠ X in atTop, ∀ n ∈ Ioc X (2 * X), n ∉ eitherEnd X → c X n = 0)
    (hg : ∀ᶠ X in atTop, ∀ n ∈ Ioc X (2 * X),
      |c X n| ≤ D * tau n ^ 2 * tau (n + 2) ^ 2) :
    Rapid fun X => (∑ n ∈ Ioc X (2 * X), c X n ^ 2) / X := by
  refine rapid_joint (C := D ^ 4 * 6 * 4 ^ (2 ^ 16 : ℕ)) (j := 2 ^ 16) c hc ?_
  filter_upwards [hg, eventually_ge_atTop 2, large_pos,
    log_atTop_nat.eventually (eventually_ge_atTop 1)] with X h hx hp hL
  exact (fourth_majorant hx hD h).trans (log_moment_bound hL hp _ D)


end RiemannResearch.Analysis.CompositeMellinTransfer
