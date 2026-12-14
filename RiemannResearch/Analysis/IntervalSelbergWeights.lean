import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Finite Selberg weights for a translated interval
The quadratic-form strategy is the classical Selberg upper-bound sieve.
Compare Mathlib.NumberTheory.SelbergSieve, section QuadForm, and Heath-Brown,
Lectures on sieves (reference in the Mathlib module).
Here the indices run over the positive integers up to z. Möbius inversion prescribes the diagonal coordinates
μ(k)/k, which suffice without minimising the form.
-/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.IntervalSieve

/-- Unnormalised mass at the first divisor. -/
def mass (z : ℕ) : ℝ := ∑ k ∈ Icc 1 z, (μ k : ℝ)^2 / k

/-- Weights whose multiples sums invert the prescribed diagonal coordinates. -/
def weight (z d : ℕ) : ℝ :=
  (d : ℝ) * ∑ k ∈ Icc 1 z, if d ∣ k then (μ (k / d) : ℝ) * ((μ k : ℝ) / k) else 0

def score (z n : ℕ) : ℝ := ∑ d ∈ Icc 1 z, if d ∣ n then weight z d else 0

theorem weight_one (z : ℕ) : weight z 1 = mass z := by
  simp only [weight,mass,Nat.cast_one,one_mul,one_dvd,if_true,Nat.div_one,← mul_div_assoc,sq]

theorem score_rough {z n : ℕ} (hz : 1 ≤ z) (hn : z < n.minFac) :
    score z n = mass z := by
  rw [score, sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hz⟩), if_pos (one_dvd n), weight_one]
  intro d hd hne
  rw [mem_Icc] at hd
  exact if_neg fun h => (hn.not_ge ((Nat.minFac_le_of_dvd (by omega) h).trans hd.2))

private theorem mass_term_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (μ k : ℝ)^2 / k ∧ (μ k : ℝ)^2 / k ≤ 1 := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by positivity, (div_le_one (by linarith : (0:ℝ) < k)).mpr ?_⟩
  rcases moebius_eq_or k with h₀ | h₀ | h₀ <;> rw [h₀] <;> norm_num <;> linarith

theorem mass_bounds {z : ℕ} (hz : 1 ≤ z) : 1 ≤ mass z ∧ mass z ≤ z := by
  have hn (k : ℕ) (hk : k ∈ Icc 1 z) := mass_term_bounds (mem_Icc.mp hk).1
  constructor
  · have h := single_le_sum (f := fun k : ℕ => (μ k : ℝ)^2 / k)
      (fun k hk => (hn k hk).1) (mem_Icc.mpr ⟨le_rfl,hz⟩)
    simpa [mass] using h
  · unfold mass
    apply (sum_le_sum (fun k hk => (hn k hk).2)).trans_eq
    simp [Nat.card_Icc]

theorem weight_abs_le (z d : ℕ) : |weight z d| ≤ z := by
  unfold weight
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Icc 1 z, (1:ℝ) := by
      apply sum_le_sum
      intro k hk
      have hk0 : 0 < k := (mem_Icc.mp hk).1
      by_cases hd : d ∣ k
      · have hdk : (d : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk0 hd
        have hd0 : (0 : ℝ) ≤ d := by positivity
        have ha (i : ℕ) : |(μ i : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := i))
        rw [if_pos hd,abs_mul,abs_of_nonneg hd0,abs_mul,abs_div, Nat.abs_cast]
        apply (mul_le_mul_of_nonneg_left
          (mul_le_mul (ha _) (div_le_div_of_nonneg_right (ha k) (by positivity : (0:ℝ) ≤ k))
            (by positivity) zero_le_one) hd0).trans
        rw [one_mul, mul_one_div]
        exact (div_le_one (by positivity : (0:ℝ) < k)).mpr hdk
      · simp [hd]
    _ = _ := by simp [Nat.card_Icc]

private theorem divisors_upto {z k : ℕ} (hk : k ∈ Icc 1 z) :
    (Icc 1 z).filter (fun d => d ∣ k) = k.divisors := by
  have hk0 : 0 < k := (mem_Icc.mp hk).1
  ext i
  rw [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,hk0.ne'⟩,fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk0,(Nat.le_of_dvd hk0 h.1).trans (mem_Icc.mp hk).2⟩,h.1⟩⟩

private theorem multiple_inverse {z k : ℕ} (hk : k ∈ Icc 1 z) (l : ℕ) :
    (∑ d ∈ Icc 1 z, if d ∣ k then (μ (k/d) : ℝ) * (if l ∣ d then 1 else 0) else 0) =
      if k = l then 1 else 0 := by
  let f := fun i : ℕ => if i = l then (1:ℝ) else 0
  let g := fun i : ℕ => if l ∣ i then (1:ℝ) else 0
  have hg (n : ℕ) (hn : 0 < n) : ∑ i ∈ n.divisors, f i = g n := by
    simp [f,g,Nat.mem_divisors,hn.ne']
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hg k (mem_Icc.mp hk).1
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℝ) * g b)] at h
  rw [← sum_filter,divisors_upto hk]
  exact h

/-- Exact diagonal coordinates in the gcd form. -/
theorem weight_multiples {z l : ℕ} (hl : l ∈ Icc 1 z) :
    (∑ d ∈ Icc 1 z, if l ∣ d then weight z d / (d:ℝ) else 0) = (μ l : ℝ) / l := by
  let F := fun k d : ℕ =>
    (if d ∣ k then (μ (k/d) : ℝ) * (if l ∣ d then 1 else 0) else 0) * ((μ k : ℝ)/k)
  calc
    _ = ∑ d ∈ Icc 1 z, ∑ k ∈ Icc 1 z, F k d := by
      apply sum_congr rfl
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hd' : (d:ℝ) ≠ 0 := by positivity
      by_cases hl' : l ∣ d
      · rw [if_pos hl',weight,mul_div_cancel_left₀ _ hd']
        apply sum_congr rfl
        intro k _
        by_cases h : d ∣ k <;> simp [F,h,hl']
      · simp [F,hl']
    _ = ∑ k ∈ Icc 1 z, if k = l then (μ k : ℝ)/k else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      dsimp [F]
      rw [← sum_mul,multiple_inverse hk]
      split <;> simp
    _ = _ := by simp [hl]

private theorem reciprocal_square_bound (z : ℕ) :
    (∑ j ∈ Icc 1 z, (1 : ℝ) / (j : ℝ)^2) ≤ 2 := by
  let f := fun j : ℕ => -(2 / (j:ℝ))
  calc
    _ ≤ ∑ j ∈ Icc 1 z, (f (j+1) - f j) := by
      apply sum_le_sum
      intro j hj
      have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
      have hj0 : 0 < (j:ℝ) := by linarith
      dsimp [f]
      push_cast
      field_simp
      <;> nlinarith
    _ = f (z+1) - f 1 := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      exact sum_Ico_sub f (by omega)
    _ ≤ 2 := by
      dsimp [f]
      norm_num
      linarith [show 0 ≤ 2 / ((z : ℝ)+1) by positivity]

/-- Squarefree harmonic mass, with a fully finite lower bound.
Choose one square-times-squarefree factorisation for each index. -/
theorem log_le_two_mass (z : ℕ) : Real.log ((z:ℝ)+1) ≤ 2 * mass z := by
  classical
  choose a b he hsf using Nat.sq_mul_squarefree
  let F := fun n => (a n, b n)
  let U := Icc 1 z
  let G := fun p : ℕ × ℕ => (μ p.1 : ℝ)^2 / (p.1:ℝ) * (1 / (p.2:ℝ)^2)
  have hpos (n) (hn : n ∈ U) : 0 < a n ∧ 0 < b n := by
    have h0 : b n ^ 2 * a n ≠ 0 := by rw [he]; exact (show 0 < n from (mem_Icc.mp hn).1).ne'
    exact ⟨Nat.pos_of_ne_zero (fun e => h0 (by rw [e,mul_zero])),
      Nat.pos_of_ne_zero (fun e => h0 (by simp [e]))⟩
  have hmap : U.image F ⊆ U ×ˢ U := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb⟩ := hpos n hn
    have hn' : b n ^ 2 * a n ≤ z := (he n).le.trans (mem_Icc.mp hn).2
    have ha' := Nat.le_mul_of_pos_left (a n) (show 0 < b n ^ 2 by positivity)
    have hb' := Nat.le_mul_of_pos_right (b n ^ 2) ha
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,ha'.trans hn'⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_self_pow (by decide : 2 ≠ 0) (b n)).trans (hb'.trans hn')⟩⟩
  have hinj : Function.Injective F := by
    intro n m h
    have ha : a n = a m := congrArg Prod.fst h
    have hb : b n = b m := congrArg Prod.snd h
    exact (he n).symm.trans (by rw [ha,hb,he])
  have hH := log_add_one_le_harmonic z
  rw [harmonic_eq_sum_Icc] at hH
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one] at hH
  apply hH.trans
  calc
    _ = ∑ p ∈ U.image F, G p := by
      rw [sum_image hinj.injOn]
      apply sum_congr rfl
      intro n hn
      have hμ : (μ (a n) : ℝ)^2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree (hsf n)
      have hn' : (b n:ℝ)^2 * (a n:ℝ) = n := by exact_mod_cast he n
      dsimp [G,F]
      rw [hμ,← hn',mul_inv,one_div,one_div,mul_comm]
    _ ≤ ∑ p ∈ U ×ˢ U, G p := sum_le_sum_of_subset_of_nonneg hmap
      (fun p _ _ => by dsimp [G]; positivity)
    _ = mass z * ∑ j ∈ U, (1 : ℝ) / (j : ℝ)^2 := by
      rw [sum_product,mass,sum_mul]
      simp only [U,G,mul_sum]
    _ ≤ mass z * 2 := mul_le_mul_of_nonneg_left (reciprocal_square_bound z)
      (sum_nonneg fun _ _ => by positivity)
    _ = _ := mul_comm _ _

/-- Mean square of the finite sieve over complete residue classes. -/
def mainTerm (z : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, weight z d * weight z e / (Nat.lcm d e : ℝ)

private theorem gram_entry {z d e : ℕ} (hd : d ∈ Icc 1 z) (he : e ∈ Icc 1 z)
    (u v : ℝ) :
    u * v / (Nat.lcm d e : ℝ) =
      ∑ l ∈ Icc 1 z, (l.totient : ℝ) *
        (if l ∣ d then u / (d:ℝ) else 0) * (if l ∣ e then v / (e:ℝ) else 0) := by
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have he0 : 0 < e := (mem_Icc.mp he).1
  have hl0 := Nat.lcm_pos hd0 he0
  have hg : d.gcd e ∈ Icc 1 z := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left e hd0,
    (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d e)).trans (mem_Icc.mp hd).2⟩
  have hm : (d.gcd e:ℝ) * (Nat.lcm d e:ℝ) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  have ht : (∑ l ∈ (d.gcd e).divisors, (l.totient:ℝ)) = (d.gcd e:ℝ) := by
    exact_mod_cast Nat.sum_totient (d.gcd e)
  calc
    _ = (d.gcd e:ℝ) * (u/d) * (v/e) := by
      field_simp
      linarith only [congrArg (fun t : ℝ => u*v*t) hm]
    _ = ∑ l ∈ (d.gcd e).divisors, (l.totient:ℝ) * (u/d) * (v/e) := by
      rw [← ht,sum_mul,sum_mul]
    _ = _ := by
      rw [← divisors_upto hg,sum_filter]
      apply sum_congr rfl
      intro l _
      by_cases h₁ : l ∣ d <;> by_cases h₂ : l ∣ e <;>
        simp [Nat.dvd_gcd_iff,h₁,h₂]

/-- Exact Selberg diagonalisation, before estimating the totients. -/
theorem mainTerm_exact (z : ℕ) :
    mainTerm z = ∑ l ∈ Icc 1 z, (l.totient:ℝ) * ((μ l:ℝ)/l)^2 := by
  let F := fun l d : ℕ => if l ∣ d then weight z d / (d:ℝ) else 0
  calc
    _ = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, ∑ l ∈ Icc 1 z,
        (l.totient:ℝ) * F l d * F l e := by
      unfold mainTerm
      exact sum_congr rfl fun d hd => sum_congr rfl fun e he => gram_entry hd he _ _
    _ = ∑ l ∈ Icc 1 z, ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        (l.totient:ℝ) * F l d * F l e := by
      rw [eq_comm,sum_comm]
      exact sum_congr rfl fun d _ => sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      rw [← weight_multiples hl, sq, ← mul_assoc]
      simp only [F,mul_sum,sum_mul]
      exact sum_comm

theorem mainTerm_le (z : ℕ) : mainTerm z ≤ mass z := by
  rw [mainTerm_exact,mass]
  apply sum_le_sum
  intro l hl
  have h : (l.totient : ℝ) ≤ l := by exact_mod_cast Nat.totient_le l
  have hl0 : 0 < l := (mem_Icc.mp hl).1
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by field_simp)

end RiemannResearch.Analysis.IntervalSieve
