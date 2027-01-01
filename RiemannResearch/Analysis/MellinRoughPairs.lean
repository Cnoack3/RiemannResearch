import RiemannResearch.Analysis.CompositeMellinWidths
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common-divisor error in the rough double sum

Source: Note 487, last paragraph. We majorize the overlap by a sum over all
common divisors above the cutoff and telescope an inverse-square tail.
-/
noncomputable section
open Filter Finset Real
open scoped Topology

namespace RiemannResearch.Analysis.CompositeMellinTransfer

def roughRange (X N : ℕ) := (Icc 1 N).filter (fun d => d.Coprime (wheel X (zetaCut X)))

def signedRecip (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ) / n

def overlapMass (X N : ℕ) : ℝ :=
  ∑ d ∈ roughRange X N, ∑ e ∈ roughRange X N,
    if d.Coprime e then 0 else signedRecip d * signedRecip e

private def packet (k n : ℕ) : ℝ := if k ∣ n then (n : ℝ)⁻¹ else 0

private theorem packet_nonneg (k n : ℕ) : 0 ≤ packet k n := by
  unfold packet
  split <;> positivity

private theorem packet_bound {k X : ℕ} (hk : 0 < k) (s : Finset ℕ) (hs : s ⊆ Icc 1 X) :
    ∑ d ∈ s, packet k d ≤ (k : ℝ)⁻¹ * (1 + log X) := by
  let D := s.filter fun n => k ∣ n
  have hinj : Set.InjOn (fun d : ℕ => d / k) ↑D := by
    intro x hx y hy h
    change x / k = y / k at h
    have eq := congrArg (fun a => a*k) h
    simpa only [Nat.div_mul_cancel (mem_filter.mp hx).2,
      Nat.div_mul_cancel (mem_filter.mp hy).2] using eq
  have sub : D.image (fun d => d / k) ⊆ Icc 1 X := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    obtain ⟨hds,hkd⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hds)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hkd) hk, (Nat.div_le_self d k).trans h₂⟩
  have hh := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  calc
    _ = (k : ℝ)⁻¹ * ∑ n ∈ D.image (fun d => d / k), (n : ℝ)⁻¹ := by
      unfold packet
      rw [← sum_filter, sum_image hinj, mul_sum]
      apply sum_congr rfl
      intro d hd
      have h : (k : ℝ) * (↑(d / k) : ℝ) = d := by
        exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp hd).2
      rw [← mul_inv, h]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans hh) (by positivity)


private theorem tail_sq {A : ℕ} (hA : 0 < A) (X : ℕ) :
    ∑ k ∈ Ioc A X, ((k : ℝ)⁻¹)^2 ≤ (A : ℝ)⁻¹ := by
  by_cases h : X ≤ A
  · rw [Ioc_eq_empty_of_le h, sum_empty]
    positivity
  have h' : A ≤ X := by omega
  suffices hh : ∑ k ∈ Ioc A X, ((k : ℝ)⁻¹)^2 ≤ (A : ℝ)⁻¹ - (X : ℝ)⁻¹ by
    exact hh.trans (sub_le_self _ (by positivity))
  clear h
  induction X, h' using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have e : Ioc A (n+1) = insert (n+1) (Ioc A n) := by
      ext k
      simp only [mem_Ioc, mem_insert]
      omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (hA.trans_le hn)
    rw [e, sum_insert (by simp), Nat.cast_succ]
    have ht : (((n : ℝ)+1)⁻¹)^2 ≤ (n : ℝ)⁻¹ - ((n : ℝ)+1)⁻¹ := by
      field_simp
      linarith
    linarith

private theorem packet_dom {X N d e : ℕ} (hN : N ≤ X) (hd : d ∈ roughRange X N) :
    |if d.Coprime e then (0 : ℝ) else signedRecip d * signedRecip e| ≤
      ∑ k ∈ Ioc ⌊zetaCut X⌋₊ X, packet k d * packet k e := by
  split
  · rw [abs_zero]
    exact sum_nonneg fun _ _ => mul_nonneg (packet_nonneg _ _) (packet_nonneg _ _)
  next h =>
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show d.gcd e ≠ 1 from h)
    have hpd := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpe := hpg.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨hds,hdc⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hds
    have hpx : p ≤ X := (Nat.le_of_dvd h₁ hpd).trans (h₂.trans hN)
    have hpk : ⌊zetaCut X⌋₊ < p := by
      by_contra! hle
      have hpw : p ∣ wheel X (zetaCut X) := dvd_prod_of_mem (fun n : ℕ => n)
        (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpx), hp,
          (Nat.le_floor_iff (Real.exp_pos _).le).mp hle⟩)
      exact hp.coprime_iff_not_dvd.mp (hdc.of_dvd_left hpd) hpw
    have hb (a : ℕ) : |signedRecip a| ≤ (a : ℝ)⁻¹ := by
      rw [signedRecip, abs_div, Nat.abs_cast, ← one_div]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)) (by positivity)
    refine le_trans ?_ (single_le_sum (f := fun k => packet k d * packet k e)
      (fun k _ => mul_nonneg (packet_nonneg _ _) (packet_nonneg _ _))
      (mem_Ioc.mpr ⟨hpk,hpx⟩))
    rw [abs_mul, packet, packet, if_pos hpd, if_pos hpe]
    exact mul_le_mul (hb d) (hb e) (abs_nonneg _) (by positivity)


theorem overlap_bound {X N : ℕ} (hN : N ≤ X) (hz : 0 < ⌊zetaCut X⌋₊) :
    |overlapMass X N| ≤ (1 + log X)^2 * (⌊zetaCut X⌋₊ : ℝ)⁻¹ := by
  let R := roughRange X N
  let I := Ioc ⌊zetaCut X⌋₊ X
  have hs : R ⊆ Icc 1 X := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨h₁,h₂.trans hN⟩
  calc
    _ ≤ ∑ d ∈ R, ∑ e ∈ R, ∑ k ∈ I, packet k d * packet k e := by
      unfold overlapMass
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro d hd
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => packet_dom hN hd)
    _ = ∑ k ∈ I, (∑ d ∈ R, packet k d)^2 := by
      simp_rw [sum_comm (s := R) (t := I)]
      refine sum_congr rfl fun k _ => ?_
      rw [sq, sum_mul]
      simp only [mul_sum]
    _ ≤ ∑ k ∈ I, (1 + log X)^2 * ((k : ℝ)⁻¹)^2 := by
      refine sum_le_sum fun k hk => ?_
      rw [mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => packet_nonneg _ _)
        (packet_bound (hz.trans (mem_Ioc.mp hk).1) R hs) 2
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_sq hz X) (sq_nonneg _)


theorem overlap_rapid (N : ℕ → ℕ) (hN : ∀ᶠ X in atTop, N X ≤ X) :
    Rapid fun X => overlapMass X (N X) := by
  intro a
  have h := (rapid_buffer (a+2)).const_mul (4 : ℝ)
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [hN, log_atTop_nat.eventually (eventually_ge_atTop 1),
    small_atTop.eventually (eventually_ge_atTop 6250),
    buffer_atTop.eventually (eventually_ge_atTop 2)] with X hn hl hs hk
  change 1 ≤ Real.log X at hl
  have hs0 : 0 < small X := by linarith
  have hx : 0 < log X := by linarith
  have hb : buffer X ^ 2 ≤ zetaCut X := by
    unfold buffer zetaCut
    rw [sq, ← Real.exp_add, Real.exp_le_exp, le_div_iff₀ (by positivity)]
    calc
      _ = 2 * small X ^ 4 := by ring
      _ ≤ Real.log X := (exp_dom_four hs).trans_eq (Real.exp_log hx)
  have hfloor : buffer X ≤ (⌊zetaCut X⌋₊ : ℝ) := by
    nlinarith [Nat.lt_floor_add_one (zetaCut X)]
  have hz : 0 < (⌊zetaCut X⌋₊ : ℝ) := by linarith
  rw [abs_of_pos hx]
  have inv : (⌊zetaCut X⌋₊ : ℝ)⁻¹ ≤ 1 / buffer X := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) hfloor
  refine (mul_le_mul_of_nonneg_left (overlap_bound hn (by exact_mod_cast hz))
    (show 0 ≤ log X ^ a by positivity)).trans ?_
  calc
    _ ≤ log X ^ a * (4 * log X ^ 2 * (1 / buffer X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith) inv (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by rw [pow_add]; ring


def roughPair (X N : ℕ) : ℝ :=
  ∑ d ∈ roughRange X N, ∑ e ∈ roughRange X N,
    if d.Coprime e then signedRecip d * signedRecip e else 0

theorem pair_split (X N : ℕ) :
    roughPair X N + overlapMass X N =
      (∑ d ∈ roughRange X N, signedRecip d)^2 := by
  unfold roughPair overlapMass
  rw [← sum_add_distrib, sq, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp

theorem pair_rapid_of_mean (N : ℕ → ℕ) (hn : ∀ᶠ X in atTop, N X ≤ X)
    (hm : Rapid fun X => ∑ d ∈ roughRange X (N X), signedRecip d) :
    Rapid fun X => roughPair X (N X) := by
  intro a
  have hz := hm 0
  simp only [pow_zero, one_mul] at hz
  have h := ((hm a).mul hz).sub (overlap_rapid N hn a)
  rw [mul_zero, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  have e := pair_split X (N X)
  rw [mul_assoc, ← sq, ← e]
  ring


end RiemannResearch.Analysis.CompositeMellinTransfer
