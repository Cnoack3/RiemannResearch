import RiemannResearch.Analysis.IntervalSelbergWeights
import RiemannResearch.Analysis.TranslatedIntervalSieve
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Von Mangoldt mass on all short intervals of cubic reach
Use a finite upper sieve for the large least prime factors. For each small
base, every relevant prime power divides the largest power up to the upper
endpoint. The exact divisor sum of Λ covers all exponents simultaneously.
The application and cutoff are from RH/SignedHorizontalTransferSlopeTwo.md.
-/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.IntervalSieve

/-- All powers of one prime in an arbitrary subset up to b cost at most log b.
The sum can include the prime itself. -/
theorem prime_power_fiber {b p : ℕ} (hb : 0 < b) (hp : 1 ≤ p) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≤ b) :
    (∑ n ∈ s with n.minFac = p, (Λ n : ℝ)) ≤ Real.log b := by
  let m := p ^ Nat.log p b
  have hm : 0 < m := pow_pos hp _
  have hmb : m ≤ b := Nat.pow_log_le_self p hb.ne'
  let t := s.filter fun n => n.minFac = p
  have hsub : t.filter IsPrimePow ⊆ m.divisors := by
    intro n hn
    obtain ⟨ht,hpow⟩ := mem_filter.mp hn
    obtain ⟨hn',he⟩ := mem_filter.mp ht
    have hpp : 1 < p := by
      rw [← he]
      exact (Nat.minFac_prime hpow.one_lt.ne').one_lt
    obtain ⟨k,_,_,hk⟩ := (isPrimePow_nat_iff_bounded_log_minFac n).mp hpow
    rw [he] at hk
    have hkb : p^k ≤ b := hk.symm.le.trans (hs n hn')
    rw [Nat.mem_divisors,hk]
    exact ⟨pow_dvd_pow _ (Nat.le_log_of_pow_le hpp hkb),hm.ne'⟩
  calc
    _ = ∑ n ∈ t with IsPrimePow n, (Λ n : ℝ) := by
      symm
      exact sum_subset (filter_subset _ _) (fun n hn hnp =>
        vonMangoldt_eq_zero_iff.mpr (fun h => hnp (mem_filter.mpr ⟨hn,h⟩)))
    _ ≤ ∑ n ∈ m.divisors, (Λ n : ℝ) := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log m := vonMangoldt_sum
    _ ≤ Real.log b := Real.log_le_log (by positivity) (by exact_mod_cast hmb)

/-- Exact partition at the least prime factor threshold. -/
theorem least_factor_split (s : Finset ℕ) (z : ℕ) :
    (∑ n ∈ s, (Λ n : ℝ)) =
      (∑ p ∈ Icc 1 z, ∑ n ∈ s with n.minFac = p, (Λ n : ℝ)) +
        ∑ n ∈ s with z < n.minFac, (Λ n : ℝ) := by
  let t := s.filter (fun n => n.minFac ≤ z)
  have ht (n) (hn : n ∈ t) : n.minFac ∈ Icc 1 z :=
    mem_Icc.mpr ⟨Nat.minFac_pos n,(mem_filter.mp hn).2⟩
  rw [← sum_filter_add_sum_filter_not s (fun n => n.minFac ≤ z)]
  simp only [not_le]
  congr 1
  change (∑ n ∈ t, (Λ n : ℝ)) = _
  rw [← sum_fiberwise_of_maps_to (g := Nat.minFac) ht]
  apply sum_congr rfl
  intro p hp
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [t,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,h.2.le.trans (mem_Icc.mp hp).2⟩,h.2⟩⟩

/-- A uniform finite inequality, before choosing the level. -/
theorem interval_weighted_bound {a b z : ℕ} (hab : a ≤ b) (hb : 0 < b) (hz : 1 ≤ z)
    {s : Finset ℕ} (hs : s ⊆ Ioc a b) :
    (∑ n ∈ s, (Λ n : ℝ)) ≤ (z:ℝ)*Real.log b +
      (Real.log b / (mass z)^2) * (((b:ℝ)-a)*mass z + (z:ℝ)^4) := by
  have hlog : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  have hm : 0 < mass z := zero_lt_one.trans_le (mass_bounds hz).1
  have hpos : 0 ≤ Real.log b / (mass z)^2 := by positivity
  rw [least_factor_split s z]
  apply add_le_add
  · apply (sum_le_sum (fun p hp => prime_power_fiber hb (mem_Icc.mp hp).1 s
      (fun n hn => (mem_Ioc.mp (hs hn)).2))).trans_eq
    simp [Nat.card_Icc]
  · let t := s.filter (fun n => z < n.minFac)
    have ht : t ⊆ Ioc a b := (filter_subset _ _).trans hs
    calc
      _ ≤ ∑ n ∈ t, Real.log b / (mass z)^2 * (score z n)^2 := by
        apply sum_le_sum
        intro n hn
        have he := mem_Ioc.mp (ht hn)
        have hn0 : 0 < n := Nat.zero_lt_of_lt he.1
        rw [score_rough hz (mem_filter.mp hn).2,div_mul_cancel₀ _ (by positivity)]
        exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast he.2))
      _ ≤ ∑ n ∈ Ioc a b, Real.log b / (mass z)^2 * (score z n)^2 :=
        sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => mul_nonneg hpos (sq_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (interval_square_bound hab z) hpos

/-- A fourth-root level buys a log saving while paying for every rounding
error, including intervals of length one. -/
theorem level_choice {h : ℝ} (hh : 1 ≤ h) :
    ∃ z : ℕ, 1 ≤ z ∧ (z:ℝ)^4 ≤ h ∧ h ≤ ((z:ℝ)+1)^4 := by
  let y := h ^ ((4:ℕ):ℝ)⁻¹
  have hy : 1 ≤ y := Real.one_le_rpow hh (by positivity)
  have he : y^4 = h := Real.rpow_inv_natCast_pow (zero_le_one.trans hh) (by decide)
  refine ⟨⌊y⌋₊, Nat.floor_pos.mpr hy,?_,?_⟩
  · exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans hy)) 4).trans_eq he
  · exact he.symm.le.trans (pow_le_pow_left₀ (zero_le_one.trans hy) (Nat.lt_floor_add_one y).le 4)

theorem log_endpoint_le {b z : ℕ} {h : ℝ} (hb : 0 < b) (hz : 1 ≤ z)
    (hh : 1 ≤ h) (hu : h ≤ ((z:ℝ)+1)^4) (hx : (b:ℝ) ≤ 2*h^3) :
    Real.log b ≤ 26 * mass z := by
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have h2 : (2:ℝ) ≤ (z:ℝ)+1 := by linarith
  have hl := mul_le_mul h2 (pow_le_pow_left₀ (zero_le_one.trans hh) hu 3)
    (by positivity) (by positivity)
  have ht := Real.log_le_log (by positivity : (0:ℝ) < b) (hx.trans hl)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at ht
  push_cast at ht
  linarith [log_le_two_mass z]

theorem cubic_endpoint_bound {a b : ℕ} {h : ℝ} (hh : 1 ≤ h) (hab : a ≤ b) (hb : 0 < b)
    (hspan : (b:ℝ)-a ≤ 3*h) (hx : (b:ℝ) ≤ 2*h^3)
    {s : Finset ℕ} (hs : s ⊆ Ioc a b) :
    (∑ n ∈ s, (Λ n : ℝ)) ≤ 130*h := by
  obtain ⟨z,hz,hl,hu⟩ := level_choice hh
  obtain ⟨hm,hz'⟩ := mass_bounds hz
  have hm0 : 0 < mass z := by linarith
  have hp : 0 < h := by linarith
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hlog := log_endpoint_le hb hz hh hu hx
  have hsmall : (z:ℝ) * Real.log b ≤ 26*h := by
    calc
      _ ≤ (z:ℝ) * (26*z) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 26*(z:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hz1 (by decide : 2 ≤ (4:ℕ))).trans hl) (by norm_num)
  have hhead : 0 ≤ ((b:ℝ)-a) := sub_nonneg.mpr (by exact_mod_cast hab)
  have hsieve : ((b:ℝ)-a)*mass z + (z:ℝ)^4 ≤ 4*h*mass z := by
    linarith only [mul_le_mul_of_nonneg_right hspan hm0.le, hl, le_mul_of_one_le_right hp.le hm]
  apply (interval_weighted_bound hab hb hz hs).trans
  apply (add_le_add hsmall (mul_le_mul
    (div_le_div_of_nonneg_right hlog (sq_nonneg _)) hsieve (by positivity) (by positivity))).trans_eq
  field_simp
  <;> ring

/-- Uniform short intervals including all higher powers and arbitrary
subsets. Offsetting the lower endpoint by one preserves an integral left
endpoint. Zero itself contributes zero. -/
theorem mangoldt_short_interval (x h : ℝ) (hx : 1 ≤ x) (hp : 0 < h) (hc : x ≤ h^3)
    (s : Finset ℕ) (hs : ∀ n ∈ s, |(n:ℝ) - x| ≤ h) :
    (∑ n ∈ s, (Λ n : ℝ)) ≤ 130*h := by
  have hh : 1 ≤ h := by
    by_contra! hlt
    have h' := pow_lt_pow_left₀ hlt hp.le (by decide : (3:ℕ) ≠ 0)
    norm_num at h'
    linarith
  let a := ⌈x-h⌉₊ - 1
  let b := ⌊x+h⌋₊
  have hb : 0 < b := Nat.floor_pos.mpr (by linarith)
  have hb' : (b:ℝ) ≤ x+h := Nat.floor_le (by linarith)
  have ha : x-h ≤ (a:ℝ)+1 := by
    have hk : ⌈x-h⌉₊ ≤ a+1 := by dsimp [a];omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hab : a ≤ b := by
    apply Nat.le_floor
    by_cases h0 : ⌈x-h⌉₊ = 0
    · simp only [a,h0,Nat.zero_sub,Nat.cast_zero]
      linarith
    have hpos : 0 ≤ x-h := by
      by_contra! he
      exact h0 (Nat.ceil_eq_zero.mpr he.le)
    have ht := Nat.ceil_lt_add_one hpos
    rw [show a = ⌈x-h⌉₊ - 1 from rfl,Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  have hspan : (b:ℝ)-a ≤ 3*h := by linarith
  have hsize : (b:ℝ) ≤ 2*h^3 := by
    have h₁ : h ≤ h^3 := by simpa using pow_le_pow_right₀ hh (by decide : 1 ≤ (3:ℕ))
    linarith
  have hsub : s.erase 0 ⊆ Ioc a b := by
    intro n hn
    obtain ⟨hn0,hn'⟩ := mem_erase.mp hn
    have he := abs_le.mp (hs n hn')
    have hlo : ⌈x-h⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
    exact mem_Ioc.mpr ⟨by dsimp [a];omega,Nat.le_floor (by linarith)⟩
  have he := cubic_endpoint_bound hh hab hb hspan hsize hsub
  by_cases h0 : 0 ∈ s
  · rw [← sum_erase_add _ _ h0]
    simpa using he
  · rwa [erase_eq_of_notMem h0] at he

end RiemannResearch.Analysis.IntervalSieve
