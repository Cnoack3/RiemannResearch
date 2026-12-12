import RiemannResearch.Analysis.LogarithmicPrimePairOddAnnulus
import RiemannResearch.Analysis.LogarithmicFejerKernel
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity and wheel centering at odd lags

For b(n) = 2 1_{n odd}, subtracting b rather than 1 removes the artificial
lag-one main term. More generally any baseline supported on odd integers has
an odd-lag product supported on powers of two. The exact support identity
and annular count give O(log X / X) normalized correlations, uniformly over
odd shifts up to d log X. A growing even wheel is allowed whenever its
amplitude (W / phi(W)) / X tends to zero.

The starting obstruction is `LogarithmicPrimePairDiscrepancy.centered_one_limit`
at commit e3be3d734679a4c1a89fc2c47457144adbe200e4. No prime number theorem,
Hardy--Littlewood correlation hypothesis, RH, or GUE input is used here.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology ArithmeticFunction

namespace RiemannResearch.Analysis.LogarithmicPrimePairs

open OddGapPrimeCorrelation FractionalFejer

/-- The conditional mean on the odd residue class. -/
def parityCentering (n : ℕ) : ℝ := if n % 2 = 1 then 2 else 0

def parityCenteredMangoldt (n : ℕ) : ℝ := Λ n - parityCentering n

theorem parityCentering_of_even (n : ℕ) (hn : n % 2 = 0) :
    parityCentering n = 0 := by simp [parityCentering, hn]

theorem abs_parityCentering_le (n : ℕ) : |parityCentering n| ≤ 2 := by
  unfold parityCentering
  split_ifs <;> norm_num

/-- The residue-class mean used by the W-trick. -/
def wheelFactor (W : ℕ) : ℝ := (W : ℝ) / Nat.totient W

def wheelCentering (W n : ℕ) : ℝ :=
  if Nat.Coprime n W then wheelFactor W else 0

theorem wheelFactor_nonneg (W : ℕ) : 0 ≤ wheelFactor W := by
  unfold wheelFactor
  positivity

theorem wheelFactor_le (W : ℕ) : wheelFactor W ≤ W := by
  by_cases hW : W = 0
  · simp [wheelFactor, hW]
  have hp : 0 < (Nat.totient W : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hW)
  have hp1 : (1 : ℝ) ≤ Nat.totient W := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hW))
  unfold wheelFactor
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg W : (0 : ℝ) ≤ W)]

theorem abs_wheelCentering_le (W n : ℕ) :
    |wheelCentering W n| ≤ wheelFactor W := by
  unfold wheelCentering
  split_ifs
  · exact le_of_eq (abs_of_nonneg (wheelFactor_nonneg W))
  · simpa using wheelFactor_nonneg W

theorem wheelCentering_of_even {W : ℕ} (hW : 2 ∣ W) (n : ℕ)
    (hn : n % 2 = 0) : wheelCentering W n = 0 := by
  have hnot : ¬Nat.Coprime n W := by
    intro hc
    have hd := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hn) hW
    change Nat.gcd n W = 1 at hc
    rw [hc] at hd
    norm_num at hd
  simp [wheelCentering, hnot]

theorem wheelCentering_two (n : ℕ) : wheelCentering 2 n = parityCentering n := by
  have hc : Nat.Coprime n 2 ↔ n % 2 = 1 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd,
      Nat.dvd_iff_mod_eq_zero]
    omega
  simp [wheelCentering, wheelFactor, Nat.totient_two, hc, parityCentering]

private theorem mangoldt_zero_of_even_not_power {n L : ℕ}
    (hn : n ≤ L) (he : n % 2 = 0) (hp : n ∉ powersTwo L) : Λ n = 0 := by
  by_contra hΛ
  obtain ⟨k, hk, hk0, hpow⟩ := even_prime_pow n
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    (Nat.dvd_iff_mod_eq_zero.mpr he)
  exact hp (mem_powersTwo_of_witness hn hk hk0 hpow)

/-- Exact prime-power support for every baseline which vanishes on even sites. -/
theorem odd_supported_product_exact (g : ℕ → ℝ)
    (hg : ∀ n, n % 2 = 0 → g n = 0) (n h L : ℕ)
    (hh : h % 2 = 1) (hn : n ≤ L) (hm : n + h ≤ L) :
    (Λ n - g n) * (Λ (n + h) - g (n + h)) = Real.log 2 *
      ((if n ∈ powersTwo L then Λ (n + h) - g (n + h) else 0) +
        (if n + h ∈ powersTwo L then Λ n - g n else 0)) := by
  by_cases h1 : n ∈ powersTwo L
  · have he1 := even_of_mem_powersTwo h1
    have h2 : n + h ∉ powersTwo L := by
      intro h2
      have he2 := even_of_mem_powersTwo h2
      omega
    rw [if_pos h1, if_neg h2, mangoldt_of_mem_powersTwo h1, hg n he1]
    ring
  · by_cases h2 : n + h ∈ powersTwo L
    · have he2 := even_of_mem_powersTwo h2
      rw [if_neg h1, if_pos h2, mangoldt_of_mem_powersTwo h2, hg (n + h) he2]
      ring
    · have he : n % 2 = 0 ∨ (n + h) % 2 = 0 := by omega
      rcases he with he | he
      · rw [if_neg h1, if_neg h2, mangoldt_zero_of_even_not_power hn he h1, hg n he]
        ring
      · rw [if_neg h1, if_neg h2, mangoldt_zero_of_even_not_power hm he h2, hg (n + h) he]
        ring

/-- Both cutoffs are retained; the nonnegative majorant may discard the second.
This uses the public `powers_on_annulus` count from the odd-annulus module. -/
theorem odd_supported_annular_bound (g : ℕ → ℝ)
    (hg : ∀ n, n % 2 = 0 → g n = 0)
    {a b h k : ℕ} (hk : 0 < k) (hb : b < 2 ^ k * (a + 1))
    (hh : h % 2 = 1) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hΛ : ∀ n, n ≤ b + h → Λ n ≤ K)
    (hgb : ∀ n, |g n| ≤ c) :
    |correlation (Ioc a b) (fun n => Λ n - g n) h| ≤
      2 * k * Real.log 2 * (K + c) := by
  let L := b + h
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have habs (n : ℕ) (hn : n ≤ L) : |Λ n - g n| ≤ K + c := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact add_le_add (hΛ n hn) (hgb n)
  have hs (j : ℕ) :
      (∑ n ∈ Ioc a b, if n + j ∈ powersTwo L then K + c else 0) ≤ k * (K + c) := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast powers_on_annulus a b j L k hk hb) (add_nonneg hK hc)
  have hs0 := hs 0
  simp only [Nat.add_zero] at hs0
  have hpoint (n : ℕ) (hn : n ∈ Ioc a b) :
      |if n + h ∈ Ioc a b then (Λ n - g n) * (Λ (n + h) - g (n + h)) else 0| ≤
        Real.log 2 * ((if n ∈ powersTwo L then K + c else 0) +
          (if n + h ∈ powersTwo L then K + c else 0)) := by
    have hnL : n ≤ L := by dsimp [L]; have := (mem_Ioc.mp hn).2; omega
    have hmL : n + h ≤ L := Nat.add_le_add_right (mem_Ioc.mp hn).2 h
    by_cases hi : n + h ∈ Ioc a b
    · rw [if_pos hi, odd_supported_product_exact g hg n h L hh hnL hmL,
        abs_mul, abs_of_nonneg hlog]
      apply mul_le_mul_of_nonneg_left _ hlog
      apply (abs_add_le _ _).trans
      apply add_le_add
      · split_ifs
        · exact habs (n + h) hmL
        · simp
      · split_ifs
        · exact habs n hnL
        · simp
    · rw [if_neg hi, abs_zero]
      positivity
  calc
    |correlation (Ioc a b) (fun n => Λ n - g n) h| ≤
        ∑ n ∈ Ioc a b, Real.log 2 *
          ((if n ∈ powersTwo L then K + c else 0) +
            (if n + h ∈ powersTwo L then K + c else 0)) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum hpoint)
    _ = Real.log 2 * ((∑ n ∈ Ioc a b, if n ∈ powersTwo L then K + c else 0) +
        ∑ n ∈ Ioc a b, if n + h ∈ powersTwo L then K + c else 0) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ Real.log 2 * (k * (K + c) + k * (K + c)) :=
      mul_le_mul_of_nonneg_left (add_le_add hs0 (hs h)) hlog
    _ = 2 * k * Real.log 2 * (K + c) := by ring

/-- Uniformity over every odd shift in the logarithmic range, with a baseline
and amplitude which may themselves depend on X. -/
theorem eventually_odd_supported_annular_bound {A B d : ℝ}
    (hA : 0 < A) (hAB : A < B) (hd : 0 < d)
    (g : ℝ → ℕ → ℝ) (c : ℝ → ℝ)
    (hg : ∀ X n, n % 2 = 0 → g X n = 0)
    (hc : ∀ X, 0 ≤ c X) (hgb : ∀ X n, |g X n| ≤ c X) :
    ∃ k : ℕ, 0 < k ∧ B < (2 : ℝ) ^ k * A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ h ≤ shiftWidth d X, h % 2 = 1 →
        |correlation (Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => Λ n - g X n) h| ≤
          2 * k * Real.log 2 * (2 * Real.log X + c X) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / A) (by norm_num : (1 : ℝ) < 2)
  have hkB : B < (2 : ℝ) ^ k * A := (div_lt_iff₀ hA).mp hk
  have hk0 : 0 < k := by
    by_contra! he
    have hkz : k = 0 := Nat.le_zero.mp he
    rw [hkz, pow_zero, one_mul] at hkB
    exact (not_lt_of_ge hAB.le) hkB
  refine ⟨k, hk0, hkB, ?_⟩
  filter_upwards [eventually_window_mangoldt (hA.trans hAB) hd,
    eventually_gt_atTop (1 : ℝ)] with X hΛ hX
  intro h hh hodd
  have hx : 0 < X := by linarith
  have hL := Real.log_pos hX
  let a := ⌊A * X⌋₊
  let b := ⌊B * X⌋₊
  have hscale : b < 2 ^ k * (a + 1) := by
    have hab := Nat.floor_le (mul_pos (hA.trans hAB) hx).le
    have ha := Nat.lt_floor_add_one (A * X)
    have he : (b : ℝ) < (2 : ℝ) ^ k * ((a : ℝ) + 1) := calc
      _ ≤ B * X := hab
      _ < (2 : ℝ) ^ k * (A * X) := by
        linarith [mul_lt_mul_of_pos_right hkB hx]
      _ < _ := mul_lt_mul_of_pos_left ha (by positivity)
    exact_mod_cast he
  exact odd_supported_annular_bound (g X) (hg X) hk0 hscale hodd
    (by positivity) (hc X)
    (fun n hn => hΛ n (hn.trans (Nat.add_le_add_left hh b))) (hgb X)

/-- A growing odd-supported baseline is allowed if its amplitude is o(X). -/
theorem odd_supported_annular_limit {A B d : ℝ}
    (hA : 0 < A) (hAB : A < B) (hd : 0 < d)
    (g : ℝ → ℕ → ℝ) (c : ℝ → ℝ)
    (hg : ∀ X n, n % 2 = 0 → g X n = 0)
    (hc : ∀ X, 0 ≤ c X) (hgb : ∀ X n, |g X n| ≤ c X)
    (hclim : Tendsto (fun X => c X / X) atTop (𝓝 0))
    (h : ℝ → ℕ)
    (hh : ∀ᶠ X in atTop, h X ≤ shiftWidth d X ∧ h X % 2 = 1) :
    Tendsto (fun X : ℝ =>
      correlation (Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) (fun n => Λ n - g X n) (h X) / X)
      atTop (𝓝 0) := by
  obtain ⟨k, _, _, hbound⟩ :=
    eventually_odd_supported_annular_bound hA hAB hd g c hg hc hgb
  have hlog : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_pow_atTop (1 : ℝ) 1 (by norm_num)
  have hlim := ((hlog.const_mul 2).add hclim).const_mul (2 * (k : ℝ) * Real.log 2)
  simp only [mul_zero, add_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hbound, hh, eventually_gt_atTop (1 : ℝ)] with X hb hh hX
  have hx : 0 < X := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hx]
  calc
    _ ≤ (2 * (k : ℝ) * Real.log 2 * (2 * Real.log X + c X)) / X :=
      div_le_div_of_nonneg_right (hb (h X) hh.1 hh.2) hx.le
    _ = (2 * (k : ℝ) * Real.log 2) * (2 * (Real.log X / X) + c X / X) := by ring

/-- The sharper annular rate holds uniformly over all allowed odd shifts. -/
theorem parity_odd_annular_rate {A B d : ℝ}
    (hA : 0 < A) (hAB : A < B) (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ B < (2 : ℝ) ^ k * A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ h ≤ shiftWidth d X, h % 2 = 1 →
        |correlation (Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) parityCenteredMangoldt h / X| ≤
          (8 * (k : ℝ) * Real.log 2) * (Real.log X / X) := by
  obtain ⟨k, hk, hkB, hbound⟩ := eventually_odd_supported_annular_bound hA hAB hd
    (fun _ => parityCentering) (fun _ => 2)
    (fun _ => parityCentering_of_even) (fun _ => by norm_num)
    (fun _ => abs_parityCentering_le)
  refine ⟨k, hk, hkB, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hb hX hL
  intro h hh hodd
  have hx : 0 < X := by linarith
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ 2 * (k : ℝ) * Real.log 2 := by positivity
  rw [abs_div, abs_of_pos hx, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hx.le
  calc
    _ ≤ 2 * (k : ℝ) * Real.log 2 * (2 * Real.log X + 2) := hb h hh hodd
    _ ≤ 2 * (k : ℝ) * Real.log 2 * (4 * Real.log X) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    _ = (8 * (k : ℝ) * Real.log 2) * Real.log X := by ring

theorem parity_odd_shift_limit {A B d : ℝ}
    (hA : 0 < A) (hAB : A < B) (hd : 0 < d)
    (h : ℝ → ℕ)
    (hh : ∀ᶠ X in atTop, h X ≤ shiftWidth d X ∧ h X % 2 = 1) :
    Tendsto (fun X : ℝ =>
      correlation (Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) parityCenteredMangoldt (h X) / X)
      atTop (𝓝 0) := by
  have htwo : Tendsto (fun X : ℝ => (2 : ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact odd_supported_annular_limit hA hAB hd
    (fun _ => parityCentering) (fun _ => 2)
    (fun _ => parityCentering_of_even) (fun _ => by norm_num)
    (fun _ => abs_parityCentering_le) htwo h hh

/-- Unconditional normalized lag-one vanishing after parity centering. -/
theorem parity_one_limit {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Tendsto (fun X : ℝ =>
      correlation (Ioc ⌊A * X⌋₊ ⌊B * X⌋₊) parityCenteredMangoldt 1 / X)
      atTop (𝓝 0) := by
  apply parity_odd_shift_limit hA hAB (by norm_num : (0 : ℝ) < 1) (fun _ => 1)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hL
  exact ⟨Nat.le_floor (by simpa [shiftWidth] using hL), by norm_num⟩

/-- Even wheel schedules need no arithmetic-progression theorem at odd lags. -/
theorem wheel_odd_shift_limit {A B d : ℝ}
    (hA : 0 < A) (hAB : A < B) (hd : 0 < d)
    (W : ℝ → ℕ) (hW : ∀ X, 2 ∣ W X)
    (hclim : Tendsto (fun X => wheelFactor (W X) / X) atTop (𝓝 0))
    (h : ℝ → ℕ)
    (hh : ∀ᶠ X in atTop, h X ≤ shiftWidth d X ∧ h X % 2 = 1) :
    Tendsto (fun X : ℝ => correlation (Ioc ⌊A * X⌋₊ ⌊B * X⌋₊)
      (fun n => Λ n - wheelCentering (W X) n) (h X) / X) atTop (𝓝 0) := by
  exact odd_supported_annular_limit hA hAB hd
    (fun X => wheelCentering (W X)) (fun X => wheelFactor (W X))
    (fun X => wheelCentering_of_even (hW X))
    (fun X => wheelFactor_nonneg (W X))
    (fun X => abs_wheelCentering_le (W X)) hclim h hh

/-- In particular each fixed even wheel has vanishing normalized lag one. -/
theorem wheel_one_limit {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    {W : ℕ} (hW : 2 ∣ W) :
    Tendsto (fun X : ℝ => correlation (Ioc ⌊A * X⌋₊ ⌊B * X⌋₊)
      (fun n => Λ n - wheelCentering W n) 1 / X) atTop (𝓝 0) := by
  have hclim : Tendsto (fun X : ℝ => wheelFactor W / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply wheel_odd_shift_limit hA hAB (by norm_num : (0 : ℝ) < 1)
    (fun _ => W) (fun _ => hW) hclim (fun _ => 1)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hL
  exact ⟨Nat.le_floor (by simpa [shiftWidth] using hL), by norm_num⟩

/-- The elementary amplitude bound gives a sufficient growing-wheel condition. -/
theorem wheelFactor_div_tendsto_zero_of_wheel_div
    (W : ℝ → ℕ)
    (hW : Tendsto (fun X : ℝ => (W X : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => wheelFactor (W X) / X) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ hW
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_nonneg (wheelFactor_nonneg (W X)) hX.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_le_div_of_nonneg_right (wheelFactor_le (W X)) hX.le

end RiemannResearch.Analysis.LogarithmicPrimePairs
