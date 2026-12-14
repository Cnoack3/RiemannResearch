import RiemannResearch.Analysis.MangoldtIntervalBound
import RiemannResearch.Analysis.LogPrimeEdgeLayers
import RiemannResearch.Analysis.FMZMovingRightLine
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic prime windows from an ordinary interval bound

The finite Selberg estimate in MangoldtIntervalBound supplies the interval
bound for all prime powers. The conversion includes intervals larger than
the center and k = 0.
-/
noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Topology
namespace RiemannResearch.Analysis.ZeroOrdinate

/-- A finite-subset formulation using nonnegative von Mangoldt weights.
The condition x ≤ h³ makes the logarithms comparable in the short case. -/
def MangoldtShortIntervals : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x h : ℝ, 1 ≤ x → 0 < h → x ≤ h^3 →
    ∀ s : Finset ℕ, (∀ k ∈ s, |(k:ℝ) - x| ≤ h) → ∑ k ∈ s, (Λ k : ℝ) ≤ C*h

/-- Uniform finite-subset estimate, including all prime powers. -/
theorem mangoldtShortIntervals : MangoldtShortIntervals :=
  ⟨130, by norm_num, IntervalSieve.mangoldt_short_interval⟩

#print axioms mangoldtShortIntervals

private theorem exp_unit_le_three : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]

private theorem one_log_slab {C : ℝ} (hC : 0 < C)
    (hw : ∀ x h : ℝ, 1 ≤ x → 0 < h → x ≤ h^3 →
      ∀ s : Finset ℕ, (∀ k ∈ s, |(k:ℝ) - x| ≤ h) → ∑ k ∈ s, (Λ k : ℝ) ≤ C*h)
    (b : ℝ) (s : Finset ℕ) (hs : ∀ k ∈ s, b-1 ≤ Real.log k ∧ Real.log k ≤ b) :
    ∑ k ∈ s, (Λ k : ℝ) / k ≤ 3*C := by
  by_cases hb : b < 0
  · have he (k : ℕ) (hk : k ∈ s) : k = 0 := by
      by_contra hn
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact hb.not_ge ((Real.log_nonneg hk1).trans (hs k hk).2)
    rw [Finset.sum_eq_zero (fun k hk => by rw [he k hk]; simp)]
    positivity
  let X := Real.exp b
  have hX : 1 ≤ X := Real.one_le_exp_iff.mpr (le_of_not_gt hb)
  have hp : 0 < X := Real.exp_pos _
  have hsub (k : ℕ) (hk : k ∈ s) : |(k:ℝ)-X| ≤ X := by
    have h : (k:ℝ) ≤ X := by
      rcases eq_or_ne k 0 with rfl | h0
      · simpa using hp.le
      exact (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero h0 : 0 < (k:ℝ))).symm.le.trans
        (Real.exp_le_exp.mpr (hs k hk).2)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) k],by linarith⟩
  have hm := hw X X hX hp (by simpa using pow_le_pow_right₀ hX (by decide : 1 ≤ (3:ℕ))) s hsub
  calc
    _ ≤ ∑ k ∈ s, (Λ k : ℝ) * (3/X) := by
      apply Finset.sum_le_sum
      intro k hk
      rcases eq_or_ne k 0 with rfl | h0
      · simp
      have hkp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h : X ≤ 3*(k:ℝ) := by
        have h₁ : X ≤ Real.exp (1 + Real.log k) :=
          Real.exp_le_exp.mpr (by linarith only [(hs k hk).1])
        rw [Real.exp_add, Real.exp_log hkp] at h₁
        exact h₁.trans (mul_le_mul_of_nonneg_right exp_unit_le_three hkp.le)
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hkp hp).mpr (by linarith))
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ C * X * (3/X) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp

private theorem many_log_slabs {C : ℝ} (hC : 0 < C)
    (hw : ∀ x h : ℝ, 1 ≤ x → 0 < h → x ≤ h^3 →
      ∀ s : Finset ℕ, (∀ k ∈ s, |(k:ℝ) - x| ≤ h) → ∑ k ∈ s, (Λ k : ℝ) ≤ C*h)
    (n : ℕ) (b : ℝ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, b-((n:ℝ)+1) ≤ Real.log k ∧ Real.log k ≤ b) :
    ∑ k ∈ s, (Λ k : ℝ) / k ≤ ((n:ℝ)+1) * (3*C) := by
  induction n generalizing b s with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at hs ⊢
    exact one_log_slab hC hw b s hs
  | succ n ih =>
    let p := fun k : ℕ => b-1 ≤ Real.log k
    have htop := one_log_slab hC hw b (s.filter p) (fun k hk =>
      ⟨(Finset.mem_filter.mp hk).2,(hs k (Finset.mem_filter.mp hk).1).2⟩)
    have hbot := ih (b-1) (s.filter fun k => ¬p k) (by
      intro k hk
      obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
      have h₁ := (hs k hk).1
      rw [Nat.cast_succ] at h₁
      exact ⟨by linarith only [h₁], (lt_of_not_ge hk').le⟩)
    rw [← Finset.sum_filter_add_sum_filter_not s p, Nat.cast_succ]
    linarith only [htop,hbot]

private theorem log_window_small {C : ℝ}
    (hw : ∀ x h : ℝ, 1 ≤ x → 0 < h → x ≤ h^3 →
      ∀ s : Finset ℕ, (∀ k ∈ s, |(k:ℝ) - x| ≤ h) → ∑ k ∈ s, (Λ k : ℝ) ≤ C*h)
    {T u r : ℝ} (hp : 0 < T) (hu : 1 < u) (hu' : 3*Real.log T ≤ 2*u)
    (hr : 1/T ≤ r) (hr1 : r ≤ 1) (s : Finset ℕ)
    (hs : ∀ k ∈ s, |u - Real.log k| ≤ r) :
    ∑ k ∈ s, (Λ k : ℝ) / k ≤ 9*C*r := by
  let X := Real.exp u
  have hX : 1 ≤ X := Real.one_le_exp_iff.mpr (by linarith)
  have hx : 0 < X := Real.exp_pos _
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hpow : T^3 ≤ X^2 := by
    calc
      _ = Real.exp ((3:ℕ)*Real.log T) := by rw [Real.exp_nat_mul,Real.exp_log hp]
      _ ≤ Real.exp ((2:ℕ)*u) := Real.exp_le_exp.mpr (by push_cast; exact hu')
      _ = _ := Real.exp_nat_mul _ _
  have hh : X ≤ (3*r*X)^3 := by
    have h₁ := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ r^3*X)
    have h₂ := one_le_pow₀ ((div_le_iff₀ hp).mp hr) (n:=3)
    have h₃ := mul_le_mul_of_nonneg_right h₂ hx.le
    have h₄ : X ≤ (r*X)^3 := by linarith only [h₁,h₃]
    exact h₄.trans (pow_le_pow_left₀ (by positivity)
      (by linarith only [mul_pos hr0 hx]) 3)
  have hmem (k) (hk : k ∈ s) : 0 < (k:ℝ) ∧ X ≤ 3*k ∧ |(k:ℝ) - X| ≤ 3*r*X := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hs k hk)
    have hk0 : 0 < (k:ℝ) := by
      rcases eq_or_ne k 0 with rfl | hn
      · norm_num at h₂; linarith
      exact_mod_cast Nat.pos_of_ne_zero hn
    have low : X ≤ 3*k := by
      have h : X ≤ Real.exp (1 + Real.log k) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add,Real.exp_log hk0] at h
      exact h.trans (mul_le_mul_of_nonneg_right exp_unit_le_three hk0.le)
    have high : (k:ℝ) ≤ 3*X := by
      have h : Real.exp (Real.log k) ≤ Real.exp (1 + u) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add,Real.exp_log hk0] at h
      exact h.trans (mul_le_mul_of_nonneg_right exp_unit_le_three hx.le)
    have ht := Real.log_le_sub_one_of_pos (div_pos hx hk0)
    have ht' := Real.log_le_sub_one_of_pos (div_pos hk0 hx)
    rw [Real.log_div hx.ne' hk0.ne',show Real.log X = u by exact Real.log_exp _] at ht
    rw [Real.log_div hk0.ne' hx.ne',show Real.log X = u by exact Real.log_exp _] at ht'
    have h₃ := (le_div_iff₀ hk0).mp (show 1-r ≤ X/k by linarith)
    have h₄ := (le_div_iff₀ hx).mp (show 1-r ≤ (k:ℝ)/X by linarith)
    exact ⟨hk0,low,abs_le.mpr ⟨by linarith only [h₄,mul_pos hr0 hx],
      by linarith only [h₃,mul_le_mul_of_nonneg_left high hr0.le]⟩⟩
  have hm := hw X (3*r*X) hX (by positivity) hh s (fun k hk => (hmem k hk).2.2)
  calc
    _ ≤ ∑ k ∈ s, (Λ k : ℝ) * (3/X) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk0,h,_⟩ := hmem k hk
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hk0 hx).mpr (by linarith))
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ C * (3*r*X) * (3/X) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp; ring

theorem high_frequency_prime_windows :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, T < Real.exp (u/2) * Real.log T →
      ∀ r : ℝ, 1/T ≤ r → ∀ s : Finset ℕ, (∀ k ∈ s, |u - Real.log k| ≤ r) →
        ∑ k ∈ s, (Λ k : ℝ) / k ≤ C * r := by
  obtain ⟨C,hC,hw⟩ := mangoldtShortIntervals
  refine ⟨12*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 32]
    with T hT hL
  intro u htop r hr s hs
  have hp := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hlog : Real.log (Real.log T) ≤ Real.log T / 4 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < Real.log T / 8 by positivity)
    rw [Real.log_div hl.ne' (by norm_num),show Real.log 8 = 3 * Real.log 2 by
      rw [show (8:ℝ) = 2^(3:ℕ) by norm_num,Real.log_pow]; norm_num] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := Real.log_lt_log hp htop
  rw [Real.log_mul (Real.exp_pos _).ne' hl.ne',Real.log_exp] at ht
  have hr0 := lt_of_lt_of_le (by positivity : 0 < 1/T) hr
  rcases le_total r 1 with hr1 | hr1
  · have hsmall := log_window_small hw hp (by linarith : 1 < u) (by linarith) hr hr1 s hs
    exact hsmall.trans (by linarith only [mul_pos hC hr0])
  let n := ⌈2*r⌉₊
  have hn : 2*r ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < 2*r+1 := Nat.ceil_lt_add_one (by positivity)
  have hlong := many_log_slabs hC hw n (u+r) s (by
    intro k hk
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hs k hk)
    constructor <;> linarith)
  exact hlong.trans (by
    linarith only [mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)+1 ≤ 4*r) hC.le])

theorem logPrimeWindows_of_mangoldt : LogPrimeWindows := by
  obtain ⟨C,hC,hw⟩ := high_frequency_prime_windows
  exact ⟨C,hC,hw.mono (fun T ht u _ _ => ht u)⟩

end RiemannResearch.Analysis.ZeroOrdinate
