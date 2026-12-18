import RiemannResearch.Analysis.FMZTwinDiagonal
import RiemannResearch.Analysis.FMZTwinFrequencies
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FMZNearestPrimePower
import RiemannResearch.Analysis.FMZPrimeRHComparison
import RiemannResearch.Analysis.SievedPrimeLandau
import RiemannResearch.Analysis.FMZMovingEdgeRemainder
import RiemannResearch.Analysis.PrimeSpectrumHeight
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Linearizing the twin diagonal under critical-line simplicity

Source: FMZ · Haar · Primes, equal-heights. Apply the real-base and
sieved integer versions of the Landau bound separately to the two tones.
Compare Gonek, A Formula of Landau and Mean Values of ζ(s), Theorem 1.
-/
noncomputable section
open Zeta23 Filter Finset
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.FMZSampling
open ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate FMZQuantitativeEndpoint

theorem no_product_power {n : ℕ} (hn : 2 < n) : (Λ (n * (n+2)) : ℝ) = 0 := by
  by_contra h
  obtain ⟨p,k,hp,_,he⟩ := (isPrimePow_nat_iff _).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp
    (show n ∣ p^k by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hp).mp
    (show n+2 ∣ p^k by rw [he]; exact dvd_mul_left _ _)
  have hab : a ≤ b := by
    by_contra! h
    have := pow_lt_pow_right₀ hp.one_lt h
    omega
  have hd : n ∣ n+2 := by
    conv_lhs => rw [ha]
    rw [hb]
    exact pow_dvd_pow _ hab
  have h2 := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) ((Nat.dvd_add_right (dvd_refl n)).mp hd)
  omega

theorem ratio_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 9 ≤ T → ∀ n : ℕ, 8 ≤ n →
      |(ordinateSum T (Real.log (n+2:ℕ) - Real.log n)).re| ≤
        C * (Real.log (T+3)^2 + Real.log (T+3) * ((n:ℝ)+2)) + 2 := by
  obtain ⟨C,hC,h⟩ := small_FMZ_landau
  refine ⟨C,hC,?_⟩
  intro T ht n hn
  push_cast
  let u := Real.log ((n:ℝ)+2) - Real.log n
  have h8 : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hu : 0 < u := sub_pos.mpr (Real.log_lt_log h0 (by linarith))
  have hv : u ≤ 1/4 := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+2)/n by positivity)
    rw [Real.log_div (by positivity) h0.ne'] at hlog
    have he := (div_le_iff₀ h0).mpr (show (n:ℝ)+2 ≤ 5/4*n by linarith)
    dsimp [u]
    linarith
  have hl : 1 ≤ u * ((n:ℝ)+2) := by
    dsimp [u]
    linarith [sub_le_mul_log_sub h0 (by linarith : (n:ℝ) ≤ n+2)]
  let q := nearestPrimePower u
  have hq : (2:ℝ) ≤ q := by
    obtain ⟨p,k,hp,hk,hq⟩ := (nearestPrimePower_spec u).1
    dsimp [q]
    rw [hq]
    exact_mod_cast (hp.two_le.trans (le_self_pow₀ hp.one_lt.le (by omega : k ≠ 0)))
  have hqL : 1/2 ≤ Real.log q := by
    have hq' := sub_le_mul_log_sub (show (0:ℝ)<1 by norm_num) (by norm_num : (1:ℝ) ≤ 2)
    rw [Real.log_one] at hq'
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hq]
  have hdiff : 0 < |u - Real.log q| := abs_pos.mpr (by linarith)
  have hker : ‖(((Λ q : ℝ)/(2*Real.pi) : ℝ):ℂ) *
      finitePhaseKernel 0 T (u - Real.log q)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
    refine (mul_le_mul_of_nonneg_left (norm_finitePhaseKernel_le (abs_pos.mp hdiff) 0 T)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))).trans ?_
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (ArithmeticFunction.vonMangoldt_le_log (n:=q)) (by positivity : 0 ≤ 2*Real.pi))
        (by positivity)).trans ?_
    field_simp
    rw [abs_of_neg (by linarith : u - Real.log q < 0)]
    nlinarith [Real.pi_gt_three]
  specialize h T u ht hu (by linarith)
  rw [landau_eq_ordinate_of_cutoff T _
    (fun ρ hρ => RH_implies_on_line rh (mem_cutoff.mp hρ).1)] at h
  have hg : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  have hb : Real.log (T+3)/u ≤ Real.log (T+3)*((n:ℝ)+2) :=
    (div_le_iff₀ hu).mpr (by linarith only [mul_le_mul_of_nonneg_left hl hg])
  have hsub (a b : ℂ) : ‖a‖ ≤ ‖a+b‖ + ‖b‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (a+b) b
  have hsum := (hsub _ _).trans (add_le_add h hker)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hsum
  refine (Complex.abs_re_le_norm (ordinateSum T u)).trans ?_
  have he := le_mul_of_one_le_left (norm_nonneg (ordinateSum T u))
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ u/2))
  exact he.trans (hsum.trans (by gcongr))

theorem product_bound (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ n : ℕ, 2 < n →
      Real.log ((n:ℝ)*(n+2)) = u → ∀ T : ℝ, 9 ≤ T → Real.log (T+3) ≤ 4*u →
      |(ordinateSum T (Real.log n + Real.log (n+2:ℕ))).re| ≤
        C * ((n:ℝ)+2) * u * (1 + Real.log u) := by
  obtain ⟨C,hC,h⟩ := sieved_landau_band
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with u hu h1
  intro n hn he T ht hl
  have hn0 : 0 < (n:ℝ) := by positivity
  have he' : Real.log (n * (n+2) : ℕ) = u := by push_cast; exact he
  have hsum := hu (n*(n+2)) (by positivity) he' T ht hl
  rw [classicalKernel, no_product_power hn, zero_div, Complex.ofReal_zero, zero_mul,
    add_zero, landau_eq_ordinate_of_cutoff T _ (fun ρ hρ =>
      RH_implies_on_line rh (mem_cutoff.mp hρ).1), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hsum
  have hy : Real.exp (u/2) * Real.exp (u/2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hy] at hsum
  have hlog := Real.log_nonneg h1
  have hv : Real.exp (u/2) ≤ (n:ℝ)+2 := by
    have hx := Real.exp_log (show 0 < (n:ℝ)*(n+2) by positivity)
    rw [he, ← hy] at hx
    nlinarith
  push_cast
  rw [← Real.log_mul hn0.ne' (by positivity), he]
  refine (Complex.abs_re_le_norm _).trans ?_
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (u/2))).mp
  have hu' : 0 < u := by linarith
  have aux := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ Real.exp (u/2) * C * u * (1 + Real.log u) by positivity)
  exact hsum.trans (by linarith only [aux])

def envelope (X : ℕ) (T C A : ℝ) : ℝ :=
  let U := 2 * Real.log (3 * X)
  C * (Real.log (T + 3)^2 + Real.log (T + 3) * (3 * X)) + 2 +
    A * (3 * X) * U * (1 + Real.log U)

/-- The simple critical-line case is linear in the two Landau sums.
For X ≤ T ≤ X³ the bound is O(X³(1 + log log X)/(T² log X)). -/
theorem simple_diagonal (rh : RiemannHypothesis) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ T : ℝ,
      9 ≤ T → Real.log (T + 3) ≤ 4 * Real.log X →
      (∀ ρ ∈ cutoff T, zeroMult ρ = 1) →
      |diagonal X T| ≤ X * (siteSq X T * envelope X T C A) / 2 := by
  obtain ⟨C,hC,h⟩ := ratio_bound rh
  obtain ⟨A,hA,hp⟩ := product_bound rh
  obtain ⟨U,hU⟩ := eventually_atTop.1 hp
  refine ⟨C,A,hC,hA,?_⟩
  filter_upwards [eventually_ge_atTop 8,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max U 1))] with X hX hlog
  intro T ht hb hs
  have hinj := (copyOrdinate_injective_iff T).mpr fun ρ hρ =>
    ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1, hs ρ hρ⟩
  have he : (block X).card = X := by rw [block, Nat.card_Ioc]; omega
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,
    show 2 * |diagonal X T| = |2 * diagonal X T| by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)], diagonal_linear hinj]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g := fun _ => siteSq X T * envelope X T C A) ?_).trans_eq
    (by simp only [sum_const, he, nsmul_eq_mul])
  intro n hn
  have hx : 2 ≤ X := by omega
  obtain ⟨hn8,hn2⟩ := mem_Ioc.mp hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hxn : (X:ℝ) ≤ n := by exact_mod_cast hn8.le
  have hnx : (n:ℝ) ≤ 2*X := by exact_mod_cast hn2
  have hxn2 : (n:ℝ)+2 ≤ 3*X := by exact_mod_cast (show n+2 ≤ 3*X by omega)
  have ht0 : 0 < T := by linarith
  have hc : |coef T n * coef T (n+2)| ≤ siteSq X T := by
    have hu := coef_sq hx ht0 hn8.le (by linarith)
    have hv := coef_sq hx ht0 (by omega : X ≤ n+2) (by push_cast; linarith)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (coef T n + coef T (n+2))],
      by nlinarith [sq_nonneg (coef T n - coef T (n+2))]⟩
  rw [abs_mul]
  apply mul_le_mul hc _ (abs_nonneg _) (by unfold siteSq; positivity)
  apply (abs_add_le _ _).trans
  unfold envelope
  apply add_le_add
  · have hneg (u v : ℝ) : (ordinateSum T (u-v)).re = (ordinateSum T (v-u)).re := by
      rw [ordinateSum, ordinateSum, sum_eq_copies, sum_eq_copies, Complex.re_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, Real.exp_zero, one_mul]
      rw [← neg_sub u v, neg_mul, Real.cos_neg]
    rw [hneg]
    refine (h T ht n (by omega)).trans ?_
    have hlg := Real.log_nonneg (by linarith : 1 ≤ T + 3)
    gcongr
  · let u := Real.log ((n:ℝ)*(n+2))
    have hL : max U 1 ≤ Real.log X := hlog
    have hx0 : 0 < (X:ℝ) := by positivity
    have hv : Real.log X ≤ u := Real.log_le_log hx0 (by nlinarith)
    have hu := (le_max_right U 1).trans (hL.trans hv)
    have hmax : u ≤ 2 * Real.log (3*X) := by
      dsimp [u]
      rw [Real.log_mul hn0.ne' (by positivity), two_mul]
      exact add_le_add (Real.log_le_log hn0 (by linarith))
        (Real.log_le_log (by positivity) hxn2)
    refine (hU u ((le_max_left U 1).trans (hL.trans hv)) n (by omega) rfl T ht
      (by linarith)).trans ?_
    have hul := Real.log_nonneg hu
    have hp0 : 0 < u := by linarith
    have hlp := Real.log_nonneg (hu.trans hmax)
    have hlog3 : 0 ≤ Real.log (3 * X) := by linarith
    gcongr

end RiemannResearch.Analysis.FMZSampling
