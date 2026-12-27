import RiemannResearch.Analysis.PrimeShiftTupleBand
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.PrimeShiftOrdinateSpacing
import RiemannResearch.Analysis.PrimeThirdMomentIntegral
import RiemannResearch.Analysis.ActualZeroCountNormalization

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega


/-!
# Uniform approximation for all tuple widths through the square root

Source: user-provided reversible mask argument. All constants below
are independent of the anchor prime and the selected tuple width.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open Zeta23 PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate
  FMZQuantitativeEndpoint OrdinateSpacing

def height (x : ℝ) := x * Real.log x ^ 2

def budget (a x : ℝ) :=
  8 * Real.pi / Real.log x +
    2 * (128 * Real.pi * (Real.log x ^ 2 / Real.sqrt x) +
      (2 * (12 * a / Real.log x) + 12 / x)) + 2 * Real.log 3 / Real.log x

theorem budget_zero (a : ℝ) : Tendsto (budget a) atTop (𝓝 0) := by
  have hs := PrimeThirdMomentIntegral.log_pow_div_sqrt_tendsto 2
  have hu (c : ℝ) : Tendsto (fun x : ℝ => c / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hd : Tendsto (fun x : ℝ => 12 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold budget
  simpa only [mul_zero, add_zero] using
    ((hu (8 * Real.pi)).add (((hs.const_mul (128 * Real.pi)).add
      (((hu (12 * a)).const_mul 2).add hd)).const_mul 2)).add (hu (2 * Real.log 3))

structure Ready (x : ℝ) : Prop where
  large : 12 ≤ x
  log : 1 ≤ Real.log x
  low : x ≤ height x
  high : 2 * height x ≤ x ^ 2
  count : ((idx (height x)).card : ℝ) ≤ 4 * x * Real.log x ^ 3

theorem eventually_ready : ∀ᶠ x : ℝ in atTop, Ready x := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_count_le_log_of_lt
    (c := 1) (by rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three]))
  filter_upwards [eventually_ge_atTop (12 : ℝ), eventually_ge_atTop B,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (PrimeThirdMomentIntegral.log_pow_div_sqrt_tendsto 2).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx hb hl hu
  have hx0 : 0 < x := by linarith
  have hlo : x ≤ height x := by
    unfold height
    exact le_mul_of_one_le_right hx0.le (one_le_pow₀ hl)
  have hh : 0 < height x := hx0.trans_le hlo
  have hhi : 2 * height x ≤ x ^ 2 := by
    have h1 : Real.log x ^ 2 < 1 / 2 * Real.sqrt x :=
      (div_lt_iff₀ (Real.sqrt_pos_of_pos hx0)).mp hu
    have h2 : Real.sqrt x ≤ x := by
      nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
    unfold height
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * Real.log x ^ 2 ≤ x by linarith) hx0.le]
  refine ⟨hx,hl,hlo,hhi,?_⟩
  have hs : ((idx (height x)).card : ℝ) ≤ (Ncount 0 (2 * height x) : ℝ) := by
    unfold idx
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range _).le)
  have ht := Real.log_le_log (by positivity) hhi
  rw [Real.log_pow, Nat.cast_ofNat] at ht
  refine (hs.trans (hB _ (by linarith : B ≤ 2 * height x))).trans ?_
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 * (2 * height x))).trans
    (le_of_eq (by unfold height; ring))

def BandApprox (a x : ℝ) := ∀ n : ℕ, 1 < n → (n : ℝ) ≤ 3 * x →
  |bandScore (height x) n - score n| ≤ 12 * a / Real.log x

theorem band_approx (rh : RiemannHypothesis) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, Ready x → BandApprox a x := by
  obtain ⟨a,ha,he⟩ := signal_bound
  refine ⟨a,ha,?_⟩
  intro x hx n hn hn'
  have hx0 : 0 < x := by linarith [hx.large]
  have hl : 0 < Real.log x := by linarith [hx.log]
  have hh : 1 < height x := by linarith [hx.low, hx.large]
  have hpos : 0 < height x := by linarith
  have ht : Real.log (3 * x) ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by positivity : 0 < 3 * x)
      (show 3 * x ≤ x ^ 2 by nlinarith [hx.large])
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have est (T : ℝ) (hT : 1 < T) (hs : T ≤ 2 * height x) :
      |(signal T n).re - score n| * T ≤ 6 * a * x * Real.log x := by
    have h := he (3 * x) T hT (by nlinarith [hx.high])
      (fun ρ hr => RH_implies_on_line rh (mem_cutoff.mp hr).1) n hn hn'
    have hd : |(signal T n).re - score n| ≤ ‖signal T n - (score n : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        Complex.abs_re_le_norm (signal T n - (score n : ℂ))
    refine ((mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ T)).trans h).trans ?_
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ a * (3 * x))).trans
      (le_of_eq (by ring))
  rw [band_eq hpos, show 2 * (signal (2 * height x) n).re - (signal (height x) n).re -
    score n = 2 * ((signal (2 * height x) n).re - score n) -
      ((signal (height x) n).re - score n) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
  apply le_of_mul_le_mul_right _ hpos
  rw [show 12 * a / Real.log x * height x = 12 * a * x * Real.log x by unfold height; field_simp]
  linarith only [est (2 * height x) (by linarith) le_rfl,
    est (height x) hh (by linarith)]

theorem side_error {x a : ℝ} {p n : ℕ} (hx : Ready x) (_ha : 0 < a)
    (he : BandApprox a x) (hp : x ≤ p) (hu : (p : ℝ) ≤ 2 * x)
    (hd : |(n : ℝ) - p| ≤ 2) :
    |shifted (height x) p n - score n| ≤
      128 * Real.pi * (Real.log x ^ 2 / Real.sqrt x) + (2 * (12 * a / Real.log x) + 12 / x) := by
  have hx0 : 0 < x := by linarith [hx.large]
  have hl : 0 < Real.log x := by linarith [hx.log]
  have hp0 := hx0.trans_le hp
  have hh := hx0.trans_le hx.low
  have hpl := Real.log_le_log hx0 hp
  have hh' := Real.sqrt_le_sqrt hp
  have hs := Real.sqrt_pos_of_pos hx0
  have hn : 1 < n := by
    exact_mod_cast (show 1 < (n : ℝ) by linarith [(abs_le.mp hd).1,hx.large])
  have hc := (correction_bound (by linarith [hx.large]) (hx.log.trans hpl) hd).trans
    (div_le_div_of_nonneg_left (by norm_num) hx0 hp)
  have hc' : |correction p n| ≤ 2 := by
    rw [abs_le] at hc ⊢
    constructor <;> linarith [(div_le_one hx0).mpr hx.large, hc.1, hc.2]
  have hu' := he n hn (by linarith [hx.large,(abs_le.mp hd).2])
  have hm := shifted_error hh (by linarith [hx.large] : 4 ≤ (p : ℝ)) hd
  have hz := score_range hn
  have h1 : |shifted (height x) p n - correction p n * bandScore (height x) n| ≤
      128 * Real.pi * (Real.log x ^ 2 / Real.sqrt x) := by
    refine hm.trans ?_
    calc
      _ ≤ 32 * Real.pi * (4 * x * Real.log x ^ 3) / (x * Real.sqrt x * Real.log x) := by
        apply div_le_div₀ (by positivity) _ (by positivity) _
        · exact mul_le_mul_of_nonneg_left hx.count (by positivity)
        · gcongr
      _ = _ := by field_simp; norm_num
  rw [show shifted (height x) p n - score n =
    (shifted (height x) p n - correction p n * bandScore (height x) n) +
    (correction p n * (bandScore (height x) n - score n) +
      (correction p n - 1) * score n) by ring]
  refine (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg hz.1]
  exact add_le_add (mul_le_mul hc' hu' (abs_nonneg _) (by norm_num))
    ((mul_le_of_le_one_right (abs_nonneg _) hz.2.1).trans hc)

theorem backward {x : ℝ} {p : ℕ} (hx : Ready x) (hp : x ≤ p)
    (hr : p % 6 = 5) : |score (p - 2)| ≤ 2 * Real.log 3 / Real.log x := by
  have hp' : 12 ≤ p := by exact_mod_cast hx.large.trans hp
  have hn : 1 < p - 2 := by omega
  have hn' : 1 < ((p - 2 : ℕ) : ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  have hx0 : 0 < x := by linarith [hx.large]
  have hl' : 0 < Real.log x := by linarith [hx.log]
  have hd : 3 ∣ p - 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hm : ArithmeticFunction.vonMangoldt (p - 2) ≤ Real.log 3 := by
    rw [ArithmeticFunction.vonMangoldt_apply]
    split
    · apply Real.log_le_log
      · exact_mod_cast (Nat.minFac_prime hn.ne').pos
      · exact_mod_cast Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
    · exact Real.log_nonneg (by norm_num)
  have hb : Real.log x ≤ 2 * Real.log ((p - 2 : ℕ) : ℝ) := by
    have hv : x ≤ ((p - 2 : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
      nlinarith [hx.large]
    have he := Real.log_le_log hx0 hv
    rwa [Real.log_pow, Nat.cast_ofNat] at he
  rw [abs_of_nonneg (score_range hn).1, score, div_le_div_iff₀ hl hl']
  linarith only [mul_le_mul_of_nonneg_right hm hl'.le,
    mul_le_mul_of_nonneg_left hb (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]

theorem mask_budget {x a : ℝ} {p k : ℕ} (hx : Ready x) (ha : 0 < a)
    (he : BandApprox a x) (hp : x ≤ p) (hu : (p : ℝ) ≤ 2 * x) (hr : p % 6 = 5)
    (hk : 0 < k) (hk' : (k : ℝ) ≤ Real.sqrt x) :
    |mask (height x) k p - score (p + 2)| ≤ budget a x := by
  have hx0 : 0 < x := by linarith [hx.large]
  have hl : 0 < Real.log x := by linarith [hx.log]
  have hp2 : 2 ≤ p := by exact_mod_cast (show 2 ≤ (p : ℝ) by linarith [hx.large])
  have h1 := side_error (n := p + 2) hx ha he hp hu (by push_cast; simp)
  have h2 := side_error (n := p - 2) hx ha he hp hu (by
    rw [Nat.cast_sub hp2, Nat.cast_ofNat, show (p : ℝ) - 2 - p = -2 by ring]
    norm_num)
  have h3 := backward hx hp hr
  have h4 := mask_error (hx0.trans_le hx.low) hp2 hk
  have hm : 8 * Real.pi * k / (Real.sqrt p * Real.log p) ≤ 8 * Real.pi / Real.log x := by
    have hs := Real.sqrt_pos_of_pos hx0
    have hr' := Real.sqrt_le_sqrt hp
    have hl' := Real.log_le_log hx0 hp
    calc
      _ ≤ 8 * Real.pi * Real.sqrt x / (Real.sqrt x * Real.log x) := by
        apply div_le_div₀ (by positivity) _ (by positivity) _ <;> gcongr
      _ = _ := by field_simp
  unfold budget
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,hm]

theorem uniform_mask (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ Ioc X (2 * X), p % 6 = 5 → ∀ k : ℕ,
      0 < k → (k : ℝ) ≤ Real.sqrt X → |mask (height X) k p - score (p + 2)| ≤ ε := by
  obtain ⟨a,ha,he⟩ := band_approx rh
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_ready,
    tendsto_natCast_atTop_atTop.eventually ((budget_zero a).eventually
      (gt_mem_nhds hε))] with X hx hb p hp hr k hk hk'
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  exact (mask_budget hx ha (he _ hx) (Nat.cast_le.mpr hl.le)
    (by exact_mod_cast hu) hr hk hk').trans (le_of_lt hb)

end RiemannResearch.Analysis.PrimeShift.Reversible
