import RiemannResearch.Analysis.CompositeMellinWidths
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moving the rough Möbius coefficients from 1/d to 1/φ(d)

Source: Note 487 in the research notebook. On the actual wheel the
totient correction is negligible even after taking absolute values.
This transfers cancellation for the 1/d sum to its 1/φ(d) counterpart.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace RiemannResearch.Analysis.CompositeMellinTransfer

private theorem finite_deficit (P : Finset ℕ) (h : ∀ p ∈ P, Nat.Prime p) :
    1 - ∑ p ∈ P, (p : ℝ)⁻¹ ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, sum_insert hp]
    have hl : (1 : ℝ) ≤ p := by exact_mod_cast (h p (mem_insert_self p S)).one_le
    have hd := ih (fun q hq => h q (mem_insert_of_mem hq))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hl)))
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ)⁻¹ by positivity)
      (show 0 ≤ ∑ q ∈ S, (q : ℝ)⁻¹ by positivity)]

/-- For a rough d ≤ X the total reciprocal-prime mass is at most 2 log X / z. -/
theorem rough_prime_mass {X d : ℕ} {z : ℝ} (hz : 0 < z) (hd : 0 < d) (hx : d ≤ X)
    (hc : d.Coprime (wheel X z)) :
    ∑ p ∈ d.primeFactors, (p : ℝ)⁻¹ ≤ 2 * Real.log X / z := by
  have prime := fun p (h : p ∈ d.primeFactors) => Nat.prime_of_mem_primeFactors h
  have hprod : (∏ p ∈ d.primeFactors, p) ≤ X :=
    (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)).trans hx
  have hpos (p) (h : p ∈ d.primeFactors) : 0 < (p : ℝ) := by
    exact_mod_cast (prime p h).pos
  have he : ∑ p ∈ d.primeFactors, Real.log p ≤ Real.log X := by
    rw [← Real.log_prod (fun p h => (hpos p h).ne')]
    apply Real.log_le_log (prod_pos hpos)
    rw [← Nat.cast_prod]
    exact_mod_cast hprod
  calc
    _ ≤ ∑ p ∈ d.primeFactors, (2 * Real.log p / z) := by
      refine sum_le_sum fun p h => ?_
      have pp := prime p h
      have hpd := Nat.dvd_of_mem_primeFactors h
      have hpx := (Nat.le_of_dvd hd hpd).trans hx
      have hpz : z ≤ p := by
        by_contra! h'
        have hdiv : p ∣ wheel X z := by
          unfold wheel
          exact dvd_prod_of_mem (fun x => x)
            (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpx),pp,h'.le⟩)
        exact pp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpd) hdiv
      have htwo : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at hh
      have hl : 1 ≤ 2 * Real.log p := by linarith [Real.log_le_log (by norm_num) htwo]
      rw [← one_div]
      exact (one_div_le_one_div_of_le hz hpz).trans
        (div_le_div_of_nonneg_right hl hz.le)
    _ ≤ _ := by
      rw [← sum_div, ← mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hz.le

theorem rough_totient_loss {X d : ℕ} {z : ℝ} (hz : 0 < z) (hd : 0 < d) (hx : d ≤ X)
    (hc : d.Coprime (wheel X z)) (hsmall : 2 * Real.log X / z ≤ 1 / 2) :
    |(ArithmeticFunction.moebius d : ℝ) / Nat.totient d -
      (ArithmeticFunction.moebius d : ℝ) / d| ≤
      4 * Real.log X / z * (d : ℝ)⁻¹ := by
  let t := 2 * Real.log X / z
  let u := (Nat.totient d : ℝ)
  have ht : 0 ≤ t := (show 0 ≤ ∑ p ∈ d.primeFactors, (p : ℝ)⁻¹ by positivity).trans
    (rough_prime_mass hz hd hx hc)
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hup : 0 < u := by unfold u; exact_mod_cast Nat.totient_pos.mpr hd
  have hud : u ≤ (d : ℝ) := by unfold u; exact_mod_cast Nat.totient_le d
  have htot : u = d * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at h
    exact h
  have h1 : (d : ℝ) * (1-t) ≤ u := by
    rw [htot]
    apply mul_le_mul_of_nonneg_left _ hdp.le
    refine le_trans ?_ (finite_deficit d.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h))
    exact sub_le_sub_left (rough_prime_mass hz hd hx hc) _
  change t ≤ 1 / 2 at hsmall
  have h2 : (d : ℝ) ≤ 2*u := by nlinarith
  have hr : 1/u - 1/d ≤ 2*t/d := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 ht]
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  change |(ArithmeticFunction.moebius d : ℝ) / u - _| ≤ _
  rw [show ∀ m : ℝ, m / u - m / d = m * (1/u - 1/d) by intro m; ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hup hud))]
  refine (mul_le_mul hmu hr (sub_nonneg.mpr (one_div_le_one_div_of_le hup hud))
    zero_le_one).trans_eq ?_
  unfold t
  ring

theorem rough_loss_sum {X N : ℕ} {z : ℝ} (hz : 0 < z) (hl : 1 ≤ Real.log X)
    (hN : N ≤ X) (hsmall : 2 * Real.log X / z ≤ 1 / 2) :
    ∑ d ∈ (Icc 1 N).filter (fun d => d.Coprime (wheel X z)),
      |(ArithmeticFunction.moebius d : ℝ) / Nat.totient d -
        (ArithmeticFunction.moebius d : ℝ) / d| ≤
      8 * (Real.log X) ^ 2 / z := by
  have hh := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hl0 : 0 < Real.log X := by linarith
  let P := (Icc 1 N).filter (fun d => d.Coprime (wheel X z))
  have hs : P ⊆ Icc 1 X := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨h1,h2.trans hN⟩
  calc
    _ ≤ ∑ d ∈ P, 4 * Real.log X / z * (d : ℝ)⁻¹ := by
      refine sum_le_sum fun d h => ?_
      obtain ⟨hd,hdX⟩ := mem_Icc.mp (hs h)
      exact rough_totient_loss hz hd hdX (mem_filter.mp h).2 hsmall
    _ ≤ 4 * Real.log X / z * (2 * Real.log X) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
      linarith
    _ = _ := by ring

theorem reciprocal_cut_rapid : Rapid fun X => 1 / zetaCut X := by
  intro a
  refine squeeze_zero' ?_ ?_ (rapid_buffer a)
  · exact Eventually.of_forall fun X => by unfold zetaCut; positivity
  filter_upwards [small_atTop.eventually (eventually_ge_atTop 6250),
    log_atTop_nat.eventually (eventually_gt_atTop 0)] with X hs hl
  have hs0 : 0 < small X := by linarith
  change 0 < Real.log X at hl
  have hz : buffer X ≤ zetaCut X := by
    unfold buffer zetaCut
    rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2 * small X ^ 4 := by nlinarith [show 0 ≤ small X ^ 4 by positivity]
      _ ≤ Real.log X := (exp_dom_four hs).trans_eq (Real.exp_log hl)
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.exp_pos _) hz) (by positivity)

theorem totient_loss_rapid (N : ℕ → ℕ) (hN : ∀ᶠ X in atTop, N X ≤ X) :
    Rapid fun X =>
      ∑ d ∈ (Icc 1 (N X)).filter (fun d => d.Coprime (wheel X (zetaCut X))),
        |(ArithmeticFunction.moebius d : ℝ) / Nat.totient d -
          (ArithmeticFunction.moebius d : ℝ) / d| := by
  intro a
  have h := (reciprocal_cut_rapid (a+2)).const_mul 8
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [hN, log_atTop_nat.eventually (eventually_ge_atTop 1),
    (reciprocal_cut_rapid 1).eventually (gt_mem_nhds
      (show (0 : ℝ) < 1 / 4 by norm_num))] with X hn hl hX
  change 1 ≤ Real.log X at hl
  have hl0 : 0 ≤ Real.log X := by linarith
  have hz : 0 < zetaCut X := Real.exp_pos _
  change |Real.log X| ^ 1 * (1 / zetaCut X) < 1 / 4 at hX
  rw [abs_of_nonneg hl0, pow_one, ← mul_div_assoc, mul_one] at hX
  have hsmall : 2 * Real.log X / zetaCut X ≤ 1 / 2 := by
    rw [mul_div_assoc]
    linarith
  refine (mul_le_mul_of_nonneg_left (rough_loss_sum hz hl hn hsmall)
    (show 0 ≤ |Real.log X| ^ a by positivity)).trans_eq ?_
  rw [pow_add, abs_of_nonneg hl0]
  ring

/-- In the φ-weighted sum one may replace 1/φ(d) by 1/d, with rapid error. -/
theorem totient_difference_rapid (N : ℕ → ℕ) (hN : ∀ᶠ X in atTop, N X ≤ X) :
    Rapid fun X =>
      ∑ d ∈ (Icc 1 (N X)).filter (fun d => d.Coprime (wheel X (zetaCut X))),
        ((ArithmeticFunction.moebius d : ℝ) / Nat.totient d -
          (ArithmeticFunction.moebius d : ℝ) / d) := by
  intro a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (totient_loss_rapid N hN a)
  intro X
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

end RiemannResearch.Analysis.CompositeMellinTransfer
