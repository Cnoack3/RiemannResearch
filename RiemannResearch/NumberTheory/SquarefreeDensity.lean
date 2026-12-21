import RiemannResearch.RH.DampedMobiusFourierSymbol
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The natural density of the squarefree numbers

Source: the elementary square-divisor argument in the user's question.
We use Tannery's theorem on the floor sum. No zero hypothesis occurs.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.NumberTheory.SquarefreeDensity

def indicator (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)^2
def count (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, indicator n

theorem square_divisor_sum {n N : ℕ} (hn : 0 < n) (hle : n ≤ N) :
    indicator n = ∑ d ∈ Finset.Ioc 0 N, if d^2 ∣ n then
      (ArithmeticFunction.moebius d : ℝ) else 0 := by
  obtain ⟨a,b,ha,hb,he,hf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd (d : ℕ) (h : 0 < d) : d^2 ∣ n ↔ d ∣ b := by
    constructor
    · intro hdn
      rw [← Nat.factorization_le_iff_dvd h.ne' hb.ne']
      intro p
      have hq := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 h.ne') hn.ne').mpr hdn p
      rw [← he, Nat.factorization_mul (pow_ne_zero 2 hb.ne') ha.ne',
        Nat.factorization_pow, Nat.factorization_pow] at hq
      simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hq
      have := hf.natFactorization_le_one p
      omega
    · intro hdb
      rw [← he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdb 2) _
  have hbN : b ≤ N := by
    refine (Nat.le_of_dvd hn ?_).trans hle
    rw [← he, sq]
    exact dvd_mul_of_dvd_left (dvd_mul_right b b) a
  have hset : (Finset.Ioc 0 N).filter (fun d => d^2 ∣ n) = b.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨(hd d h.1.1).mp h.2,hb.ne'⟩
    · intro h
      have hpos := Nat.pos_of_dvd_of_pos h.1 hb
      exact ⟨⟨hpos,(Nat.le_of_dvd hb h.1).trans hbN⟩,(hd d hpos).mpr h.1⟩
  rw [← Finset.sum_filter, hset, indicator, ← Int.cast_pow, ← Int.cast_sum,
    ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply, ArithmeticFunction.moebius_sq]
  have heq : Squarefree n ↔ b = 1 := by
    constructor
    · intro hs
      have hdiv : b * b ∣ n := by rw [← he, sq]; exact dvd_mul_right _ _
      exact Nat.isUnit_iff.mp (hs b hdiv)
    · rintro rfl
      rw [← he]
      simpa using hf
  simp only [heq]

theorem count_floor (x : ℝ) :
    count x = ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * ⌊x / (d : ℝ)^2⌋₊ := by
  unfold count
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  have h0 : indicator 0 = 0 := by simp [indicator]
  rw [h0, zero_add]
  refine Eq.trans (Finset.sum_congr rfl (fun n hn =>
    square_divisor_sum (Finset.mem_Ioc.mp hn).1 (Finset.mem_Ioc.mp hn).2)) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
    ← Nat.cast_pow, Nat.floor_div_natCast, mul_comm]

private theorem mu_series :
    (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2) = 6 / Real.pi^2 := by
  have h := (ArithmeticFunction.moebius_dirichlet_hasSum_inv_zeta
    (s := 2) (by norm_num)).tsum_eq
  rw [riemannZeta_two, inv_div] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  simpa [Complex.cpow_ofNat] using h

theorem density_limit : Tendsto (fun x : ℝ => count x / x) atTop (𝓝 (6 / Real.pi^2)) := by
  let F (x : ℝ) (d : ℕ) :=
    (ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ)^2⌋₊ : ℝ) / x
  have ht (d : ℕ) : Tendsto (fun x => F x d) atTop
      (𝓝 ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2)) := by
    have hg : Tendsto (fun x : ℝ => (⌊x / (d : ℝ)^2⌋₊ : ℝ) / x) atTop
        (𝓝 (1 / (d : ℝ)^2)) := by
      have hl : Tendsto (fun x : ℝ => 1 / (d : ℝ)^2 - 1 / x) atTop (𝓝 (1 / (d : ℝ)^2)) := by
        simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := 1 / (d : ℝ)^2)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [le_div_iff₀ hx, sub_mul, div_mul_cancel₀ _ hx.ne', div_mul_eq_mul_div, one_mul]
        linarith [Nat.lt_floor_add_one (x / (d : ℝ)^2)]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [div_le_iff₀ hx, div_mul_eq_mul_div, one_mul]
        exact Nat.floor_le (by positivity)
    simpa only [F, ← mul_div_assoc, mul_one] using hg.const_mul (ArithmeticFunction.moebius d : ℝ)
  have hb : ∀ᶠ x : ℝ in atTop, ∀ d, ‖F x d‖ ≤ 1 / (d : ℝ)^2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx d
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hx,
      abs_of_nonneg (show (0 : ℝ) ≤ (⌊x / (d : ℝ)^2⌋₊ : ℝ) by positivity),
      div_le_iff₀ hx, div_mul_eq_mul_div, one_mul]
    exact (mul_le_of_le_one_left (by positivity) hmu).trans (Nat.floor_le (by positivity))
  rw [← mu_series]
  refine (tendsto_tsum_of_dominated_convergence (f := F) hasSum_zeta_two.summable ht hb).congr' ?_
  filter_upwards with x
  change (∑' d, F x d) = count x / x
  rw [count_floor, Finset.sum_div]
  apply tsum_eq_sum
  intro d hd
  by_cases h0 : d = 0
  · simp [F,h0]
  have hlt : ⌊x⌋₊ < d := by simp [Finset.mem_Ioc, Nat.pos_of_ne_zero h0] at hd; exact hd
  have hd2 : ⌊x⌋₊ < d^2 := hlt.trans_le (Nat.le_self_pow (by decide) _)
  simp [F, ← Nat.cast_pow, Nat.floor_div_natCast, Nat.div_eq_of_lt hd2]

/-- info: 'RiemannResearch.NumberTheory.SquarefreeDensity.density_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_limit

end RiemannResearch.NumberTheory.SquarefreeDensity
