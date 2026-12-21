import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.ShiftedXiPrimeEvaluation
import RiemannResearch.Analysis.IntegerPrimeDirichletTail
import RiemannResearch.RH.DigammaAsymptotic

/-!
# Absolute precision in the smoothed distinct sum

The exact even-line prime evaluation and the Bernoulli bounds for the
digamma function give the constant 7/4 in the all-sign count. Two copies
at a conjugate pair reduce that constant by at least two asymptotically.
We keep a shrinking 1/q margin at the boundary -1/4.
-/

noncomputable section
open Zeta23
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.CompanionPoisson
open CompanionEndpoint SquarefreeXiCompanion ShiftedXiPrimeEvaluation
open IntegerPrimeDirichletTail RiemannResearch.RH.DigammaAsymptotic

private theorem coeff_step {s : ℕ} (hs : 10 ≤ s) (n : ℕ) :
    (↑(s+1 : ℕ) : ℝ)^2 * coeff (s+1) n ≤ (s:ℝ)^2 * coeff s n := by
  rcases lt_or_ge n 2 with hn|hn
  · interval_cases n <;> simp [coeff,ArithmeticFunction.vonMangoldt_apply_one]
  have hs' : (10:ℝ) ≤ s := by exact_mod_cast hs
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hpow : ((s:ℝ)+1)^2 ≤ (s:ℝ)^2 * n := by
    nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (s:ℝ))]
  calc
    _ ≤ ((s:ℝ)^2 * n) * coeff (s+1) n :=
      mul_le_mul_of_nonneg_right (by simpa using hpow) (coeff_nonneg _ _)
    _ = _ := by
      unfold coeff
      rw [pow_succ]
      field_simp
      ring

theorem prime_error {s : ℕ} (hs : 10 ≤ s) :
    (s:ℝ)^2 * (∑' n : ℕ, coeff s n) ≤ 1 / 10 := by
  induction s,hs using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat]
    linarith only [primeTen_le_one_thousandth]
  | succ s hs ih =>
    rw [← tsum_mul_left]
    refine le_trans ?_ ih
    rw [← tsum_mul_left]
    exact ((coeff_summable (s:=s+1) (by omega)).mul_left _).tsum_le_tsum
      (coeff_step hs) ((coeff_summable (s:=s) (by omega)).mul_left _)

def main (q : ℝ) := q / 2 * Real.log (q / (2 * Real.pi))

def node (n : ℕ) : ℝ := ((2*(n+1) : ℕ) : ℝ) - 1/2

theorem node_eq (n : ℕ) : node n = 2 * (n:ℝ) + 3/2 := by
  unfold node
  push_cast
  ring

private theorem arch_bounds {s : ℝ} (hs : 10 ≤ s) :
    Real.log (s/2) - 1/s - 1/(3*s^2) ≤ (Complex.digamma ((s/2:ℝ) : ℂ)).re ∧
    (Complex.digamma ((s/2:ℝ) : ℂ)).re ≤ Real.log (s/2) - 1/s := by
  have hp : 0 < s := by linarith
  obtain ⟨hl,hu⟩ := re_digamma_bernoulli_bounds (half_pos hp)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show 12 * (s/2)^2 = 3*s^2 by ring] at hl hu
  have he : 1/(120*(s/2)^4) ≤ 1/(3*s^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ s^2-100 by nlinarith) (sq_nonneg s)]
  exact ⟨hl, by linarith⟩

private theorem comparison {s q p u : ℝ} (hs : 10 ≤ s) (hq : q = s - 1/2)
    (h₁ : Real.log (s/2) - 1/s - 1/(3*s^2) ≤ u)
    (h₂ : u ≤ Real.log (s/2) - 1/s)
    (hp : 0 ≤ p) (he : s^2 * p ≤ 1/10) :
    |q * (1/s + 1/(s-1) + u/2 - Real.log Real.pi/2 - p) -
      (main q + 7/4)| ≤ 1/(2*q) := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : 0 < s-1 := by linarith
  have hq₀ : 0 < q := by linarith
  have hlog : Real.log (s/2) - Real.log Real.pi =
      Real.log (q/(2*Real.pi)) + Real.log (s/q) := by
    rw [Real.log_div (by positivity) (by norm_num),Real.log_div hq₀.ne' (by positivity),
      Real.log_mul (by norm_num) Real.pi_ne_zero,Real.log_div hs₀.ne' hq₀.ne']
    ring
  have lu : Real.log (s/q) ≤ 1/(2*q) := by
    refine (Real.log_le_sub_one_of_pos (show 0 < s/q by positivity)).trans ?_
    field_simp
    linarith
  have ll : 1/(2*s) ≤ Real.log (s/q) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < q/s by positivity)
    rw [Real.log_div hq₀.ne' hs₀.ne'] at hh
    rw [Real.log_div hs₀.ne' hq₀.ne']
    have ht : 1/(2*s) = 1 - q/s := by field_simp; linarith
    linarith
  have hpl : p ≤ 1/(10*s^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hbr : 3/2 ≤ q * (1/(2*s) + 1/(s-1)) := by
    field_simp
    rw [hq]
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hs) hs₀.le]
  have hur : q * (1/(2*s) + 1/(s-1)) ≤ 3/2 + 1/(2*q) := by
    field_simp
    rw [hq]
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hs) hs₀.le]
  have hb : 1/4 - 1/(2*q) ≤ q * (1/(4*s) - 1/(6*s^2) - 1/(10*s^2)) := by
    field_simp
    rw [hq]
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hs) hs₀.le]
  have ht : q * (1/(4*q)) = 1/4 := by field_simp
  rw [abs_le]
  unfold main
  constructor
  · have hl : 1/(2*s) + 1/(s-1) + Real.log (q/(2*Real.pi))/2 +
        (1/(4*s) - 1/(6*s^2) - 1/(10*s^2)) ≤
        1/s + 1/(s-1) + u/2 - Real.log Real.pi/2 - p := by
      have ha : 1/(2*s) = (1/s)/2 := by ring
      have hb' : 1/(4*s) = (1/(2*s))/2 := by ring
      have hc : 1/(6*s^2) = (1/(3*s^2))/2 := by ring
      linarith only [h₁,hlog,ll,hpl,ha,hb',hc]
    linarith only [mul_le_mul_of_nonneg_left hl hq₀.le,hbr,hb]
  · have hh : 1/s + 1/(s-1) + u/2 - Real.log Real.pi/2 - p ≤
        1/(2*s) + 1/(s-1) + Real.log (q/(2*Real.pi))/2 + 1/(4*q) := by
      have ha : 1/(2*s) = (1/s)/2 := by ring
      have hb' : 1/(4*q) = (1/(2*q))/2 := by ring
      linarith only [h₂,hlog,lu,hp,ha,hb']
    linarith only [mul_le_mul_of_nonneg_left hh hq₀.le,hur,ht]

/-- All signs and all multiplicities, with an absolute error tending to zero. -/
theorem full_estimate (n : ℕ) (hn : 4 ≤ n) :
    |full (node n) - (main (node n) + 7/4)| ≤ 1 / (2 * node n) := by
  let s : ℕ := 2 * (n+1)
  have hs : 10 ≤ s := by unfold s; omega
  have hs' : (10 : ℝ) ≤ s := by exact_mod_cast hs
  have hd := arch_bounds hs'
  have ha : (((s:ℝ)/2:ℝ) : ℂ) = (n:ℂ)+1 := by
    unfold s
    push_cast
    ring
  rw [ha,re_digamma_nat_add_one] at hd
  have hval : full (node n) = node n * (1/(s:ℝ) + 1/((s:ℝ)-1) +
      (((harmonic n : ℚ) : ℝ) - Real.eulerMascheroniConstant)/2 -
      Real.log Real.pi/2 - ∑' j, coeff s j) := by
    have hh : ((node n + 1/2:ℝ) : ℂ) = (s:ℂ) := by
      unfold node s
      push_cast
      ring
    rw [full,hh]
    unfold s
    rw [logDeriv_xi_even_re,sub_div]
    ring
  rw [hval]
  exact comparison hs' rfl hd.1 hd.2 (tsum_nonneg (coeff_nonneg s)) (prime_error hs)

/-- One success gives a closed finite simplicity certificate. -/
theorem simple_through (rh : RiemannHypothesis) (n : ℕ) (hn : 4 ≤ n)
    (hs : main (node n) - 1/4 + 1 / node n ≤ mass (node n))
    {z : ℂ} (hz : IsNontrivialZero z) (hy : 0 < z.im) (hcut : 4 * z.im^2 ≤ node n) :
    zeroMult z = 1 := by
  by_contra hm
  have hq : 1/2 ≤ node n := by
    rw [node_eq]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0 < node n := by linarith
  have hi : 1 / node n = 2 * (1 / (2*node n)) := by ring
  have hu := (abs_le.mp (full_estimate n hn)).2
  have hl := multiple_cost rh hq hz hy hm
  have hx : 1 / (2 * node n) ≤ 2 * z.im^2 / (node n ^ 2 + z.im^2) := by
    rw [show 2 * z.im^2 / (node n ^ 2 + z.im^2) =
      2 - 2 * (node n ^ 2 / (node n ^ 2 + z.im^2)) by field_simp; ring]
    linarith only [hl,hu,hs,hi]
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hcut hp.le,sq_pos_of_pos hy]

/-- A one-sided estimate on an unbounded subsequence. The additive
tolerance tends to the critical value -1/4 from above. -/
theorem lower_iff_smooth (rh : RiemannHypothesis) :
    target ≤ ‖companion 1‖ ↔
      ∀ A : ℝ, ∃ n : ℕ, 4 ≤ n ∧ A ≤ node n ∧
        main (node n) - 1/4 + 1 / node n ≤ mass (node n) := by
  constructor
  · intro h A
    obtain ⟨k,hk⟩ := exists_nat_gt A
    let n := k + 4
    have hn : 4 ≤ n := by unfold n; omega
    have hq : 9 ≤ node n := by
      rw [node_eq]
      have : (4:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have ha : A ≤ node n := by
      rw [node_eq]
      have : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    refine ⟨n,hn,ha,?_⟩
    rw [no_loss rh h (by linarith)]
    have ht : 1/(2 * node n) + 1/node n ≤ 2 := by
      have hp : 0 < node n := by linarith
      field_simp
      linarith
    linarith only [ht,(abs_le.mp (full_estimate n hn)).1]
  · intro h
    apply (lower_iff_unbounded rh).mpr
    intro M
    obtain ⟨n,hn,ha,hs⟩ := h (max 1 (2*M+1))
    have hq : 1 ≤ node n := (le_max_left _ _).trans ha
    have hp : 0 < node n := by linarith
    refine ⟨node n,by linarith,?_⟩
    have hu := (abs_le.mp (full_estimate n hn)).2
    have hi : 1 / node n = 2 * (1 / (2*node n)) := by ring
    calc
      M < node n / 2 := by linarith [(le_max_right _ _).trans ha]
      _ = node n ^ 2 * (1 / (2 * node n)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hi,hu,hs]) (sq_nonneg _)

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.prime_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_error

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.full_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_estimate

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.simple_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_through

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.lower_iff_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_iff_smooth

end RiemannResearch.Analysis.CompanionPoisson
