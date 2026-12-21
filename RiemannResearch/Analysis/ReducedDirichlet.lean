import RiemannResearch.Analysis.ReducedZeta
import RiemannResearch.Analysis.IntegerPrimeDirichletTail
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Ordinary Dirichlet series and an approximation threshold for the reduced zeta

Source: user-provided argument, *The squarefree xi product and the multiplicity
deficit*, §7. We allow complex coefficients, changing with the evaluation point,
and errors in the real-axis samples. The fixed-series test uses no constant
coefficient, exactly as in (14). Its existence remains an open condition.
-/

noncomputable section
open Filter Zeta23
open LiCriterion hiding logDeriv
open scoped ArithmeticFunction BigOperators Topology
namespace RiemannResearch.Analysis.ReducedZeta
open CompanionPoisson CompanionEndpoint IntegerPrimeDirichletTail

/-- The ordinary series is absolutely convergent on a right half-plane. -/
def Representable : Prop :=
  ∃ (a : ℕ → ℂ) (b : ℕ), a 1 = 0 ∧ ∀ z : ℂ, (b : ℝ) ≤ z.re →
    LSeriesSummable a z ∧ LSeries a z = -logDeriv reduced z

def cost (a : ℕ → ℂ) (b : ℕ) : ℝ :=
  ∑' j, ‖LSeries.term a (b : ℂ) j‖

private theorem term_le {a : ℕ → ℂ} {b n : ℕ} (h1 : a 1 = 0) (hn : b ≤ n) (j : ℕ) :
    ‖LSeries.term a (n:ℂ) j‖ ≤ ‖LSeries.term a (b:ℂ) j‖ / (2:ℝ)^(n-b) := by
  rcases lt_or_ge j 2 with hj|hj
  · interval_cases j <;> simp [LSeries.term, h1]
  have hj0 : j ≠ 0 := by omega
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [LSeries.norm_term_eq, if_neg hj0, Complex.natCast_re, Real.rpow_natCast]
  rw [show ‖a j‖ / (j:ℝ)^b / (2:ℝ)^(n-b) =
      ‖a j‖ / ((j:ℝ)^b * (2:ℝ)^(n-b)) by ring]
  have hpow : (j:ℝ)^b * 2^(n-b) ≤ (j:ℝ)^n := by
    calc
      _ ≤ (j:ℝ)^b * (j:ℝ)^(n-b) := by gcongr
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hn]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hpow

/-- An ordinary series supported on n ≥ 2 contracts at least geometrically. -/
theorem norm_le_cost {a : ℕ → ℂ} {b n : ℕ} (h1 : a 1 = 0)
    (hb : LSeriesSummable a b) (hn : b ≤ n) :
    ‖LSeries a n‖ ≤ cost a b / (2:ℝ)^(n-b) := by
  have hsum : LSeriesSummable a n := hb.of_re_le_re (by simpa using hn)
  have hnorm : Summable (fun j => ‖LSeries.term a (b : ℂ) j‖) :=
    summable_norm_iff.mpr hb
  have hnrm : Summable (fun j => ‖LSeries.term a (n : ℂ) j‖) :=
    summable_norm_iff.mpr hsum
  unfold cost LSeries
  rw [← tsum_div_const]
  exact (norm_tsum_le_tsum_norm hnrm).trans
    (hnrm.tsum_le_tsum (term_le h1 hn) (hnorm.div_const _))

/-- Complete cost includes both the weighted coefficient norm and the error. -/
def charge (a : ℕ → ℂ) (b n : ℕ) : ℝ :=
  ((n:ℝ)-1/2) * (cost a b / (2:ℝ)^(n-b) +
    ‖-logDeriv reduced (n : ℂ) - LSeries a n‖)

/-- The smallest possible charge is achieved by the zero approximant.
Changing coefficients cannot lower the cost below this pointwise value. -/
theorem minimum_charge {a : ℕ → ℂ} {b n : ℕ} (h1 : a 1 = 0)
    (hb : LSeriesSummable a b) (hbn : b ≤ n) (hn : 2 ≤ n) :
    charge 0 b n = ((n:ℝ)-1/2) * ‖-logDeriv reduced (n:ℂ)‖ ∧
    ((n:ℝ)-1/2) * ‖-logDeriv reduced (n:ℂ)‖ ≤ charge a b n := by
  have he : ‖-logDeriv reduced (n:ℂ)‖ ≤
      cost a b / (2:ℝ)^(n-b) + ‖-logDeriv reduced (n:ℂ) - LSeries a n‖ := by
    calc
      _ = ‖LSeries a n + (-logDeriv reduced (n:ℂ) - LSeries a n)‖ := by
        congr 1; abel
      _ ≤ ‖LSeries a n‖ + ‖-logDeriv reduced (n:ℂ) - LSeries a n‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_le_cost h1 hb hbn
  constructor
  · simp [charge, cost, LSeries, LSeries.term]
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left he (by linarith)

theorem charge_lower (rh : RiemannHypothesis) {a : ℕ → ℂ} {b n : ℕ}
    (h1 : a 1 = 0) (hb : LSeriesSummable a b) (hbn : b ≤ n) (hn : 2 ≤ n) :
    full ((n:ℝ)-1/2) - mass ((n:ℝ)-1/2) ≤ charge a b n := by
  have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h := real_axis rh hx
  rw [Complex.ofReal_natCast] at h
  have hp : 0 ≤ (-logDeriv riemannZeta (n:ℂ)).re := by
    rw [← primeSum_eq hn]
    exact tsum_nonneg (coeff_nonneg n)
  have hr := Complex.re_le_norm (-logDeriv reduced (n:ℂ))
  conv_lhs at hr => rw [h, Complex.add_re, Complex.ofReal_re]
  refine le_trans ?_ (minimum_charge h1 hb hbn hn).2
  rw [mul_comm, ← div_le_iff₀ (show 0 < (n:ℝ) - 1/2 by linarith)]
  exact (le_add_of_nonneg_left hp).trans hr

/-- A single repeated conjugate pair puts a uniform upper bound on the
rescaled saving of all approximants, irrespective of their length. -/
theorem obstruction (rh : RiemannHypothesis) {z : ℂ} (hz : IsNontrivialZero z)
    (hp : 0 < z.im) (hm : zeroMult z ≠ 1) {a : ℕ → ℂ} {b n : ℕ}
    (h1 : a 1 = 0) (hb : LSeriesSummable a b) (hbn : b ≤ n) (hn : 2 ≤ n) :
    ((n:ℝ)-1/2)^2 * (2 - charge a b n) ≤ 2 * z.im^2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (bounded_if_multiple rh (q:=(n:ℝ)-1/2) (by linarith) hz hp hm)
  exact mul_le_mul_of_nonneg_left (by linarith only [charge_lower rh h1 hb hbn hn])
    (sq_nonneg _)

/-- No common coefficients, fixed abscissa or exact agreement is requested. -/
def Approximation : Prop :=
  ∀ C : ℝ, ∃ (a : ℕ → ℂ) (b n : ℕ), a 1 = 0 ∧ LSeriesSummable a b ∧ b ≤ n ∧
    2 ≤ n ∧ C < ((n:ℝ)-1/2)^2 * (2 - charge a b n)

theorem simple_of_approximation (rh : RiemannHypothesis) (h : Approximation) :
    ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  apply lower_iff_simple.mp
  apply (lower_iff_unbounded rh).mpr
  intro C
  obtain ⟨a,b,n,h1,hb,hbn,hn,ht⟩ := h C
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(n:ℝ)-1/2, by linarith, ht.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith only [charge_lower rh h1 hb hbn hn])
    (sq_nonneg _)

theorem approximation_of_representable (h : Representable) : Approximation := by
  obtain ⟨a,b,h1,ha⟩ := h
  have hb := (ha b (by simp)).1
  let K := cost a b * 2^b
  have ht : Tendsto (fun n : ℕ => ((n:ℝ) / 2^n) * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1
      (show (1:ℝ) < 2 by norm_num)).mul_const K
  intro C
  obtain ⟨n,hn,hbn,hC,hs⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((eventually_ge_atTop b).and ((tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop C)).and
      (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))))).exists
  refine ⟨a,b,n,h1,hb,hbn,hn,?_⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he : charge a b n ≤ 1 := by
    unfold charge
    rw [(ha n (by simpa using hbn)).2, sub_self, norm_zero, add_zero]
    calc
      _ ≤ (n:ℝ) * (cost a b / (2:ℝ)^(n-b)) := by
        apply mul_le_mul_of_nonneg_right (by linarith)
        exact div_nonneg (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
      _ = ((n:ℝ)/2^n) * K := by
        unfold K
        rw [show (2:ℝ)^n = 2^b * 2^(n-b) by rw [← pow_add, Nat.add_sub_of_le hbn]]
        field_simp
      _ ≤ 1 := le_of_lt hs
  have hnC : C < (n:ℝ) := hC
  exact hnC.trans (by nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg ((n:ℝ)-1/2))])

theorem canonical_series (hs : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1)
    {s : ℂ} (h : 1 < s.re) :
    LSeriesSummable (fun j => (Λ j : ℂ)) s ∧
      LSeries (fun j => (Λ j : ℂ)) s = -logDeriv reduced s := by
  have hr : reduced = riemannZeta := by
    funext z
    have hzero : ∀ ρ : NontrivialZero, excess ρ = 0 := by
      intro ρ
      simp [excess, hs ρ.val ρ.property]
    simp [reduced, logExtra, piece, hzero]
  refine ⟨ArithmeticFunction.LSeriesSummable_vonMangoldt h, ?_⟩
  rw [hr, logDeriv_apply, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h]
  ring

theorem representable_iff_simple (rh : RiemannHypothesis) :
    Representable ↔ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  refine ⟨fun h => simple_of_approximation rh (approximation_of_representable h), fun h => ?_⟩
  refine ⟨fun j => (Λ j : ℂ), 2, by simp [ArithmeticFunction.vonMangoldt_apply_one], ?_⟩
  intro s hs
  exact canonical_series h (by norm_num at hs; linarith)

theorem approximation_iff_series (rh : RiemannHypothesis) :
    Approximation ↔ Representable :=
  ⟨fun h => (representable_iff_simple rh).mpr (simple_of_approximation rh h),
    approximation_of_representable⟩

/-- info: 'RiemannResearch.Analysis.ReducedZeta.prime_and_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_and_excess

/-- info: 'RiemannResearch.Analysis.ReducedZeta.representable_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms representable_iff_simple

/-- info: 'RiemannResearch.Analysis.ReducedZeta.approximation_iff_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms approximation_iff_series

/-- info: 'RiemannResearch.Analysis.ReducedZeta.minimum_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimum_charge
end RiemannResearch.Analysis.ReducedZeta
