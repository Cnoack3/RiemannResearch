import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Analytic.Order
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.RH.ChebyshevMidpoint
import RiemannResearch.RH.WeilExplicitFormula.Statement.Seam
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicity from the Dirichlet exponential of the midpoint Chebyshev function

Source: user-provided floor substitution and convolution-exponential question.
The triangular coefficient recursion is the Dirichlet product rule.
The prime-side input and spectral identity are from PrimeMultiplicity.
The optional continuous correction in the radial limit is specialized
to the arithmetic floor correction in MidpointMellin.

Three consecutive rows determine the exact moments of orders zero, two
and four of the narrowest window. A quadratic polynomial equal to one
at the center gives a nonnegative majorant after squaring. Its optimal
value tightens the upper bound on the central multiplicity.

The arithmetic inequality in arithmetic_iff remains open. Neither RH
nor its generalizations have been used to assert that inequality.
-/
noncomputable section
open Filter Zeta23
open scoped Topology ArithmeticFunction
open LiCriterion (NontrivialZero)
open RiemannResearch.RH.ChebyshevMidpoint
namespace RiemannResearch.Analysis.MidpointDetector
open PrimeMultiplicity

/-- Coefficients of the Dirichlet exponential on sequences supported in n ≥ 2,
using D(exp_* h) = (D h) * exp_* h with D f(n) = (log n) f(n).
The leading contribution d = n is separated. -/
def expCoeff (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  if _hn : 1 < n then
    h n + ∑ d ∈ n.properDivisors, if _hd : 1 < d then
        Real.log d / Real.log n * h d * expCoeff h (n / d) else 0
  else if n = 1 then 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) _hd

/-- Triangular inversion. Each coefficient is obtained from a finite prefix. -/
def logCoeff (F : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 1 < n then
    F n - ∑ d ∈ n.properDivisors, if _hd : 1 < d ∧ d < n then
        Real.log d / Real.log n * logCoeff F d * F (n / d) else 0
  else 0
termination_by n
decreasing_by exact _hd.2

theorem log_exp (h : ℕ → ℝ) (n : ℕ) (hn : 1 < n) :
    logCoeff (expCoeff h) n = h n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [logCoeff, expCoeff]
    simp only [hn, ↓reduceIte, ↓reduceDIte]
    apply sub_eq_iff_eq_add.mpr
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hlt : d < n := (Nat.mem_properDivisors.mp hd).2
    by_cases h1 : 1 < d
    · simp [h1, hlt, ih d hlt h1]
    · simp [h1]

def coeff : ℕ → ℝ := expCoeff psiMid

theorem log_coeff (n : ℕ) : logCoeff coeff n = psiMid n := by
  by_cases hn : 1 < n
  · exact log_exp psiMid n hn
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · rw [logCoeff]
    simp [psiMid]
  · rw [logCoeff]
    have he : psiNat 1 = 0 := by simpa [jump] using psiNat_succ 0
    simp [psiMid, he]

/-- Undo the splitting of the jump between adjacent midpoint samples. -/
def recover (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * (logCoeff F (n + 1) - logCoeff F n) - recover F n

theorem recover_coeff (n : ℕ) : recover coeff n = Λ n := by
  induction n with
  | zero => simp [recover]
  | succ n ih =>
    rw [recover, ih, log_coeff, log_coeff, psiMid, psiMid, psiNat_succ, jump]
    ring

open Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-- Signed divided differences in the region of absolute convergence.
Only the coefficients, elementary parameters and the completed-zeta
gamma and rational correction enter the definition. -/
def readRow (F : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, y => a * (Lfn (point a y) -
      LSeries (fun n => (recover F n : ℂ)) (point a y)).re
  | n + 1, a, y =>
    (width (n + 1) ^ 2 * readRow F n a y -
      a ^ 2 * readRow F n (width (n + 1)) y) / (width (n + 1) ^ 2 - a ^ 2)

theorem readRow_coeff (n : ℕ) (a y : ℝ) : readRow coeff n a y = row n a y := by
  induction n generalizing a with
  | zero => simp only [readRow, row, prime, recover_coeff]
  | succ n ih => rw [readRow, row, ih, ih]

/-- Moment of order two for the last of three nested windows. -/
def second (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  width (n + 2) ^ 2 * (R (n + 1) - R (n + 2))

/-- Moment of order four, retaining both signed differences. -/
def fourth (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  width (n + 2) ^ 2 *
    (width (n + 1) ^ 2 * (R n - R (n + 1)) - second R n)

/-- Multiply the final window by (1 − c d²)². -/
def score (R : ℕ → ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  R (n + 2) - 2 * c * second R n + c ^ 2 * fourth R n

def samples (F : ℕ → ℝ) (y : ℝ) (n : ℕ) := readRow F n 1 y

private theorem step (n : ℕ) (y : ℝ) (ρ : NontrivialZero) :
    width (n + 1) ^ 2 * (term n 1 y ρ - term (n + 1) 1 y ρ) =
      (y - ρ.val.im) ^ 2 * term (n + 1) 1 y ρ := by
  have hw := (width_bounds (n + 1)).1
  have hp : 0 < width (n + 1) := by linarith
  have hden : width (n + 1) ^ 2 + (y - ρ.val.im) ^ 2 ≠ 0 := by positivity
  simp only [term, window, kernel]
  field_simp
  ring

theorem score_sum (rh : RiemannHypothesis) (y : ℝ) (n : ℕ) (c : ℝ) :
    HasSum (fun ρ : NontrivialZero =>
      (1 - c * (y - ρ.val.im) ^ 2) ^ 2 * term (n + 2) 1 y ρ)
      (score (samples coeff y) n c) := by
  have hs (j : ℕ) : HasSum (term j 1 y) (samples coeff y j) := by
    rw [samples, readRow_coeff]
    exact row_sum rh j (by norm_num) (width_bounds j).1 y
  have h₂ := ((hs (n + 1)).sub (hs (n + 2))).mul_left (width (n + 2) ^ 2)
  have h₄ := ((((hs n).sub (hs (n + 1))).mul_left (width (n + 1) ^ 2)).sub
    h₂).mul_left (width (n + 2) ^ 2)
  refine (((hs (n + 2)).sub (h₂.mul_left (2 * c))).add
    (h₄.mul_left (c ^ 2))).congr_fun ?_
  intro ρ
  have h := step (n + 1) y ρ
  rw [step n y ρ, h]
  symm
  linear_combination (c ^ 2 * (y - ρ.val.im) ^ 2) * h


theorem score_dominates (rh : RiemannHypothesis) (ρ : NontrivialZero) (n : ℕ) (c : ℝ) :
    (zeroMult ρ.val : ℝ) ≤ score (samples coeff ρ.val.im) n c := by
  have hs := score_sum rh ρ.val.im n c
  rw [← hs.tsum_eq]
  have hw (j : ℕ) : window j 0 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hp : 0 < width (j + 1) := by linarith [(width_bounds (j + 1)).1]
      rw [window, ih, kernel, zero_pow (by decide : 2 ≠ 0), add_zero,
        div_self (by positivity), one_mul]
  simpa [term, hw, kernel] using hs.summable.le_tsum ρ
    (fun σ _ => mul_nonneg (sq_nonneg _) (term_nonneg _ _ _ _))

theorem optimal (R : ℕ → ℝ) (n : ℕ) (hb : 0 < fourth R n) (c : ℝ) :
    score R n c = R (n + 2) - second R n ^ 2 / fourth R n +
      fourth R n * (c - second R n / fourth R n) ^ 2 := by
  unfold score
  field_simp
  ring

/-- The fourth moment is nonnegative despite its signed difference formula. -/
theorem fourth_sum (rh : RiemannHypothesis) (y : ℝ) (n : ℕ) :
    HasSum (fun ρ : NontrivialZero =>
      (y - ρ.val.im) ^ 4 * term (n + 2) 1 y ρ) (fourth (samples coeff y) n) := by
  have hs (j : ℕ) : HasSum (term j 1 y) (samples coeff y j) := by
    rw [samples, readRow_coeff]
    exact row_sum rh j (by norm_num) (width_bounds j).1 y
  have h₂ := ((hs (n + 1)).sub (hs (n + 2))).mul_left (width (n + 2) ^ 2)
  have h₄ := ((((hs n).sub (hs (n + 1))).mul_left (width (n + 1) ^ 2)).sub
    h₂).mul_left (width (n + 2) ^ 2)
  refine h₄.congr_fun ?_
  intro ρ
  have h := step (n + 1) y ρ
  rw [step n y ρ, h]
  symm
  linear_combination (y - ρ.val.im) ^ 2 * h

/-- Exact value at the optimal quadratic coefficient. A zero denominator
gives the unmodified row, using Lean's total division. -/
def sharpen (F : ℕ → ℝ) (y : ℝ) (n : ℕ) :=
  let R := samples F y
  R (n + 2) - second R n ^ 2 / fourth R n

theorem sharpen_eq (F : ℕ → ℝ) (y : ℝ) (n : ℕ) :
    sharpen F y n = score (samples F y) n
      (second (samples F y) n / fourth (samples F y) n) := by
  unfold sharpen score
  dsimp only
  by_cases h : fourth (samples F y) n = 0
  · simp [h]
  field_simp
  ring

theorem sharpen_le (rh : RiemannHypothesis) (y : ℝ) (n : ℕ) :
    sharpen coeff y n ≤ row (n + 2) 1 y := by
  have hb : 0 ≤ fourth (samples coeff y) n :=
    (fourth_sum rh y n).nonneg fun ρ => mul_nonneg (by positivity) (term_nonneg _ _ _ _)
  apply le_trans _ (readRow_coeff (n + 2) 1 y).le
  exact sub_le_self _ (div_nonneg (sq_nonneg (second (samples coeff y) n)) hb)

/-- The logarithmic residue for the actual zeta function, including order zero. -/
theorem zeta_residue {z : ℂ} (hz : z ≠ 1) :
    Tendsto (fun s => (s - z) * logDeriv riemannZeta s)
      (𝓝[≠] z) (𝓝 (zeroMult z : ℂ)) := by
  have ha := riemannZeta_analyticOnNhd_compl_one z hz
  have ho : analyticOrderAt riemannZeta z = ↑(zeroMult z) :=
    (ENat.natCast_toNat (analyticOrderAt_riemannZeta_ne_top hz)).symm
  obtain ⟨g, hg, h0, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  have hlog : ContinuousAt (logDeriv g) z := hg.deriv.continuousAt.div hg.continuousAt h0
  have ht : Tendsto (fun s => (zeroMult z : ℂ) + (s - z) * logDeriv g s)
      (𝓝[≠] z) (𝓝 (zeroMult z : ℂ)) := by
    have hc : ContinuousAt (fun s => (zeroMult z : ℂ) + (s - z) * logDeriv g s) z :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
    simpa using (hc.continuousWithinAt (s := {z}ᶜ)).tendsto
  have eqn : riemannZeta =ᶠ[𝓝 z] fun s => (s - z) ^ (zeroMult z) * g s := by
    filter_upwards [he] with s hs
    simpa only [smul_eq_mul] using hs
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.mpr eqn),
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne h0)]
      with s hs hs' hga hsg
  have heq : riemannZeta =ᶠ[𝓝 s] fun w => (w - z) ^ (zeroMult z) * g w := hs'
  have hd : s - z ≠ 0 := sub_ne_zero.mpr hs
  have hf : DifferentiableAt ℂ (fun w : ℂ => w - z) s :=
    differentiableAt_id.sub_const z
  have he' : logDeriv riemannZeta s =
      logDeriv (fun w => (w - z) ^ zeroMult z * g w) s := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have hfd : HasDerivAt (fun w : ℂ => w - z) 1 s := (hasDerivAt_id' s).sub_const z
  rw [he', logDeriv_mul (f := fun w : ℂ => (w - z) ^ zeroMult z) s
    (pow_ne_zero _ hd) hsg (hf.pow _) hga.differentiableAt,
    logDeriv_fun_pow hf, logDeriv_apply (fun w : ℂ => w - z), hfd.deriv]
  field_simp

def line (t : ℝ) : ℂ := ⟨1/2, t⟩

def ray (z : ℂ) (u : ℝ) : ℂ := z + (u : ℂ) / z

/-- Exponential with any continuous local correction. -/
def model (H : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (-(logDeriv riemannZeta s) / s + H s)

def detector (t : ℝ) : ℝ := Real.exp (-(zeroMult (line t) : ℝ))

theorem radial (t : ℝ) {H : ℂ → ℂ} (hc : ContinuousAt H (line t)) :
    Tendsto (fun u : ℝ => ‖model H (ray (line t) u)‖ ^ u)
      (𝓝[>] 0) (𝓝 (detector t)) := by
  let z := line t
  have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [z, line] at this
  have hz1 : z ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num [z, line] at this
  have hu : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have hr : Tendsto (ray z) (𝓝[>] 0) (𝓝 z) := by
    unfold ray
    simpa using (hu.div_const z).const_add z
  have hp : Tendsto (ray z) (𝓝[>] 0) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (h : 0 < u)
    change z + (u : ℂ) / z ≠ z
    exact fun e => (div_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') hz)
      (add_left_cancel (e.trans (add_zero z).symm))
  have hl := (zeta_residue hz1).comp hp
  have hm : Tendsto (fun u : ℝ =>
      (-(logDeriv riemannZeta (ray z u)) / ray z u + H (ray z u)) * (u : ℂ))
      (𝓝[>] 0) (𝓝 (-(zeroMult z : ℂ))) := by
    have ht := ((hl.neg.mul (tendsto_const_nhds (x := z) |>.div hr hz))).add
      ((hc.tendsto.comp hr).mul hu)
    rw [div_self hz, mul_one, mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards with u
    simp only [Function.comp_apply, Pi.div_apply]
    rw [show ray z u - z = (u : ℂ) / z by simp [ray]]
    rw [div_eq_mul_inv (u : ℂ) z, div_eq_mul_inv z (ray z u),
      div_eq_mul_inv (-(logDeriv riemannZeta (ray z u))) (ray z u)]
    linear_combination -(u : ℂ) * logDeriv riemannZeta (ray z u) * (ray z u)⁻¹ *
      (inv_mul_cancel₀ hz)
  have he := (Complex.continuous_re.continuousAt.tendsto.comp hm).rexp
  simpa [model, detector, Function.comp_def, Complex.norm_exp, Real.exp_mul,
    Complex.mul_re, z] using he

/-- The arithmetic transform obtained by first undoing the midpoint split. -/
def corrected (F : ℕ → ℝ) (s : ℂ) : ℂ :=
  Complex.exp (LSeries (fun n => (recover F n : ℂ)) s / s)

theorem corrected_eq {s : ℂ} (hs : 1 < s.re) :
    corrected coeff s = model (fun _ => 0) s := by
  simp only [corrected, recover_coeff, model,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_apply, add_zero, neg_div]

theorem inf_iff (rh : RiemannHypothesis) :
    Real.exp (-2) < ⨅ t : ℝ, detector t ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro h z hz
    have hb : BddBelow (Set.range detector) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (Real.exp_pos _).le
    have ht := h.trans_le (ciInf_le hb z.im)
    have he : line z.im = z := Complex.ext (RH_implies_on_line rh hz).symm rfl
    rw [detector, he, Real.exp_lt_exp] at ht
    have hn : zeroMult z < 2 := by exact_mod_cast (neg_lt_neg_iff.mp ht)
    have hp := zetaSeam.one_le_mult z hz
    omega
  · intro h
    refine lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1))
      (le_ciInf fun t => ?_)
    rw [detector, Real.exp_le_exp]
    by_cases he : riemannZeta (line t) = 0
    · have hz : IsNontrivialZero (line t) := ⟨he, by norm_num [line], by norm_num [line]⟩
      rw [h _ hz]
      simp
    · have h1 : line t ≠ 1 := by
        intro e
        have := congrArg Complex.re e
        norm_num [line] at this
      have ha := riemannZeta_analyticOnNhd_compl_one (line t) h1
      simp [zeroMult, ha.analyticOrderAt_eq_zero.mpr he]

theorem mult_le_sharpen (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    (zeroMult (line t) : ℝ) ≤ sharpen coeff t n := by
  rw [sharpen_eq]
  by_cases hz : riemannZeta (line t) = 0
  · have ht : IsNontrivialZero (line t) := ⟨hz, by norm_num [line], by norm_num [line]⟩
    exact score_dominates rh ⟨line t, ht⟩ n _
  · have h1 : line t ≠ 1 := by
      intro e
      have := congrArg Complex.re e
      norm_num [line] at this
    have ha := riemannZeta_analyticOnNhd_compl_one (line t) h1
    rw [zeroMult, ha.analyticOrderAt_eq_zero.mpr hz]
    simp only [ENat.toNat_zero, Nat.cast_zero]
    exact (score_sum rh t n _).nonneg fun ρ => mul_nonneg (sq_nonneg _) (term_nonneg _ _ _ _)

theorem lower_bound (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    Real.exp (-sharpen coeff t n) ≤ detector t :=
  Real.exp_le_exp.mpr (neg_le_neg (mult_le_sharpen rh t n))

private theorem atom_eq (rh : RiemannHypothesis) (y : ℝ) :
    atom y = (zeroMult (line y) : ℝ) := by
  by_cases e : riemannZeta (line y) = 0
  · have hz : IsNontrivialZero (line y) := ⟨e, by norm_num [line], by norm_num [line]⟩
    let ρ : NontrivialZero := ⟨line y, hz⟩
    unfold atom
    rw [tsum_eq_single ρ, if_pos (show y = ρ.val.im from rfl)]
    · intro σ hne
      apply if_neg
      intro heq
      exact hne (Subtype.ext (Complex.ext (RH_implies_on_line rh σ.property) heq.symm))
  · have h1 : line y ≠ 1 := by
      intro he
      have := congrArg Complex.re he
      norm_num [line] at this
    have ha := riemannZeta_analyticOnNhd_compl_one (line y) h1
    have hne (σ : NontrivialZero) : y ≠ σ.val.im := by
      intro h
      have he : line y = σ.val := Complex.ext (RH_implies_on_line rh σ.property).symm h
      apply e
      rw [he]
      exact σ.property.1
    simp [atom, hne, zeroMult, ha.analyticOrderAt_eq_zero.mpr e]

theorem sharpen_limit (rh : RiemannHypothesis) (t : ℝ) :
    Tendsto (sharpen coeff t) atTop (𝓝 (zeroMult (line t) : ℝ)) := by
  have hu := (row_limit rh t).comp (tendsto_add_atTop_nat 2)
  rw [atom_eq rh] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (mult_le_sharpen rh t) (sharpen_le rh t)

theorem arithmetic_iff (rh : RiemannHypothesis) :
    Real.exp (-2) < ⨅ t : ℝ, detector t ↔
      ∀ t : ℝ, ∃ n : ℕ, sharpen coeff t n < 2 := by
  rw [inf_iff rh]
  constructor
  · intro h t
    have hm : (zeroMult (line t) : ℝ) < 2 := by
      by_cases he : riemannZeta (line t) = 0
      · have hz : IsNontrivialZero (line t) := ⟨he, by norm_num [line], by norm_num [line]⟩
        rw [h _ hz]
        norm_num
      · have h1 : line t ≠ 1 := by
          intro e
          have := congrArg Complex.re e
          norm_num [line] at this
        have ha := riemannZeta_analyticOnNhd_compl_one (line t) h1
        simp [zeroMult, ha.analyticOrderAt_eq_zero.mpr he]
    exact ((sharpen_limit rh t).eventually (gt_mem_nhds hm)).exists
  · intro h z hz
    obtain ⟨n, hn⟩ := h z.im
    have hlt := (mult_le_sharpen rh z.im n).trans_lt hn
    rw [show line z.im = z from Complex.ext (RH_implies_on_line rh hz).symm rfl] at hlt
    have hn' : zeroMult z < 2 := by exact_mod_cast hlt
    have hp := zetaSeam.one_le_mult z hz
    omega

end RiemannResearch.Analysis.MidpointDetector
