import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.RunEdgeQuartet
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunEdgeSum
import RiemannResearch.Analysis.RunEdgeThin
import RiemannResearch.Analysis.RunFiniteDifference
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSlopeRecursion
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Series
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.DirichletLine
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A local zero-free bound for the constant jump threshold

Use the classical de la Vallée Poussin polynomial on the line 4/3.
The numerical estimates below use the digamma series and the positive
logarithmic derivative formula for xi, keeping the reflected zero as well.
Keep seven primes and their squares using the double-angle identity.
Use lower bounds for the cosine phases at 3, 13 and 2 with shifted digamma tails to reach slope 577.
Retain the cube and fourth power of 2 on separate height intervals to reach slope 601.
A rational midpoint bound for the imaginary part of the tail gives slope 615.
Refine the height bands to reach slope 618 and count rises with distinct destinations.
-/

noncomputable section
open Filter Zeta23 Zeta23.XiPrime
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

private def psiTerm (z : ℂ) (n : ℕ) := 1 / ((n:ℂ)+1) - 1 / (z+n+1)

private def psiSlice (D : ℝ) (n : ℕ) : ℝ :=
  1 / ((n:ℝ)+1) - (2/3+n+1) / ((2/3+n+1)^2 + D)

private def psiTail (D : ℝ) (n : ℕ) : ℝ :=
  (2/3) / ((n:ℝ)+2/3) + D / (4*((n:ℝ)+7/6)^2) +
    D / (4*(((n:ℝ)+7/6)^2+D))

/-- Exact real part before bounding the squared imaginary coordinate. -/
private theorem psi_real_eq {z : ℂ} (hx : z.re = 2 / 3) (n : ℕ) :
    (psiTerm z n).re = psiSlice (z.im ^ 2) n := by
  have he : 1/((n:ℂ)+1) = ((1/((n:ℝ)+1) : ℝ) : ℂ) := by push_cast; rfl
  rw [psiTerm,Complex.sub_re,he,Complex.ofReal_re,one_div (z+n+1),
    Complex.inv_re,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,hx,Complex.natCast_re,Complex.natCast_im,
    Complex.one_re,Complex.one_im,add_zero,psiSlice,sq]

private theorem psi_compare {z : ℂ} (hx : z.re = 2 / 3) {D : ℝ} (hy : z.im ^ 2 ≤ D) (n : ℕ) :
    (psiTerm z n).re ≤ psiSlice D n := by
  rw [psi_real_eq hx,psiSlice,psiSlice]
  refine sub_le_sub le_rfl ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add le_rfl hy)

set_option maxHeartbeats 4000000 in
-- Clearing the four tail fractions gives a polynomial in x and D.
/-- Bound the imaginary-coordinate correction at the midpoint by a rational difference. -/
theorem digamma_midpoint_step {x D : ℝ} (hx : 0 < x) (hD : 0 ≤ D) :
    D / ((x+1/2)*((x+1/2)^2+D)) ≤
      (D/(4*x^2) + D/(4*(x^2+D))) -
      (D/(4*(x+1)^2) + D/(4*((x+1)^2+D))) := by
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxHeartbeats 1800000 in
-- Separate the real-axis difference from the midpoint correction.
private theorem psi_tail_step {D : ℝ} (hD : 0 ≤ D) {n : ℕ} (hn : 0 < n) :
    psiSlice D n ≤ psiTail D n - psiTail D (n+1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := digamma_midpoint_step (x := (n:ℝ)+7/6) (by positivity) hD
  rw [show (n:ℝ)+7/6+1/2 = 2/3+n+1 by ring,
    show (n:ℝ)+7/6+1 = (n:ℝ)+1+7/6 by ring] at h
  have hbase : psiSlice D n - D / ((2/3+(n:ℝ)+1)*((2/3+(n:ℝ)+1)^2+D)) ≤
      (2/3) / ((n:ℝ)+2/3) - (2/3) / ((n:ℝ)+1+2/3) := by
    unfold psiSlice
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  unfold psiTail
  rw [Nat.cast_succ]
  linarith only [h,hbase]

private theorem psi_bound {z : ℂ} (hx : z.re = 2 / 3) (m : ℕ) (hm : 0 < m)
    {D R : ℝ} (hy : z.im ^ 2 ≤ D)
    (hhead : (∑ n ∈ Finset.range m, psiSlice D n) + psiTail D m ≤ R) :
    (Complex.digamma z).re + Real.eulerMascheroniConstant + (1/z).re ≤ R := by
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨m,hm⟩
    have hr := congrArg Complex.re hm
    rw [Complex.intCast_re,hx] at hr
    have h₁ : (0:ℤ) < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
    have h₂ : m < (1:ℤ) := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    omega
  have hD := (sq_nonneg _).trans hy
  have head (N : ℕ) : (∑ n ∈ Finset.range N, psiTerm z n).re ≤
      ∑ n ∈ Finset.range N, psiSlice D n := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Complex.add_re]
      exact add_le_add ih (psi_compare hx hy N)
  have bound (N : ℕ) (h : m ≤ N) :
      (∑ n ∈ Finset.range N, psiTerm z n).re + psiTail D N ≤ R := by
    induction N, h using Nat.le_induction with
    | base => exact (add_le_add (head m) le_rfl).trans hhead
    | succ n hn ih =>
      rw [Finset.sum_range_succ,Complex.add_re]
      linarith only [ih,psi_compare hx hy n,psi_tail_step hD (hm.trans_le hn)]
  have ht := (DigammaSeries.hasSum_digamma_series hz).tendsto_sum_nat
  have hm : (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1/z).re ≤ R := by
    apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
    filter_upwards [eventually_ge_atTop m] with n hn'
    exact (le_add_of_nonneg_right (by unfold psiTail; positivity : (0:ℝ) ≤ psiTail D n)).trans
      (bound n hn')
  rw [Complex.add_re,Complex.add_re,Complex.ofReal_re] at hm
  exact hm

def eulerTestPoint (t : ℝ) : ℂ := ((4/3:ℝ) : ℂ) + t * Complex.I

@[simp] private theorem test_re (t : ℝ) : (eulerTestPoint t).re = 4/3 := by simp [eulerTestPoint]
@[simp] private theorem test_im (t : ℝ) : (eulerTestPoint t).im = t := by simp [eulerTestPoint]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- A short exponential comparison at 4 + 7/2500 avoids a logarithm table. -/
theorem gamma_log_pi_lower :
    1719/1000 < Real.eulerMascheroniConstant + Real.log Real.pi := by
  have he : (271828:ℝ)/100000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (314159:ℝ)/100000 < Real.pi := by linarith [Real.pi_gt_d6]
  have hx : (2507:ℝ)/2500 ≤ Real.exp (7/2500) := by
    linarith only [Real.add_one_le_exp (7/2500)]
  have hlog : Real.log 172 < Real.log Real.pi + (4 + 7/2500) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num),Real.exp_add,Real.exp_log Real.pi_pos,
      Real.exp_add, show Real.exp 4 = Real.exp 1 ^ 4 by
        rw [show (4:ℝ) = (4:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]]
    refine lt_of_lt_of_le ?_ (mul_le_mul hp.le
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) he.le 4) hx (by norm_num)
        (by positivity)) (by norm_num) Real.pi_pos.le)
    norm_num
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 171
  have hs : Real.eulerMascheroniSeq 171 =
      79420358593399392802809886960528676722270491081611226148888287566481165349 /
      13880309301456766718169645534485312116208863916210197754275864148562288000 -
      Real.log 172 := by
    rw [Real.eulerMascheroniSeq]
    norm_num
  linarith only [h,hs,hlog]

/-- Cancel the simple pole of the digamma series before estimating. -/
private theorem point_upper (t : ℝ) {B R : ℝ}
    (hψ : (Complex.digamma (eulerTestPoint t / 2)).re + Real.eulerMascheroniConstant +
      (1 / (eulerTestPoint t / 2)).re ≤ R)
    (hB : (1 / (eulerTestPoint t - 1)).re ≤ B) :
    (logDeriv xi (eulerTestPoint t)).re ≤
      (R-1719/1000)/2+B+(logDeriv riemannZeta (eulerTestPoint t)).re := by
  let s := eulerTestPoint t
  have hr : s.re = 4/3 := test_re t
  have hs : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun he => by rw [he,Complex.one_re] at hs; exact lt_irrefl _ hs
  have he : (1 / (eulerTestPoint t / 2) : ℂ) = 1/s + 1/s := by
    unfold s
    rw [div_div_eq_mul_div]
    ring
  rw [he,Complex.add_re] at hψ
  change (logDeriv xi s).re ≤ (R-1719/1000)/2+B+(logDeriv riemannZeta s).re
  rw [logDeriv_xi_eq (by linarith) hs1 (riemannZeta_ne_zero_of_one_le_re hs.le),
    Lfn_eq_digamma (by linarith)]
  rw [show -(Real.log Real.pi : ℂ)/2 = ((-Real.log Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
  linarith only [hψ,hB,gamma_log_pi_lower]

private theorem psi_line (u : ℝ) (m : ℕ) (hm : 0 < m) {D R : ℝ}
    (hy : (u / 2) ^ 2 ≤ D)
    (hhead : (∑ n ∈ Finset.range m, psiSlice D n) + psiTail D m ≤ R) :
    (Complex.digamma (eulerTestPoint u/2)).re + Real.eulerMascheroniConstant +
      (1 / (eulerTestPoint u/2)).re ≤ R := by
  refine psi_bound (by simp; norm_num) m hm ?_ hhead
  simpa using hy

private theorem head_three :
    (∑ n ∈ Finset.range 3, psiSlice 0 n) + psiTail 0 3 ≤ 81/100 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 800000 in
-- Normalize the exact sum of thirteen rational terms and its tail.
private theorem head_thirteen :
    (∑ n ∈ Finset.range 13, psiSlice 169 n) + psiTail 169 13 ≤ 335/100 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 1600000 in
-- The doubled height needs twenty-six rational terms with larger denominators.
private theorem head_twentySix :
    (∑ n ∈ Finset.range 26, psiSlice 676 n) + psiTail 676 26 ≤ 402/100 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 1080000 in
-- Normalize the 12 rational digamma terms and the telescoping tail together.
private theorem head_zero :
    (∑ n ∈ Finset.range 12, psiSlice (0) n) + psiTail (0) 12 ≤ 75968/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 1800000 in
-- Normalize the 20 rational digamma terms and the telescoping tail together.
private theorem head_at_23 :
    (∑ n ∈ Finset.range 20, psiSlice (529/4) n) + psiTail (529/4) 20 ≤ 30618/10000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 3600000 in
-- Normalize the 40 rational digamma terms and the telescoping tail together.
private theorem head_double_23 :
    (∑ n ∈ Finset.range 40, psiSlice (529) n) + psiTail (529) 40 ≤ 37438/10000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 2160000 in
-- Normalize the 24 rational digamma terms and the telescoping tail together.
private theorem head_at_25 :
    (∑ n ∈ Finset.range 24, psiSlice (625/4) n) + psiTail (625/4) 24 ≤ 310814/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 4320000 in
-- Normalize the 48 rational digamma terms and the telescoping tail together.
private theorem head_double_25 :
    (∑ n ∈ Finset.range 48, psiSlice (625) n) + psiTail (625) 48 ≤ 379819/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 1440000 in
-- Normalize the 16 rational digamma terms and the telescoping tail together.
private theorem head_at_30 :
    (∑ n ∈ Finset.range 16, psiSlice (900/4) n) + psiTail (900/4) 16 ≤ 330410/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 2880000 in
-- Normalize the 32 rational digamma terms and the telescoping tail together.
private theorem head_double_30 :
    (∑ n ∈ Finset.range 32, psiSlice (900) n) + psiTail (900) 32 ≤ 399739/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 900000 in
-- Normalize the ten rational terms at height 32 and their tail.
private theorem head_at_32 :
    (∑ n ∈ Finset.range 10, psiSlice 256 n) + psiTail 256 10 ≤ 40798/10000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 1800000 in
-- Normalize the twenty rational terms at doubled height and their tail.
private theorem head_double_32 :
    (∑ n ∈ Finset.range 20, psiSlice 1024 n) + psiTail 1024 20 ≤ 47303/10000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 2400000 in
-- Normalize the 22 rational terms at height 26 and their tail.
private theorem head_at_26 :
    (∑ n ∈ Finset.range 22, psiSlice 169 n) + psiTail 169 22 ≤ 314792/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 4800000 in
-- Normalize the 44 rational terms at doubled height and their tail.
private theorem head_double_26 :
    (∑ n ∈ Finset.range 44, psiSlice 676 n) + psiTail 676 44 ≤ 383829/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 2310000 in
-- Evaluate the 22 rational terms and shifted tail as a single certificate.
private theorem head_at_quarter :
    (∑ n ∈ Finset.range 22, psiSlice (9409/64) n) + psiTail (9409/64) 22 ≤ 307827/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 4620000 in
-- Evaluate the 44 rational terms and shifted tail as a single certificate.
private theorem head_double_quarter :
    (∑ n ∈ Finset.range 44, psiSlice (9409/16) n) + psiTail (9409/16) 44 ≤ 376815/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 1680000 in
-- Evaluate the 16 rational terms and shifted tail as a single certificate.
private theorem head_at_28 :
    (∑ n ∈ Finset.range 16, psiSlice (196) n) + psiTail (196) 16 ≤ 330422/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 3360000 in
-- Evaluate the 32 rational terms and shifted tail as a single certificate.
private theorem head_double_28 :
    (∑ n ∈ Finset.range 32, psiSlice (784) n) + psiTail (784) 32 ≤ 400130/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 1260000 in
-- Evaluate the 12 rational terms and shifted tail as a single certificate.
private theorem head_at_33 :
    (∑ n ∈ Finset.range 12, psiSlice (1089/4) n) + psiTail (1089/4) 12 ≤ 371732/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 2520000 in
-- Evaluate the 24 rational terms and shifted tail as a single certificate.
private theorem head_double_33 :
    (∑ n ∈ Finset.range 24, psiSlice (1089) n) + psiTail (1089) 24 ≤ 444556/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 1500000 in
-- Normalize the 14 rational terms and the shifted remainder.
private theorem head_at_34 :
    (∑ n ∈ Finset.range 14, psiSlice 289 n) + psiTail 289 14 ≤ 364869/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 3000000 in
-- Normalize the doubled-height sum of 28 rational terms and its remainder.
private theorem head_double_34 :
    (∑ n ∈ Finset.range 28, psiSlice 1156 n) + psiTail 1156 28 ≤ 436250/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 2500000 in
-- Bound the 20 rational terms and the tail at height 36.
private theorem head_at_36 :
    (∑ n ∈ Finset.range 20, psiSlice (1296/4) n) + psiTail (1296/4) 20 ≤ 348354/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 5000000 in
-- Bound the corresponding 40 rational terms and the tail at double height.
private theorem head_double_36 :
    (∑ n ∈ Finset.range 40, psiSlice 1296 n) + psiTail 1296 40 ≤ 417684/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 3200000 in
-- Normalize 24 rational terms at height 249/10.
private theorem head_at_249 :
    (∑ n ∈ Finset.range 24, psiSlice (62001/400) n) + psiTail (62001/400) 24 ≤ 310414/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 6500000 in
-- The doubled height uses 48 rational terms.
private theorem head_double_249 :
    (∑ n ∈ Finset.range 48, psiSlice (62001/100) n) + psiTail (62001/100) 48 ≤ 379417/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 3200000 in
-- Normalize 22 rational terms at height 259/10.
private theorem head_at_259 :
    (∑ n ∈ Finset.range 22, psiSlice (67081/400) n) + psiTail (67081/400) 22 ≤ 314406/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

set_option maxHeartbeats 6500000 in
-- The doubled height uses 44 rational terms.
private theorem head_double_259 :
    (∑ n ∈ Finset.range 44, psiSlice (67081/100) n) + psiTail (67081/100) 44 ≤ 383441/100000 := by
  norm_num [Finset.sum_range_succ, psiSlice, psiTail]

private theorem pole_high {u : ℝ} (hu : 22 ≤ u) :
    (1 / (eulerTestPoint u-1)).re ≤ 1/1000 := by
  rw [one_div,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,test_re,test_im]
  rw [div_le_iff₀ (by nlinarith [sq_nonneg u])]
  nlinarith

private def vm (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)

private theorem term_cos (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (LSeries.term vm (eulerTestPoint t) n).re =
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ)^(-(4/3:ℝ)) *
        Real.cos (t * Real.log n) := by
  rw [eulerTestPoint,LSeries_term_line vm _ _ hn,vm,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  simp [neg_mul]

/-- The nonnegative Euler contribution of one index to the 3,4,1 test. -/
def eulerGain (t : ℝ) (n : ℕ) : ℝ :=
  2 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ)^(-(4/3:ℝ)) *
    (1 + Real.cos (t * Real.log n))^2

/-- The polynomial 2(a + cos x)² supports both 3,4,1 and 11,12,2. -/
def weightedEulerGain (a t : ℝ) (n : ℕ) : ℝ :=
  2 * (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ)^(-(4/3:ℝ)) *
    (a + Real.cos (t * Real.log n))^2

/-- Any finite selection of Euler terms can be kept in the zero-free estimate. -/
theorem finite_weighted_euler_gain (a t : ℝ) (F : Finset ℕ) :
    (2*a^2+1) * (logDeriv riemannZeta (eulerTestPoint 0)).re +
    (4*a) * (logDeriv riemannZeta (eulerTestPoint t)).re +
    (logDeriv riemannZeta (eulerTestPoint (2*t))).re ≤ -(∑ n ∈ F, weightedEulerGain a t n) := by
  let S := fun (u : ℝ) (N : ℕ) => (∑ n ∈ Finset.range N, LSeries.term vm (eulerTestPoint u) n).re
  have ht (u : ℝ) : Tendsto (S u) atTop (𝓝 (-(logDeriv riemannZeta (eulerTestPoint u)).re)) := by
    have hu : 1 < (eulerTestPoint u).re := by rw [test_re]; norm_num
    have h : Summable (LSeries.term vm (eulerTestPoint u)) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hu
    have he : HasSum (LSeries.term vm (eulerTestPoint u))
        (-(logDeriv riemannZeta (eulerTestPoint u))) := by
      have heq : LSeries vm (eulerTestPoint u) = -(logDeriv riemannZeta (eulerTestPoint u)) := by
        unfold vm
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hu,
          logDeriv,Pi.div_apply]
        ring
      rw [← heq]
      exact h.hasSum
    rw [← Complex.neg_re]
    exact (Complex.continuous_re.tendsto _).comp he.tendsto_sum_nat
  have hN (N : ℕ) : ∑ n ∈ Finset.range N, weightedEulerGain a t n =
      (2*a^2+1) * S 0 N + (4*a) * S t N + S (2*t) N := by
    induction N with
    | zero => simp [S]
    | succ n ih =>
      have he (u : ℝ) : S u (n+1) = S u n + (LSeries.term vm (eulerTestPoint u) n).re := by
        simp only [S,Finset.sum_range_succ,Complex.add_re]
      rw [Finset.sum_range_succ,ih,he,he,he]
      by_cases hn : n = 0
      · subst n
        simp [LSeries.term_zero,weightedEulerGain]
      rw [term_cos _ hn,term_cos _ hn,term_cos _ hn,zero_mul,Real.cos_zero,
        mul_assoc 2 t,Real.cos_two_mul,weightedEulerGain]
      ring
  have hb : ∀ᶠ N : ℕ in atTop, ∑ n ∈ F, weightedEulerGain a t n ≤
      (2*a^2+1) * S 0 N + (4*a) * S t N + S (2*t) N := by
    filter_upwards [eventually_ge_atTop (F.sup id + 1)] with N hN'
    rw [← hN]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hh : n ≤ F.sup id := Finset.le_sup (f := id) hn
      exact Finset.mem_range.mpr (by omega)
    · intro n _ _
      unfold weightedEulerGain
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        ArithmeticFunction.vonMangoldt_nonneg) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        (sq_nonneg _)
  have h := ge_of_tendsto
    (((ht 0).const_mul (2*a^2+1)).add ((ht t).const_mul (4*a)) |>.add (ht (2*t))) hb
  linarith only [h]

/-- Any finite selection of Euler terms can be kept in the zero-free estimate. -/
theorem finite_euler_gain (t : ℝ) (F : Finset ℕ) :
    3 * (logDeriv riemannZeta (eulerTestPoint 0)).re +
    4 * (logDeriv riemannZeta (eulerTestPoint t)).re +
    (logDeriv riemannZeta (eulerTestPoint (2*t))).re ≤ -(∑ n ∈ F, eulerGain t n) := by
  have h := finite_weighted_euler_gain 1 t F
  rw [show 2*(1:ℝ)^2+1 = 3 by norm_num, show 4*(1:ℝ) = 4 by norm_num] at h
  exact h

private theorem two_weight : 3/8 ≤ (2:ℝ)^(-(4/3:ℝ)) := by
  have h : ((2:ℝ)^(-(4/3:ℝ)))^3 = 1/16 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show -(4/3:ℝ) * ↑(3:ℕ) = -↑(4:ℕ) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    norm_num
  by_contra! hlt
  have ha := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-(4/3:ℝ)))
    hlt.le 3
  linarith only [ha,h]

private theorem pair_gain (x r L : ℝ) (hr : 3 / 8 ≤ r) (hl : 2 / 3 ≤ L) :
    21/128 ≤ 2 * L * r * (1+x)^2 + 2 * L * r^2 * (1+(2*x^2-1))^2 := by
  have hg : 21/64 ≤ (1+x)^2 + 3/2*x^4 := by
    have hs := mul_nonneg (sq_nonneg (x+1/2)) (show 0 ≤ (x-1/2)^2 + 1/2 by positivity)
    nlinarith only [hs,sq_nonneg (x+5/8)]
  have hp : 1/2 ≤ 2*L*r := by
    nlinarith only [hr,hl,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
  have hx : 21/64 ≤ (1+x)^2 + 4*r*x^4 := by
    linarith only [hg,mul_le_mul_of_nonneg_right hr (show 0 ≤ x^4 by positivity)]
  have hm := mul_le_mul hp hx (by norm_num) (by linarith)
  linarith only [hm]

/-- The pair 2 and 4 cannot simultaneously minimize their Euler terms. -/
theorem euler_gain_two_four (t : ℝ) : 21/128 ≤ eulerGain t 2 + eulerGain t 4 := by
  have hv : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    rw [show (4:ℕ) = 2^2 by decide,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have hw : (4:ℝ)^(-(4/3:ℝ)) = ((2:ℝ)^(-(4/3:ℝ)))^2 := by
    have he := Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) 2 (-(4/3:ℝ))
    rw [mul_comm (↑(2:ℕ) : ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (2:ℝ)^2 = 4 by norm_num] at he
    exact he.symm
  have ht : t * Real.log 4 = 2 * (t * Real.log 2) := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    ring
  unfold eulerGain
  rw [hv,ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  rw [hw,ht,Real.cos_two_mul]
  exact pair_gain _ _ _ two_weight (by linarith [Real.log_two_gt_d9])

/-- Exact remainder for a tangent lower bound on the prime and square pair. -/
theorem pair_quartic_identity (x R u : ℝ) :
    (1+x)^2 + 4*R*x^4 = 1 - 12*R*u^4 - (1-8*R*u^3)^2 +
      (x+1-8*R*u^3)^2 + 4*R*(x+u)^2*((x-u)^2 + 2*u^2) := by
  ring

/-- The two Euler terms have one common phase. -/
theorem euler_prime_square_eq (t : ℝ) {p : ℕ} (hp : p.Prime) :
    eulerGain t p + eulerGain t (p^2) =
      2 * Real.log p * (p:ℝ)^(-(4/3:ℝ)) *
        ((1 + Real.cos (t * Real.log p))^2 +
          4 * (p:ℝ)^(-(4/3:ℝ)) * Real.cos (t * Real.log p)^4) := by
  have hw : ((p:ℝ)^2)^(-(4/3:ℝ)) = ((p:ℝ)^(-(4/3:ℝ)))^2 := by
    have he := Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) p) 2 (-(4/3:ℝ))
    rw [mul_comm (↑(2:ℕ) : ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg p)] at he
    exact he.symm
  unfold eulerGain
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2:ℕ) ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, hw, Real.log_pow]
  push_cast
  rw [show t * (2 * Real.log p) = 2 * (t * Real.log p) by ring, Real.cos_two_mul]
  ring

private theorem rpow_lower_of_cube {p : ℕ} {R : ℝ} (hc : R^3 < ((p:ℝ)^4)⁻¹) :
    R ≤ (p:ℝ)^(-(4/3:ℝ)) := by
  let r := (p:ℝ)^(-(4/3:ℝ))
  change R ≤ r
  have h : r^3 = ((p:ℝ)^4)⁻¹ := by
    unfold r
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      show -(4/3:ℝ) * ↑(3:ℕ) = -↑(4:ℕ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg p),Real.rpow_natCast]
  by_contra! hlt
  rw [← h] at hc
  exact hc.not_ge (pow_le_pow_left₀
    (show 0 ≤ r from Real.rpow_nonneg (Nat.cast_nonneg p) _) hlt.le 3)

theorem euler_prime_square_cos_floor (t : ℝ) {p : ℕ} (hp : p.Prime) {R L : ℝ}
    (hR : 0 ≤ R) (hc : R^3 < ((p:ℝ)^4)⁻¹)
    (hL : 0 ≤ L) (hl : L ≤ Real.log p) {a : ℝ} (ha₀ : -1 ≤ a) (hx : a ≤ Real.cos (t * Real.log p)) :
    2*L*R*(1+a)^2 ≤ eulerGain t p + eulerGain t (p^2) := by
  rw [euler_prime_square_eq t hp]
  have hr := rpow_lower_of_cube hc
  have ha : 2*L*R ≤ 2*Real.log p*(p:ℝ)^(-(4/3:ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) hr hR
      (mul_nonneg (by norm_num) (hL.trans hl))
  refine mul_le_mul ha ?_ (sq_nonneg _) ((by positivity : 0 ≤ 2*L*R).trans ha)
  exact le_add_of_le_of_nonneg
    (pow_le_pow_left₀ (by linarith only [ha₀]) (add_le_add le_rfl hx) 2) (by positivity)

/-- A nonnegative cosine permits keeping the full leading weight. -/
theorem euler_prime_square_nonneg_cos (t : ℝ) {p : ℕ} (hp : p.Prime) {R L : ℝ}
    (hR : 0 ≤ R) (hc : R^3 < ((p:ℝ)^4)⁻¹)
    (hL : 0 ≤ L) (hl : L ≤ Real.log p) (hx : 0 ≤ Real.cos (t * Real.log p)) :
    2*L*R ≤ eulerGain t p + eulerGain t (p^2) := by
  simpa using euler_prime_square_cos_floor t hp hR hc hL hl (a := 0) (by norm_num) hx

/-- Use only a lower weight and lower logarithm, with an arbitrary tangent parameter. -/
theorem euler_prime_square_lower (t : ℝ) {p : ℕ} (hp : p.Prime) {R L : ℝ} (u : ℝ)
    (hR : 0 ≤ R) (hc : R^3 < ((p:ℝ)^4)⁻¹)
    (hL : 0 ≤ L) (hl : L ≤ Real.log p) :
    2*L*R*(1 - 12*R*u^4 - (1-8*R*u^3)^2) ≤
      eulerGain t p + eulerGain t (p^2) := by
  let r := (p:ℝ)^(-(4/3:ℝ))
  have hr : R ≤ r := rpow_lower_of_cube hc
  let x := Real.cos (t * Real.log p)
  rw [euler_prime_square_eq t hp]
  change _ ≤ 2 * Real.log p * r * ((1+x)^2 + 4*r*x^4)
  have hs : 1 - 12*R*u^4 - (1-8*R*u^3)^2 ≤ (1+x)^2 + 4*R*x^4 := by
    rw [pair_quartic_identity x R u]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_right (by positivity))
  have ha : 2*L*R ≤ 2*Real.log p*r :=
    mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) hr hR
      (mul_nonneg (by norm_num) (hL.trans hl))
  have hb : (1+x)^2 + 4*R*x^4 ≤ (1+x)^2 + 4*r*x^4 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by norm_num)) (by positivity))
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*L*R)).trans
    (mul_le_mul ha hb (by positivity) ((by positivity : 0 ≤ 2*L*R).trans ha))

private theorem log_from_power (p k : ℕ) (h : 2^k ≤ p^16) :
    693 * (k:ℝ) / 16000 ≤ Real.log p := by
  have h' : (2:ℝ)^k ≤ (p:ℝ)^16 := by exact_mod_cast h
  have hh := Real.log_le_log (by positivity) h'
  rw [Real.log_pow,Real.log_pow] at hh
  have h₂ : (693:ℝ)/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  norm_num at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)]

private theorem cos_three_band {t : ℝ} (hl : 22 ≤ t) (hu : t ≤ 97/4) :
    0 ≤ Real.cos (t * Real.log 3) := by
  have h₁ : (693*25:ℝ)/16000 ≤ Real.log 3 := by
    simpa using log_from_power 3 25 (by decide)
  have h₂ : Real.log 3 ≤ 11/10 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3^29)
      (by norm_num : (3:ℝ)^29 ≤ 2^46)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 3) 4]
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · push_cast
    linarith only [h₃,Real.pi_lt_d4]
  · push_cast
    linarith only [h₄,Real.pi_gt_d4]

private theorem cos_thirteen_band {t : ℝ} (hl : 97/4 ≤ t) (hu : t ≤ 25) :
    0 ≤ Real.cos (t * Real.log 13) := by
  have h₁ : (693*59:ℝ)/16000 ≤ Real.log 13 := by
    simpa using log_from_power 13 59 (by decide)
  have h₂ : Real.log 13 ≤ 257/100 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 13^27)
      (by norm_num : (13:ℝ)^27 ≤ 2^100)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 13) 10]
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · push_cast
    linarith only [h₃,Real.pi_lt_d4]
  · push_cast
    linarith only [h₄,Real.pi_gt_d4]

private theorem cos_two_band {t : ℝ} (hl : 25 ≤ t) (hu : t ≤ 29) :
    0 ≤ Real.cos (t * Real.log 2) := by
  have h₁ : (693:ℝ)/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ : Real.log 2 ≤ 694/1000 := by linarith [Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 2) 3]
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · push_cast
    linarith only [h₃,Real.pi_lt_d4]
  · push_cast
    linarith only [h₄,Real.pi_gt_d4]

private theorem half_cos_of_small {x : ℝ} (hl : -(Real.pi/3) ≤ x) (hu : x ≤ Real.pi/3) :
    1/2 ≤ Real.cos x := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
    (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) (abs_le.mpr ⟨hl,hu⟩)
  rwa [Real.cos_abs, Real.cos_pi_div_three] at h

private theorem cos_three_inner {t : ℝ} (hl : 22467/1000 ≤ t) (hu : t ≤ 594/25) :
    1/2 ≤ Real.cos (t * Real.log 3) := by
  have h₁ : (693*25:ℝ)/16000 ≤ Real.log 3 := by
    simpa using log_from_power 3 25 (by decide)
  have h₂ : Real.log 3 ≤ 11/10 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3^29)
      (by norm_num : (3:ℝ)^29 ≤ 2^46)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 3) 4]
  apply half_cos_of_small
  · push_cast
    linarith only [h₃,Real.pi_lt_d4]
  · push_cast
    linarith only [h₄,Real.pi_gt_d4]

set_option maxHeartbeats 1200000 in
-- Combine an exact 396-bit power comparison with the two phase endpoints.
private theorem cos_thirteen_inner {t : ℝ} (hl : 97/4 ≤ t) (hu : t ≤ 249/10) :
    1/2 ≤ Real.cos (t * Real.log 13) := by
  have h₁ : (693*59:ℝ)/16000 ≤ Real.log 13 := by
    simpa using log_from_power 13 59 (by decide)
  have h₂ : Real.log 13 ≤ 25653/10000 := by
    have hn : (13:ℕ)^107 ≤ 2^396 := by decide
    have hr : (13:ℝ)^107 ≤ 2^396 := by exact_mod_cast hn
    have h := Real.log_le_log (by positivity) hr
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 13) 10]
  apply half_cos_of_small
  · push_cast
    linarith only [h₃,Real.pi_lt_d4]
  · push_cast
    linarith only [h₄,Real.pi_gt_d4]

private theorem cos_two_inner {t : ℝ} (hl : 259/10 ≤ t) (hu : t ≤ 28) :
    1/2 ≤ Real.cos (t * Real.log 2) := by
  have h₁ : (693:ℝ)/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ : Real.log 2 ≤ 694/1000 := by linarith [Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 2) 3]
  apply half_cos_of_small
  · push_cast
    linarith only [h₃,Real.pi_lt_d4]
  · push_cast
    linarith only [h₄,Real.pi_gt_d4]

/-- The prime 2 phase may cross the zero at 11π/2. Bound the signed
cosine from below even on the negative side of this crossing. -/
theorem cos_two_crossing {t : ℝ} (hl : 249/10 ≤ t) (hu : t ≤ 25) :
    -(2/25) ≤ Real.cos (t * Real.log 2) := by
  have h₁ : (693:ℝ)/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ : Real.log 2 ≤ 694/1000 := by linarith [Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 2) 3, ← Real.sin_add_pi_div_two]
  have h : |t * Real.log 2 - ↑(3:ℕ) * (2 * Real.pi) + Real.pi/2| ≤ 2/25 := by
    rw [abs_le]
    push_cast
    constructor <;> linarith only [h₃,h₄,Real.pi_lt_d4,Real.pi_gt_d4]
  exact (abs_le.mp (Real.abs_sin_le_abs.trans h)).1

set_option maxHeartbeats 5000000 in
-- Seven exact power and quartic comparisons share the same lower-bound theorem.
private theorem seven_pair_bounds (t : ℝ) :
    49/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n ∧
    ((0 ≤ Real.cos (t * Real.log 3) ∨ 0 ≤ Real.cos (t * Real.log 2)) →
      85/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n) ∧
    (0 ≤ Real.cos (t * Real.log 13) → 64/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n) ∧
    (1/2 ≤ Real.cos (t * Real.log 3) → 135/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n) ∧
    (1/2 ≤ Real.cos (t * Real.log 13) → 84/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n) ∧
    28985/100000 + (eulerGain t 2 + eulerGain t 4) +
      (eulerGain t 13 + eulerGain t 169) ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n ∧
    15/1000 ≤ eulerGain t 13 + eulerGain t 169 := by
  have h2 : 19035/100000 ≤ eulerGain t 2 + eulerGain t 4 := by
    refine le_trans ?_ (euler_prime_square_lower t (p := 2) (by decide)
      (R := 3968/10000) (53/100) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 2 16 (by decide)))
    norm_num
  have h3 : 14003/100000 ≤ eulerGain t 3 + eulerGain t 9 := by
    refine le_trans ?_ (euler_prime_square_lower t (p := 3) (by decide)
      (R := 2311/10000) (60/100) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 3 25 (by decide)))
    norm_num
  have h5 : 7571/100000 ≤ eulerGain t 5 + eulerGain t 25 := by
    refine le_trans ?_ (euler_prime_square_lower t (p := 5) (by decide)
      (R := 1169/10000) (69/100) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 5 37 (by decide)))
    norm_num
  have h7 : 4461/100000 ≤ eulerGain t 7 + eulerGain t 49 := by
    refine le_trans ?_ (euler_prime_square_lower t (p := 7) (by decide)
      (R := 746/10000) (75/100) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 7 44 (by decide)))
    norm_num
  have h11 : 2064/100000 ≤ eulerGain t 11 + eulerGain t 121 := by
    refine le_trans ?_ (euler_prime_square_lower t (p := 11) (by decide)
      (R := 408/10000) (82/100) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 11 55 (by decide)))
    norm_num
  have h13 : 1515/100000 ≤ eulerGain t 13 + eulerGain t 169 := by
    refine le_trans ?_ (euler_prime_square_lower t (p := 13) (by decide)
      (R := 327/10000) (84/100) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 13 59 (by decide)))
    norm_num
  have h17 : 886/100000 ≤ eulerGain t 17 + eulerGain t 289 := by
    refine le_trans ?_ (euler_prime_square_lower t (p := 17) (by decide)
      (R := 228/10000) (88/100) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 17 65 (by decide)))
    norm_num
  have htail : 14982/100000 + (eulerGain t 13 + eulerGain t 169) + (eulerGain t 2 + eulerGain t 4) +
      (eulerGain t 3 + eulerGain t 9) ≤
      ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n := by
    iterate 13 rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    linarith only [h5,h7,h11,h17]
  refine ⟨by linarith only [htail,h2,h3,h13], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (hx | hx)
    · have h : 50/100 ≤ eulerGain t 3 + eulerGain t 9 := by
        refine le_trans ?_ (euler_prime_square_nonneg_cos t (p := 3) (by decide)
          (R := 2311/10000) (by norm_num) (by norm_num) (by positivity)
          (log_from_power 3 25 (by decide)) hx)
        norm_num
      linarith only [htail,h2,h,h13]
    · have h : 549/1000 ≤ eulerGain t 2 + eulerGain t 4 := by
        refine le_trans ?_ (euler_prime_square_nonneg_cos t (p := 2) (by decide)
          (R := 3968/10000) (by norm_num) (by norm_num) (by positivity)
          (log_from_power 2 16 (by decide)) hx)
        norm_num
      linarith only [htail,h3,h,h13]
  · intro hx
    have h : 16/100 ≤ eulerGain t 13 + eulerGain t 169 := by
      refine le_trans ?_ (euler_prime_square_nonneg_cos t (p := 13) (by decide)
        (R := 327/10000) (by norm_num) (by norm_num) (by positivity)
        (log_from_power 13 59 (by decide)) hx)
      norm_num
    linarith only [htail,h2,h3,h]
  · intro hx
    have h : 11/10 ≤ eulerGain t 3 + eulerGain t 9 := by
      refine le_trans ?_ (euler_prime_square_cos_floor t (p := 3) (by decide)
        (R := 2311/10000) (by norm_num) (by norm_num) (by positivity)
        (log_from_power 3 25 (by decide)) (a := 1/2) (by norm_num) hx)
      norm_num
    linarith only [htail,h2,h13,h]
  · intro hx
    have h : 36/100 ≤ eulerGain t 13 + eulerGain t 169 := by
      refine le_trans ?_ (euler_prime_square_cos_floor t (p := 13) (by decide)
        (R := 327/10000) (by norm_num) (by norm_num) (by positivity)
        (log_from_power 13 59 (by decide)) (a := 1/2) (by norm_num) hx)
      norm_num
    linarith only [htail,h2,h3,h]
  · linarith only [htail,h3]
  · linarith only [h13]

theorem euler_gain_seven_pairs (t : ℝ) :
    49/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n :=
  (seven_pair_bounds t).1

theorem euler_gain_on_bands {t : ℝ}
    (ht : (22 ≤ t ∧ t ≤ 97/4) ∨ (25 ≤ t ∧ t ≤ 29)) :
    85/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n :=
  (seven_pair_bounds t).2.1 (ht.imp (fun h => cos_three_band h.1 h.2)
    (fun h => cos_two_band h.1 h.2))

theorem euler_gain_thirteen_band {t : ℝ} (hl : 97/4 ≤ t) (hu : t ≤ 25) :
    64/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n :=
  (seven_pair_bounds t).2.2.1 (cos_thirteen_band hl hu)

theorem euler_gain_three_inner {t : ℝ} (hl : 22467/1000 ≤ t) (hu : t ≤ 594/25) :
    135/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n :=
  (seven_pair_bounds t).2.2.2.1 (cos_three_inner hl hu)

theorem euler_gain_thirteen_inner {t : ℝ} (hl : 97/4 ≤ t) (hu : t ≤ 249/10) :
    84/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n :=
  (seven_pair_bounds t).2.2.2.2.1 (cos_thirteen_inner hl hu)

/-- Keep both the 2 and 13 terms for a joint phase estimate. -/
theorem euler_gain_crossing {t : ℝ} (hl : 249/10 ≤ t) (hu : t ≤ 25) :
    91/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n := by
  have h2 : 465/1000 ≤ eulerGain t 2 + eulerGain t 4 := by
    refine le_trans ?_ (euler_prime_square_cos_floor t (p := 2) (by decide)
      (R := 3968/10000) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 2 16 (by decide)) (a := -(2/25)) (by norm_num) (cos_two_crossing hl hu))
    norm_num
  have h13 : 16/100 ≤ eulerGain t 13 + eulerGain t 169 := by
    refine le_trans ?_ (euler_prime_square_nonneg_cos t (p := 13) (by decide)
      (R := 327/10000) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 13 59 (by decide)) (cos_thirteen_band (by linarith) hu))
    norm_num
  linarith only [h2,h13,(seven_pair_bounds t).2.2.2.2.2.1]

theorem euler_gain_two_from_259 {t : ℝ} (hl : 259/10 ≤ t) (hu : t ≤ 28) :
    150/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n := by
  have h2 : 12/10 ≤ eulerGain t 2 + eulerGain t 4 := by
    refine le_trans ?_ (euler_prime_square_cos_floor t (p := 2) (by decide)
      (R := 3968/10000) (by norm_num) (by norm_num) (by positivity)
      (log_from_power 2 16 (by decide)) (a := 1/2) (by norm_num) (cos_two_inner hl hu))
    norm_num
  obtain ⟨htail,h13⟩ := (seven_pair_bounds t).2.2.2.2.2
  linarith only [h2,h13,htail]

theorem euler_gain_two_inner {t : ℝ} (hl : 26 ≤ t) (hu : t ≤ 28) :
    150/100 ≤ ∑ n ∈ ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ), eulerGain t n :=
  euler_gain_two_from_259 (by linarith) hu

private theorem zeta_three_four (t : ℝ) :
    3 * (logDeriv riemannZeta (eulerTestPoint 0)).re +
    4 * (logDeriv riemannZeta (eulerTestPoint t)).re +
    (logDeriv riemannZeta (eulerTestPoint (2*t))).re ≤ -(49/100) := by
  have h := finite_euler_gain t {2,4,3,9,5,25,7,49,11,121,13,169,17,289}
  exact h.trans (neg_le_neg (euler_gain_seven_pairs t))

private theorem xi_atom {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    1 / (4/3 - ρ.re) ≤ (zeroMult ρ : ℝ) *
    (((eulerTestPoint ρ.im).re - ρ.re) / Complex.normSq (eulerTestPoint ρ.im - ρ)) := by
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,test_re,test_im,sub_self,
    mul_zero,add_zero]
  have hp : 0 < 4/3 - ρ.re := by linarith [hz.2.2]
  have hm : (1:ℝ) ≤ zeroMult ρ := by exact_mod_cast zetaSeam.one_le_mult ρ hz
  generalize 4/3 - ρ.re = x at hp ⊢
  rw [show x / (x*x) = 1/x by field_simp]
  exact le_mul_of_one_le_left (by positivity) hm

/-- Keep the horizontal partner in the positive sum at exactly the same ordinate. -/
private theorem xi_pair {ρ : ℂ} (hz : IsNontrivialZero ρ) (hr : 1 / 2 < ρ.re) :
    1 / (4/3 - ρ.re) + 1 / (4/3 - (1 - ρ.re)) ≤ (logDeriv xi (eulerTestPoint ρ.im)).re := by
  classical
  let s := eulerTestPoint ρ.im
  have hs : 1 < s.re := by rw [show s.re = 4/3 from test_re _]; norm_num
  have hx := ZeroFree.xi_ne_zero_of_one_le_re hs.le
  have hpos (w : zetaZeroConfig.carrier) :
      0 ≤ (zeroMult w : ℝ) * ((s.re - (w:ℂ).re) / Complex.normSq (s - w)) := by
    have hw : IsNontrivialZero (w:ℂ) := w.property
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith [hw.2.2])
      (Complex.normSq_nonneg _))
  let w : zetaZeroConfig.carrier := ⟨ρ,hz⟩
  have hz' := zetaSeam.reflect_zero ρ hz
  let v : zetaZeroConfig.carrier := ⟨Zeta23.reflect ρ,hz'⟩
  have hne : w ≠ v := by
    intro he
    have he' : ρ = Zeta23.reflect ρ := congrArg Subtype.val he
    have h := congrArg Complex.re he'
    simp only [Zeta23.reflect,Complex.sub_re,Complex.one_re,Complex.conj_re] at h
    linarith
  have ht := (ZeroFree.summable_re_one_div hx).sum_le_tsum {w,v} (fun z _ => hpos z)
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),
    Finset.sum_singleton] at ht
  rw [ZeroFree.re_logDeriv_xi_eq_tsum hx]
  refine (add_le_add (xi_atom hz) ?_).trans ht
  have h := xi_atom hz'
  rw [show (Zeta23.reflect ρ).im = ρ.im by simp [Zeta23.reflect]] at h
  rw [show (Zeta23.reflect ρ).re = 1 - ρ.re by simp [Zeta23.reflect]] at h
  exact h

/-- A lower bound for a single prime power with controlled phase. -/
theorem euler_power_cos_floor (t : ℝ) {n : ℕ} {R L a : ℝ}
    (hR : 0 ≤ R) (hc : R^3 < ((n:ℝ)^4)⁻¹)
    (hL : 0 ≤ L) (hl : L ≤ ArithmeticFunction.vonMangoldt n)
    (ha : -1 ≤ a) (hx : a ≤ Real.cos (t * Real.log n)) :
    2*L*R*(1+a)^2 ≤ eulerGain t n := by
  have hr := rpow_lower_of_cube hc
  have hw : 2*L*R ≤ 2*ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(4/3:ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) hr hR
      (mul_nonneg (by norm_num) (hL.trans hl))
  exact mul_le_mul hw (pow_le_pow_left₀ (by linarith only [ha]) (add_le_add le_rfl hx) 2)
    (sq_nonneg _) ((by positivity : 0 ≤ 2*L*R).trans hw)

theorem euler_gain_pow3_two {t : ℝ} (hl : 594/25 ≤ t) (hu : t ≤ 249/10) :
    86/1000 ≤ eulerGain t 8 := by
  have hv : ArithmeticFunction.vonMangoldt 8 = Real.log 2 := by
    rw [show (8:ℕ) = 2^3 by decide, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have h₁ : (693:ℝ)/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ : Real.log 2 ≤ 69315/100000 := by linarith [Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  have hx : 0 ≤ Real.cos (t * Real.log 8) := by
    rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 8) 8,
      show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · push_cast
      linarith only [h₃, Real.pi_lt_d4]
    · push_cast
      linarith only [h₄, Real.pi_gt_d4]
  refine le_trans ?_ (euler_power_cos_floor t (n := 8) (R := 624/10000) (L := 693/1000)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hv]; exact h₁)
    (a := 0) (by norm_num) (by push_cast; exact hx))
  norm_num

theorem euler_gain_pow4_two {t : ℝ} (hl : 25 ≤ t) (hu : t ≤ 253/10) :
    74/1000 ≤ eulerGain t 16 := by
  have hv : ArithmeticFunction.vonMangoldt 16 = Real.log 2 := by
    rw [show (16:ℕ) = 2^4 by decide, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have h₁ : (693:ℝ)/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ : Real.log 2 ≤ 69315/100000 := by linarith [Real.log_two_lt_d9]
  have h₃ := mul_le_mul hl h₁ (by norm_num) (by linarith)
  have h₄ := mul_le_mul hu h₂ (by linarith only [h₁]) (by norm_num)
  have hx : 1/2 ≤ Real.cos (t * Real.log 16) := by
    rw [← Real.cos_sub_nat_mul_two_pi (t * Real.log 16) 11,
      show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    apply half_cos_of_small
    · push_cast
      linarith only [h₃, Real.pi_lt_d4]
    · push_cast
      linarith only [h₄, Real.pi_gt_d4]
  refine le_trans ?_ (euler_power_cos_floor t (n := 16) (R := 24/1000) (L := 693/1000)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hv]; exact h₁)
    (a := 1/2) (by norm_num) (by push_cast; exact hx))
  norm_num

/-- Compare both reflected contributions with a rational majorant on a height band.
The finite digamma heads at the ordinary and doubled heights may differ. -/
private theorem beta_of_heads {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) {H : ℝ} (hu : ρ.im ≤ H)
    {G : ℝ} {A : Finset ℕ} (hG : G ≤ ∑ n ∈ A, eulerGain ρ.im n)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {D E R S b : ℝ}
    (hD : H^2 / 4 ≤ D) (hE : H^2 ≤ E)
    (hR : (∑ i ∈ Finset.range m, psiSlice D i) + psiTail D m ≤ R)
    (hS : (∑ i ∈ Finset.range n, psiSlice E i) + psiTail E n ≤ S)
    (hb : 1/2 < b)
    (hc : (3*((75968/100000-1719/1000)/2+3) +
      4*((R-1719/1000)/2+1/1000) + ((S-1719/1000)/2+1/1000) - G) *
      ((4/3-b)*(4/3-(1-b))) < 20/3) : ρ.re < b := by
  by_contra! hr
  let t := ρ.im
  have ht : t^2 ≤ H^2 := pow_le_pow_left₀ (by linarith only [hl]) hu 2
  have h₀ := point_upper 0 (psi_line 0 12 (by decide) (by norm_num) head_zero) (B := 3) (by
    rw [one_div,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,test_re,test_im]
    norm_num)
  have h₁ := point_upper t (psi_line t m hm (by linarith only [ht,hD]) hR) (pole_high hl)
  have h₂ := point_upper (2*t) (psi_line (2*t) n hn (by linarith only [ht,hE]) hS)
    (pole_high (by unfold t; linarith))
  have h₃ := re_logDeriv_xi_pos (s := eulerTestPoint 0) (by rw [test_re]; norm_num)
  have h₄ := re_logDeriv_xi_pos (s := eulerTestPoint (2*t)) (by rw [test_re]; norm_num)
  have h₅ : 1/(4/3 - ρ.re) + 1/(4/3 - (1-ρ.re)) ≤ (logDeriv xi (eulerTestPoint t)).re :=
    xi_pair hz (by linarith)
  have h₆ := (finite_euler_gain t A).trans (neg_le_neg hG)
  let M := 3*((75968/100000-1719/1000)/2+3) +
      4*((R-1719/1000)/2+1/1000) + ((S-1719/1000)/2+1/1000) - G
  have h₇ : 4 * (1/(4/3 - ρ.re) + 1/(4/3 - (1-ρ.re))) ≤ M := by
    unfold M
    linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  have hp : 0 < 4/3 - ρ.re := by linarith [hz.2.2]
  have hp' : 0 < 4/3 - (1-ρ.re) := by linarith
  have combine (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      1/a + 1/b = (b+a)/(a*b) := by
    field_simp
  rw [combine _ _ hp hp', ← mul_div_assoc, div_le_iff₀ (mul_pos hp hp')] at h₇
  have hM : 0 ≤ M := by
    by_contra! h
    have hh := mul_neg_of_neg_of_pos h (mul_pos hp hp')
    linarith only [h₇,hh]
  have hprod : (4/3-ρ.re)*(4/3-(1-ρ.re)) ≤ (4/3-b)*(4/3-(1-b)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ ρ.re+b-1 by linarith)]
  change M * ((4/3-b)*(4/3-(1-b))) < 20/3 at hc
  linarith only [h₇,hc,mul_le_mul_of_nonneg_left hprod hM]

theorem beta_lt_7276_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 594/25 ≤ ρ.im) (hu : ρ.im ≤ 97/4) : ρ.re < 7276/10000 := by
  have hg : 936/1000 ≤ ∑ n ∈ (insert 8 ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ)), eulerGain ρ.im n := by
    rw [Finset.sum_insert (by decide)]
    have h := euler_gain_on_bands (t := ρ.im) (Or.inl ⟨by linarith, hu⟩)
    linarith only [h, euler_gain_pow3_two (t := ρ.im) hl (by linarith)]
  exact beta_of_heads hz (by linarith) (H := 97/4) hu hg
    (m := 22) (n := 44) (by decide) (by decide)
    (D := 9409/64) (E := 9409/16) (by norm_num) (by norm_num)
    head_at_quarter head_double_quarter (by norm_num) (by norm_num)

theorem beta_lt_7332_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 594/25 ≤ ρ.im) (hu : ρ.im ≤ 97/4) : ρ.re < 7332/10000 :=
  (beta_lt_7276_10000 hz hl hu).trans (by norm_num)

theorem beta_lt_7374_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 97/4 ≤ ρ.im) (hu : ρ.im ≤ 249/10) : ρ.re < 7374/10000 := by
  have hg : 926/1000 ≤ ∑ n ∈ (insert 8 ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ)), eulerGain ρ.im n := by
    rw [Finset.sum_insert (by decide)]
    have h := euler_gain_thirteen_inner hl hu
    linarith only [h, euler_gain_pow3_two (t := ρ.im) (by linarith) hu]
  exact beta_of_heads hz (by linarith) (H := 249/10) (by linarith) hg
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 62001/400) (E := 62001/100) (by norm_num) (by norm_num)
    head_at_249 head_double_249 (by norm_num) (by norm_num)

theorem beta_lt_7387_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 97/4 ≤ ρ.im) (hu : ρ.im ≤ 249/10) : ρ.re < 7387/10000 := by
  have hg : 926/1000 ≤ ∑ n ∈ (insert 8 ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ)), eulerGain ρ.im n := by
    rw [Finset.sum_insert (by decide)]
    have h := euler_gain_thirteen_inner hl hu
    linarith only [h, euler_gain_pow3_two (t := ρ.im) (by linarith) hu]
  exact beta_of_heads hz (by linarith) (H := 25) (by linarith) hg
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 625/4) (E := 625) (by norm_num) (by norm_num)
    head_at_25 head_double_25 (by norm_num) (by norm_num)

theorem beta_lt_7431_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 97/4 ≤ ρ.im) (hu : ρ.im ≤ 249/10) : ρ.re < 7431/10000 :=
  (beta_lt_7387_10000 hz hl hu).trans (by norm_num)

theorem beta_lt_7513_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 253/10) : ρ.re < 7513/10000 := by
  have hg : 924/1000 ≤ ∑ n ∈ (insert 16 ({2,4,3,9,5,25,7,49,11,121,13,169,17,289} : Finset ℕ)), eulerGain ρ.im n := by
    rw [Finset.sum_insert (by decide)]
    have h := euler_gain_on_bands (t := ρ.im) (Or.inr ⟨hl, by linarith⟩)
    linarith only [h, euler_gain_pow4_two (t := ρ.im) hl hu]
  exact beta_of_heads hz (by linarith) (H := 26) (by linarith) hg
    (m := 22) (n := 44) (by decide) (by decide)
    (D := 169) (E := 676) (by norm_num) (by norm_num)
    head_at_26 head_double_26 (by norm_num) (by norm_num)

theorem beta_lt_7575_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 253/10) : ρ.re < 7575/10000 :=
  (beta_lt_7513_10000 hz hl hu).trans (by norm_num)

theorem beta_lt_8621_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 36) : ρ.re < 8621/10000 := by
  exact beta_of_heads hz hl (H := 36) hu (euler_gain_seven_pairs ρ.im)
    (m := 20) (n := 40) (by decide) (by decide)
    (D := 1296/4) (E := 1296) (by norm_num) (by norm_num)
    head_at_36 head_double_36 (by norm_num) (by norm_num)

theorem beta_lt_8695_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 35) : ρ.re < 8695/10000 :=
  (beta_lt_8621_10000 hz hl (by linarith)).trans (by norm_num)

theorem beta_lt_7451_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 249/10 ≤ ρ.im) (hu : ρ.im ≤ 25) : ρ.re < 7451/10000 := by
  have hg := euler_gain_crossing hl hu
  exact beta_of_heads hz (by linarith) (H := 25) (by linarith) hg
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 625/4) (E := 625) (by norm_num) (by norm_num)
    head_at_25 head_double_25 (by norm_num) (by norm_num)

theorem beta_lt_7587_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 259/10) : ρ.re < 7587/10000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inr ⟨hl, by linarith⟩)
  exact beta_of_heads hz (by linarith) (H := 259/10) (by linarith) hg
    (m := 22) (n := 44) (by decide) (by decide)
    (D := 67081/400) (E := 67081/100) (by norm_num) (by norm_num)
    head_at_259 head_double_259 (by norm_num) (by norm_num)

theorem beta_lt_7598_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 26) : ρ.re < 7598/10000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inr ⟨hl, by linarith⟩)
  exact beta_of_heads hz (by linarith) (H := 26) (by linarith) hg
    (m := 22) (n := 44) (by decide) (by decide)
    (D := 169) (E := 676) (by norm_num) (by norm_num)
    head_at_26 head_double_26 (by norm_num) (by norm_num)

theorem beta_lt_7658_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 26) : ρ.re < 7658/10000 :=
  (beta_lt_7598_10000 hz hl hu).trans (by norm_num)

theorem beta_lt_7282_from_259 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 259/10 ≤ ρ.im) (hu : ρ.im ≤ 28) : ρ.re < 7282/10000 := by
  have hg := euler_gain_two_from_259 hl hu
  exact beta_of_heads hz (by linarith) (H := 28) (by linarith) hg
    (m := 16) (n := 32) (by decide) (by decide)
    (D := 196) (E := 784) (by norm_num) (by norm_num)
    head_at_28 head_double_28 (by norm_num) (by norm_num)

theorem beta_lt_7282_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 26 ≤ ρ.im) (hu : ρ.im ≤ 28) : ρ.re < 7282/10000 :=
  beta_lt_7282_from_259 hz (by linarith) hu

theorem beta_lt_7997_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 29) : ρ.re < 7997/10000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inr ⟨hl, hu⟩)
  exact beta_of_heads hz (by linarith) (H := 30) (by linarith) hg
    (m := 16) (n := 32) (by decide) (by decide)
    (D := 900/4) (E := 900) (by norm_num) (by norm_num)
    head_at_30 head_double_30 (by norm_num) (by norm_num)

theorem beta_lt_8195_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 29) : ρ.re < 8195/10000 :=
  (beta_lt_7997_10000 hz hl hu).trans (by norm_num)

theorem beta_lt_6670_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22467/1000 ≤ ρ.im) (hu : ρ.im ≤ 594/25) : ρ.re < 6670/10000 := by
  have hg := euler_gain_three_inner hl hu
  exact beta_of_heads hz (by linarith) (H := 97/4) (by linarith) hg
    (m := 22) (n := 44) (by decide) (by decide)
    (D := 9409/64) (E := 9409/16) (by norm_num) (by norm_num)
    head_at_quarter head_double_quarter (by norm_num) (by norm_num)

theorem beta_lt_7535_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 97/4 ≤ ρ.im) (hu : ρ.im ≤ 249/10) : ρ.re < 7535/10000 := by
  have hg := euler_gain_thirteen_inner hl hu
  exact beta_of_heads hz (by linarith) (H := 25) (by linarith) hg
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 625/4) (E := 625) (by norm_num) (by norm_num)
    head_at_25 head_double_25 (by norm_num) (by norm_num)

theorem beta_lt_7775_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 26) : ρ.re < 7775/10000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inr ⟨hl, by linarith⟩)
  exact beta_of_heads hz (by linarith) (H := 26) (by linarith) hg
    (m := 22) (n := 44) (by decide) (by decide)
    (D := 169) (E := 676) (by norm_num) (by norm_num)
    head_at_26 head_double_26 (by norm_num) (by norm_num)

theorem beta_lt_8881_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 34) : ρ.re < 8881/10000 := by
  have hg := euler_gain_seven_pairs ρ.im
  exact beta_of_heads hz (by linarith) (H := 34) (by linarith) hg
    (m := 14) (n := 28) (by decide) (by decide)
    (D := 289) (E := 1156) (by norm_num) (by norm_num)
    head_at_34 head_double_34 (by norm_num) (by norm_num)

theorem beta_lt_7442_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 97/4) : ρ.re < 7442/10000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inl ⟨hl, hu⟩)
  exact beta_of_heads hz hl (H := 97/4) hu hg
    (m := 22) (n := 44) (by decide) (by decide)
    (D := 9409/64) (E := 9409/16) (by norm_num) (by norm_num)
    head_at_quarter head_double_quarter (by norm_num) (by norm_num)

theorem beta_lt_7756_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 97/4 ≤ ρ.im) (hu : ρ.im ≤ 25) : ρ.re < 7756/10000 := by
  exact beta_of_heads hz (by linarith) (H := 25) hu (euler_gain_thirteen_band hl hu)
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 625/4) (E := 625) (by norm_num) (by norm_num)
    head_at_25 head_double_25 (by norm_num) (by norm_num)

theorem beta_lt_7999_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 28) : ρ.re < 7999/10000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inr ⟨hl, by linarith⟩)
  exact beta_of_heads hz (by linarith) (H := 28) hu hg
    (m := 16) (n := 32) (by decide) (by decide)
    (D := 196) (E := 784) (by norm_num) (by norm_num)
    head_at_28 head_double_28 (by norm_num) (by norm_num)

theorem beta_lt_8300_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 30) : ρ.re < 8300/10000 := by
  exact beta_of_heads hz hl (H := 30) hu (euler_gain_seven_pairs ρ.im)
    (m := 16) (n := 32) (by decide) (by decide)
    (D := 900/4) (E := 900) (by norm_num) (by norm_num)
    head_at_30 head_double_30 (by norm_num) (by norm_num)

theorem beta_lt_8471_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 30) : ρ.re < 8471/10000 :=
  (beta_lt_8300_10000 hz hl hu).trans (by norm_num)

theorem beta_lt_8980_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 33) : ρ.re < 8980/10000 := by
  exact beta_of_heads hz hl (H := 33) hu (euler_gain_seven_pairs ρ.im)
    (m := 12) (n := 24) (by decide) (by decide)
    (D := 1089/4) (E := 1089) (by norm_num) (by norm_num)
    head_at_33 head_double_33 (by norm_num) (by norm_num)

theorem beta_lt_734_1000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 23) : ρ.re < 734/1000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inl ⟨hl, by linarith⟩)
  exact beta_of_heads hz hl (H := 23) hu hg
    (m := 20) (n := 40) (by decide) (by decide)
    (D := 529/4) (E := 529) (by norm_num) (by norm_num)
    head_at_23 head_double_23 (by norm_num) (by norm_num)

theorem beta_lt_756_1000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 97/4) : ρ.re < 756/1000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inl ⟨hl, by linarith⟩)
  exact beta_of_heads hz hl (H := 25) (by linarith) hg
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 625/4) (E := 625) (by norm_num) (by norm_num)
    head_at_25 head_double_25 (by norm_num) (by norm_num)

theorem beta_lt_779_1000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 97/4 ≤ ρ.im) (hu : ρ.im ≤ 25) : ρ.re < 779/1000 := by
  exact beta_of_heads hz (by linarith) (H := 25) hu (euler_gain_thirteen_band hl hu)
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 625/4) (E := 625) (by norm_num) (by norm_num)
    head_at_25 head_double_25 (by norm_num) (by norm_num)

theorem beta_lt_787_1000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 26) : ρ.re < 787/1000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inr ⟨hl, by linarith⟩)
  exact beta_of_heads hz (by linarith) (H := 26) hu hg
    (m := 22) (n := 44) (by decide) (by decide)
    (D := 169) (E := 676) (by norm_num) (by norm_num)
    head_at_26 head_double_26 (by norm_num) (by norm_num)

theorem beta_lt_830_1000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 25 ≤ ρ.im) (hu : ρ.im ≤ 27) : ρ.re < 830/1000 := by
  have hg := euler_gain_on_bands (t := ρ.im) (Or.inr ⟨hl, by linarith⟩)
  exact beta_of_heads hz (by linarith) (H := 30) (by linarith) hg
    (m := 16) (n := 32) (by decide) (by decide)
    (D := 900/4) (E := 900) (by norm_num) (by norm_num)
    head_at_30 head_double_30 (by norm_num) (by norm_num)

theorem beta_lt_940_1000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 32) : ρ.re < 940/1000 := by
  have hg := euler_gain_seven_pairs ρ.im
  exact beta_of_heads hz hl (H := 32) hu hg
    (m := 10) (n := 20) (by decide) (by decide)
    (D := 256) (E := 1024) (by norm_num) (by norm_num)
    head_at_32 head_double_32 (by norm_num) (by norm_num)

theorem beta_lt_7760_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 23) : ρ.re < 7760/10000 := by
  exact beta_of_heads hz hl hu (euler_gain_seven_pairs ρ.im)
    (m := 20) (n := 40) (by decide) (by decide)
    (D := 529/4) (E := 529) (by norm_num) (by norm_num)
    head_at_23 head_double_23 (by norm_num) (by norm_num)

theorem beta_lt_7938_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 25) : ρ.re < 7938/10000 := by
  exact beta_of_heads hz hl hu (euler_gain_seven_pairs ρ.im)
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 625/4) (E := 625) (by norm_num) (by norm_num)
    head_at_25 head_double_25 (by norm_num) (by norm_num)

theorem beta_lt_8390_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 26) : ρ.re < 8390/10000 := by
  exact beta_of_heads hz hl hu (euler_gain_seven_pairs ρ.im)
    (m := 13) (n := 26) (by decide) (by decide)
    (D := 169) (E := 676) (by norm_num) (by norm_num)
    head_thirteen head_twentySix (by norm_num) (by norm_num)

theorem beta_lt_8560_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 30) : ρ.re < 8560/10000 := by
  exact beta_of_heads hz hl hu (euler_gain_seven_pairs ρ.im)
    (m := 16) (n := 32) (by decide) (by decide)
    (D := 900/4) (E := 900) (by norm_num) (by norm_num)
    head_at_30 head_double_30 (by norm_num) (by norm_num)

theorem beta_lt_8068_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 23) : ρ.re < 8068/10000 := by
  exact beta_of_heads hz hl hu (euler_gain_seven_pairs ρ.im)
    (m := 20) (n := 40) (by decide) (by decide)
    (D := 529/4) (E := 529) (by norm_num) (by norm_num)
    head_at_23 head_double_23 (by norm_num) (by norm_num)

theorem beta_lt_8220_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 25) : ρ.re < 8220/10000 := by
  exact beta_of_heads hz hl hu (euler_gain_seven_pairs ρ.im)
    (m := 24) (n := 48) (by decide) (by decide)
    (D := 625/4) (E := 625) (by norm_num) (by norm_num)
    head_at_25 head_double_25 (by norm_num) (by norm_num)

theorem beta_lt_8765_10000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 30) : ρ.re < 8765/10000 := by
  exact beta_of_heads hz hl hu (euler_gain_seven_pairs ρ.im)
    (m := 16) (n := 32) (by decide) (by decide)
    (D := 900/4) (E := 900) (by norm_num) (by norm_num)
    head_at_30 head_double_30 (by norm_num) (by norm_num)

/-- A local zero-free bound from both reflected denominators. -/
theorem beta_lt_437_500 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 26) : ρ.re < 437/500 := by
  by_contra! hr
  let t := ρ.im
  have h₀ := point_upper 0 (psi_line 0 3 (by decide) (by norm_num) head_three) (B := 3) (by
    rw [one_div,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,test_re,test_im]
    norm_num)
  have h₁ := point_upper t (psi_line t 13 (by decide) (by unfold t; nlinarith) head_thirteen)
    (pole_high hl)
  have h₂ := point_upper (2*t) (psi_line (2*t) 26 (by decide) (by unfold t; nlinarith)
    head_twentySix) (pole_high (by unfold t; linarith))
  have h₃ := re_logDeriv_xi_pos (s := eulerTestPoint 0) (by rw [test_re]; norm_num)
  have h₄ := re_logDeriv_xi_pos (s := eulerTestPoint (2*t)) (by rw [test_re]; norm_num)
  have h₅ : 1/(4/3 - ρ.re) + 1/(4/3 - (1-ρ.re)) ≤ (logDeriv xi (eulerTestPoint t)).re :=
    xi_pair hz (by linarith)
  have h₆ := zeta_three_four t
  have h₇ : 4 * (1/(4/3 - ρ.re) + 1/(4/3 - (1-ρ.re))) ≤ 1217/100 - 21/128 :=
    by linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  have hp : 0 < 4/3 - ρ.re := by linarith [hz.2.2]
  have hp' : 0 < 4/3 - (1-ρ.re) := by linarith
  have combine (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      1/a + 1/b = (b+a)/(a*b) := by
    field_simp
  rw [combine _ _ hp hp', ← mul_div_assoc, div_le_iff₀ (mul_pos hp hp')] at h₇
  nlinarith only [h₇, hr, sq_nonneg (ρ.re - 437/500)]

theorem beta_lt_177_200 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 26) : ρ.re < 177/200 :=
  (beta_lt_437_500 hz hl hu).trans (by norm_num)

theorem beta_lt_1943_2000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 47 / 2) : ρ.re < 1943/2000 :=
  (beta_lt_177_200 hz hl (by linarith)).trans (by norm_num)

theorem beta_lt_499_500 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 23) : ρ.re < 499/500 :=
  (beta_lt_1943_2000 hz hl (by linarith)).trans (by norm_num)

set_option maxHeartbeats 1000000 in
-- Eleven height ranges require separate nonlinear rate comparisons.
theorem rate_neg_through_618 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 618)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 := by
  obtain ⟨hz',hi,_⟩ := mem_cutoff.mp hz
  by_cases ht : z.im ≤ 22467/1000
  · have h := (simple_critical_through_22467_div_1000 ⟨z,hz'⟩
      (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact ht)).2
    change z.re = 1/2 at h
    exact (rate_lt hj hz).trans_eq (sub_eq_zero.mpr h)
  have hj' : 0 < j := by omega
  have hju : (j:ℝ) ≤ 618 := by exact_mod_cast hu
  have hpos : 0 ≤ 4 * (j:ℝ) := by positivity
  unfold rate
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity : 0 < 4 * (j:ℝ))]
  by_cases hm23 : z.im ≤ 594/25
  · have hb := beta_lt_6670_10000 hz' (by linarith) hm23
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22467/1000) (le_of_not_ge ht) 2]
  by_cases hm24 : z.im ≤ 97/4
  · have hb := beta_lt_7276_10000 hz' (by linarith) hm24
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 594/25) (le_of_not_ge hm23) 2]
  by_cases hm249 : z.im ≤ 249/10
  · have hb := beta_lt_7374_10000 hz' (by linarith) hm249
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 97/4) (le_of_not_ge hm24) 2]
  by_cases hm25 : z.im ≤ 25
  · have hb := beta_lt_7451_10000 hz' (by linarith) hm25
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 249/10) (le_of_not_ge hm249) 2]
  by_cases hm253 : z.im ≤ 253/10
  · have hb := beta_lt_7513_10000 hz' (by linarith) hm253
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 25) (le_of_not_ge hm25) 2]
  by_cases hm259 : z.im ≤ 259/10
  · have hb := beta_lt_7587_10000 hz' (by linarith) hm259
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 253/10) (le_of_not_ge hm253) 2]
  by_cases hm28 : z.im ≤ 28
  · have hb := beta_lt_7282_from_259 hz' (by linarith) hm28
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 259/10) (le_of_not_ge hm259) 2]
  by_cases hm29 : z.im ≤ 29
  · have hb := beta_lt_7997_10000 hz' (by linarith) hm29
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28) (le_of_not_ge hm28) 2]
  by_cases hm30 : z.im ≤ 30
  · have hb := beta_lt_8300_10000 hz' (by linarith) hm30
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 29) (le_of_not_ge hm29) 2]
  by_cases hm36 : z.im ≤ 36
  · have hb := beta_lt_8621_10000 hz' (by linarith) hm36
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 30) (le_of_not_ge hm30) 2]
  nlinarith only [hju,mul_le_mul_of_nonneg_left hz'.2.2.le hpos,
    pow_le_pow_left₀ hz'.2.1.le hz'.2.2.le 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 36) (le_of_not_ge hm36) 2]

theorem rate_neg_through_615 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 615)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_618 hj (by omega) hz

theorem rate_neg_through_601 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 601)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_615 hj (by omega) hz

theorem rate_neg_through_577 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 577)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_601 hj (by omega) hz

theorem rate_neg_through_562 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 562)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_577 hj (by omega) hz

theorem rate_neg_through_533 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 533)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_562 hj (by omega) hz

theorem rate_neg_through_511 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 511)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_533 hj (by omega) hz

theorem rate_neg_through_449 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 449)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_511 hj (by omega) hz

theorem rate_neg_through_410 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 410)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_449 hj (by omega) hz

theorem rate_neg_through_337 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 337)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_410 hj (by omega) hz

theorem rate_neg_through_327 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 327)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_337 hj (by omega) hz

theorem rate_neg_through_267 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 267)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_327 hj (by omega) hz

theorem rate_253_neg {z : ℂ} (hz : z ∈ modes 253) : rate 253 z < 0 :=
  rate_neg_through_267 (by decide) (by decide) hz

theorem prime_band_through_618 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 618 → |sampled runReading n - 1/2| < δ := by
  apply band_of_limits _ hδ
  intro i hi hu
  exact prime_limit_of_neg_rates hi (fun _ h => rate_neg_through_618 hi hu h)

theorem prime_band_through_615 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 615 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_618 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_601 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 601 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_615 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_577 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 577 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_601 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_562 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 562 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_577 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_533 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 533 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_562 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_511 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 511 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_533 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_449 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 449 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_511 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_410 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 410 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_449 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_337 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 337 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_410 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_327 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 327 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_337 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_267 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 267 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_327 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_253 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 253 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_267 hδ] with n hn
  exact fun h => hn (by omega)

/-- Through index 333 the reserve is at most twelve. Allow a spare binary digit. -/
theorem edge_reserved_probe_through_333 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j < e) (hu : e ≤ 334) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe j (reservedBudget j)) := by
  have ht : 2 * (reservedBudget j - 1) + 1 < 2^5 := by
    unfold reservedBudget
    omega
  have hidx : runIndex (j-4) (reservedBudget j - 1) < 2^e := by
    unfold runIndex
    refine (Nat.mul_lt_mul_of_pos_left ht (show 0 < (2:ℕ)^(j-4) by positivity)).trans_le ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hstride : 2 ^ runIndex (j-4) (reservedBudget j - 1) ≤ q - 1 := by
    have hlt : 2 ^ runIndex (j-4) (reservedBudget j - 1) < q := by
      rw [hq]
      exact pow_lt_pow_right₀ (by decide) hidx
    omega
  obtain ⟨A,hA⟩ := edge_thin_blocks (by omega : 1 ≤ e) hq hC (by
    filter_upwards [prime_band_through_337 (half_pos hC)] with n hn
    exact fun h => hn (by omega))
  have hp : 1 < q := by rw [hq]; exact one_lt_pow₀ (by decide) (by positivity)
  intro N
  let a := q^(N+1) * (2*A) + 1
  have ha : 2*A ≤ q^(N+1) * (2*A) :=
    le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ hp.le)
  let L := thinLength q (N+1)
  have hc : (q-1) * runCount (edgeRise C 0) a L + (N+1) ≤ L :=
    hA A (N+1) (by omega)
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hh : runCount (edgeRise C 0) a L * 2 ^ runIndex (j-4) (reservedBudget j - 1) ≤ L := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hstride).trans (by omega)
  refine ⟨a,L,by omega,?_⟩
  rw [runFraction,edgeProbe,div_le_div_iff₀ hl (by positivity),one_mul]
  exact_mod_cast hh

theorem edge_reserved_probe_through_323 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j < e) (hu : e ≤ 324) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe j (reservedBudget j)) :=
  edge_reserved_probe_through_333 hj hje (by omega) hq hC

theorem edge_reserved_probe_through_264 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j ≤ e) (hu : e ≤ 264) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe j (reservedBudget j)) :=
  edge_reserved_probe_through_323 (e := e+1) (q := q^2) hj
    (by omega) (by omega) (by rw [hq,Nat.pow_succ 2 e,pow_mul]) hC

theorem edge_reserved_probe_250 {e q : ℕ} (he : e = 250) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe 250 (reservedBudget 250)) := by
  exact edge_reserved_probe_through_264 (by decide) (by omega) (by omega) hq hC

/-- One late cutoff works for all lengths and all injective destination maps.
The second bound retains the exact one-position boundary count. -/
theorem prime_matched_rises_through_615 {e q : ℕ} (he : e ≤ 615) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ a : ℕ in atTop, ∀ L M k : ℕ, L ≤ M → M ≤ q^k →
      ∀ τ : ℕ → ℕ, Function.Injective τ →
      (∀ n, a+1 ≤ n → n < a+1+L → a+1 ≤ τ n ∧ τ n < a+1+M) →
      let R := runCount (fun n => C ≤ sampled runReading (τ n) - sampled runReading n) (a+1) L
      (q-1)*R ≤ M + (q-1)*(k+1) ∧
      (M = q^k → (q-1)*R + 1 ≤
        M + (q-1)*runCount (fun n => 3+e < runSlope n) (a/q^k+1) 1) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (prime_band_through_618 (half_pos hC))
  filter_upwards [eventually_ge_atTop A] with a ha
  intro L M k hL hM τ hi ht
  have hb : ∀ n, a+1 ≤ n → n < a+1+M → ¬ (3+e < runSlope n) →
      |sampled runReading n - 1/2| < C/2 := by
    intro n hn _ hs
    exact hA n (by omega) (by omega)
  have h := Nat.mul_le_mul_left (q-1)
    (matched_rise_count_le (f := sampled runReading) (c := 1/2)
      (P := fun n => 3+e < runSlope n) hC hL hb hi ht)
  refine ⟨h.trans (largeSlope_count_upper hq a M k hM), ?_⟩
  intro hpow
  subst M
  exact (show _ + 1 ≤ _ + 1 from Nat.succ_le_succ h).trans_eq (largeSlope_count_power hq a k)

/-- On a translated block of q^k readings the exceptional endpoints
cost at most the geometric sum plus a single boundary position. -/
theorem prime_rise_power_through_615 {e q : ℕ} (he : e ≤ 615) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ a : ℕ in atTop, ∀ L k : ℕ, L+1 = q^k →
      (q-1)*runCount (fun n => C ≤ runDifference 1 (sampled runReading) n) (a+1) L + 1 ≤
        q^k + (q-1)*runCount (fun n => 3+e < runSlope n) (a/q^k+1) 1 := by
  filter_upwards [prime_matched_rises_through_615 he hq hC] with a ha
  intro L k hL
  exact (ha L (q^k) k (by omega) le_rfl (fun n => n+1) (by intro m n h; exact Nat.succ.inj h)
    (by intro n hn hu; omega)).2 rfl

/-- In every sufficiently late search interval of length 4q, a window of
q consecutive readings has all q-1 upward steps strictly below C. -/
theorem prime_rise_window_through_615 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 615)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C := by
  apply prime_rise_window_of_band he hq hC
  filter_upwards [prime_band_through_618 (half_pos hC)] with n hn
  exact fun h => hn (by omega)

theorem prime_rise_window_through_612 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 612)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_615 he (by omega) hq hC

theorem prime_rise_window_through_598 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 598)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_612 he (by omega) hq hC

theorem prime_rise_window_through_574 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 574)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_598 he (by omega) hq hC

theorem prime_rise_window_through_559 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 559)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_574 he (by omega) hq hC

theorem prime_rise_window_through_530 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 530)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_559 he (by omega) hq hC

theorem prime_rise_window_through_508 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 508)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_530 he (by omega) hq hC

theorem prime_rise_window_through_446 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 446)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_508 he (by omega) hq hC

theorem prime_rise_window_through_407 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 407)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_446 he (by omega) hq hC

theorem prime_rise_window_through_334 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 334)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_407 he (by omega) hq hC

theorem prime_rise_window_through_324 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 324)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C :=
  prime_rise_window_through_334 he (by omega) hq hC

theorem prime_rise_window_through_264 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 264)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C := by
  exact prime_rise_window_through_324 he (by omega) hq hC

#print axioms euler_prime_square_nonneg_cos
#print axioms euler_gain_on_bands
#print axioms beta_lt_734_1000
#print axioms beta_lt_756_1000
#print axioms euler_gain_thirteen_band
#print axioms beta_lt_779_1000
#print axioms beta_lt_787_1000
#print axioms beta_lt_830_1000
#print axioms beta_lt_940_1000
#print axioms beta_lt_7442_10000
#print axioms beta_lt_7756_10000
#print axioms beta_lt_7999_10000
#print axioms beta_lt_8471_10000
#print axioms beta_lt_8980_10000
#print axioms euler_prime_square_cos_floor
#print axioms euler_gain_three_inner
#print axioms euler_gain_thirteen_inner
#print axioms beta_lt_6670_10000
#print axioms beta_lt_7535_10000
#print axioms beta_lt_7775_10000
#print axioms beta_lt_8881_10000
#print axioms cos_two_crossing
#print axioms euler_gain_crossing
#print axioms euler_gain_two_inner
#print axioms beta_lt_7451_10000
#print axioms beta_lt_7658_10000
#print axioms beta_lt_7282_10000
#print axioms beta_lt_8195_10000
#print axioms rate_neg_through_577
#print axioms prime_band_through_577
#print axioms prime_rise_window_through_574
#print axioms rate_neg_through_562
#print axioms prime_band_through_562
#print axioms prime_rise_window_through_559
#print axioms rate_neg_through_533
#print axioms prime_band_through_533
#print axioms prime_rise_window_through_530
#print axioms rate_neg_through_511
#print axioms prime_band_through_511
#print axioms prime_rise_window_through_508
#print axioms pair_quartic_identity
#print axioms euler_prime_square_eq
#print axioms euler_prime_square_lower
#print axioms euler_gain_seven_pairs
#print axioms beta_lt_7760_10000
#print axioms beta_lt_7938_10000
#print axioms beta_lt_8390_10000
#print axioms beta_lt_8560_10000
#print axioms rate_neg_through_449
#print axioms prime_band_through_449
#print axioms prime_rise_window_through_446
#print axioms gamma_log_pi_lower
#print axioms beta_lt_8068_10000
#print axioms beta_lt_8220_10000
#print axioms beta_lt_8765_10000
#print axioms rate_neg_through_410
#print axioms prime_band_through_410
#print axioms prime_rise_window_through_407
#print axioms finite_weighted_euler_gain
#print axioms finite_euler_gain
#print axioms euler_gain_two_four
#print axioms beta_lt_437_500
#print axioms rate_neg_through_337
#print axioms prime_band_through_337
#print axioms edge_reserved_probe_through_333
#print axioms prime_rise_window_through_334
#print axioms prime_rise_window_through_324
#print axioms beta_lt_177_200
#print axioms rate_neg_through_327
#print axioms prime_band_through_327
#print axioms edge_reserved_probe_through_323
#print axioms prime_rise_window_through_264
#print axioms beta_lt_1943_2000
#print axioms rate_neg_through_267
#print axioms prime_band_through_267
#print axioms edge_reserved_probe_through_264
#print axioms beta_lt_499_500
#print axioms rate_253_neg
#print axioms prime_band_through_253
#print axioms edge_reserved_probe_250
#print axioms euler_power_cos_floor
#print axioms euler_gain_pow3_two
#print axioms euler_gain_pow4_two
#print axioms beta_lt_7332_10000
#print axioms beta_lt_7431_10000
#print axioms beta_lt_7575_10000
#print axioms beta_lt_8695_10000
#print axioms rate_neg_through_601
#print axioms prime_band_through_601
#print axioms prime_rise_window_through_598
#print axioms digamma_midpoint_step
#print axioms beta_lt_7276_10000
#print axioms beta_lt_7387_10000
#print axioms beta_lt_7513_10000
#print axioms beta_lt_7598_10000
#print axioms beta_lt_7997_10000
#print axioms beta_lt_8300_10000
#print axioms beta_lt_8621_10000
#print axioms rate_neg_through_615
#print axioms prime_band_through_615
#print axioms prime_rise_window_through_612
#print axioms euler_gain_two_from_259
#print axioms beta_lt_7374_10000
#print axioms beta_lt_7587_10000
#print axioms beta_lt_7282_from_259
#print axioms rate_neg_through_618
#print axioms prime_band_through_618
#print axioms prime_matched_rises_through_615
#print axioms prime_rise_power_through_615
#print axioms prime_rise_window_through_615
end RiemannResearch.Analysis.PrimeRuns
