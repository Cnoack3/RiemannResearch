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
import Mathlib.Analysis.Real.Pi.Bounds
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
Only the interval [22,26] is needed.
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
  (2/3) / n + D / (2*(n:ℝ)^2)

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

/-- A rational telescoping majorant, used only after the finite head. -/
private theorem psi_tail_step {D : ℝ} (hD : 0 ≤ D) {n : ℕ} (hn : 0 < n) :
    psiSlice D n ≤ psiTail D n - psiTail D (n+1) := by
  unfold psiSlice psiTail
  rw [Nat.cast_succ]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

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

private def testPoint (t : ℝ) : ℂ := ((4/3:ℝ) : ℂ) + t * Complex.I

@[simp] private theorem test_re (t : ℝ) : (testPoint t).re = 4/3 := by simp [testPoint]
@[simp] private theorem test_im (t : ℝ) : (testPoint t).im = t := by simp [testPoint]

/-- Compare log 23 with log π + 2 before bounding the Euler constant. -/
private theorem gamma_log_pi_lower :
    169/100 < Real.eulerMascheroniConstant + Real.log Real.pi := by
  have he : (271:ℝ)/100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (314:ℝ)/100 < Real.pi := by linarith [Real.pi_gt_d2]
  have hlog : Real.log 23 < Real.log Real.pi + 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num),Real.exp_add,Real.exp_log Real.pi_pos,
      show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    exact lt_of_lt_of_le (by norm_num : (23:ℝ) < 314/100 * (271/100 * (271/100)))
      (mul_le_mul hp.le (mul_le_mul he.le he.le (by norm_num) (Real.exp_pos _).le)
        (by norm_num) Real.pi_pos.le)
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 22
  have hs : Real.eulerMascheroniSeq 22 = 19093197/5173168 - Real.log 23 := by
    rw [Real.eulerMascheroniSeq]
    norm_num
  linarith only [h,hs,hlog]

/-- Cancel the simple pole of the digamma series before estimating. -/
private theorem point_upper (t : ℝ) {B R : ℝ}
    (hψ : (Complex.digamma (testPoint t / 2)).re + Real.eulerMascheroniConstant +
      (1 / (testPoint t / 2)).re ≤ R)
    (hB : (1 / (testPoint t - 1)).re ≤ B) :
    (logDeriv xi (testPoint t)).re ≤ (R-169/100)/2+B+(logDeriv riemannZeta (testPoint t)).re := by
  let s := testPoint t
  have hr : s.re = 4/3 := test_re t
  have hs : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun he => by rw [he,Complex.one_re] at hs; exact lt_irrefl _ hs
  have he : (1 / (testPoint t / 2) : ℂ) = 1/s + 1/s := by
    unfold s
    rw [div_div_eq_mul_div]
    ring
  rw [he,Complex.add_re] at hψ
  change (logDeriv xi s).re ≤ (R-169/100)/2+B+(logDeriv riemannZeta s).re
  rw [logDeriv_xi_eq (by linarith) hs1 (riemannZeta_ne_zero_of_one_le_re hs.le),
    Lfn_eq_digamma (by linarith)]
  rw [show -(Real.log Real.pi : ℂ)/2 = ((-Real.log Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
  linarith only [hψ,hB,gamma_log_pi_lower]

private theorem psi_line (u : ℝ) (m : ℕ) (hm : 0 < m) {D R : ℝ}
    (hy : (u / 2) ^ 2 ≤ D)
    (hhead : (∑ n ∈ Finset.range m, psiSlice D n) + psiTail D m ≤ R) :
    (Complex.digamma (testPoint u/2)).re + Real.eulerMascheroniConstant +
      (1 / (testPoint u/2)).re ≤ R := by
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

private theorem pole_high {u : ℝ} (hu : 22 ≤ u) :
    (1 / (testPoint u-1)).re ≤ 1/1000 := by
  rw [one_div,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,test_re,test_im]
  rw [div_le_iff₀ (by nlinarith [sq_nonneg u])]
  nlinarith

private def vm (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)

private theorem term_cos (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (LSeries.term vm (testPoint t) n).re =
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ)^(-(4/3:ℝ)) *
        Real.cos (t * Real.log n) := by
  rw [testPoint,LSeries_term_line vm _ _ hn,vm,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  simp [neg_mul]

private theorem zeta_three_four (t : ℝ) :
    3 * (logDeriv riemannZeta (testPoint 0)).re +
    4 * (logDeriv riemannZeta (testPoint t)).re +
    (logDeriv riemannZeta (testPoint (2*t))).re ≤ 0 := by
  let S := fun (u : ℝ) (N : ℕ) => (∑ n ∈ Finset.range N, LSeries.term vm (testPoint u) n).re
  have ht (u : ℝ) : Tendsto (S u) atTop (𝓝 (-(logDeriv riemannZeta (testPoint u)).re)) := by
    have hu : 1 < (testPoint u).re := by rw [test_re]; norm_num
    have h : Summable (LSeries.term vm (testPoint u)) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hu
    have he : HasSum (LSeries.term vm (testPoint u)) (-(logDeriv riemannZeta (testPoint u))) := by
      have heq : LSeries vm (testPoint u) = -(logDeriv riemannZeta (testPoint u)) := by
        unfold vm
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hu,
          logDeriv,Pi.div_apply]
        ring
      rw [← heq]
      exact h.hasSum
    rw [← Complex.neg_re]
    exact (Complex.continuous_re.tendsto _).comp he.tendsto_sum_nat
  have hN (N : ℕ) : 0 ≤ 3 * S 0 N + 4 * S t N + S (2*t) N := by
    induction N with
    | zero => simp [S]
    | succ n ih =>
      have he (u : ℝ) : S u (n+1) = S u n + (LSeries.term vm (testPoint u) n).re := by
        simp only [S,Finset.sum_range_succ,Complex.add_re]
      rw [he,he,he]
      by_cases hn : n = 0
      · subst n
        simpa [LSeries.term_zero] using ih
      rw [term_cos _ hn,term_cos _ hn,term_cos _ hn,zero_mul,Real.cos_zero,
        mul_assoc 2 t,Real.cos_two_mul]
      have hΛ : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hpos := mul_nonneg (mul_nonneg hΛ
        (Real.rpow_nonneg (Nat.cast_nonneg n) (-(4/3:ℝ))))
        (sq_nonneg (1 + Real.cos (t * Real.log n)))
      nlinarith only [ih,hpos]
  have h := ge_of_tendsto (((ht 0).const_mul 3).add ((ht t).const_mul 4) |>.add (ht (2*t)))
    (Eventually.of_forall hN)
  linarith only [h]

private theorem xi_atom {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    1 / (4/3 - ρ.re) ≤ (zeroMult ρ : ℝ) *
    (((testPoint ρ.im).re - ρ.re) / Complex.normSq (testPoint ρ.im - ρ)) := by
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,test_re,test_im,sub_self,
    mul_zero,add_zero]
  have hp : 0 < 4/3 - ρ.re := by linarith [hz.2.2]
  have hm : (1:ℝ) ≤ zeroMult ρ := by exact_mod_cast zetaSeam.one_le_mult ρ hz
  generalize 4/3 - ρ.re = x at hp ⊢
  rw [show x / (x*x) = 1/x by field_simp]
  exact le_mul_of_one_le_left (by positivity) hm

/-- Keep the horizontal partner in the positive sum at exactly the same ordinate. -/
private theorem xi_pair {ρ : ℂ} (hz : IsNontrivialZero ρ) (hr : 1 / 2 < ρ.re) :
    1 / (4/3 - ρ.re) + 1 / (4/3 - (1 - ρ.re)) ≤ (logDeriv xi (testPoint ρ.im)).re := by
  classical
  let s := testPoint ρ.im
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

/-- A local zero-free bound from both reflected denominators. -/
theorem beta_lt_177_200 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 26) : ρ.re < 177/200 := by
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
  have h₃ := re_logDeriv_xi_pos (s := testPoint 0) (by rw [test_re]; norm_num)
  have h₄ := re_logDeriv_xi_pos (s := testPoint (2*t)) (by rw [test_re]; norm_num)
  have h₅ : 1/(4/3 - ρ.re) + 1/(4/3 - (1-ρ.re)) ≤ (logDeriv xi (testPoint t)).re :=
    xi_pair hz (by linarith)
  have h₆ := zeta_three_four t
  have h₇ : 4 * (1/(4/3 - ρ.re) + 1/(4/3 - (1-ρ.re))) ≤ 1217/100 :=
    by linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  have hp : 0 < 4/3 - ρ.re := by linarith [hz.2.2]
  have hp' : 0 < 4/3 - (1-ρ.re) := by linarith
  have combine (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      1/a + 1/b = (b+a)/(a*b) := by
    field_simp
    <;> ring
  rw [combine _ _ hp hp', ← mul_div_assoc, div_le_iff₀ (mul_pos hp hp')] at h₇
  nlinarith only [h₇, hr, sq_nonneg (ρ.re - 177/200)]

theorem beta_lt_1943_2000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 47 / 2) : ρ.re < 1943/2000 :=
  (beta_lt_177_200 hz hl (by linarith)).trans (by norm_num)

theorem beta_lt_499_500 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 23) : ρ.re < 499/500 :=
  (beta_lt_1943_2000 hz hl (by linarith)).trans (by norm_num)

theorem rate_neg_through_327 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 327)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 := by
  obtain ⟨hz',hi,_⟩ := mem_cutoff.mp hz
  by_cases ht : z.im ≤ 22467/1000
  · have h := (simple_critical_through_22467_div_1000 ⟨z,hz'⟩
      (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact ht)).2
    change z.re = 1/2 at h
    exact (rate_lt hj hz).trans_eq (sub_eq_zero.mpr h)
  have hj' : 0 < j := by omega
  have hju : (j:ℝ) ≤ 327 := by exact_mod_cast hu
  have hpos : 0 ≤ 4 * (j:ℝ) := by positivity
  unfold rate
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity : 0 < 4 * (j:ℝ))]
  by_cases hm : z.im ≤ 26
  · have hb := beta_lt_177_200 hz' (by linarith) hm
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22467/1000) (le_of_not_ge ht) 2]
  · nlinarith only [hju,mul_le_mul_of_nonneg_left hz'.2.2.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hz'.2.2.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 26) (le_of_not_ge hm) 2]

theorem rate_neg_through_267 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 267)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 :=
  rate_neg_through_327 hj (by omega) hz

theorem rate_253_neg {z : ℂ} (hz : z ∈ modes 253) : rate 253 z < 0 :=
  rate_neg_through_267 (by decide) (by decide) hz

theorem prime_band_through_327 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 327 → |sampled runReading n - 1/2| < δ := by
  apply band_of_limits _ hδ
  intro i hi hu
  exact prime_limit_of_neg_rates hi (fun _ h => rate_neg_through_327 hi hu h)

theorem prime_band_through_267 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 267 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_327 hδ] with n hn
  exact fun h => hn (by omega)

theorem prime_band_through_253 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 253 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_267 hδ] with n hn
  exact fun h => hn (by omega)

/-- Above index 272 the reserve can reach ten. Allow a spare binary digit. -/
theorem edge_reserved_probe_through_323 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j < e) (hu : e ≤ 324) (hq : q = 2 ^ (2 ^ e))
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
    filter_upwards [prime_band_through_327 (half_pos hC)] with n hn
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

theorem edge_reserved_probe_through_264 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j ≤ e) (hu : e ≤ 264) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe j (reservedBudget j)) :=
  edge_reserved_probe_through_323 (e := e+1) (q := q^2) hj
    (by omega) (by omega) (by rw [hq,Nat.pow_succ 2 e,pow_mul]) hC

theorem edge_reserved_probe_250 {e q : ℕ} (he : e = 250) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe 250 (reservedBudget 250)) := by
  exact edge_reserved_probe_through_264 (by decide) (by omega) (by omega) hq hC

/-- In every sufficiently late search interval of length 4q, a window of
q consecutive readings has all q-1 upward steps strictly below C. -/
theorem prime_rise_window_through_324 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 324)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C := by
  apply prime_rise_window_of_band he hq hC
  filter_upwards [prime_band_through_327 (half_pos hC)] with n hn
  exact fun h => hn (by omega)

theorem prime_rise_window_through_264 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 264)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C := by
  exact prime_rise_window_through_324 he (by omega) hq hC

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
end RiemannResearch.Analysis.PrimeRuns
