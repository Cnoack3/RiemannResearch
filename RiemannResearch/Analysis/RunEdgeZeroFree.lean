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
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A local zero-free bound for the constant jump threshold

Use the classical de la Vallée Poussin polynomial on the line 7/6.
The numerical estimates below use the digamma series and the positive
logarithmic derivative formula for xi, keeping the reflected zero as well.
Only the interval [22,47/2] is needed.
-/

noncomputable section
open Filter Zeta23 Zeta23.XiPrime
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

private theorem inv_real_nonneg {z : ℂ} (h : 0 < z.re) : 0 ≤ (1/z).re := by
  rw [one_div,Complex.inv_re]
  exact div_nonneg h.le (Complex.normSq_nonneg _)

private def psiTerm (z : ℂ) (n : ℕ) := 1 / ((n:ℂ)+1) - 1 / (z+n+1)

private theorem psi_head {z : ℂ} (hp : 0 < z.re) (N : ℕ) :
    (∑ n ∈ Finset.range N, psiTerm z n).re ≤
    ∑ n ∈ Finset.range N, 1 / ((n:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Complex.add_re]
    apply add_le_add ih
    have h := inv_real_nonneg (z := z+N+1) (by simp <;> positivity)
    have he : 1/((N:ℂ)+1) = ((1/((N:ℝ)+1) : ℝ) : ℂ) := by push_cast; rfl
    unfold psiTerm
    rw [Complex.sub_re,he,Complex.ofReal_re]
    exact sub_le_self _ h

/-- After the first m terms the comparison B/k - B/(k+1) telescopes. -/
private theorem psi_bound {z : ℂ} (hx : z.re = 7/12) (m : ℕ) {A B R : ℝ}
    (hn : ‖z‖ ≤ A) (hab : A ≤ B) (hcut : A * (m+2) ≤ B * (m+1))
    (hhead : (∑ n ∈ Finset.range m, psiTerm z n).re + B / (m+1) ≤ R) :
    (Complex.digamma z).re + Real.eulerMascheroniConstant + (1/z).re ≤ R := by
  have hp : 0 < z.re := by linarith
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨m,hm⟩
    have hr := congrArg Complex.re hm
    rw [Complex.intCast_re,hx] at hr
    have h₁ : (0:ℤ) < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
    have h₂ : m < (1:ℤ) := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    omega
  have ha := (norm_nonneg z).trans hn
  have hb := ha.trans hab
  have tail (n : ℕ) (h : m ≤ n) :
      (psiTerm z n).re ≤ B/((n:ℝ)+1) - B/((n:ℝ)+1+1) := by
    let k : ℝ := n+1
    have hk : (m:ℝ)+1 ≤ k := add_le_add (by exact_mod_cast h) le_rfl
    have hk' : 0 < k := by unfold k; positivity
    have hcomp : A * (k+1) ≤ B * k := by
      nlinarith only [hcut,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hk)]
    have hc : k ≤ ‖z+k‖ :=
      le_trans (by simp <;> linarith : k ≤ (z+k).re) (Complex.re_le_norm _)
    have hne : z+(k:ℂ) ≠ 0 := norm_pos_iff.mp (hk'.trans_le hc)
    have he : psiTerm z n = z / ((k:ℂ)*(z+k)) := by
      have h₀ : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
      have h₁ : ((n:ℂ)+1) = k := by simp [k]
      unfold psiTerm
      rw [add_assoc,h₁]
      field_simp
      <;> ring
    apply (Complex.re_le_norm _).trans
    rw [he,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk']
    refine (div_le_div_of_nonneg_right hn (mul_nonneg hk'.le (norm_nonneg _))).trans ?_
    refine (div_le_div_of_nonneg_left ha (mul_pos hk' hk')
      (mul_le_mul_of_nonneg_left hc hk'.le)).trans ?_
    change A / (k*k) ≤ B/k - B/(k+1)
    field_simp
    <;> nlinarith only [hcomp,mul_le_mul_of_nonneg_left hcomp hk'.le]
  have bound (N : ℕ) (h : m ≤ N) :
      (∑ n ∈ Finset.range N, psiTerm z n).re + B/((N:ℝ)+1) ≤ R := by
    induction N, h using Nat.le_induction with
    | base => exact hhead
    | succ n hn ih =>
      rw [Finset.sum_range_succ,Complex.add_re,Nat.cast_succ]
      linarith only [tail n hn,ih]
  have ht := (DigammaSeries.hasSum_digamma_series hz).tendsto_sum_nat
  have hm : (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1/z).re ≤ R := by
    apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
    filter_upwards [eventually_ge_atTop m] with n hn'
    exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ B/((n:ℝ)+1))).trans (bound n hn')
  rw [Complex.add_re,Complex.add_re,Complex.ofReal_re] at hm
  exact hm

private def testPoint (t : ℝ) : ℂ := ((7/6:ℝ) : ℂ) + t * Complex.I

@[simp] private theorem test_re (t : ℝ) : (testPoint t).re = 7/6 := by simp [testPoint]
@[simp] private theorem test_im (t : ℝ) : (testPoint t).im = t := by simp [testPoint]

/-- Cancel the simple pole of the digamma series before estimating. -/
private theorem point_upper (t : ℝ) {B R : ℝ}
    (hψ : (Complex.digamma (testPoint t/2)).re + Real.eulerMascheroniConstant +
      (1/(testPoint t/2)).re ≤ R)
    (hB : (1/(testPoint t-1)).re ≤ B) :
    (logDeriv xi (testPoint t)).re ≤ (R-3/2)/2+B+(logDeriv riemannZeta (testPoint t)).re := by
  let s := testPoint t
  have hr : s.re = 7/6 := test_re t
  have hs : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun he => by rw [he,Complex.one_re] at hs; exact lt_irrefl _ hs
  have hπ : 1 < Real.log Real.pi :=
    (Real.lt_log_iff_exp_lt Real.pi_pos).mpr (by linarith [Real.exp_one_lt_d9,Real.pi_gt_three])
  have he : (1/(testPoint t/2) : ℂ) = 1/s + 1/s := by
    unfold s
    rw [div_div_eq_mul_div]
    ring
  rw [he,Complex.add_re] at hψ
  change (logDeriv xi s).re ≤ (R-3/2)/2+B+(logDeriv riemannZeta s).re
  rw [logDeriv_xi_eq (by linarith) hs1 (riemannZeta_ne_zero_of_one_le_re hs.le),
    Lfn_eq_digamma (by linarith)]
  rw [show -(Real.log Real.pi : ℂ)/2 = ((-Real.log Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
  linarith only [hψ,hB,hπ,Real.one_half_lt_eulerMascheroniConstant]

private theorem psi_real :
    (Complex.digamma (testPoint 0/2)).re + Real.eulerMascheroniConstant +
      (1/(testPoint 0/2)).re ≤ 41/50 := by
  have he : testPoint 0 / 2 = ((7/12 : ℝ) : ℂ) := by
    simp [testPoint]
    <;> ring
  rw [he]
  apply psi_bound (by rw [Complex.ofReal_re]) 1 (A := 7/12) (B := 7/8)
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 7/12)]
  · norm_num
  · norm_num
  · rw [Finset.sum_range_one]
    norm_num [psiTerm,one_div,Complex.inv_re,Complex.normSq_apply]

private theorem psi_high (u : ℝ) (m : ℕ) {H : ℝ}
    (hn : (7/6:ℝ)^2 + u^2 ≤ (2 * (m:ℝ))^2)
    (hh : ∑ n ∈ Finset.range m, 1 / ((n:ℝ)+1) ≤ H) :
    (Complex.digamma (testPoint u/2)).re + Real.eulerMascheroniConstant +
      (1/(testPoint u/2)).re ≤ H+1 := by
  have hx : (testPoint u/2).re = 7/12 := by simp <;> norm_num
  apply psi_bound hx m (A := m) (B := m+1)
  · have h : ‖testPoint u‖ ^ 2 ≤ (2 * (m:ℝ))^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,test_re,test_im]
      simpa only [sq] using hn
    rw [norm_div,Complex.norm_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · linarith
  · nlinarith
  · rw [div_self (by positivity : (m:ℝ)+1 ≠ 0)]
    exact add_le_add ((psi_head (z := testPoint u/2) (by rw [hx]; norm_num) m).trans hh) le_rfl

private theorem pole_high {u : ℝ} (hu : 22 ≤ u) :
    (1/(testPoint u-1)).re ≤ 1/100 := by
  rw [one_div,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,test_re,test_im]
  rw [div_le_iff₀ (by nlinarith [sq_nonneg u])]
  nlinarith

private def vm (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)

private theorem term_cos (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (LSeries.term vm (testPoint t) n).re =
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ)^(-(7/6:ℝ)) *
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
        (Real.rpow_nonneg (Nat.cast_nonneg n) (-(7/6:ℝ))))
        (sq_nonneg (1 + Real.cos (t * Real.log n)))
      nlinarith only [ih,hpos]
  have h := ge_of_tendsto (((ht 0).const_mul 3).add ((ht t).const_mul 4) |>.add (ht (2*t)))
    (Eventually.of_forall hN)
  linarith only [h]

private theorem xi_atom {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    1 / (7/6 - ρ.re) ≤ (zeroMult ρ : ℝ) *
    (((testPoint ρ.im).re - ρ.re) / Complex.normSq (testPoint ρ.im - ρ)) := by
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,test_re,test_im,sub_self,
    mul_zero,add_zero]
  have hp : 0 < 7/6 - ρ.re := by linarith [hz.2.2]
  have hm : (1:ℝ) ≤ zeroMult ρ := by exact_mod_cast zetaSeam.one_le_mult ρ hz
  generalize 7/6 - ρ.re = x at hp ⊢
  rw [show x / (x*x) = 1/x by field_simp]
  exact le_mul_of_one_le_left (by positivity) hm

/-- Keep the horizontal partner in the positive sum at exactly the same ordinate. -/
private theorem xi_pair {ρ : ℂ} (hz : IsNontrivialZero ρ) (hr : 1/2 < ρ.re) :
    1 / (7/6 - ρ.re) + 6/7 ≤ (logDeriv xi (testPoint ρ.im)).re := by
  classical
  let s := testPoint ρ.im
  have hs : 1 < s.re := by rw [show s.re = 7/6 from test_re _]; norm_num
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
  refine le_trans ?_ h
  rw [le_div_iff₀ (by linarith [hz'.2.2])]
  linarith [hz'.2.1]

/-- Local zero-free rectangle, independent of any critical-line assumption. -/
theorem beta_lt_1943_2000 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 47/2) : ρ.re < 1943/2000 := by
  by_cases hr : ρ.re ≤ 1/2
  · linarith
  let t := ρ.im
  have h₀ := point_upper 0 psi_real (B := 6) (by
    rw [one_div,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,test_re,test_im]
    norm_num)
  have h₁ := point_upper t (psi_high t 12 (H := 311/100)
    (by unfold t; norm_num; nlinarith) (by norm_num [Finset.sum_range_succ])) (pole_high hl)
  have h₂ := point_upper (2*t) (psi_high (2*t) 24 (H := 378/100)
    (by unfold t; norm_num; nlinarith) (by norm_num [Finset.sum_range_succ]))
    (pole_high (by unfold t; linarith))
  have h₃ := re_logDeriv_xi_pos (s := testPoint 0) (by rw [test_re]; norm_num)
  have h₄ := re_logDeriv_xi_pos (s := testPoint (2*t)) (by rw [test_re]; norm_num)
  have h₅ : 1/(7/6 - ρ.re) + 6/7 ≤ (logDeriv xi (testPoint t)).re :=
    xi_pair hz (lt_of_not_ge hr)
  have h₆ := zeta_three_four t
  have h₇ : 4 * (1/(7/6 - ρ.re)) ≤ 2389/100 - 24/7 :=
    by linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  have hp : 0 < 7/6 - ρ.re := by linarith [hz.2.2]
  rw [← mul_div_assoc,div_le_iff₀ hp] at h₇
  linarith only [h₇]

theorem beta_lt_499_500 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 23) : ρ.re < 499/500 :=
  (beta_lt_1943_2000 hz hl (by linarith)).trans (by norm_num)

theorem rate_neg_through_267 {j : ℕ} (hj : 4 ≤ j) (hu : j ≤ 267)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < 0 := by
  obtain ⟨hz',hi,_⟩ := mem_cutoff.mp hz
  by_cases ht : z.im ≤ 22467/1000
  · have h := (simple_critical_through_22467_div_1000 ⟨z,hz'⟩
      (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact ht)).2
    change z.re = 1/2 at h
    exact (rate_lt hj hz).trans_eq (sub_eq_zero.mpr h)
  have hj' : 0 < j := by omega
  have hju : (j:ℝ) ≤ 267 := by exact_mod_cast hu
  have hpos : 0 ≤ 4 * (j:ℝ) := by positivity
  unfold rate
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity : 0 < 4 * (j:ℝ))]
  by_cases hm : z.im ≤ 47/2
  · have hb := beta_lt_1943_2000 hz' (by linarith) hm
    nlinarith only [hju,mul_le_mul_of_nonneg_left hb.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hb.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22467/1000) (le_of_not_ge ht) 2]
  · nlinarith only [hju,mul_le_mul_of_nonneg_left hz'.2.2.le hpos,
      pow_le_pow_left₀ hz'.2.1.le hz'.2.2.le 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47/2) (le_of_not_ge hm) 2]

theorem rate_253_neg {z : ℂ} (hz : z ∈ modes 253) : rate 253 z < 0 :=
  rate_neg_through_267 (by decide) (by decide) hz

theorem prime_band_through_267 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 267 → |sampled runReading n - 1/2| < δ := by
  apply band_of_limits _ hδ
  intro i hi hu
  exact prime_limit_of_neg_rates hi (fun _ h => rate_neg_through_267 hi hu h)

theorem prime_band_through_253 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 253 → |sampled runReading n - 1/2| < δ := by
  filter_upwards [prime_band_through_267 hδ] with n hn
  exact fun h => hn (by omega)

/-- Constant threshold, with an explicit finite deficit. -/
theorem edge_reserved_probe_through_264 {e q j : ℕ} (hj : 5 ≤ j)
    (hje : j ≤ e) (hu : e ≤ 264) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe j (reservedBudget j)) := by
  have ht : 2 * (reservedBudget j - 1) + 1 < 2^4 := by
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
    filter_upwards [prime_band_through_267 (half_pos hC)] with n hn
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

theorem edge_reserved_probe_250 {e q : ℕ} (he : e = 250) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe 250 (reservedBudget 250)) := by
  exact edge_reserved_probe_through_264 (by decide) (by omega) (by omega) hq hC

/-- In every sufficiently late search interval of length 4q, a window of
q consecutive readings has all q-1 upward steps strictly below C. -/
theorem prime_rise_window_through_264 {e q : ℕ} (he : 2 ≤ e) (hu : e ≤ 264)
    (hq : q = 2 ^ (2 ^ e)) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, N ≤ a ∧ a < N + 4*q ∧ ∀ n : ℕ, a ≤ n → n + 1 < a + q →
      runDifference 1 (sampled runReading) n < C := by
  apply prime_rise_window_of_band he hq hC
  filter_upwards [prime_band_through_267 (half_pos hC)] with n hn
  exact fun h => hn (by omega)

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
