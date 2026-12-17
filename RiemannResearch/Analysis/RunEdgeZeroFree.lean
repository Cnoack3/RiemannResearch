import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.RunEdgeQuartet
import RiemannResearch.Analysis.RunEdgeStrip
import RiemannResearch.Analysis.RunEdgeSum
import RiemannResearch.Analysis.RunEdgeThin
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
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

Use the classical de la Vallée Poussin polynomial on the line 81/80.
The numerical estimates below use the digamma series and the positive
logarithmic derivative formula for xi. Only the interval [22,23] is needed.
-/

noncomputable section
open Filter Zeta23 Zeta23.XiPrime
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

private theorem inv_real_nonneg {z : ℂ} (h : 0 < z.re) : 0 ≤ (1/z).re := by
  rw [one_div,Complex.inv_re]
  exact div_nonneg h.le (Complex.normSq_nonneg _)

private theorem psi_six {z : ℂ} (hx : z.re = 81/160) (hn : ‖z‖ ≤ 24) :
    (Complex.digamma z).re ≤ 6 := by
  have hp : 0 < z.re := by linarith
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨m,hm⟩
    have hr := congrArg Complex.re hm
    rw [Complex.intCast_re,hx] at hr
    have h₁ : (0:ℤ) < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
    have h₂ : m < (1:ℤ) := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    omega
  let f := fun n : ℕ => 1 / ((n:ℂ)+1) - 1 / (z+n+1)
  have head (N : ℕ) : (∑ n ∈ Finset.range N, f n).re ≤
      ∑ n ∈ Finset.range N, 1 / ((n:ℝ)+1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Complex.add_re]
      apply add_le_add ih
      have h := inv_real_nonneg (z := z+N+1) (by simp <;> positivity)
      have he : 1/((N:ℂ)+1) = ((1/((N:ℝ)+1) : ℝ) : ℂ) := by push_cast; rfl
      unfold f
      rw [Complex.sub_re,he,Complex.ofReal_re]
      exact sub_le_self _ h
  have tail (n : ℕ) (h : 8 ≤ n) :
      (f n).re ≤ 27/((n:ℝ)+1) - 27/((n:ℝ)+1+1) := by
    let k : ℝ := n+1
    have hk : 9 ≤ k := by
      unfold k
      have : (8:ℝ) ≤ n := by exact_mod_cast h
      linarith
    have hk' : 0 < k := by linarith
    have hc : k ≤ ‖z+k‖ :=
      le_trans (by simp <;> linarith : k ≤ (z+k).re) (Complex.re_le_norm _)
    have hne : z+(k:ℂ) ≠ 0 := norm_pos_iff.mp (hk'.trans_le hc)
    have he : f n = z / ((k:ℂ)*(z+k)) := by
      have h₀ : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
      have h₁ : ((n:ℂ)+1) = k := by simp [k]
      unfold f
      rw [add_assoc,h₁]
      field_simp
      <;> ring
    apply (Complex.re_le_norm _).trans
    rw [he,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk']
    refine (div_le_div_of_nonneg_right hn (mul_nonneg hk'.le (norm_nonneg _))).trans ?_
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 24) (mul_pos hk' hk')
      (mul_le_mul_of_nonneg_left hc hk'.le)).trans ?_
    change 24 / (k*k) ≤ 27/k - 27/(k+1)
    field_simp
    <;> nlinarith
  have bound (N : ℕ) (h : 8 ≤ N) :
      (∑ n ∈ Finset.range N, f n).re + 27/((N:ℝ)+1) ≤ 6 := by
    induction N, h using Nat.le_induction with
    | base =>
      have ht := head 8
      norm_num [Finset.sum_range_succ] at ht ⊢
      linarith only [ht]
    | succ n hn ih =>
      rw [Finset.sum_range_succ,Complex.add_re,Nat.cast_succ]
      linarith only [tail n hn,ih]
  have ht := (DigammaSeries.hasSum_digamma_series hz).tendsto_sum_nat
  have hm : (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1/z).re ≤ 6 := by
    apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
    filter_upwards [eventually_ge_atTop (8:ℕ)] with n hn'
    exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 27/((n:ℝ)+1))).trans (bound n hn')
  rw [Complex.add_re,Complex.add_re,Complex.ofReal_re] at hm
  linarith only [hm,inv_real_nonneg hp,Real.one_half_lt_eulerMascheroniConstant]

private def testPoint (t : ℝ) : ℂ := ((81/80:ℝ) : ℂ) + t * Complex.I

@[simp] private theorem test_re (t : ℝ) : (testPoint t).re = 81/80 := by simp [testPoint]
@[simp] private theorem test_im (t : ℝ) : (testPoint t).im = t := by simp [testPoint]

private theorem point_upper (t : ℝ) (ht : |t| ≤ 46) {B : ℝ}
    (hB : 1 ≤ B * ‖testPoint t - 1‖) :
    (logDeriv xi (testPoint t)).re ≤ 4+B+(logDeriv riemannZeta (testPoint t)).re := by
  let s := testPoint t
  have hr : s.re = 81/80 := test_re t
  have hs : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun he => by rw [he,Complex.one_re] at hs; exact lt_irrefl _ hs
  have hn : ‖s/2‖ ≤ 24 := by
    have h : ‖s‖ ≤ 48 := by
      rw [← Complex.re_add_im s]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,hr,abs_of_pos (by norm_num : (0:ℝ) < 81/80)]
      rw [show s.im = t from test_im t]
      linarith
    rw [norm_div,Complex.norm_ofNat]
    linarith
  have hψ := psi_six (z := s/2) (by simp [hr] <;> norm_num) hn
  have h₁ : (1/s).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_div,norm_one]
    have h := hs.trans_le (Complex.re_le_norm s)
    exact (div_le_one (by linarith)).mpr h.le
  have h₂ : (1/(s-1)).re ≤ B := by
    apply (Complex.re_le_norm _).trans
    rw [norm_div,norm_one,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))]
    exact hB
  change (logDeriv xi s).re ≤ 4+B+(logDeriv riemannZeta s).re
  rw [logDeriv_xi_eq (by linarith) hs1 (riemannZeta_ne_zero_of_one_le_re hs.le),
    Lfn_eq_digamma (by linarith)]
  rw [show -(Real.log Real.pi : ℂ)/2 = ((-Real.log Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
  linarith only [hψ,h₁,h₂,Real.log_pos (show 1 < Real.pi by linarith [Real.pi_gt_three])]

private def vm (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)

private theorem term_cos (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (LSeries.term vm (testPoint t) n).re =
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ)^(-(81/80:ℝ)) *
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
        (Real.rpow_nonneg (Nat.cast_nonneg n) (-(81/80:ℝ))))
        (sq_nonneg (1 + Real.cos (t * Real.log n)))
      nlinarith only [ih,hpos]
  have h := ge_of_tendsto (((ht 0).const_mul 3).add ((ht t).const_mul 4) |>.add (ht (2*t)))
    (Eventually.of_forall hN)
  linarith only [h]

private theorem xi_single {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    1 / (81/80 - ρ.re) ≤ (logDeriv xi (testPoint ρ.im)).re := by
  let s := testPoint ρ.im
  have hs : 1 < s.re := by rw [show s.re = 81/80 from test_re _]; norm_num
  have hx := ZeroFree.xi_ne_zero_of_one_le_re hs.le
  have hpos (w : zetaZeroConfig.carrier) :
      0 ≤ (zeroMult w : ℝ) * ((s.re - (w:ℂ).re) / Complex.normSq (s - w)) := by
    have hw : IsNontrivialZero (w:ℂ) := w.property
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith [hw.2.2])
      (Complex.normSq_nonneg _))
  let w : zetaZeroConfig.carrier := ⟨ρ,hz⟩
  have ht := (ZeroFree.summable_re_one_div hx).sum_le_tsum {w} (fun z _ => hpos z)
  rw [Finset.sum_singleton] at ht
  rw [ZeroFree.re_logDeriv_xi_eq_tsum hx]
  refine le_trans ?_ ht
  change 1 / (81/80 - ρ.re) ≤ (zeroMult ρ : ℝ) *
    (((testPoint ρ.im).re - ρ.re) / Complex.normSq (testPoint ρ.im - ρ))
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,test_re,test_im,sub_self,
    mul_zero,add_zero]
  have hp : 0 < 81/80 - ρ.re := by linarith [hz.2.2]
  have hm : (1:ℝ) ≤ zeroMult ρ := by exact_mod_cast zetaSeam.one_le_mult ρ hz
  generalize 81/80 - ρ.re = x at hp ⊢
  rw [show x / (x*x) = 1/x by field_simp]
  exact le_mul_of_one_le_left (by positivity) hm

/-- Local zero-free rectangle, independent of any critical-line assumption. -/
theorem beta_lt_499_500 {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : 22 ≤ ρ.im) (hu : ρ.im ≤ 23) : ρ.re < 499/500 := by
  let t := ρ.im
  have mid (u : ℝ) (h : 22 ≤ u) (h' : u ≤ 46) :
      (logDeriv xi (testPoint u)).re ≤ 4+1/2+(logDeriv riemannZeta (testPoint u)).re := by
    apply point_upper u (abs_le.mpr ⟨by linarith,h'⟩)
    have hn := Complex.im_le_norm (testPoint u - 1)
    rw [Complex.sub_im,Complex.one_im,test_im] at hn
    linarith
  have h₀ := point_upper 0 (by norm_num) (B := 80) (by
    have hn := Complex.re_le_norm (testPoint 0 - 1)
    rw [Complex.sub_re,Complex.one_re,test_re] at hn
    linarith)
  have h₁ := mid t hl (by unfold t; linarith)
  have h₂ := mid (2*t) (by unfold t; linarith) (by unfold t; linarith)
  have h₃ := re_logDeriv_xi_pos (s := testPoint 0) (by rw [test_re]; norm_num)
  have h₄ := re_logDeriv_xi_pos (s := testPoint (2*t)) (by rw [test_re]; norm_num)
  have h₅ : 1/(81/80 - ρ.re) ≤ (logDeriv xi (testPoint t)).re := xi_single hz
  have h₆ := zeta_three_four t
  have h₇ : 4 * (1/(81/80 - ρ.re)) ≤ 549/2 :=
    by linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  have hp : 0 < 81/80 - ρ.re := by linarith [hz.2.2]
  rw [← mul_div_assoc,div_le_iff₀ hp] at h₇
  linarith only [h₇]

theorem rate_253_neg {z : ℂ} (hz : z ∈ modes 253) : rate 253 z < 0 := by
  obtain ⟨hz',hi,_⟩ := mem_cutoff.mp hz
  by_cases ht : z.im ≤ 22467/1000
  · have h := (simple_critical_through_22467_div_1000 ⟨z,hz'⟩
      (show |z.im| ≤ _ by rw [abs_of_pos hi]; exact ht)).2
    change z.re = 1/2 at h
    exact (rate_lt (by decide : 4 ≤ 253) hz).trans_eq (sub_eq_zero.mpr h)
  unfold rate
  norm_num
  by_cases hu : z.im ≤ 23
  · have hb := beta_lt_499_500 hz' (by linarith) hu
    nlinarith only [hb,hz'.2.1,ht,sq_nonneg z.im,hi]
  · nlinarith only [hu,hz'.2.1,hz'.2.2,hi]

theorem prime_band_through_253 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, runSlope n ≤ 253 → |sampled runReading n - 1/2| < δ := by
  apply band_of_limits _ hδ
  intro i hi hu
  by_cases he : i = 253
  · subst i
    exact prime_limit_of_neg_rates hi (fun _ h => rate_253_neg h)
  have hi' : (i:ℝ) ≤ 252 := by exact_mod_cast (show i ≤ 252 by omega)
  exact prime_limit_of_checked (by norm_num) checkedBelow_edge_grid hi (by linarith only [hi'])

/-- Constant threshold, with an explicit finite deficit. -/
theorem edge_reserved_probe_250 {e q : ℕ} (he : e = 250) (hq : q = 2 ^ (2 ^ e))
    {C : ℝ} (hC : 0 < C) : EdgeUpper C 0 (edgeProbe 250 (reservedBudget 250)) := by
  have hi : runIndex (250-4) (reservedBudget 250 - 1) < 2^e := by
    rw [he]
    norm_num [runIndex,reservedBudget]
  have hd : 2 ^ runIndex (250-4) (reservedBudget 250 - 1) ≤ q-1 := by
    have hlt : 2 ^ runIndex (250-4) (reservedBudget 250 - 1) < q := by
      rw [hq]
      exact pow_lt_pow_right₀ (by decide) hi
    omega
  obtain ⟨A,hA⟩ := edge_thin_blocks (by omega : 1 ≤ e) hq hC (by
    filter_upwards [prime_band_through_253 (half_pos hC)] with n hn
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
  have hh : runCount (edgeRise C 0) a L * 2 ^ runIndex (250-4) (reservedBudget 250 - 1) ≤ L := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hd).trans (by omega)
  refine ⟨a,L,by omega,?_⟩
  rw [runFraction,edgeProbe,div_le_div_iff₀ hl (by positivity),one_mul]
  exact_mod_cast hh

#print axioms beta_lt_499_500
#print axioms rate_253_neg
#print axioms prime_band_through_253
#print axioms edge_reserved_probe_250
end RiemannResearch.Analysis.PrimeRuns
