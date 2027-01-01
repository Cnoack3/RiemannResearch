import RiemannResearch.Analysis.TwoPrimeZetaMellin
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.ComplexLaplaceGamma
import RiemannResearch.Analysis.MellinSampleFolding
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.GaussianLaplaceBridge
import RiemannResearch.Analysis.TwoPrimeTraceGram
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided bounds for the two-prime zeta trace

Source: the signed moment argument proposed in the research discussion.
We keep both signs of the ordinates and the analytic multiplicities.
At each order the signed integral is evaluated before estimating its norm.
The conclusion is an equivalence. No one-sided bound is assumed as a fact.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.TwoPrimeTraceGram
open ActualZeroHorizontalEnergy ActualZeroReciprocalConstant

private def conjugation : Equiv.Perm ActualZero :=
  Equiv.mk (fun z => ⟨conj (z : ℂ), (MellinSampleGaussian.nontrivial_conj z.property).1⟩)
    (fun z => ⟨conj (z : ℂ), (MellinSampleGaussian.nontrivial_conj z.property).1⟩)
    (by intro z; apply Subtype.ext; simp) (by intro z; apply Subtype.ext; simp)

/-- The complete trace is real before any critical-line hypothesis. -/
theorem zetaWave_real (t : ℝ) : ((zetaWave t).re : ℂ) = zetaWave t := by
  apply Complex.conj_eq_iff_re.mp
  unfold zetaWave wave
  rw [Complex.conj_tsum]
  refine Eq.trans ?_ (conjugation.tsum_eq _)
  apply tsum_congr
  intro z
  have hconj : (conjugation z : ℂ) = conj (z : ℂ) := rfl
  simp only [coeff, hconj, (MellinSampleGaussian.nontrivial_conj z.property).2,
    map_mul, map_div₀, map_natCast, map_sub, map_one, map_ofNat,
    ← Complex.exp_conj, Complex.conj_ofReal]

private theorem eval_monomial (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, (t : ℂ)^n * Complex.exp (-z * t)) =
      (n.factorial : ℂ) / z^(n+1) := by
  have h : 0 < ((n : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have hi := Complex.integral_cpow_mul_exp_neg_complex h hz
  rw [add_sub_cancel_right, Complex.cpow_neg, Complex.Gamma_nat_eq_factorial,
    ← Nat.cast_succ, Complex.cpow_natCast, mul_comm _ (n.factorial : ℂ)] at hi
  simpa only [Complex.cpow_natCast, div_eq_mul_inv] using hi

private def gammaKernel (n : ℕ) (t : ℝ) : ℝ := t ^ n * Real.exp (-t)

private lemma kernel_nonneg (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ gammaKernel n t := by
  unfold gammaKernel
  positivity

private lemma kernel_integrable (n : ℕ) : IntegrableOn (gammaKernel n) (Ioi 0) := by
  unfold gammaKernel
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_one_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := 1)
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n)) zero_lt_one zero_lt_one)

private lemma kernel_integral (n : ℕ) :
    (∫ t in Ioi 0, gammaKernel n t) = (n.factorial : ℝ) := by
  simpa [gammaKernel, Real.Gamma_nat_eq_factorial] using
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1)
      (by positivity) zero_lt_one

private def momentTerm (n : ℕ) (r : ActualZero) (t : ℝ) : ℂ :=
  residueWeight r * ((t : ℂ) ^ n * Complex.exp (-(3 / 2 - (r : ℂ)) * t))

private lemma moment_sum (n : ℕ) (t : ℝ) :
    (gammaKernel n t : ℂ) * zetaWave t = ∑' r, momentTerm n r t := by
  unfold zetaWave wave
  rw [← tsum_mul_left]
  apply tsum_congr
  intro r
  simp only [gammaKernel, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
    Complex.ofReal_neg, momentTerm, residueWeight, coeff]
  rw [show -(3 / 2 - (r : ℂ)) * t = -(t : ℂ) + ((r : ℂ) - 1 / 2) * t by ring,
    Complex.exp_add]
  ring

private theorem moment_budget (n : ℕ) :
    (∀ r, IntegrableOn (momentTerm n r) (Ioi 0)) ∧
    Summable (fun r => ∫ t in Ioi 0, ‖momentTerm n r t‖) := by
  let g := fun t : ℝ => t ^ n * Real.exp (-(1 / 2) * t)
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g, Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := 1 / 2)
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n)) zero_lt_one
        (by norm_num))
  have hb (r : ActualZero) : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖momentTerm n r t‖ ≤ ‖residueWeight r‖ * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    simp only [momentTerm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht.le, Complex.norm_exp, g]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using mul_le_mul_of_nonneg_right
      (show -(3 / 2 - (r : ℂ).re) ≤ -(1 / 2) by linarith [r.property.2.2]) ht.le
  have hi (r) : IntegrableOn (momentTerm n r) (Ioi 0) :=
    (hg.const_mul _).mono' (by unfold momentTerm; fun_prop) (hb r)
  refine ⟨hi, ?_⟩
  have hw : Summable residueWeight := paired_reciprocal_summable
  refine Summable.of_nonneg_of_le (fun r => integral_nonneg (fun _ => norm_nonneg _)) ?_
    (hw.norm.mul_right (∫ t in Ioi 0, g t))
  intro r
  rw [← integral_const_mul]
  exact integral_mono_ae (hi r).norm (hg.const_mul _) (hb r)

private lemma gammaWave_integrable (n : ℕ) :
    IntegrableOn (fun t => (gammaKernel n t : ℂ) * zetaWave t) (Ioi 0) := by
  simp only [moment_sum]
  exact GaussianLaplaceBridge.complex_tsum_integrable_of_summable_integral_norm
    _ (moment_budget n).1 (moment_budget n).2

/-- Exact signed moments with both signs of each ordinate and all multiplicities. -/
theorem zetaWave_moment (n : ℕ) :
    (∫ t : ℝ in Ioi 0, ((t ^ n * Real.exp (-t) : ℝ) : ℂ) * zetaWave t) =
      (n.factorial : ℂ) * ∑' r : ActualZero, residueWeight r / (3 / 2 - (r : ℂ))^(n+1) := by
  change (∫ t in Ioi 0, (gammaKernel n t : ℂ) * zetaWave t) = _
  simp only [moment_sum]
  rw [← integral_tsum_of_summable_integral_norm (moment_budget n).1 (moment_budget n).2,
    ← tsum_mul_left]
  apply tsum_congr
  intro r
  have h : 0 < (3 / 2 - (r : ℂ)).re := by
    simp
    linarith [r.property.2.2]
  unfold momentTerm
  rw [integral_const_mul, eval_monomial n h]
  ring

/-- The normalized signed moments decay geometrically even without RH. -/
theorem zetaWave_moment_le (n : ℕ) :
    ‖∫ t : ℝ in Ioi 0, ((t ^ n * Real.exp (-t) : ℝ) : ℂ) * zetaWave t‖ ≤
      (n.factorial : ℝ) * ((∑' r, ‖residueWeight r‖) / 4^(n+1)) := by
  rw [zetaWave_moment, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hw : Summable residueWeight := paired_reciprocal_summable
  have h := hw.norm.div_const (4^(n+1))
  have hb (r : ActualZero) :
      ‖residueWeight r / (3 / 2 - (r : ℂ))^(n+1)‖ ≤ ‖residueWeight r‖ / 4^(n+1) := by
    have hm : 4 ≤ |(r : ℂ).im| := by
      nlinarith [twenty_lt_ordinate_sq r, sq_abs (r : ℂ).im, abs_nonneg (r : ℂ).im]
    have hd : 4 ≤ ‖3 / 2 - (r : ℂ)‖ :=
      le_trans hm (by simpa using Complex.abs_im_le_norm (3 / 2 - (r : ℂ)))
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hd _)
  rw [← tsum_div_const]
  exact (norm_tsum_le_tsum_norm (h.of_norm_bounded hb).norm).trans
    (((h.of_norm_bounded hb).norm).tsum_le_tsum hb h)

private def absMass : ℝ := ∑' r, ‖residueWeight r‖

private lemma budget_abs {B a : ℝ}
    (hb : ∀ t : ℝ, 0 < t → ‖zetaWave t‖ ≤ 2 * B - a * (zetaWave t).re) (n : ℕ) :
    (∫ t in Ioi 0, ‖(gammaKernel n t : ℂ) * zetaWave t‖) ≤
      (2 * B + |a| * absMass) * (n.factorial : ℝ) := by
  let F := fun t => (gammaKernel n t : ℂ) * zetaWave t
  have hf : IntegrableOn F (Ioi 0) := gammaWave_integrable n
  have hle : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖F t‖ ≤ 2 * B * gammaKernel n t - a * (F t).re := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hk := kernel_nonneg n (mem_Ioi.mp ht)
    dsimp only [F]
    rw [norm_mul, Complex.norm_of_nonneg hk, Complex.re_ofReal_mul]
    linarith only [mul_le_mul_of_nonneg_left (hb t ht) hk]
  have hi := (kernel_integrable n).const_mul (2 * B)
  have hj := hf.re.const_mul a
  have h := integral_mono_ae hf.norm (hi.sub hj) hle
  rw [integral_sub' hi hj, integral_const_mul, integral_const_mul, integral_re hf,
    kernel_integral] at h
  let J := ∫ t in Ioi 0, F t
  have hJ : |J.re| ≤ (n.factorial : ℝ) * absMass := by
    apply (Complex.abs_re_le_norm J).trans
    refine (zetaWave_moment_le n).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h0 : 0 ≤ absMass := tsum_nonneg (fun _ => norm_nonneg _)
    exact div_le_self h0 (one_le_pow₀ (by norm_num))
  have ha : -(a * J.re) ≤ |a| * ((n.factorial : ℝ) * absMass) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
  refine h.trans ?_
  change 2 * B * (n.factorial : ℝ) - a * J.re ≤ _
  linarith only [ha]

private lemma sum_damped {B a : ℝ}
    (hb : ∀ t : ℝ, 0 < t → ‖zetaWave t‖ ≤ 2 * B - a * (zetaWave t).re)
    {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    IntegrableOn (fun t : ℝ => (Real.exp ((q - 1) * t) : ℂ) * zetaWave t) (Ioi 0) := by
  let k := fun n : ℕ => q^n / (n.factorial : ℝ)
  let G := fun (n : ℕ) (t : ℝ) =>
    (k n : ℂ) * ((gammaKernel n t : ℂ) * zetaWave t)
  have hg (n : ℕ) : IntegrableOn (G n) (Ioi 0) := (gammaWave_integrable n).const_mul _
  have hs : Summable (fun n => ∫ t in Ioi 0, ‖G n t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((summable_geometric_of_lt_one h0 h1).mul_right (2 * B + |a| * absMass))
    intro n
    have hk : 0 ≤ k n := by unfold k; positivity
    simp only [G, norm_mul (k n : ℂ), Complex.norm_of_nonneg hk]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (budget_abs hb n) hk).trans_eq ?_
    unfold k
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have eq (t : ℝ) : (Real.exp ((q - 1) * t) : ℂ) * zetaWave t = ∑' n, G n t := by
    have he : Real.exp (q * t) = ∑' n : ℕ, (q * t)^n / (n.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [show (q - 1) * t = q * t + -t by ring, Real.exp_add, Complex.ofReal_mul,
      he, Complex.ofReal_tsum, ← tsum_mul_right, ← tsum_mul_right]
    apply tsum_congr
    intro n
    simp only [G, k, gammaKernel, mul_pow, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow]
    ring
  simp only [eq]
  exact GaussianLaplaceBridge.complex_tsum_integrable_of_summable_integral_norm G hg hs

/-- Exponential integrability from a single signed bound excludes each pole
strictly to the right of the critical line. -/
private theorem rh_of_envelope {B a : ℝ}
    (hb : ∀ t : ℝ, 0 < t → ‖zetaWave t‖ ≤ 2 * B - a * (zetaWave t).re) :
    RiemannHypothesis := by
  have ha : AnalyticOnNhd ℂ zetaMellin {s : ℂ | 1 / 2 < s.re} := by
    apply zetaMellin_analytic_of_damping
    intro b hpos hmax
    have hi := (sum_damped hb (q := 1 - b) (by linarith) (by linarith)).norm
    simpa only [IntegrableOn, show 1 - b - 1 = -b by ring, norm_mul,
      Complex.norm_of_nonneg (Real.exp_pos _).le] using hi
  have upper (r : ActualZero) : (r : ℂ).re ≤ 1 / 2 := by
    by_contra! hr
    have he := zetaResolvent_continuation_of_analytic ha (r : ℂ) hr
    have hc : ContinuousAt (fun s : ℂ => (s - (r : ℂ)) * zetaMellin s) (r : ℂ) :=
      (continuousAt_id.sub continuousAt_const).mul (ha _ hr).continuousAt
    have ht : Tendsto (fun s : ℂ => (s - (r : ℂ)) * zetaMellin s) (𝓝[≠] (r : ℂ)) (𝓝 0) := by
      simpa using hc.continuousWithinAt (s := ({(r : ℂ)} : Set ℂ)ᶜ) |>.tendsto
    have hz : residueWeight r = 0 :=
      tendsto_nhds_unique (zetaResolvent_residue r) (ht.congr' (by
        filter_upwards [he] with s hs
        simp only [hs]))
    have h0 : (r : ℂ) ≠ 0 := by
      intro e
      simpa [e] using r.property.2.1
    have h1 : 1 - (r : ℂ) ≠ 0 := sub_ne_zero.mpr (by
      intro e
      simpa [← e] using r.property.2.2)
    have hm : 0 < zeroMult (r : ℂ) := zetaSeam.one_le_mult _ r.property
    exact (div_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (mul_ne_zero h0 h1)) hz
  apply RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mpr
  intro s hz h0 h1
  let r : ActualZero := ⟨s, hz, h0, h1⟩
  have h := upper ⟨Zeta23.reflect s, zeta_reflect_zero s r.property⟩
  change (Zeta23.reflect s).re ≤ 1 / 2 at h
  rw [Zeta23.reflect_re] at h
  exact le_antisymm (upper r) (by linarith)

private lemma lift_upper {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hb : ∀ w, 0 < word w → f (word w) ≤ B) (t : ℝ) (ht : 0 < t) : f t ≤ B := by
  have h : t ≤ 0 ∨ f t ≤ B :=
    dense_words.induction (P := fun s => s ≤ 0 ∨ f s ≤ B)
      (fun _ ⟨w, e⟩ => e ▸ or_iff_not_imp_left.mpr (fun hn => hb w (lt_of_not_ge hn)))
      ((isClosed_le continuous_id continuous_const).union
        (isClosed_le hf continuous_const)) t
  exact h.resolve_left ht.not_ge

private lemma norm_as_abs (t : ℝ) : ‖zetaWave t‖ = |(zetaWave t).re| :=
  calc
    _ = ‖((zetaWave t).re : ℂ)‖ := congrArg norm (zetaWave_real t).symm
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]

/-- No prescribed constant, lower bound or negative observation times are needed. -/
theorem rh_iff_zeta_word_upper :
    RiemannHypothesis ↔ ∃ B : ℝ, ∀ w, 0 < word w → (zetaWave (word w)).re ≤ B := by
  refine ⟨fun rh => ⟨reciprocalConstant, fun w _ =>
    (Complex.re_le_norm _).trans (zeta_bound rh _)⟩, ?_⟩
  rintro ⟨B, hB⟩
  apply rh_of_envelope (B := max B 0) (a := 1)
  intro t ht
  have h := lift_upper (f := fun x => (zetaWave x).re)
    (Complex.continuous_re.comp continuous_zetaWave) hB t ht
  rw [norm_as_abs]
  exact abs_le.mpr ⟨by linarith [le_max_right B 0], by linarith [le_max_left B 0]⟩

/-- The opposite one-sided criterion also uses only positive observation times. -/
theorem rh_iff_zeta_word_lower :
    RiemannHypothesis ↔ ∃ L : ℝ, ∀ w, 0 < word w → L ≤ (zetaWave (word w)).re := by
  refine ⟨fun rh => ⟨-reciprocalConstant, fun w _ =>
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (zeta_bound rh (word w)))).1⟩, ?_⟩
  rintro ⟨L, hL⟩
  apply rh_of_envelope (B := max (-L) 0) (a := -1)
  intro t ht
  have h := lift_upper (f := fun x => -(zetaWave x).re)
    (Complex.continuous_re.comp continuous_zetaWave).neg (B := -L)
    (fun w hw => neg_le_neg (hL w hw)) t ht
  rw [norm_as_abs]
  exact abs_le.mpr ⟨by linarith [le_max_left (-L) 0], by linarith [le_max_right (-L) 0]⟩

/-- If RH fails, each of the two strict excursions is witnessed at a positive word. -/
theorem zeta_word_excursions (h : ¬ RiemannHypothesis) (A : ℝ) :
    (∃ w, 0 < word w ∧ A < (zetaWave (word w)).re) ∧
    (∃ w, 0 < word w ∧ (zetaWave (word w)).re < -A) := by
  constructor
  · by_contra! he
    exact h (rh_iff_zeta_word_upper.mpr ⟨A, he⟩)
  · by_contra! he
    exact h (rh_iff_zeta_word_lower.mpr ⟨-A, he⟩)

run_cmd do
  for decl in [``zetaWave_real, ``zetaWave_moment, ``zetaWave_moment_le,
      ``rh_iff_zeta_word_upper, ``rh_iff_zeta_word_lower, ``zeta_word_excursions] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
