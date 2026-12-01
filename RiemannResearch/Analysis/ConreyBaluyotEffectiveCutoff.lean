import RiemannResearch.Analysis.ConreyBaluyotPositiveMellinWeight
import RiemannResearch.Analysis.ConreyBaluyotDyadicGrid
import RiemannResearch.Analysis.ConreyBaluyotMollifierTruncation
import RiemannResearch.RH.WeilExplicitFormula.RvM.ZetaGrowth

/-! # Effective cutoff for Baluyot's actual dyadic mollified moment

Baluyot, *On the zeros of Riemann's zeta-function* (2017), (1.2.6)–(1.2.7),
uses the fixed cutoff floor(y ^ (1 + ε)). This file clips that exact polynomial
at an integer N before taking the actual dyadic moment. The error retains
the zeta second moment and the positive Mellin coefficient decay.
-/

noncomputable section
open Complex MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- Integer cutoff with the same coefficient for every retained index. -/
def integerMollifier (σ y : ℝ) (M : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range M, mollifierCoefficient σ y (j + 1) / ((j + 1 : ℕ) : ℂ) ^ s

theorem nonstandardMollifier_eq_integerMollifier (σ y ε : ℝ) (s : ℂ) :
    nonstandardMollifier σ y ε s = integerMollifier σ y ⌊y ^ (1 + ε)⌋₊ s := by
  symm
  unfold nonstandardMollifier integerMollifier
  apply Finset.sum_bij (fun j _ => j + 1)
  · intro j hj
    have := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj k hk he
    omega
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

/-- Geometric coefficient tail after the last retained index. -/
def coeffTailBudget (y : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-(N : ℝ) / (2 * y)) / (1 - Real.exp (-1 / (2 * y)))

theorem coeffTailBudget_pos {y : ℝ} (hy : 0 < y) (N : ℕ) : 0 < coeffTailBudget y N := by
  have hq : Real.exp (-1 / (2 * y)) < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  exact div_pos (Real.exp_pos _) (sub_pos.mpr hq)

/-- Exact signed difference of two nested finite Dirichlet polynomials. -/
theorem integerMollifier_sub_eq_tail (σ y : ℝ) (s : ℂ) (M N : ℕ) (h : N ≤ M) :
    integerMollifier σ y M s - integerMollifier σ y N s =
      ∑ j ∈ Finset.range (M - N),
        mollifierCoefficient σ y (N + 1 + j) / ((N + 1 + j : ℕ) : ℂ) ^ s := by
  unfold integerMollifier
  nth_rewrite 1 [show M = N + (M - N) by omega]
  rw [Finset.sum_range_add, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show N + j + 1 = N + 1 + j by omega]

/-- Clipping at N gains the Dirichlet denominator of the first omitted index,
even when the original polynomial ends before N. -/
theorem norm_integerMollifier_sub_min_le {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {s : ℂ} (hs : 0 ≤ s.re) (M N : ℕ) :
    ‖integerMollifier σ y M s - integerMollifier σ y (min M N) s‖ ≤
      coeffTailBudget y N / ((N + 1 : ℕ) : ℝ) ^ s.re := by
  have hp : 0 < ((N + 1 : ℕ) : ℝ) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
  by_cases h : M ≤ N
  · rw [min_eq_left h, sub_self, norm_zero]
    exact div_nonneg (coeffTailBudget_pos hy N).le hp.le
  rw [min_eq_right (by omega : N ≤ M)]
  rw [integerMollifier_sub_eq_tail σ y s M N (by omega)]
  calc
    _ ≤ ∑ j ∈ Finset.range (M - N),
          ‖mollifierCoefficient σ y (N + 1 + j) / ((N + 1 + j : ℕ) : ℂ) ^ s‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (M - N),
          ‖mollifierCoefficient σ y (N + 1 + j)‖ / ((N + 1 : ℕ) : ℝ) ^ s.re := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_div, Complex.norm_natCast_cpow_of_pos (show 0 < N + 1 + j by omega)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hp
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show N + 1 ≤ N + 1 + j by omega)) hs)
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (sum_norm_mollifierCoefficient_tail_le hσ hy N _) hp.le

theorem norm_integerMollifier_le {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {s : ℂ} (hs : 0 ≤ s.re) (M : ℕ) :
    ‖integerMollifier σ y M s‖ ≤ coeffTailBudget y 0 := by
  simpa [integerMollifier] using norm_integerMollifier_sub_min_le hσ hy hs M 0

theorem analyticAt_integerMollifier (σ y : ℝ) (M : ℕ) (s : ℂ) :
    AnalyticAt ℂ (integerMollifier σ y M) s := by
  have hform : integerMollifier σ y M = fun z => ∑ j ∈ Finset.range M, mollifierCoefficient σ y (j + 1) * Complex.exp (-(Complex.log (((j + 1 : ℕ) : ℂ)) * z)) := by
    funext z
    unfold integerMollifier
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show j + 1 ≠ 0 by omega)),
      Complex.exp_neg, div_eq_mul_inv]
  rw [hform]
  fun_prop

/-- Dyadic second moment of the actual polynomial with both cutoffs enforced. -/
def effectiveCutoffMoment (σ y ε l S : ℝ) (N : ℕ) : ℝ :=
  ∫ t in S..2 * S, ‖riemannZeta ((l : ℂ) + (t : ℂ) * I) * integerMollifier σ y (min ⌊y ^ (1 + ε)⌋₊ N) ((l : ℂ) + (t : ℂ) * I)‖^2

/-- Uniform clipping estimate retaining the measured zeta second moment, with
no restriction relating the cutoff to y or the evaluation line to σ. -/
theorem mollifiedSecondMoment_effectiveCutoff_error {σ y l S : ℝ}
    (hσ : 1 / 2 < σ) (hy : 0 < y) (hl : 0 ≤ l) (hS : 0 < S) (ε : ℝ) (N : ℕ) :
    |mollifiedSecondMoment σ y ε l S (2 * S) - effectiveCutoffMoment σ y ε l S N| ≤
      (2 * coeffTailBudget y 0 * (coeffTailBudget y N / ((N + 1 : ℕ) : ℝ) ^ l)) *
          ∫ t in S..2 * S, ‖riemannZeta ((l : ℂ) + (t : ℂ) * I)‖^2 := by
  let z := fun t : ℝ => (l : ℂ) + (t : ℂ) * I
  let M := ⌊y ^ (1 + ε)⌋₊
  let f := fun t : ℝ => ‖riemannZeta (z t) * integerMollifier σ y M (z t)‖^2
  let g := fun t : ℝ => ‖riemannZeta (z t) * integerMollifier σ y (min M N) (z t)‖^2
  let q := fun t : ℝ => ‖riemannZeta (z t)‖^2
  let K := 2 * coeffTailBudget y 0 * (coeffTailBudget y N / ((N + 1 : ℕ) : ℝ) ^ l)
  have hst : S ≤ 2 * S := by linarith
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hzc : ContinuousOn (fun t => riemannZeta (z t)) (uIcc S (2 * S)) := by
    intro t ht
    rw [uIcc_of_le hst] at ht
    have hn : z t ≠ 1 := by
      intro he
      have e := congrArg Complex.im he
      simp [z] at e
      linarith only [ht.1, hS, e]
    exact ((analyticAt_riemannZeta hn).continuousAt.comp hz.continuousAt).continuousWithinAt
  have hc (L : ℕ) : Continuous (fun t => integerMollifier σ y L (z t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (analyticAt_integerMollifier σ y L (z t)).continuousAt.comp hz.continuousAt
  have hf : ContinuousOn f (uIcc S (2 * S)) := (hzc.mul (hc M).continuousOn).norm.pow 2
  have hg : ContinuousOn g (uIcc S (2 * S)) := (hzc.mul (hc (min M N)).continuousOn).norm.pow 2
  have hq : ContinuousOn q (uIcc S (2 * S)) := hzc.norm.pow 2
  have hpoint (t : ℝ) : |f t - g t| ≤ K * q t := by
    have hre : (z t).re = l := by simp [z]
    have ha := norm_integerMollifier_le hσ hy (s := z t) (hre.symm ▸ hl) M
    have hb := norm_integerMollifier_le hσ hy (s := z t) (hre.symm ▸ hl) (min M N)
    have hd := norm_integerMollifier_sub_min_le hσ hy (s := z t) (hre.symm ▸ hl) M N
    rw [hre] at hd
    let a := integerMollifier σ y M (z t)
    let b := integerMollifier σ y (min M N) (z t)
    have hdiff : |‖a‖ - ‖b‖| ≤ coeffTailBudget y N / ((N + 1 : ℕ) : ℝ) ^ l :=
      (abs_norm_sub_norm_le a b).trans hd
    have hsum : ‖a‖+‖b‖ ≤ 2 * coeffTailBudget y 0 := by linarith only [ha, hb]
    change |‖riemannZeta (z t) * a‖^2 - ‖riemannZeta (z t) * b‖^2| ≤ K * q t
    simp only [norm_mul]
    rw [show (‖riemannZeta (z t)‖*‖a‖) ^ 2 - (‖riemannZeta (z t)‖*‖b‖) ^ 2 = ((‖a‖ - ‖b‖) * (‖a‖+‖b‖)) * ‖riemannZeta (z t)‖^2 by ring,
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖riemannZeta (z t)‖), abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold K
    rw [mul_comm (2 * coeffTailBudget y 0)]
    exact mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (div_nonneg (coeffTailBudget_pos hy N).le (Real.rpow_nonneg (by positivity) _))
  have hcan : mollifiedSecondMoment σ y ε l S (2 * S) = ∫ t in S..2 * S, f t := by
    simp only [mollifiedSecondMoment, mollifiedZeta, f, M, z, nonstandardMollifier_eq_integerMollifier]
  rw [hcan]
  change |(∫ t in S..2 * S, f t) - (∫ t in S..2 * S, g t)| ≤ K * ∫ t in S..2 * S, q t
  rw [← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable,
    ← intervalIntegral.integral_const_mul K q]
  apply abs_le.mpr
  constructor
  · rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hst
      ((continuousOn_const.mul hq).neg.intervalIntegrable) (hf.sub hg).intervalIntegrable
      (fun t _ => (abs_le.mp (hpoint t)).1)
  · exact intervalIntegral.integral_mono_on hst (hf.sub hg).intervalIntegrable
      (continuousOn_const.mul hq).intervalIntegrable (fun t _ => (abs_le.mp (hpoint t)).2)

/-- Pointwise linear zeta growth gives a completely explicit polynomial
height factor. The first omitted denominator remains in the statement. -/
theorem mollifiedSecondMoment_effectiveCutoff_powerBound {σ y l S : ℝ}
    (hσ : 1 / 2 < σ) (hy : 1 ≤ y) (hS : 1 ≤ S) (hl : 1 / 2 ≤ l) (ε : ℝ) (N : ℕ) :
    |mollifiedSecondMoment σ y ε l S (2 * S) - effectiveCutoffMoment σ y ε l S N| ≤
      1458 * y ^ 2 * S ^ 3 * Real.exp (-(N : ℝ) / (2 * y)) / ((N + 1 : ℕ) : ℝ) ^ l := by
  have hSp : 0 < S := by linarith
  have hyp : 0 < y := by linarith
  have hz (t : ℝ) (ht : t ∈ Icc S (2 * S)) : ‖riemannZeta ((l : ℂ) + (t : ℂ) * I)‖^2 ≤ (9 * S) ^ 2 := by
    have him : (((l : ℂ) + (t : ℂ) * I) : ℂ).im = t := by simp
    have hre : (((l : ℂ) + (t : ℂ) * I) : ℂ).re = l := by simp
    have ht0 : 0 ≤ t := by linarith only [ht.1, hS]
    have zz := Zeta23.RvM.riemannZeta_linear_growth (by norm_num : (0 : ℝ) < 1 / 2)
      (hre.symm ▸ hl) (by rw [him, abs_of_nonneg ht0]; exact hS.trans ht.1)
    rw [him, abs_of_nonneg ht0] at zz
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    norm_num at zz
    linarith only [ht.2, zz]
  have hst : S ≤ 2 * S := by linarith
  have hc : ContinuousOn (fun t : ℝ => ‖riemannZeta ((l : ℂ) + (t : ℂ) * I)‖^2) (uIcc S (2 * S)) := by
    apply ContinuousOn.pow _ 2
    apply ContinuousOn.norm
    intro t ht
    rw [uIcc_of_le hst] at ht
    have hn : (l : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro e
      have he := congrArg Complex.im e
      simp at he
      linarith only [ht.1, hSp, he]
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (l : ℂ) + (t : ℂ) * I)
      (analyticAt_riemannZeta hn).continuousAt (by fun_prop)).continuousWithinAt
  have hint : (∫ t in S..2 * S, ‖riemannZeta ((l : ℂ) + (t : ℂ) * I)‖^2) ≤ S * (9 * S) ^ 2 := calc
    _ ≤ ∫ _ in S..2 * S, (9 * S) ^ 2 :=
      intervalIntegral.integral_mono_on hst hc.intervalIntegrable (continuousOn_const.intervalIntegrable) hz
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  let n := ((N + 1 : ℕ) : ℝ)
  have hp : 0 < n ^ l := Real.rpow_pos_of_pos (by dsimp [n]; positivity) _
  have hzero : coeffTailBudget y 0 ≤ 3 * y := by
    simpa [coeffTailBudget] using geometric_denominator_inv_le hy
  have htail : coeffTailBudget y N ≤ Real.exp (-(N : ℝ) / (2 * y)) * (3 * y) := by
    unfold coeffTailBudget
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (geometric_denominator_inv_le hy) (Real.exp_pos _).le
  have hK := mul_le_mul (mul_le_mul_of_nonneg_left hzero (by norm_num : (0 : ℝ) ≤ 2))
    (div_le_div_of_nonneg_right htail hp.le)
    (div_nonneg (coeffTailBudget_pos hyp N).le hp.le) (by positivity)
  have hKp : 0 ≤ 2 * coeffTailBudget y 0 * (coeffTailBudget y N / n ^ l) :=
    mul_nonneg (by have := coeffTailBudget_pos hyp 0; positivity)
      (div_nonneg (coeffTailBudget_pos hyp _).le hp.le)
  calc
    _ ≤ _ := mollifiedSecondMoment_effectiveCutoff_error hσ hyp (by linarith) hSp ε N
    _ ≤ 2 * (3 * y) * ((Real.exp (-(N : ℝ) / (2 * y)) * (3 * y)) / n ^ l) * (S * (9 * S) ^ 2) :=
      (mul_le_mul_of_nonneg_left hint hKp).trans (mul_le_mul_of_nonneg_right hK (by positivity))
    _ = _ := by dsimp only [n]; ring

/-- The full finite-height exponent budget keeps the suppression from
the first omitted Dirichlet denominator. -/
theorem mollifiedSecondMoment_effectiveCutoff_error_le_power {σ y l S v : ℝ}
    (hσ : 1 / 2 < σ) (hy : 1 ≤ y) (hS : 1 ≤ S) (hl : 1 / 2 ≤ l) (ε : ℝ) (N : ℕ)
    (hcap : (3 - v) * Real.log S + 2 * Real.log y ≤ (N : ℝ) / (2 * y) + l * Real.log ((N + 1 : ℕ) : ℝ)) :
    |mollifiedSecondMoment σ y ε l S (2 * S) - effectiveCutoffMoment σ y ε l S N| ≤
      1458 * S ^ v := by
  have hSp : 0 < S := by linarith
  have hyp : 0 < y := by linarith
  have hn : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  apply (mollifiedSecondMoment_effectiveCutoff_powerBound hσ hy hS hl ε N).trans
  have hye : y ^ 2 = Real.exp (2 * Real.log y) := by
    rw [show 2 * Real.log y = Real.log y + Real.log y by ring, Real.exp_add, Real.exp_log hyp]; ring
  have hse : S ^ 3 = Real.exp (3 * Real.log S) := by
    rw [show 3 * Real.log S = Real.log S + (Real.log S + Real.log S) by ring, Real.exp_add, Real.exp_add, Real.exp_log hSp]; ring
  rw [hye, hse, Real.rpow_def_of_pos hn, Real.rpow_def_of_pos hSp]
  rw [show 1458 * Real.exp (2 * Real.log y) * Real.exp (3 * Real.log S) * Real.exp (-(N : ℝ) / (2 * y)) / Real.exp (Real.log ((N + 1 : ℕ) : ℝ) * l) = 1458 * (Real.exp (2 * Real.log y) * Real.exp (3 * Real.log S) * Real.exp (-(N : ℝ) / (2 * y)) / Real.exp (Real.log ((N + 1 : ℕ) : ℝ) * l)) by ring]
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_sub]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  linarith only [hcap]

/-- A cap comparable with y log S gives a constant absolute moment error. -/
theorem mollifiedSecondMoment_effectiveCutoff_error_le_const {σ y l S : ℝ}
    (hσ : 1 / 2 < σ) (hy : 1 ≤ y) (hyS : y ≤ S) (hl : 1 / 2 ≤ l) (ε : ℝ) (N : ℕ)
    (hN : 10 * y * Real.log S ≤ (N : ℝ)) :
    |mollifiedSecondMoment σ y ε l S (2 * S) - effectiveCutoffMoment σ y ε l S N| ≤ 1458 := by
  have hyp : 0 < y := by linarith
  have h := (le_div_iff₀ (show 0 < 2 * y by positivity)).2
    (show (5 * Real.log S) * (2 * y) ≤ (N : ℝ) by linarith only [hN])
  have hn : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 1 by omega))
  have hcap : (3 - 0) * Real.log S + 2 * Real.log y ≤ (N : ℝ) / (2 * y) + l * Real.log ((N + 1 : ℕ) : ℝ) := by
    linarith only [h, Real.log_le_log hyp hyS, mul_nonneg (show 0 ≤ l by linarith) hn]
  simpa using mollifiedSecondMoment_effectiveCutoff_error_le_power hσ hy (hy.trans hyS) hl ε N hcap

/-- Cap for a target absolute error on the same scale as the moment excess. -/
def gridEffectiveCap (θ σ S : ℝ) : ℕ :=
  let y := S ^ θ
  let w := 2 * θ * (σ - 1 / 2)
  max ⌈y⌉₊ ⌈2 * y * ((2 + w) * Real.log S + (2 - σ) * Real.log y)⌉₊

/-- The actual grid test with at most gridEffectiveCap terms. -/
def EffectiveCutoffGridMoment (θ ε A : ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ j : ℕ, let U := (2 : ℝ) ^ j;
    2 * H ≤ U → ∀ k : ℕ, A < (k : ℝ) → (4 / 3 - 2 * θ) * (k : ℝ) < 2 * Real.log (Real.log U) →
    (k : ℝ) ≤ Real.log U / 2 →
    let σ := 1 / 2 + (k : ℝ) / Real.log U
    let S := U / 2
    effectiveCutoffMoment σ (S ^ θ) ε σ S (gridEffectiveCap θ σ S) ≤ S + C * S ^ (1 - 2 * θ * (σ - 1 / 2))

private theorem gridEffectiveCap_difference {σ S θ : ℝ} (hσ : 1 / 2 < σ)
    (hS : 1 ≤ S) (hθ : 0 ≤ θ) (ε : ℝ) :
    |mollifiedSecondMoment σ (S ^ θ) ε σ S (2 * S) -
       effectiveCutoffMoment σ (S ^ θ) ε σ S (gridEffectiveCap θ σ S)| ≤
      1458 * S ^ (1 - 2 * θ * (σ - 1 / 2)) := by
  let y := S ^ θ
  let w := 2 * θ * (σ - 1 / 2)
  let N := gridEffectiveCap θ σ S
  have hy : 1 ≤ y := Real.one_le_rpow hS hθ
  have hyp : 0 < y := by linarith
  have hyN : y ≤ (N : ℝ) := (Nat.le_ceil y).trans (by dsimp [N, gridEffectiveCap, y]; exact_mod_cast le_max_left _ _)
  have hN : 2 * y * ((2 + w) * Real.log S + (2 - σ) * Real.log y) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp [N, gridEffectiveCap, y, w]; exact_mod_cast le_max_right _ _)
  have hlog := Real.log_le_log hyp (show y ≤ ((N + 1 : ℕ) : ℝ) by push_cast; linarith only [hyN])
  have h1 : (2 + w) * Real.log S + (2 - σ) * Real.log y ≤ (N : ℝ) / (2 * y) :=
    (le_div_iff₀ (by positivity)).2 (by linarith only [hN])
  apply mollifiedSecondMoment_effectiveCutoff_error_le_power hσ hy hS hσ.le ε N
  change (3 - (1 - w)) * Real.log S + 2 * Real.log y ≤ (N : ℝ) / (2 * y) + σ * Real.log ((N + 1 : ℕ) : ℝ)
  linarith only [h1, mul_le_mul_of_nonneg_left hlog (show 0 ≤ σ by linarith)]

/-- A fixed absolute additive constant in the diagonal budget is enough in
both directions. This equivalence includes the canonical fixed-ε cutoff. -/
theorem gridTransitionMoment_iff_effectiveCutoff {θ ε A : ℝ} (hθ : 0 ≤ θ) (hA : 0 ≤ A) :
    GridTransitionMoment θ ε A ↔ EffectiveCutoffGridMoment θ ε A := by
  constructor <;> rintro ⟨C, H, hC, hH, hm⟩
  all_goals
    refine ⟨C + 1458, H, by linarith, hH,?_⟩
    intro j
    dsimp only
    intro hU k hk hw hkU
    let U := (2 : ℝ) ^ j
    let S := U / 2
    let σ := 1 / 2 + (k : ℝ) / Real.log U
    have hS : 1 ≤ S := by dsimp [S, U]; linarith only [hU, hH]
    have hlog : 0 < Real.log U := Real.log_pos (by dsimp [U]; linarith only [hU, hH])
    have hσ : 1 / 2 < σ := by dsimp [σ]; linarith only [div_pos (hA.trans_lt hk) hlog]
    have hd := gridEffectiveCap_difference hσ hS hθ ε
    have he : 2 * S = U := by dsimp [S]; ring
    rw [he] at hd
    have hsrc := hm j hU k hk hw hkU
  · change mollifiedSecondMoment σ (S ^ θ) ε σ S U ≤ S + C * S ^ (1 - 2 * θ * (σ - 1 / 2)) at hsrc
    change effectiveCutoffMoment σ (S ^ θ) ε σ S (gridEffectiveCap θ σ S) ≤ S + (C + 1458) * S ^ (1 - 2 * θ * (σ - 1 / 2))
    linarith only [hsrc, (abs_le.mp hd).1]
  · change effectiveCutoffMoment σ (S ^ θ) ε σ S (gridEffectiveCap θ σ S) ≤ S + C * S ^ (1 - 2 * θ * (σ - 1 / 2)) at hsrc
    change mollifiedSecondMoment σ (S ^ θ) ε σ S U ≤ S + (C + 1458) * S ^ (1 - 2 * θ * (σ - 1 / 2))
    linarith only [hsrc, (abs_le.mp hd).2]

theorem uniformSelbergDensity_eightSevenths_of_effectiveCutoffGrid {ε A : ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A) (hm : EffectiveCutoffGridMoment (4 / 7) ε A) :
    UniformSelbergDensity (8 / 7) := by
  have hgrid := (gridTransitionMoment_iff_effectiveCutoff (by norm_num : 0 ≤ (4 / 7 : ℝ)) hA).2 hm
  convert uniformSelbergDensity_of_gridTransitionMoment (θ := 4 / 7)
    (by norm_num) (by norm_num) hε hgrid using 1 <;> norm_num

#print axioms mollifiedSecondMoment_effectiveCutoff_error_le_const
#print axioms uniformSelbergDensity_eightSevenths_of_effectiveCutoffGrid
end RiemannResearch.Analysis.ConreyBaluyot
