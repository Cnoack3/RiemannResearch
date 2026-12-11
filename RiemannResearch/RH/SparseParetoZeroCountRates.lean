import RiemannResearch.RH.SparseParetoZeroRates
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow
import RiemannResearch.RH.WeilExplicitFormula.RvM.Statement
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Complete
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global count discrepancies for macroscopic zeta quadrature

The dyadic Riemann–von Mangoldt theorem in the project bounds each doubling
increment by a constant times its logarithm. Induction gives a cumulative
squared-logarithm remainder, uniform over the entire interval of heights.
This supplies the arithmetic input to empirical Gram transport. The feature
modulus remains an explicit analytic hypothesis.
-/

noncomputable section

open Filter Set Zeta23
open scoped Topology ENNReal

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates

open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.HilbertNuclear
open RiemannResearch.Analysis.SquareSummableSynthesis (columnPair)

/-- Main term on a doubling interval, with the constants in the repository's
Riemann–von Mangoldt statement. -/
theorem mainCount_double {t : ℝ} (ht : 0 < t) :
    mainCount (2*t) - mainCount t = t/(2*Real.pi) * ell1 t := by
  have he := Assembly.log_eq_l_add ht
  have h' : ell1 t = Real.log t - Real.log (2*Real.pi) + 2*Real.log 2 - 1 := by
    rw [Assembly.ell1_eq]
    dsimp [Assembly.c₀]
    linarith
  rw [h']
  unfold mainCount
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht.ne']
  ring

/-- An exact increment identity valid at ordinates with multiplicity. -/
theorem remCount_double {t : ℝ} (ht : 0 < t) :
    remCount (2*t) - remCount t = (Ncount t (2*t) : ℝ) - t/(2*Real.pi)*ell1 t := by
  have h := Ncount_add (a := 0) (b := t) (c := 2*t) ht.le (by linarith)
  unfold remCount
  rw [h, Nat.cast_add, ← mainCount_double ht]
  ring

private theorem compact_mainCount {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : t ∈ Icc 0 K) :
    |mainCount t| ≤ |mainCount K| + K/(2*Real.pi)*(Real.exp 1)⁻¹ := by
  let x := t/K
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hK.le, (div_le_one hK).2 ht.2⟩
  have htx : x*K = t := div_mul_cancel₀ t hK.ne'
  have hm : mainCount (x*K) = x * mainCount K + K/(2*Real.pi)*(x*Real.log x) := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]
      simp [mainCount]
    · unfold mainCount
      rw [Real.log_mul h.ne' hK.ne']
      ring
  rw [← htx, hm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ K/(2*Real.pi))]
    exact mul_le_mul_of_nonneg_left (abs_xlogx hx) (by positivity)

/-- The constant is uniform in both the upper height and the evaluation
point. This result uses the project's proved gamma facts and dyadic RvM. -/
theorem exists_uniform_countBound_logSq :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      CountBound T (C * (1 + Real.log (max 1 T)^2)) := by
  obtain ⟨A,T₀,ha⟩ := (RvM.riemannVonMangoldt gammaFacts).main
  let K := max 1 T₀
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : T₀ ≤ K := le_max_right _ _
  have hK : 0 < K := zero_lt_one.trans_le hK1
  let B : ℝ := (Ncount 0 (2*K) : ℝ) + |mainCount (2*K)| +
    (2*K)/(2*Real.pi)*(Real.exp 1)⁻¹
  let C : ℝ := max 1 (max B (|A|/(2*Real.log 2)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le hC1
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAC : |A| ≤ C * (2*Real.log 2) := (div_le_iff₀ (by positivity)).mp
    (show |A|/(2*Real.log 2) ≤ C from (le_max_right _ _).trans (le_max_right _ _))
  have hsmall {t : ℝ} (ht : 0 ≤ t) (hlt : t ≤ 2*K) : |remCount t| ≤ C := by
    have hn : (Ncount 0 t : ℝ) ≤ (Ncount 0 (2*K) : ℝ) := by exact_mod_cast Ncount_mono le_rfl hlt
    have hm := compact_mainCount (K := 2*K) (by positivity) ⟨ht,hlt⟩
    calc
      |remCount t| ≤ |(Ncount 0 t : ℝ)| + |mainCount t| := abs_sub _ _
      _ ≤ (Ncount 0 (2*K) : ℝ) + (|mainCount (2*K)| + (2*K)/(2*Real.pi)*(Real.exp 1)⁻¹) :=
        add_le_add (by simpa only [abs_of_nonneg (Nat.cast_nonneg (Ncount 0 t) : 0 ≤ (Ncount 0 t : ℝ))] using hn) hm
      _ = B := by dsimp [B]; ring
      _ ≤ C := hBC
  let W := fun t : ℝ => C * (1 + Real.log (max 1 t)^2)
  have hi (n : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ n → |remCount t| ≤ W t := by
    induction n with
    | zero =>
      intro t ht htn
      have hh := hsmall ht (show t ≤ 2*K by simp only [Nat.cast_zero] at htn; linarith)
      dsimp [W]
      nlinarith [mul_nonneg hC.le (sq_nonneg (Real.log (max 1 t)))]
    | succ n ih =>
      intro t ht htn
      by_cases hs : t ≤ 2*K
      · have hh := hsmall ht hs
        dsimp [W]
        nlinarith [mul_nonneg hC.le (sq_nonneg (Real.log (max 1 t)))]
      · let s := t/2
        have hsK : K ≤ s := by dsimp [s]; linarith
        have hs1 := hK1.trans hsK
        have hs0 := zero_lt_one.trans_le hs1
        have hsn : s ≤ (n : ℝ) := by
          rw [Nat.cast_succ] at htn
          dsimp [s]
          linarith
        have hts : 2*s = t := by dsimp [s]; ring
        have hz := ha s (hK0.trans hsK)
        simp only [zetaZeroConfig_N] at hz
        rw [← remCount_double hs0, hts] at hz
        have hls : 0 ≤ Real.log s := Real.log_nonneg hs1
        have step : |remCount t - remCount s| ≤ C * (2 * Real.log 2) * Real.log s :=
          hz.trans (mul_le_mul_of_nonneg_right ((le_abs_self A).trans hAC) hls)
        have hprev := ih s hs0.le hsn
        calc
          |remCount t| = |(remCount t - remCount s) + remCount s| := by rw [sub_add_cancel]
          _ ≤ |remCount t - remCount s| + |remCount s| := abs_add_le _ _
          _ ≤ C * (2 * Real.log 2) * Real.log s + W s := add_le_add step hprev
          _ ≤ W t := by
            dsimp only [W]
            rw [max_eq_right hs1, max_eq_right (by linarith : 1 ≤ t), ← hts,
              Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hs0.ne']
            nlinarith [mul_nonneg hC.le (sq_nonneg (Real.log 2))]
  refine ⟨C,hC,fun T _ t ht => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have h := hi n t ht.1 hn.le
  have hlow : 0 ≤ Real.log (max 1 t) := Real.log_nonneg (le_max_left _ _)
  have hle : Real.log (max 1 t) ≤ Real.log (max 1 T) :=
    Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max_left 1 ht.2)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (pow_le_pow_left₀ hlow hle 2)) hC.le)

private theorem log_sq_le_four_mul {T : ℝ} (hT : 1 ≤ T) : Real.log T ^ 2 ≤ 4*T := by
  have hpos := zero_lt_one.trans_le hT
  have ha := Real.add_one_le_exp (Real.log T / 2)
  have hp := Real.exp_pos (Real.log T / 2)
  have hlog := Real.log_nonneg hT
  have hle : Real.log T ≤ 2 * Real.exp (Real.log T / 2) := by linarith
  have hsq := pow_le_pow_left₀ hlog hle 2
  have he : Real.exp (Real.log T / 2) * Real.exp (Real.log T / 2) = T := by
    rw [← Real.exp_add, show Real.log T / 2 + Real.log T / 2 = Real.log T by ring,
      Real.exp_log hpos]
  nlinarith

/-- Both the cumulative remainder for this height and the discrepancy rate
are supplied by the actual zero counting theory. -/
theorem actual_discrepancy_rate :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∃ E : ℝ,
      CountBound T E ∧ discrepancy T E ≤ K / Real.log T := by
  obtain ⟨C,hC,h⟩ := exists_uniform_countBound_logSq
  let b := 1/(16*Real.pi)
  let A := 1/(2*Real.pi)*(Real.exp 1)⁻¹ + 10*C
  have hb : 0 < b := by dsimp [b]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A/b, div_pos hA hb, ?_⟩
  filter_upwards [eventually_count_ge_log, eventually_gt_atTop (1 : ℝ)] with T hn hT
  have ht : 0 < T := zero_lt_one.trans hT
  have hl : 0 < Real.log T := Real.log_pos hT
  let E := C * (1 + Real.log T^2)
  have hE : CountBound T E := by simpa only [max_eq_right hT.le] using h T ht.le
  have he : E ≤ 5*C*T := by
    dsimp [E]
    nlinarith [mul_le_mul_of_nonneg_left (log_sq_le_four_mul hT.le) hC.le,
      mul_le_mul_of_nonneg_left hT.le hC.le]
  change b*T*Real.log T ≤ (Ncount 0 T : ℝ) at hn
  have hN : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (mul_pos (mul_pos hb ht) hl) hn
  refine ⟨E,hE,?_⟩
  have heq : discrepancy T E =
      (T/(2*Real.pi)*(Real.exp 1)⁻¹ + 2*E)/(Ncount 0 T : ℝ) := by
    unfold discrepancy drift
    ring
  rw [heq]
  calc
    _ ≤ (A*T)/(Ncount 0 T : ℝ) := div_le_div_of_nonneg_right (by
      calc
        _ ≤ T/(2*Real.pi)*(Real.exp 1)⁻¹ + 2*(5*C*T) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))
        _ = A*T := by dsimp only [A]; ring) hN.le
    _ ≤ (A*T)/(b*T*Real.log T) :=
      div_le_div_of_nonneg_left (mul_nonneg hA.le ht.le) (mul_pos (mul_pos hb ht) hl) hn
    _ = (A/b)/Real.log T := by field_simp <;> ring

/-- Uniform empirical CDF error for the actual zeta occurrences. -/
theorem actual_cdf_uniform_rate :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      |cdf T x - x| ≤ K / Real.log T := by
  obtain ⟨K,hK,h⟩ := actual_discrepancy_rate
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (0 : ℝ),eventually_count_pos] with T h hT hn
  obtain ⟨E,hE,hD⟩ := h
  exact fun x hx => (cdf_discrepancy hT hn hE x hx).trans hD

/-- The count input is discharged. The remaining feature hypothesis is uniform
in rank. The additional term is the cost of padding the finite mode matrix. -/
theorem empirical_rate_of_modulus {κ : Type*}
    (basis : HilbertBasis κ ℂ (WindowSpace unitBand)) {L : ℝ}
    (hl : 0 ≤ L) (hm : PrefixModulus L) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (hT : 0 < T) (hn : 0 < Ncount 0 T)
      (r : ℕ), let d := L * (K / Real.log T)
      traceNorm (empirical T hT hn r - columnPair allColumns allColumns) ≤
        ENNReal.ofReal ((2 * ‖standard r‖ + d) * d +
          2*‖allColumns‖*Real.sqrt (tailMass r)) := by
  obtain ⟨K,hK,H⟩ := actual_discrepancy_rate
  refine ⟨K,hK,?_⟩
  filter_upwards [H,eventually_gt_atTop (1 : ℝ)] with T H ht
  obtain ⟨E,hE,hD⟩ := H
  intro hT hn r
  have h0 : 0 ≤ discrepancy T E := (abs_nonneg _).trans (cdf_discrepancy hT hn hE 0 ⟨le_rfl,zero_le_one⟩)
  have hu := mul_le_mul_of_nonneg_left hD hl
  have hv : 0 ≤ L * (K / Real.log T) := mul_nonneg hl (div_nonneg hK.le (Real.log_pos ht).le)
  exact (empirical_rate basis r hT hn hE hl hm).trans (ENNReal.ofReal_le_ofReal
    (add_le_add (mul_le_mul (add_le_add le_rfl hu) hu
      (mul_nonneg hl h0) (add_nonneg (by positivity) hv)) le_rfl))

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates
