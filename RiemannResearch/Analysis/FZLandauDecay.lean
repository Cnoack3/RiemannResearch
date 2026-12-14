import RiemannResearch.Analysis.FMZRealLandauProof
import RiemannResearch.Analysis.FMZRealLandauBand
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# Summable Landau estimates on a fixed circle lattice

From the repository's unconditional form of the real Landau formula
(Ford–Meng–Zaharescu, Lemma 1, https://arxiv.org/abs/1511.06814).
The nearest prime power term is retained even at exact resonance.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open GeneralFrequencyFMZ ZeroOrdinate
open scoped ArithmeticFunction

theorem landau_conj (T u : ℝ) :
    landauSum T (-u) = conj (landauSum T u) := by
  rw [landauSum_eq_cosh,landauSum_eq_cosh,sum_eq_copies,sum_eq_copies,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [neg_mul,Real.cosh_neg,map_mul,Complex.conj_ofReal,phase,
    ← Complex.exp_conj]
  simp

theorem nearest_decay {v : ℝ} (hv : 0 < v) {n : ℕ}
    (hn : PrimePowerIndex n) (hd : |Real.exp v - (n : ℝ)| ≤ |Real.exp v - 2|) :
    (Λ n : ℝ) / (2 * Real.pi) ≤ 4 * Real.exp (v/4) := by
  have hexp := Real.exp_pos v
  have hone : 1 ≤ Real.exp v := Real.one_le_exp_iff.mpr hv.le
  have hnpos : 0 < (n : ℝ) := by
    obtain ⟨p,k,hp,_,rfl⟩ := hn
    exact_mod_cast pow_pos hp.pos k
  have hneg : (n : ℝ) - Real.exp v ≤ |Real.exp v - n| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have htwo : |Real.exp v - 2| ≤ Real.exp v + 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnexp : (n : ℝ) ≤ 4 * Real.exp v := by linarith
  have hx : Real.log (n : ℝ) ≤ Real.log 4 + v := by
    simpa only [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hexp.ne', Real.log_exp] using
      Real.log_le_log hnpos hnexp
  have hlog : Real.log 4 ≤ 3 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ (Λ n : ℝ) := div_le_self ArithmeticFunction.vonMangoldt_nonneg
      (by linarith [Real.pi_gt_three])
    _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ 4 * Real.exp (v/4) := by linarith [Real.add_one_le_exp (v/4)]

theorem landau_error_linear {T a v : ℝ} (ht : 1 < T) (ha : 0 < a)
    (hl : a ≤ v) (hh : v ≤ Real.log T / 4) :
    Real.exp v * (Real.log 2 + v + Real.log T)^2 + (Real.log 2 + Real.log T)/v ≤
      (64 + 1 / a) * T := by
  have hv := ha.trans_le hl
  have hL := Real.log_pos ht
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hb : Real.log 2 + v + Real.log T ≤ 8 * Real.exp (Real.log T/4) := by
    linarith [Real.add_one_le_exp (Real.log T/4)]
  have h1 : Real.exp v * (Real.log 2 + v + Real.log T)^2 ≤ 64*T := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hb 2) (Real.exp_nonneg _)).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    rw [mul_left_comm, ← Real.exp_add,show (8:ℝ)^2 = 64 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith : v + 2 * (Real.log T / 4) ≤ Real.log T)).trans_eq
      (Real.exp_log (by linarith))
  have h2' : (Real.log 2 + Real.log T) / v ≤ T / a :=
    div_le_div₀ (by linarith) (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < T)]) ha hl
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  exact add_le_add h1 h2'


theorem landau_exp_band {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T v : ℝ, 1 < T → a ≤ |v| → |v| ≤ Real.log T / 4 →
      ‖landauSum T v‖ ≤ C*T * Real.exp (-|v|/4) := by
  obtain ⟨n,hn,B,hB,hf⟩ := fmzRealLandauFormula_unconditional
  let D := B * (64 + 1/a)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D+4,by positivity,?_⟩
  intro T u hT hlo hhi
  have hnrm : ‖landauSum T u‖ = ‖landauSum T |u|‖ := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,landau_conj,RCLike.norm_conj]
  rw [hnrm]
  let v := |u|
  have hv := ha.trans_le hlo
  have ht : 0 < T := by linarith
  obtain ⟨hp,hd⟩ := hn v hv
  have htwo : PrimePowerIndex 2 := ⟨2,1,by decide,by decide,by norm_num⟩
  let c := (Λ (n v) : ℝ)/(2*Real.pi)
  let k := finitePhaseKernel 0 T (v - Real.log (n v : ℝ))
  have hc : 0 ≤ c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hm : c ≤ 4*Real.exp (v/4) := nearest_decay hv hp (by simpa using hd 2 htwo)
  have hk' (q : ℝ) : ‖finitePhaseKernel 0 T q‖ ≤ T := by
    rw [← integral_phase_eq_finitePhaseKernel]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := 1) (f := fun x : ℝ =>
        Complex.exp (((q : ℂ) * Complex.I) * (x : ℂ)))
      (fun x _ => by rw [Complex.norm_exp]; simp)
    simpa [abs_of_pos ht] using h
  have hk : ‖k‖ ≤ T := hk' _
  have hb : ‖(c : ℂ)*k‖ ≤ (4*Real.exp (v/4))*T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul hm hk (norm_nonneg _) (by positivity)
  have he := (hf T hT v hv).trans (mul_le_mul_of_nonneg_left
    (landau_error_linear hT ha hlo hhi) hB)
  have hq : D*T ≤ D*T * Real.exp (v/4) :=
    le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (div_nonneg hv.le (by norm_num)))
  have hraw : ‖(Real.exp (v/2) : ℂ) * landauSum T v‖ ≤
      (D+4)*T * Real.exp (v/4) := by
    let z := (Real.exp (v/2) : ℂ) * landauSum T v
    have he' : ‖z + (c:ℂ)*k‖ ≤ D*T := by
      exact he.trans_eq (by unfold D;ring)
    have hh := (norm_sub_le (z+(c:ℂ)*k) ((c:ℂ)*k)).trans (add_le_add (he'.trans hq) hb)
    rw [add_sub_cancel_right] at hh
    exact hh.trans_eq (by ring)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hraw
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (v/2))).mp
  refine hraw.trans_eq ?_
  change _ = _ * (_ * Real.exp (-v/4))
  rw [mul_left_comm,← Real.exp_add]
  ring_nf

end RiemannResearch.Analysis.FZInterval
