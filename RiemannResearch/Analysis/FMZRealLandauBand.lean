import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly

/-!
# Uniform real frequencies on the signed Landau contour

The proof uses Ford–Meng–Zaharescu, Lemma 1,
https://arxiv.org/pdf/1511.06814 (p. 5), in logarithmic coordinates.
The normalized error is bounded uniformly over the real-frequency band.
-/
noncomputable section
open Filter
open scoped Topology BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate ZeroOrdinate

def PrimePowerIndex (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k

/-- The published real-base Landau formula. Writing x=exp(v) turns the
unshifted sum ∑ x^ρ into exp(v/2) times the repository's centered sum.
The nearest prime power can be chosen arbitrarily in a tie. -/
def FMZRealLandauFormula : Prop :=
  ∃ n : ℝ → ℕ, (∀ v : ℝ, 0 < v → PrimePowerIndex (n v) ∧
    ∀ m : ℕ, PrimePowerIndex m → |Real.exp v - (n v : ℝ)| ≤ |Real.exp v - (m : ℝ)|) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 < T → ∀ v : ℝ, 0 < v →
    ‖(Real.exp (v/2) : ℂ) * landauSum T v +
      (((Λ (n v) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
        finitePhaseKernel 0 T (v - Real.log (n v : ℝ))‖ ≤
      C * (Real.exp v * (Real.log 2 + v + Real.log T)^2 + (Real.log 2 + Real.log T)/v)

private theorem phase_le_length {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    ‖finitePhaseKernel 0 T t‖ ≤ T := by
  rw [← integral_phase_eq_finitePhaseKernel]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (C := 1) (f := fun x : ℝ => Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ)))
    (fun x _ => by rw [Complex.norm_exp]; simp)
  simpa [abs_of_nonneg hT] using h

private theorem nearest_mangoldt_le {v : ℝ} (hv : 0 < v) {n : ℕ}
    (hn : PrimePowerIndex n) (hd : |Real.exp v - (n : ℝ)| ≤ |Real.exp v - 2|) :
    (Λ n : ℝ) / (2 * Real.pi) ≤ 3 * Real.exp (v/2) := by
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
    _ ≤ 3 * Real.exp (v/2) := by linarith [Real.add_one_le_exp (v/2)]

/-- The two explicit errors of FMZ Lemma 1 are bounded on the logarithmic
frequency interval, uniformly at both endpoints after height normalization. -/
private theorem formula_error_le {T v : ℝ} (hT : 1 < T)
    (hlo : Real.exp (-(Real.log T)/4) ≤ v) (hhi : v ≤ Real.log T/8) :
    Real.exp v * (Real.log 2 + v + Real.log T)^2 + (Real.log 2 + Real.log T)/v ≤
      68 * T * Real.exp (v/2) := by
  let L := Real.log T
  let E := Real.exp (L/4)
  let H := Real.exp (L/2)
  let Q := Real.exp (v/2)
  change Real.exp (-L/4) ≤ v at hlo
  change v ≤ L/8 at hhi
  change Real.exp v * (Real.log 2 + v + L)^2 + (Real.log 2 + L)/v ≤ 68*T*Q
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ L := Real.log_nonneg hT.le
  have hv : 0 < v := (Real.exp_pos _).trans_le hlo
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hH : 0 ≤ H := (Real.exp_pos _).le
  have hQ : 0 < Q := Real.exp_pos _
  have hQ1 : 1 ≤ Q := Real.one_le_exp_iff.mpr (by linarith)
  have hQE : Q ≤ H := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have heL : Real.exp L = T := Real.exp_log hT0
  have hEE : E^2 = H := by
    dsimp [E,H]; rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hHH : H^2 = T := by
    calc
      _ = Real.exp L := by dsimp [H]; rw [pow_two, ← Real.exp_add]; congr 1; ring
      _ = T := heL
  have hQQ : Q^2 = Real.exp v := by
    dsimp [Q]; rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hEL : 1 + L/4 ≤ E := by
    simpa only [add_comm] using Real.add_one_le_exp (L/4)
  have habs : 0 ≤ Real.log 2 + v + L := by
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hsize : Real.log 2 + v + L ≤ 8*E := by linarith
  have hsq : (Real.log 2 + v + L)^2 ≤ (8*E)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsize) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hE) habs)]
  have hfirst : Q*(Real.log 2 + v + L)^2 ≤ 64*T := by
    calc
      _ ≤ H*(8*E)^2 := mul_le_mul hQE hsq (sq_nonneg _) hH
      _ = 64*(E^2)*H := by ring
      _ = 64*T := by rw [hEE, ← hHH]; ring
  have hEt : E ≤ T*v := by
    calc
      _ ≤ Real.exp (3*L/4) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp L * Real.exp (-L/4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ T*v := by rw [heL]; exact mul_le_mul_of_nonneg_left hlo hT0.le
  have hsecond : (Real.log 2 + L)/v ≤ 4*T := (div_le_iff₀ hv).mpr (by linarith)
  have hsecondQ : (Real.log 2 + L)/v ≤ 4*T*Q :=
    hsecond.trans (le_mul_of_one_le_right (by positivity) hQ1)
  calc
    _ = Q*(Q*(Real.log 2 + v + L)^2) + (Real.log 2 + L)/v := by rw [← hQQ]; ring
    _ ≤ Q*(64*T) + 4*T*Q :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst hQ.le) hsecondQ
    _ = _ := by ring

/-- FMZ Lemma 1 implies the sole real-frequency band input of Fourier synthesis.
All cutoffs, treatment of the nearest prime power and endpoint estimates are internal. -/
theorem realLandauBand_of_FMZ_formula (h : FMZRealLandauFormula) : RealLandauBand := by
  obtain ⟨n,hn,C,hC,hformula⟩ := h
  refine ⟨3+68*C, by positivity, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
  intro v hlo hhi
  let Q := Real.exp (v/2)
  let c := (Λ (n v) : ℝ)/(2*Real.pi)
  let k := finitePhaseKernel 0 T (v - Real.log (n v : ℝ))
  have hT0 : 0 < T := by linarith
  have hv : 0 < v := (Real.exp_pos _).trans_le hlo
  have hQ : 0 < Q := Real.exp_pos _
  have hc : 0 ≤ c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  obtain ⟨hprime,hd⟩ := hn v hv
  have htwo : PrimePowerIndex 2 := ⟨2,1,by decide, by decide, by norm_num⟩
  have hcoef : c ≤ 3*Q :=
    nearest_mangoldt_le hv hprime (by simpa using hd 2 htwo)
  have hk : ‖k‖ ≤ T := phase_le_length hT0.le _
  have hmain : ‖(c : ℂ)*k‖ ≤ (3*Q)*T := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul hcoef hk (norm_nonneg _) (by positivity)
  have hf := (hformula T hT v hv).trans
    (mul_le_mul_of_nonneg_left (formula_error_le hT hlo hhi) hC)
  change ‖(Q : ℂ)*landauSum T v+(c : ℂ)*k‖ ≤ C*(68*T*Q) at hf
  have hraw : Q*‖landauSum T v‖ ≤ (3+68*C)*T*Q := by
    calc
      _ = ‖(Q : ℂ)*landauSum T v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ]
      _ = ‖((Q : ℂ)*landauSum T v+(c : ℂ)*k)-(c : ℂ)*k‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖(Q : ℂ)*landauSum T v+(c : ℂ)*k‖+‖(c : ℂ)*k‖ := norm_sub_le _ _
      _ ≤ C*(68*T*Q)+(3*Q)*T := add_le_add hf hmain
      _ = _ := by ring
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  apply (div_le_iff₀ hT0).mpr
  apply (mul_le_mul_iff_right₀ hQ).mp
  calc
    _ ≤ _ := hraw
    _ = _ := by ring

end RiemannResearch.Analysis.GeneralFrequencyFMZ
