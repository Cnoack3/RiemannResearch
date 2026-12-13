import RiemannResearch.Analysis.HalfStepAlias
import RiemannResearch.Analysis.RunRiseGenerating
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Opposite half-steps are necessary for cancellation
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, equations (1)-(3).
Even a non-leading mode forces a partner if the real term test holds.
-/
noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

def signedFrequency (j : ℕ) (i : ℂ × Bool) : ℝ :=
  if i.2 then freq j i.1 else -freq j i.1

def cycleFrequency (j : ℕ) (i : ℂ × Bool) : ℝ :=
  signedFrequency j i / (2 * Real.pi)

theorem group_zero_of_term_test {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} (hb : 0 < b)
    (ht : Tendsto (riseCoeff v b) atTop (𝓝 0)) {i : ℂ × Bool}
    (hi : b ≤ rate j i.1) :
    ∑ k ∈ signedModes j with riseRatio j v b k = riseRatio j v b i,
      riseAmplitude j v b k = 0 := by
  have hr : 1 ≤ ‖riseRatio j v b i‖ := by
    rw [riseRatio_norm, Real.one_le_exp_iff]
    exact mul_nonneg (stride_pos _).le (sub_nonneg.mpr hi)
  apply HalfStepAlias.isolate _ _ _ hr
  have h0 := (runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const hb
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h0).mul (rise_trace_limit hv hj)
  rw [zero_mul] at he
  have he' : Tendsto (riseError j v b) atTop (𝓝 0) := by
    have hw := (Complex.continuous_ofReal.tendsto _).comp he
    rw [Complex.ofReal_zero] at hw
    exact hw
  have h := ht.sub he'
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with r
  rw [riseCoeff_eq j]
  ring

theorem odd_partner {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} (hb : 0 < b)
    (ht : Tendsto (riseCoeff v b) atTop (𝓝 0)) {i : ℂ × Bool}
    (hi : i ∈ signedModes j) (hd : b ≤ rate j i.1) :
    ∃ k ∈ signedModes j, rate j k.1 = rate j i.1 ∧ ∃ m : ℤ, Odd m ∧
      stride v * (cycleFrequency j k - cycleFrequency j i) = (m : ℝ) := by
  let u := fun k => (stride v : ℂ) * riseExponent j b k
  let w := fun k => Complex.exp (u k / 2)
  have hw (k) : w k ^ 2 = riseRatio j v b k := by
    dsimp [w]
    rw [sq, ← Complex.exp_add, add_halves]
    rfl
  have hm (k) (hk : k ∈ signedModes j) : 0 < zeroMult k.1 :=
    multiplicity_pos (Finset.mem_product.mp hk).1
  have hz := group_zero_of_term_test hv hj hb ht hd
  have ha (k) : riseAmplitude j v b k = -(zeroMult k.1 : ℂ) * w k := by
    unfold riseAmplitude w u
    congr 2
    ring
  simp_rw [ha] at hz
  obtain ⟨k,hk,hq,hwk⟩ := HalfStepAlias.partner _ w (riseRatio j v b)
    (fun z => zeroMult z.1) hw hm hi (Complex.exp_ne_zero _) hz
  have hr : rate j k.1 = rate j i.1 := by
    have he := congrArg norm hq
    rw [riseRatio_norm, riseRatio_norm, Real.exp_eq_exp] at he
    linarith only [mul_left_cancel₀ (stride_pos v).ne' he]
  obtain ⟨m,hm',he⟩ := HalfStepAlias.half_period (a := u k) (b := u i) hq hwk
  have him (l) : (u l).im = stride v * signedFrequency j l := by
    unfold u riseExponent signedFrequency
    split <;> simp [Complex.mul_im, Complex.mul_re]
  have hmi := congrArg Complex.im he
  rw [Complex.add_im, him, him] at hmi
  simp [Complex.mul_im,Complex.mul_re] at hmi
  refine ⟨k,hk,hr,m,hm',?_⟩
  unfold cycleFrequency
  field_simp
  linarith only [hmi]

#print axioms group_zero_of_term_test
#print axioms odd_partner
end RiemannResearch.Analysis.PrimeRuns
