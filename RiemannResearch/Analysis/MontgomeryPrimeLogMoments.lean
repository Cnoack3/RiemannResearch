import RiemannResearch.Analysis.MontgomeryPrimeFourthResponse
import RiemannResearch.Analysis.MontgomeryPrimeProbeMertensTests
import RiemannResearch.Analysis.MontgomeryPrimeProbeLogSpectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Moments of the scaled Mangoldt measure

Use the centered Mertens test estimate of `MontgomeryPrimeProbeMertensTests`.
Both variables in the fourth moment below use the same cutoff. The
diagonal and all powers are included before expanding the polynomial.
-/
noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter MeasureTheory Set
open scoped Topology BigOperators

def scaledMoment (T : ℝ) (k : ℕ) :=
  ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, logAtom T n * (Real.log n / Real.log T)^k

theorem scaledMoment_abel {T : ℝ} (ht : 1 < T) (k : ℕ) :
    scaledMoment T k - 1/((k:ℝ)+1) =
      primeLogTest (Real.log T) (fun y => y^k) / (Real.log T)^(k+1) := by
  have hp := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hi : (∫ y in (0:ℝ)..Real.log T, y^k) =
      Real.log T^(k+1) / ((k:ℝ)+1) := by
    rw [integral_pow]
    simp
  rw [primeLogTest,Real.exp_log hp,hi,sub_div,Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [logAtom,primeAtomWeight,div_pow,pow_succ]
    ring
  · field_simp

theorem scaledMoment_error :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ Real.log T → 1 < T → ∀ k : ℕ,
      |scaledMoment T k - 1/((k:ℝ)+1)| ≤ C*(1+(k:ℝ))/Real.log T := by
  obtain ⟨C,hC,h⟩ := primeLogTest_uniform
  refine ⟨C,hC,?_⟩
  intro T hL ht k
  let L := Real.log T
  have h1 : 1 ≤ L := by unfold L; linarith
  have h0 := zero_lt_one.trans_le h1
  have ha (x : ℝ) (hx : x ∈ Icc 0 L) : |x^k| ≤ L^k := by
    rw [abs_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_pow_left₀ hx.1 hx.2 _
  have hb (x : ℝ) (hx : x ∈ Icc 1 (L-1)) :
      |(k:ℝ) * x^(k-1)| ≤ (k:ℝ)*L^k := by
    have hx' := zero_le_one.trans hx.1
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hx' (show x ≤ L by linarith [hx.2]) _).trans
      (pow_le_pow_right₀ h1 (Nat.sub_le k 1))) (Nat.cast_nonneg k)
  have hh := h hL (pow_nonneg h0.le k) (by positivity : 0 ≤ (k:ℝ)*L^k)
    (fun y => hasDerivAt_pow k y) (by fun_prop) ha hb
  rw [scaledMoment_abel ht,abs_div,abs_of_pos (pow_pos h0 (k+1))]
  apply (div_le_div_of_nonneg_right hh (pow_nonneg h0.le (k+1))).trans_eq
  change C * (L^k + (k:ℝ)*L^k) / L^(k+1) = C*(1+(k:ℝ))/L
  rw [pow_succ]
  field_simp

theorem scaledMoment_limit (k : ℕ) :
    Tendsto (fun T => scaledMoment T k) atTop (𝓝 (1/((k:ℝ)+1))) := by
  obtain ⟨C,_,h⟩ := scaledMoment_error
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (Real.tendsto_log_atTop.const_div_atTop (C*(1+(k:ℝ))))
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_gt_atTop (1:ℝ)] with T hl ht
  rw [Real.norm_eq_abs]
  exact h T hl ht k

def fourthLogMoment (T : ℝ) :=
  ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, ∑ m ∈ Finset.Ioc 0 ⌊T⌋₊,
    logAtom T n * logAtom T m * (logAngle T n - logAngle T m)^4

theorem fourthLogMoment_eq (T : ℝ) :
    fourthLogMoment T = (2*Real.pi)^4 *
      (2*scaledMoment T 4*scaledMoment T 0 - 8*scaledMoment T 3*scaledMoment T 1 +
        6*scaledMoment T 2*scaledMoment T 2) := by
  let s := Finset.Ioc 0 ⌊T⌋₊
  let a := fun (k : ℕ) (n : ℕ) => logAtom T n * (Real.log n / Real.log T)^k
  calc
    _ = (2*Real.pi)^4 *
        (∑ n ∈ s, ∑ m ∈ s, (a 4 n * a 0 m - 4*(a 3 n * a 1 m) +
          6*(a 2 n * a 2 m) - 4*(a 1 n * a 3 m) + a 0 n * a 4 m)) := by
      simp only [fourthLogMoment,Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      unfold a logAngle
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
      simp only [scaledMoment,a,s]
      ring

theorem fourthLogMoment_limit :
    Tendsto fourthLogMoment atTop (𝓝 ((2*Real.pi)^4 / 15)) := by
  have h := ((((scaledMoment_limit 4).const_mul 2).mul (scaledMoment_limit 0)).sub
    (((scaledMoment_limit 3).const_mul 8).mul (scaledMoment_limit 1))).add
      (((scaledMoment_limit 2).const_mul 6).mul (scaledMoment_limit 2))
  have hh := h.const_mul ((2*Real.pi)^4)
  rw [show fourthLogMoment = _ from funext fourthLogMoment_eq]
  convert hh using 2
  norm_num
  ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
