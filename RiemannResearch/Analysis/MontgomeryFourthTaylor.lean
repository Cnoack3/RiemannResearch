import RiemannResearch.Analysis.MontgomeryPrimeLogMoments
import RiemannResearch.Analysis.MontgomeryPrimeFourthResponse
import RiemannResearch.Analysis.MontgomeryPrimePairDeterminant
import RiemannResearch.Analysis.SineGaussianMoment
import Mathlib.Tactic

/-!
# Uniform Taylor error for the signed prime response

The coefficient 28 is computed before summing over prime powers.
The remainder has a sign for all phases, even outside the first lobe.
-/
noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

theorem cosine_defect_fourth (x : ℝ) :
    x^2/2 - (1 - Real.cos x) ≤ x^4/24 := by
  by_cases h : x = 0
  · simp [h]
  have hs := GaussianGapTests.one_sub_sinc_sq_le (x/2)
  have hid : 1 - Real.cos x = (x^2/2) * Real.sinc (x/2)^2 := by
    rw [Real.sinc_of_ne_zero (div_ne_zero h (by norm_num : (2:ℝ) ≠ 0)),
      show Real.cos x = 1-2*Real.sin (x/2)^2 by
        have ht := Real.cos_two_mul_eq_one_sub (x/2)
        rw [show 2*(x/2)=x by ring] at ht
        exact ht]
    field_simp
    ring
  rw [hid]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

theorem fourthResponse_taylor (x : ℝ) :
    0 ≤ 28*x^4 - fourthResponse x ∧ 28*x^4 - fourthResponse x ≤ 21*x^6 := by
  let d := 1 - Real.cos x
  have hp : 0 ≤ d := sub_nonneg.mpr (Real.cos_le_one x)
  have hu : d ≤ x^2/2 := by
    unfold d
    linarith only [Real.one_sub_sq_div_two_le_cos (x := x)]
  have he : 28*x^4 - fourthResponse x =
      112*(x^2/2-d)*(x^2/2+d) + 128*d^3 - 32*d^4 := by
    unfold d fourthResponse
    ring
  have h1 : (x^2/2-d)*(x^2/2+d) ≤ x^4/24*x^2 :=
    mul_le_mul (cosine_defect_fourth x) (by linarith) (by positivity) (by positivity)
  have h2 := pow_le_pow_left₀ hp hu 3
  exact ⟨sub_nonneg.mpr ((le_abs_self _).trans (fourthResponse_abs _)),
    by linarith only [he,h1,h2,pow_nonneg hp 4,show 0 ≤ x^6 by positivity]⟩

theorem fourthDensity_taylor {T u : ℝ} (ht : 1 < T) (hu : 0 ≤ u) :
    |28*fourthLogMoment T*u^4 - fourthDensity T u| ≤
      (probeDiagonalMass T)^2 * (21*(2*Real.pi*u)^6) := by
  rw [fourthDensity_eq, fourthLogMoment, ← logAtom_sum,pow_two]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun n hn => ?_
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun m hm => ?_
  let x := u*(logAngle T n-logAngle T m)
  have h := fourthResponse_taylor x
  have hlim : x^6 ≤ (2*Real.pi*u)^6 := by
    have hx := pow_le_pow_left₀ (abs_nonneg _) (logAngle_phase ht hu hn hm) 6
    change |x|^6 ≤ _ at hx
    rw [show (6:ℕ) = 2*3 by rfl,pow_mul,sq_abs,← pow_mul] at hx
    exact hx
  have he : 28*(logAtom T n*logAtom T m*(logAngle T n-logAngle T m)^4)*u^4 -
        logAtom T n*logAtom T m*fourthResponse x =
      logAtom T n*logAtom T m*(28*x^4-fourthResponse x) := by unfold x; ring
  rw [he, abs_of_nonneg (mul_nonneg (mul_nonneg (logAtom_nonneg ht n)
    (logAtom_nonneg ht m)) h.1)]
  rw [mul_comm (logAtom T m) (logAtom T n)]
  exact mul_le_mul_of_nonneg_left (h.2.trans (mul_le_mul_of_nonneg_left hlim (by norm_num)))
    (mul_nonneg (logAtom_nonneg ht _) (logAtom_nonneg ht _))

end RiemannResearch.Analysis.MontgomeryPrimeTrace
