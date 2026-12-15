import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import Mathlib.Tactic

/-! # The raw exponential sum on the high-frequency plateau

The self-pairs contribute exactly one, independently of the heights.
The reference amplitude costs at most 1/(π|ξ|). Distinct occurrences
with equal ordinates remain in the real cosine sum.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing TentFourierIntegral
open DyadicPrimeGapZeroMode (ranks)

def raw (T ξ : ℝ) := ∑ i ∈ ranks T, wave ξ (-(position T i))

def rawPower (T ξ : ℝ) := ‖raw T ξ‖^2 / countD T

def offDiagonal (T ξ : ℝ) :=
  (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i,
    Real.cos (2 * Real.pi * ξ * (position T j - position T i))) / countD T

theorem rawPower_continuous (T : ℝ) : Continuous (rawPower T) := by
  unfold rawPower raw wave
  fun_prop

theorem rawPower_nonneg (T ξ : ℝ) : 0 ≤ rawPower T ξ :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem rawPower_eq {T : ℝ} (hd : 0 < countD T) (ξ : ℝ) :
    rawPower T ξ = 1 + offDiagonal T ξ := by
  let f := fun u : ℝ => Real.cos (2 * Real.pi * ξ * u)
  have he : ‖raw T ξ‖^2 = ∑ i ∈ ranks T, ∑ j ∈ ranks T,
      f (position T j - position T i) := by
    have h : ((‖raw T ξ‖^2 : ℝ) : ℂ) =
        ∑ i ∈ ranks T, ∑ j ∈ ranks T, wave ξ (position T j - position T i) := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,raw,map_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wave_conj,neg_neg,wave_add,neg_add_eq_sub]
    simpa only [Complex.ofReal_re,Complex.re_sum,wave,Complex.exp_ofReal_mul_I_re,f] using
      congrArg Complex.re h
  have each (i : ℕ) (hi : i ∈ ranks T) :
      (∑ j ∈ ranks T, f (position T j - position T i)) =
      1 + ∑ j ∈ (ranks T).erase i, f (position T j - position T i) := by
    rw [← Finset.sum_erase_add _ _ hi]
    simp [f,add_comm]
  rw [rawPower,he,Finset.sum_congr rfl each,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_one,add_div,show ((ranks T).card:ℝ) / countD T = 1 from div_self hd.ne']
  rfl

theorem reference_decay {a b ξ : ℝ} (hab : a ≤ b) (hx : ξ ≠ 0) :
    ‖∫ x in Ioc a b, wave ξ (-x)‖ ≤ 1 / (Real.pi * |ξ|) := by
  let c := (((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hx)) Complex.I_ne_zero
  have hc' : ‖c‖ = 2 * Real.pi * |ξ| := by
    simp [c,Complex.norm_real,Real.pi_pos.le]
  have h (x : ℝ) : ((1:ℂ) + 0 * (x:ℂ)) * Complex.exp (c * x) = wave ξ (-x) := by
    simp only [zero_mul,add_zero,one_mul,wave,c]
    congr 1
    push_cast
    ring
  have hi := integral_affine_mul_cexp 1 0 c hc a b
  simp_rw [h] at hi
  simp only [zero_mul,add_zero,zero_div,sub_zero] at hi
  have hnorm (x : ℝ) : ‖Complex.exp (c * x)‖ = 1 := by
    simpa only [zero_mul,add_zero,one_mul] using (congrArg norm (h x)).trans (wave_norm _ _)
  rw [← intervalIntegral.integral_of_le hab,hi]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,hnorm,hnorm,norm_div,norm_one,hc']
  exact le_of_eq (by ring)

theorem raw_sub_centered {T B ξ : ℝ} (hl : 0 ≤ lengthU T) (hb : 1 ≤ B)
    (hx : B ≤ |ξ|) : ‖raw T ξ - Z T ξ‖ ≤ 1/B := by
  rw [Z_eq,raw,sub_sub_cancel]
  refine (reference_decay (sub_nonneg.mp hl) (abs_pos.mp (by linarith))).trans ?_
  have hp : 0 < B := by linarith
  exact one_div_le_one_div_of_le hp (hx.trans (le_mul_of_one_le_left (abs_nonneg _)
    (by linarith [Real.pi_gt_three])))

private theorem squared_change {x y d B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 1 ≤ d) (hb : 1 ≤ B) (he : |x - y| ≤ 1 / B) :
    |x^2/d - y^2/d| ≤ 2 / (B*Real.sqrt d) * (y^2/d + 1) := by
  have hp : 0 < B := by linarith
  have hd0 : 0 < d := by linarith
  have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd
  have hs0 : 0 < Real.sqrt d := by linarith
  have ha : x ≤ y+1 := by linarith [abs_le.mp he, (one_div_le_one_div_of_le
    (show (0:ℝ) < 1 by norm_num) hb)]
  have hm : (x+y)*Real.sqrt d ≤ 2*(y^2+d) := by
    have hu := mul_le_mul_of_nonneg_right ha hs0.le
    nlinarith only [hu, sq_nonneg (y-Real.sqrt d),Real.sq_sqrt hd0.le,
      mul_le_mul_of_nonneg_right hs hs0.le,sq_nonneg y]
  rw [← sub_div,show x^2-y^2 = (x+y)*(x-y) by ring,abs_div,abs_of_pos hd0,abs_mul,
    abs_of_nonneg (add_nonneg hx hy)]
  calc
    _ ≤ (1/B * (x+y))/d := by
      rw [mul_comm (x+y)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he
        (add_nonneg hx hy)) hd0.le
    _ ≤ _ := by
      field_simp
      linarith only [hm]

theorem power_change {T B ξ : ℝ} (hd : 1 ≤ countD T) (hl : 0 ≤ lengthU T)
    (hb : 1 ≤ B) (hx : B ≤ |ξ|) :
    |rawPower T ξ - periodogram T ξ| ≤
      2 / (B*Real.sqrt (countD T)) * (periodogram T ξ + 1) :=
  squared_change (norm_nonneg _) (norm_nonneg _) hd hb
    ((abs_norm_sub_norm_le _ _).trans (raw_sub_centered hl hb hx))

end RiemannResearch.Analysis.ExactDyadicUnfolding
