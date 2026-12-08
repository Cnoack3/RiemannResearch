import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Analysis.SinePalmRankTail
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Variation of the sine Palm Fredholm series under enlargement of the window

The determinant integrands of each order are between zero and one. Integrating
over the added part of the product box gives a modulus controlled by the
difference of exponentials of the window lengths.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open SinePalmRankTail RiemannResearch.RH.Pareto.ResidueMellin

private theorem palmMoment_nested {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) (k : ℕ) :
    |palmWindowMoment c d k - palmWindowMoment a b k| ≤
      ((c+d)^k - (a+b)^k) / k.factorial := by
  let B (u v : ℝ) := Set.univ.pi (fun _ : Fin k => Ioc (-u) v)
  let f (x : Fin k → ℝ) := (Matrix.of (fun i j => reducedSineKernel (x i) (x j))).det
  have sub : B a b ⊆ B c d := by
    intro x hx i hi
    obtain ⟨h₁,h₂⟩ := hx i hi
    exact ⟨(neg_le_neg hac).trans_lt h₁, h₂.trans hbd⟩
  have subae : B a b ≤ᵐ[volume] B c d := ae_of_all _ fun _ hx => sub hx
  have hvol {u v : ℝ} (huv : -u ≤ v) :
      (∫ _ : Fin k → ℝ in B u v, (1 : ℝ)) = (u+v)^k := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simpa [B, Measure.real, sub_neg_eq_add, add_comm v u] using
      (Real.volume_pi_Ioc_toReal (a := fun _ : Fin k => -u) (b := fun _ => v) (fun _ => huv))
  have hpos (x : Fin k → ℝ) : 0 ≤ f x := (reducedSineKernel_posSemidef x).det_nonneg
  have hub (x : Fin k → ℝ) : f x ≤ 1 := reducedSineKernel_det_le_one x
  have cf : Continuous f := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      (Real.continuous_sinc.comp
        (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))).sub
      ((Real.continuous_sinc.comp (continuous_const.mul (continuous_apply i))).mul
       (Real.continuous_sinc.comp (continuous_const.mul (continuous_apply j))))
  have hi : IntegrableOn (fun _ : Fin k → ℝ => (1 : ℝ)) (B c d) :=
    integrableOn_const (by simp [B, Real.volume_pi_Ioc])
  have hf : IntegrableOn f (B c d) :=
    hi.mono' cf.aestronglyMeasurable (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos x)] using hub x)
  have hlo := setIntegral_mono_set hf (ae_of_all _ fun x => hpos x) subae
  have hhi := setIntegral_mono_set (hi.sub hf) (ae_of_all _ fun x => sub_nonneg.mpr (hub x)) subae
  change (∫ x in B a b, 1 - f x) ≤ ∫ x in B c d, 1 - f x at hhi
  rw [integral_sub (hi.mono_set sub) (hf.mono_set sub), integral_sub hi hf,
    hvol (show -a ≤ b by linarith), hvol (show -c ≤ d by linarith)] at hhi
  unfold palmWindowMoment
  change |(∫ x in B c d, f x) / _ - (∫ x in B a b, f x) / _| ≤ _
  rw [← sub_div, abs_div, Nat.abs_cast, abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact div_le_div_of_nonneg_right (by linarith only [hhi]) (Nat.cast_nonneg _)

private theorem lengthSeries (w : ℝ) :
    HasSum (fun k : ℕ => w^k / (k.factorial : ℝ)) (Real.exp w) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp w

/-- Absolute convergence of the signed two-sided sine-Palm Fredholm series. -/
theorem palmSignedSummable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable (fun k : ℕ => (-1 : ℝ)^k * palmWindowMoment a b k) := by
  apply (lengthSeries (a+b)).summable.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (palmWindowMoment_bounds ha hb k).1]
  exact (palmWindowMoment_bounds ha hb k).2

/-- An explicit model modulus, independent of any arithmetic premise or
realization of the point process. -/
theorem palmTwoGapVoid_nested_modulus {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) :
    |palmTwoGapVoid c d - palmTwoGapVoid a b| ≤ Real.exp (c+d) - Real.exp (a+b) := by
  let u (k : ℕ) := (-1 : ℝ)^k * palmWindowMoment c d k - (-1 : ℝ)^k * palmWindowMoment a b k
  have hu : Summable u := (palmSignedSummable (ha.trans hac) (hb.trans hbd)).sub
    (palmSignedSummable ha hb)
  have ht : palmTwoGapVoid c d - palmTwoGapVoid a b = ∑' k, u k := by
    unfold palmTwoGapVoid
    exact ((palmSignedSummable (ha.trans hac) (hb.trans hbd)).hasSum.sub
      (palmSignedSummable ha hb).hasSum).tsum_eq.symm
  have he := (lengthSeries (c+d)).sub (lengthSeries (a+b))
  rw [ht, ← Real.norm_eq_abs, ← he.tsum_eq]
  refine (norm_tsum_le_tsum_norm hu.norm).trans (hu.norm.tsum_le_tsum (fun k => ?_) he.summable)
  simp only [u, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, ← sub_div]
  exact palmMoment_nested ha hb hac hbd k

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.palmTwoGapVoid_nested_modulus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms palmTwoGapVoid_nested_modulus

end RiemannResearch.Analysis.PrimeCountingWindow
