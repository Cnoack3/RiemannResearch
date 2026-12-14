import RiemannResearch.Analysis.PrimeHeatPoisson
import RiemannResearch.Analysis.PrimeHeatHarmonics
import RiemannResearch.Analysis.PrimeHeatBranch
import RiemannResearch.Analysis.PrimeLogResolvent
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute Poisson summation of the prime readings

Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Sections 5 and 6.
First sum the norms on the harmonic side. Applying the resulting
single-prime formula at the real part of the tilt majorizes the sample side.
-/
noncomputable section
open LSeries
open scoped Real FourierTransform
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

def primeWave (j h a : ℝ) (w : ℂ) (l : ℤ) (p : ℕ) : ℂ :=
  let z := heatNode (2*π/h) w l
  samplingPhase a l * (deriv (inverseHeat j) z * term primeLog (inverseHeat j z) p) / h

def primePoint (j h a : ℝ) (w : ℂ) (p r : ℕ) : ℂ :=
  primeLog p * laplaceHeat j (Real.log p) w (h*((r:ℝ)+a))

private theorem node_right {j : ℝ} (hj : 0 < j) {w : ℂ}
    (hw : 1 / 2 + 3 / (16 * j) < w.re) (h : ℝ) (l : ℤ) :
    1 < (inverseHeat j (heatNode (2*π/h) w l)).re :=
  inverseHeat_one hj (by rwa [heatNode_re])

private theorem phase_norm (a : ℝ) (l : ℤ) : ‖samplingPhase a l‖ = 1 := by
  simp [samplingPhase,Complex.norm_exp]

private theorem term_exp (s : ℂ) (p : ℕ) :
    term primeLog s p = primeLog p * Complex.exp (-(Real.log p : ℂ)*s) := by
  by_cases hp : p = 0
  · simp [hp,primeLog]
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp
  have he : Complex.log (p:ℂ) = Real.log p := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg p)).symm
  rw [term_of_ne_zero hp,Complex.cpow_def_of_ne_zero hn,he,neg_mul,
    Complex.exp_neg,div_eq_mul_inv]


theorem primeWave_summable {j h : ℝ} (hj : 0 < j) (hh : 0 < h) (a : ℝ)
    {w : ℂ} (hw : 1 / 2 + 3 / (16 * j) < w.re) :
    Summable (Function.uncurry (primeWave j h a w)) := by
  have hw' : 0 < w.re := lt_trans (by positivity) hw
  let z := heatNode (2*π/h) w
  let F := fun q : ℤ × ℕ => ‖term primeLog (inverseHeat j (z q.1)) q.2‖
  have hs : Summable F := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _ : 0 ≤ F)).mpr
    exact ⟨fun l => Summable.norm (primeLogResolvent_eq (node_right hj hw h l)).1,
      summable_primeMass hj (by positivity) hw'⟩
  apply Summable.of_norm_bounded (hs.div_const h)
  rintro ⟨l,p⟩
  dsimp only [Function.uncurry,primeWave,F,z]
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hh.le,norm_mul,
    phase_norm,one_mul,norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
    (inverseHeat_deriv_le hj (by rwa [heatNode_re]))) hh.le


private theorem wave_eq {j h : ℝ} (hj : 0 < j) (hh : 0 < h) (a : ℝ)
    {w : ℂ} (hw : 0 < w.re) {p : ℕ} (hp : p.Prime) (l : ℤ) :
    primeWave j h a w l p = primeLog p *
      (𝓕 (heatPulse j h (Real.log p) w) (l:ℝ) * samplingPhase a l) := by
  have hL := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  rw [fourier_heatPulse hj hh hL hw,primeWave]
  dsimp only
  rw [term_exp]
  ring

theorem prime_poisson {j h a : ℝ} (hj : 0 < j) (hh : 0 < h)
    (ha : 0 < a) (ha' : a < 1) {w : ℂ} (hw : 1 / 2 + 3 / (16 * j) < w.re) (p : ℕ) :
    HasSum (primePoint j h a w p) (∑' l, primeWave j h a w l p) := by
  by_cases hp : p.Prime
  · have hw' : 0 < w.re := lt_trans (by positivity) hw
    have hL := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    simp_rw [wave_eq hj hh a hw' hp,tsum_mul_left]
    exact (heat_poisson hj hh ha ha' hL hw').mul_left _
  · have hp0 : primePoint j h a w p = (fun _ => 0) := by
      funext r
      simp [primePoint,primeLog,hp]
    simp [hp0,primeWave,term_exp,primeLog,hp]

private theorem point_norm (j h a : ℝ) (w : ℂ) (p r : ℕ) :
    (‖primePoint j h a w p r‖ : ℂ) = primePoint j h a w.re p r := by
  by_cases hp : p.Prime
  · have hL := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    simp only [primePoint,primeLog,if_pos hp,laplaceHeat,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hL.le,Real.norm_of_nonneg (heatWeight_nonneg _ _ _),
      Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_add]
  · simp [primePoint,primeLog,hp]

theorem primePoint_summable {j h a : ℝ} (hj : 0 < j) (hh : 0 < h)
    (ha : 0 < a) (ha' : a < 1) {w : ℂ} (hw : 1 / 2 + 3 / (16 * j) < w.re) :
    Summable (Function.uncurry (primePoint j h a w)) := by
  have hu : 1 / 2 + 3 / (16 * j) < (w.re:ℂ).re := hw
  have hs := (primeWave_summable hj hh a hu).prod_symm.prod
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun p =>
    (prime_poisson hj hh ha ha' hw p).summable.norm, ?_⟩
  change Summable (fun p => ∑' r, ‖primePoint j h a w p r‖)
  have ht : Summable (fun p => (∑' l, primeWave j h a w.re l p).re) :=
    (Complex.reCLM.hasSum hs.hasSum).summable
  apply ht.congr
  intro p
  have he := (prime_poisson hj hh ha ha' hu p).tsum_eq
  rw [← he]
  have hc (r : ℕ) := point_norm j h a w p r
  simp_rw [← hc,← Complex.ofReal_tsum,Complex.ofReal_re]

theorem full_poisson {j h a : ℝ} (hj : 0 < j) (hh : 0 < h)
    (ha : 0 < a) (ha' : a < 1) {w : ℂ} (hw : 1 / 2 + 3 / (16 * j) < w.re) :
    HasSum (fun r => ∑' p, primePoint j h a w p r)
      ((∑' l, shiftedHeat j (2*π/h) (samplingPhase a) l w) / h) := by
  have hs := primePoint_summable hj hh ha ha' hw
  have he : (∑' r, ∑' p, primePoint j h a w p r) =
      (∑' l, shiftedHeat j (2*π/h) (samplingPhase a) l w) / h := by
    rw [hs.tsum_comm]
    simp_rw [fun p => (prime_poisson hj hh ha ha' hw p).tsum_eq]
    rw [(primeWave_summable hj hh a hw).tsum_comm,← tsum_div_const]
    apply tsum_congr
    intro l
    simp only [primeWave,tsum_div_const,tsum_mul_left]
    rw [show (∑' n, term primeLog (inverseHeat j (heatNode (2*π/h) w l)) n) =
      primeLogResolvent (inverseHeat j (heatNode (2*π/h) w l)) from
        (primeLogResolvent_eq (node_right hj hw h l)).2]
    rfl
  rw [← he]
  exact hs.prod_symm.prod.hasSum

#print axioms full_poisson
end RiemannResearch.Analysis.PrimeRuns
