import RiemannResearch.RH.NymanProjectionBoundaryTests
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Finite Gram estimates for localized boundary evaluations -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform ComplexConjugate
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange

private def phase (r : ℝ) := Complex.exp (-(r : ℂ)*Complex.I)

@[simp] private theorem norm_phase (u : ℝ) : ‖phase u‖ = 1 := by simp [phase, Complex.norm_exp]

private theorem phase_sub (u v : ℝ) : phase u * conj (phase v) = phase (u-v) := by
  simp only [phase, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- A finite linear combination of the modulated windows on the rescaled axis. -/
def windowSynthesis {ι : Type*} [Fintype ι] (γ : ι → ℝ) (w : ι → ℝ → ℂ)
    (L t : ℝ) : ℂ := ∑ i, phase (γ i * L * t) * w i t

/-- The off-diagonal Gram entries tend to zero for arbitrary fixed distinct
frequencies. The test functions already incorporate any finite coefficients. -/
theorem window_gram_entry {d : ℝ} (hd : d ≠ 0) (f : ℝ → ℂ)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => ∫ t, phase (d * L n * t) * f t ∂halfLineMeasure) atTop (𝓝 0) := by
  let g := (Ioi (0:ℝ)).indicator f
  have h := Real.zero_at_infty_fourier g
  let a := d / (2*Real.pi)
  have ha : a ≠ 0 := div_ne_zero hd (by positivity)
  have ht : Tendsto (fun n => a * L n) atTop (cocompact ℝ) := by
    rcases lt_or_gt_of_ne ha with hn | hp
    · exact (hL.const_mul_atTop_of_neg hn).mono_right atBot_le_cocompact
    · exact (hL.const_mul_atTop hp).mono_right atTop_le_cocompact
  apply (h.comp ht).congr'
  exact .of_forall fun n => by
    rw [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul]
    calc
      _ = ∫ t, (Ioi (0 : ℝ)).indicator (fun t => phase (d * L n * t) * f t) t := by
        apply integral_congr_ae
        exact .of_forall fun t => by
          by_cases ht : t ∈ Ioi (0 : ℝ)
          · have hz : -2 * Real.pi * t * (a * L n) = -(d * L n * t) := by
              dsimp only [a]
              field_simp [Real.pi_ne_zero]
            simp only [g, indicator_of_mem ht, smul_eq_mul, phase, hz, Complex.ofReal_neg]
          · simp [g, ht]
      _ = _ := integral_indicator measurableSet_Ioi

/-- Exact Gram limit for every fixed linear combination. Equal frequencies
are grouped into one window before applying this result. -/
theorem finite_window_gram {ι : Type*} [Fintype ι] (γ : ι → ℝ) (hγ : Function.Injective γ)
    (w : ι → ℝ → ℂ) (hc : ∀ i, Continuous (w i)) (hs : ∀ i, HasCompactSupport (w i))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => ∫ t, ‖windowSynthesis γ w (L n) t‖^2 ∂halfLineMeasure) atTop
      (𝓝 (∑ i, ∫ t, ‖w i t‖^2 ∂halfLineMeasure)) := by
  classical
  let G := fun n (i j : ι) (t : ℝ) =>
    phase ((γ i-γ j)*L n*t) * (w i t * conj (w j t))
  have gi n i j : Integrable (G n i j) halfLineMeasure := by
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp [G,phase]; fun_prop
    · exact ((hs i).mul_right).mul_left
  have lim i j : Tendsto (fun n => ∫ t, G n i j t ∂halfLineMeasure) atTop
      (𝓝 (if i=j then ((∫ t, ‖w i t‖^2 ∂halfLineMeasure : ℝ) : ℂ) else 0)) := by
    by_cases he : i=j
    · subst j
      simp [G, phase, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_pow, integral_complex_ofReal]
    · simpa [G, he] using window_gram_entry (sub_ne_zero.mpr (hγ.ne he))
        (fun t => w i t * conj (w j t)) hL
  have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ => lim i j))
  have he n : ((∫ t, ‖windowSynthesis γ w (L n) t‖^2 ∂halfLineMeasure : ℝ) : ℂ) =
      ∑ i, ∑ j, ∫ t, G n i j t ∂halfLineMeasure := by
    rw [← integral_complex_ofReal (μ := halfLineMeasure)
      (f := fun t => ‖windowSynthesis γ w (L n) t‖^2)]
    have he' t : ((‖windowSynthesis γ w (L n) t‖^2 : ℝ):ℂ) = ∑ i, ∑ j, G n i j t := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [windowSynthesis, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [G]
      rw [show (γ i-γ j)*L n*t = γ i*L n*t - γ j*L n*t by ring, ← phase_sub]
      ring
    simp_rw [he']
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => gi n i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _ => gi n i j)
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp hsum)
  simpa [← he, Function.comp_def] using ht

/-- Cauchy--Schwarz for the *same* finite family used in the boundary limit,
with its exact squared synthesis norm. -/
theorem window_analysis_bound {ι : Type*} [Fintype ι] (γ : ι → ℝ) (w : ι → ℝ → ℂ)
    (hc : ∀ i, Continuous (w i)) (hs : ∀ i, HasCompactSupport (w i))
    (x : HalfLine) {L : ℝ} (hL : 0 < L) :
    ‖∑ i, windowPair x (γ i) L (w i)‖^2 ≤
      (L * ∫ t, ‖windowSynthesis γ w L t‖^2 ∂halfLineMeasure) * ‖x‖^2 := by
  classical
  let v := fun (i : ι) (t : ℝ) => phase (γ i*t) * w i (t/L)
  have hm (i) : MemLp (fun t => conj (v i t)) 2 halfLineMeasure := by
    apply Continuous.memLp_of_hasCompactSupport
    · dsimp [v,phase]; fun_prop
    · have h : HasCompactSupport (fun t => w i (t/L)) := by
        simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using (hs i).comp_smul (inv_ne_zero hL.ne')
      exact h.mul_left.comp_left (map_zero _)
  let V := fun i => (hm i).toLp _
  have hrep i : ⇑(V i) =ᵐ[halfLineMeasure] fun t => conj (v i t) := (hm i).coeFn_toLp
  have hip i : inner ℂ (V i) x = windowPair x (γ i) L (w i) := by
    rw [L2.inner_def, windowPair]
    apply integral_congr_ae
    filter_upwards [hrep i] with t ht
    simp only [ht, RCLike.inner_apply, RCLike.conj_conj, v, phase, Complex.ofReal_mul]
    ring_nf
  have he : ‖∑ i, V i‖^2 = L * ∫ t, ‖windowSynthesis γ w L t‖^2 ∂halfLineMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    have hv : (⇑(∑ i, V i) : ℝ → ℂ) =ᵐ[halfLineMeasure] fun t => ∑ i, conj (v i t) := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ V, (ae_all_iff.2 hrep)] with t ht htt
      simpa [htt] using ht
    have hchange := integral_comp_mul_left_Ioi' (fun t => ‖∑ i, v i t‖^2) 0 hL
    rw [mul_zero, smul_eq_mul] at hchange
    calc
      _ = ∫ t, ‖∑ i, v i t‖^2 ∂halfLineMeasure := by
        apply integral_congr_ae
        filter_upwards [hv] with t ht
        simp only [ht, ← map_sum, Complex.norm_conj]
      _ = _ := by
        change (∫ t in Ioi (0 : ℝ), ‖∑ i, v i t‖^2) = _
        rw [← hchange]
        congr 1
        apply integral_congr_ae
        exact .of_forall fun t => by
          simp [v,windowSynthesis, mul_div_cancel_left₀ _ hL.ne', mul_assoc]
  simp_rw [← hip]
  rw [← sum_inner, ← he, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

end RiemannResearch.RH.Burnol.Volterra.NymanRange
