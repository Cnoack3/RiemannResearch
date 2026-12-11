import RiemannResearch.Analysis.DyadicMovingPrimePeak
import RiemannResearch.Analysis.DyadicPrimeAxisWeights

/-!
# Summing spectral power at the arithmetic axes of actual dyadic zeros

The multiplicities, height normalization and signed comparison are those of
`DyadicSignedPairRemainder`. The Landau error is summed before taking a relative
error. The quadratic term uses the Chebyshev bound on the sum of log q.
-/

noncomputable section
open Filter Finset Zeta23
open ArithmeticFunction hiding log
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open MontgomeryPrimeTrace PrimeCountingWindow ActualZeroOrdinate DyadicZeroWasserstein

def axisFrequency (T : ℝ) (n : ℕ) : ℝ := Real.log n / Real.log T

def axisSample (T : ℝ) (n : ℕ) : ℝ :=
  (rawPower T (axisFrequency T n) - complexPower T (axisFrequency T n)).re

def axisMultiplier (T : ℝ) : ℝ := (2*Real.pi)^2 * mass T / T^2

def axisError (T : ℝ) (n : ℕ) : ℂ :=
  ((2*Real.pi : ℝ):ℂ) * (contourAmplitude T (Real.log n)/(T:ℂ)) + (axisMain n:ℂ)

/-- The signed cross term, the positive error square and the complex row. -/
theorem axis_sample_exact {T : ℝ} (hT : 1 < T) (hD : 0 < mass T) (n : ℕ) :
    axisMultiplier T * axisSample T n = axisMain n ^ 2 -
      2 * axisMain n * (axisError T n).re + ‖axisError T n‖^2 -
        axisMultiplier T * (complexPower T (axisFrequency T n)).re := by
  have ht : 0 < T := by linarith
  let z := ((2*Real.pi : ℝ):ℂ) * (contourAmplitude T (Real.log n)/(T:ℂ))
  have hr : axisMultiplier T * (rawPower T (axisFrequency T n)).re = ‖z‖^2 := by
    rw [rawPower_eq_norm_sq,axisFrequency,div_mul_cancel₀ _ (Real.log_pos hT).ne']
    change axisMultiplier T * (((‖contourAmplitude T (Real.log n)‖^2 : ℝ):ℂ)/(mass T:ℂ)).re = _
    rw [← Complex.ofReal_div,Complex.ofReal_re]
    simp only [axisMultiplier,z,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht, abs_of_pos Real.pi_pos]
    field_simp [ht.ne',hD.ne']
    <;> ring
  have he : axisError T n = z + (axisMain n:ℂ) := rfl
  rw [axisSample,Complex.sub_re,mul_sub,hr,he]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero]
  ring

/-- Exact finite signed decomposition before any estimate or passage to a limit. -/
theorem aggregate_axis_exact {T : ℝ} (hT : 1 < T) (hD : 0 < mass T) (s : Finset ℕ) :
    axisMultiplier T * (∑ n ∈ s, axisSample T n) =
      axisReferenceMass s - 2 * (∑ n ∈ s, axisMain n * (axisError T n).re) +
      (∑ n ∈ s, ‖axisError T n‖^2) -
      axisMultiplier T * ∑ n ∈ s, (complexPower T (axisFrequency T n)).re := by
  simp only [axisReferenceMass,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun n _ => (axis_sample_exact hT hD n).trans (by ring)

private theorem axis_error_bound :
    ∃ K > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 1 < n →
      ‖axisError T n‖ ≤ K * horizontalLogRate T * (Real.log n)^2 := by
  obtain ⟨C,hC,h⟩ := integer_axis_amplitude_error
  have hc : 0 < 2*Real.pi := by positivity
  refine ⟨2*Real.pi*C,by positivity,?_⟩
  filter_upwards [h] with T ht n hn
  let b := vonMangoldt n / (2*Real.pi*Real.sqrt n)
  have hm : (2*Real.pi)*b = axisMain n := by dsimp [b,axisMain]; field_simp
  have he : axisError T n = ((2*Real.pi:ℝ):ℂ) *
      (contourAmplitude T (Real.log n)/(T:ℂ)+(b:ℂ)) := by
    rw [mul_add,← Complex.ofReal_mul,hm,axisError]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  calc
    _ ≤ (2*Real.pi)*(C*horizontalLogRate T*(Real.log n)^2) :=
      mul_le_mul_of_nonneg_left (ht n hn) hc.le
    _ = _ := by ring

theorem axis_multiplier_normalization :
    Tendsto (fun T : ℝ => axisMultiplier T * (T/Real.log T)) atTop (𝓝 (2*Real.pi)) := by
  have h := dyadic_mass_limit.const_mul ((2*Real.pi)^2)
  have he : (2*Real.pi)^2*(1/(2*Real.pi)) = 2*Real.pi := by field_simp
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have ht : T ≠ 0 := by linarith
  dsimp [axisMultiplier]
  field_simp [ht,(Real.log_pos hT).ne']

private theorem axis_row_bound :
    ∃ B > (0:ℝ), ∀ᶠ T : ℝ in atTop, 1 < T ∧ 0 < mass T ∧
      ∀ n : ℕ, 1 < n → |axisMultiplier T * (complexPower T (axisFrequency T n)).re| ≤
        B * n * (Real.log T)^2 / T := by
  obtain ⟨C,hC,hrow⟩ := exists_complexPower_physical_envelope
  obtain ⟨d,D,hd,_,hm⟩ := dyadic_mass_bounds
  let b := 2*Real.pi+1
  have hb : 0 < b := by dsimp [b]; positivity
  have hh := axis_multiplier_normalization.eventually_le_const
    (show 2*Real.pi < b by dsimp [b]; linarith)
  refine ⟨b*(4*C),by positivity,?_⟩
  filter_upwards [hh,hm,eventually_ge_atTop (3:ℝ)] with T hnorm hmass hT
  have ht : 0 < T := by linarith
  have hT' : 1 < T := by linarith
  have hL := Real.log_pos hT'
  have hD : 0 < mass T := (mul_pos (mul_pos hd ht) hL).trans_le hmass.1
  have hsc : 0 ≤ axisMultiplier T := by unfold axisMultiplier; positivity
  have hmul : axisMultiplier T ≤ b * Real.log T / T := by
    apply (le_div_iff₀ ht).2
    apply (div_le_iff₀ hL).1
    convert hnorm using 1
    ring
  refine ⟨hT',hD,?_⟩
  intro n hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hv : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlog : Real.log (2*T+3) ≤ 2*Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by linarith)
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T+1 by linarith)])
      _ = _ := by rw [Real.log_mul ht.ne' ht.ne']; ring
  have hc := hrow (Real.log n) T hT'.le (axisFrequency T n) (div_mul_cancel₀ _ hL.ne')
  rw [abs_of_pos hv,Real.exp_log hn0] at hc
  have hz : |(complexPower T (axisFrequency T n)).re| ≤ (4*C)*n*Real.log T := by
    calc
      _ ≤ ‖complexPower T (axisFrequency T n)‖ := Complex.abs_re_le_norm _
      _ ≤ 2*(n:ℝ)*C*(2*Real.log T) := hc.trans
        (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = _ := by ring
  rw [abs_mul,abs_of_nonneg hsc]
  calc
    _ ≤ (b*Real.log T/T)*((4*C)*n*Real.log T) :=
      mul_le_mul hmul hz (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem sample_error_le {T : ℝ} (hT : 1 < T) (hD : 0 < mass T) (n : ℕ) :
    |axisMultiplier T * axisSample T n - axisMain n ^ 2| ≤
      2 * axisMain n * ‖axisError T n‖ + ‖axisError T n‖^2 +
      |axisMultiplier T * (complexPower T (axisFrequency T n)).re| := by
  rw [axis_sample_exact hT hD, abs_le]
  have ha : 0 ≤ 2*axisMain n := mul_nonneg (by norm_num) (axisMain_nonneg _)
  have he := abs_le.mp (Complex.abs_re_le_norm (axisError T n))
  have h₁ := mul_le_mul_of_nonneg_left he.1 ha
  have h₂ := mul_le_mul_of_nonneg_left he.2 ha
  have h₃ := le_abs_self (axisMultiplier T * (complexPower T (axisFrequency T n)).re)
  have h₄ := neg_abs_le (axisMultiplier T * (complexPower T (axisFrequency T n)).re)
  constructor <;> nlinarith only [h₁,h₂,h₃,h₄,sq_nonneg ‖axisError T n‖]

/-- Uniform total absolute error on any finite selection of prime powers. -/
theorem aggregate_axis_remainder :
    ∃ C > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ X : ℝ, 2 ≤ X → ∀ s ⊆ primePowerAxes X,
      (∑ n ∈ s, |axisMultiplier T * axisSample T n - axisMain n ^ 2|) ≤
        C * (horizontalLogRate T * Real.sqrt X * (Real.log X)^2 +
          (horizontalLogRate T)^2 * X * (Real.log X)^3 + X^2 * (Real.log T)^2 / T) := by
  obtain ⟨K,hK,he⟩ := axis_error_bound
  obtain ⟨B,hB,hrow⟩ := axis_row_bound
  let A := 2*Real.log 4+16
  let D := Real.log 4+4+1537/Real.log 2
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let C := 2*K*A+K^2*D+B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [he,hrow] with T herr hh X hX s hs
  obtain ⟨hT,hm,hr⟩ := hh
  let H := horizontalLogRate T
  let V := Real.log X
  let L := Real.log T
  have ht : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos hT
  have hH : 0 ≤ H := div_nonneg (sq_nonneg _) hL.le
  have hX0 : 0 ≤ X := by linarith
  have hV : 0 ≤ V := Real.log_nonneg (by linarith)
  have hsub : s ⊆ Ioc 0 ⌊X⌋₊ := fun n hn => (mem_filter.mp (hs hn)).1
  have hcard : (s.card:ℝ) ≤ X := calc
    _ ≤ ((Ioc 0 ⌊X⌋₊).card:ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ X := by simpa using Nat.floor_le hX0
  have ha : ∑ n ∈ s, axisMain n ≤ A * Real.sqrt X :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => axisMain_nonneg n)).trans
      (Zeta23.Cheb.sum_vonMangoldt_div_sqrt_le (by linarith : 1 ≤ X))
  have hd := primePowerAxes_log_sum (by linarith : 1 ≤ X) hs
  change ∑ n ∈ s, Real.log n ≤ D*X at hd
  have hpoint (n : ℕ) (hn : n ∈ s) :
      |axisMultiplier T * axisSample T n - axisMain n^2| ≤
      (2*K*H*V^2)*axisMain n + (K^2*H^2*V^3)*Real.log n + B*X*L^2/T := by
    have hq := (mem_filter.mp (hs hn)).2
    have hnX : (n:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Ioc.mp (hsub hn)).2).trans (Nat.floor_le hX0)
    have hv : 0 < Real.log n := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hvX : Real.log n ≤ V := Real.log_le_log (by exact_mod_cast hq.pos) hnX
    have hnerr := herr n hq.one_lt
    have hlin : ‖axisError T n‖ ≤ K*H*V^2 := hnerr.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvX 2) (mul_nonneg hK.le hH))
    have hsq : ‖axisError T n‖^2 ≤ (K^2*H^2*V^3)*Real.log n := by
      calc
        _ ≤ (K*H*(Real.log n)^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hnerr 2
        _ = (K^2*H^2*(Real.log n)^3)*Real.log n := by ring
        _ ≤ _ := by gcongr
    have hrow' : |axisMultiplier T * (complexPower T (axisFrequency T n)).re| ≤ B*X*L^2/T :=
      (hr n hq.one_lt).trans (by gcongr)
    apply (sample_error_le hT hm n).trans
    have hn' := mul_le_mul_of_nonneg_left hlin (mul_nonneg (by norm_num : (0:ℝ)≤2) (axisMain_nonneg n))
    linarith only [hn',hsq,hrow']
  apply (sum_le_sum hpoint).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  calc
    _ ≤ (2*K*H*V^2)*(A*Real.sqrt X) + (K^2*H^2*V^3)*(D*X) + X*(B*X*L^2/T) := by
      gcongr
    _ = (2*K*A)*(H*Real.sqrt X*V^2) + (K^2*D)*(H^2*X*V^3) + B*(X^2*L^2/T) := by ring
    _ ≤ C*(H*Real.sqrt X*V^2 + H^2*X*V^3 + X^2*L^2/T) := by
      have hc₁ : 2*K*A ≤ C := by dsimp [C]; nlinarith [mul_nonneg (sq_nonneg K) hD.le]
      have hc₂ : K^2*D ≤ C := by dsimp [C]; nlinarith [mul_pos hK hA]
      have hc₃ : B ≤ C := by dsimp [C]; nlinarith [mul_pos hK hA,mul_nonneg (sq_nonneg K) hD.le]
      calc
        _ ≤ C*(H*Real.sqrt X*V^2) + C*(H^2*X*V^3) + C*(X^2*L^2/T) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc₁ (by positivity))
            (mul_le_mul_of_nonneg_right hc₂ (by positivity)))
            (mul_le_mul_of_nonneg_right hc₃ (by positivity))
        _ = _ := by ring

end RiemannResearch.Analysis.DyadicSignedPairRemainder
