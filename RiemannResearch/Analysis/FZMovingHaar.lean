import RiemannResearch.Analysis.FZSharpInterval
import RiemannResearch.Analysis.FZLandauDecay
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualZeroFMZComparison
import RiemannResearch.Analysis.ActualScaledAngularIntervals
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Probability.CompactMomentConvergence
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-!
# Haar law on the full sublogarithmic range of moving scales

The scale may oscillate. The upper end combines the real-frequency Landau
formula of Ford–Meng–Zaharescu (arXiv:1511.06814, Lemma 1) with the
reflection argument in their Lemma 2 and an unconditional Selberg bound.
The lower end uses the real-space period estimate. The normalization and
the sharp arc problem follow Ford–Soundararajan–Zaharescu, arXiv:0805.2745.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem harmonic_band {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, a ≤ |u| → |u| ≤ Real.log T / 8 →
      ‖ordinateSum T u / (Ncount 0 T : ℂ)‖ ≤
        C * (1 / Real.log T + (u / Real.log T)^2) := by
  obtain ⟨A,hA,h⟩ := landau_exp_band ha
  obtain ⟨B,H,hB,hH,hD⟩ := uniformSelbergDensity_quarter
  obtain ⟨c,hc,hn⟩ := exists_count_normalization
  let K := A+128*B/3
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K/c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop H,hn] with T ht hN
  intro u hlu hhu
  have ht1 := hH.trans_le ht
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos ht1
  have hd := rightStrictTail_of_selbergDensity _ _ _ ht0 (hD T ht)
  rw [show 1 / 4 * Real.log T = Real.log T / 4 by ring] at hd
  have he := normalized_ordinate_landau_error_of_selberg_band T u B ht0 hl hB hhu hd
  rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0,div_le_iff₀ ht0] at he
  have hw := (h T u ht1 hlu (by linarith)).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u])))
  have hu : ‖ordinateSum T u‖ ≤ K*T + K * u^2 / Real.log T * T := by
    have he' : 128*B/3 * u^2 / Real.log T * T ≤ K * u^2 / Real.log T * T := by
      have hb : 128*B/3 ≤ K := by unfold K; linarith
      gcongr
    have he'' : A*T ≤ K*T := mul_le_mul_of_nonneg_right (by unfold K; linarith) ht0.le
    linarith [norm_sub_norm_le (ordinateSum T u) (landauSum T u)]
  rw [norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hN).trans
    ((div_le_div_of_nonneg_right hu (by positivity)).trans_eq ?_)
  field_simp

theorem sublog_mode {a : ℝ} (ha : 0 < a) {u : ℝ → ℝ}
    (hlo : ∀ᶠ T : ℝ in atTop, a ≤ |u T|)
    (hhi : Tendsto (fun T => u T / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => ordinateSum T (u T) / (Ncount 0 T : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := harmonic_band ha
  have hl : Tendsto (fun T => 1 / Real.log T) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hb := (hl.add (hhi.pow 2)).const_mul C
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [h,hlo,eventually_gt_atTop (1:ℝ),
    hhi.abs.eventually_lt_const (show |(0:ℝ)| < 1/8 by norm_num)] with T ht hlo' hT hu
  rw [abs_div,abs_of_pos (Real.log_pos hT),div_lt_iff₀ (Real.log_pos hT)] at hu
  exact ht _ hlo' (by linarith)

theorem sublog_haar {a : ℝ} (ha : 0 < a) {β : ℝ → ℝ}
    (hlo : ∀ᶠ T : ℝ in atTop, a ≤ |β T|)
    (hhi : Tendsto (fun T => β T / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => scaledAngularLaw (2*Real.pi*β T) T) atTop (𝓝 angularHaar) := by
  apply ProbabilityMeasure.tendsto_of_dense_test_integrals fourier span_fourier_closure_eq_top
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  have hi : (∫ x : OrdinateAngle, fourier k x ∂(angularHaar : Measure OrdinateAngle)) = 0 := by
    have h := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) k) 0
    simpa [fourierCoeff, angularHaar, Pi.single_apply, hk, Ne.symm hk] using h
  rw [hi]
  let c := (k:ℝ) * (2 * Real.pi)
  have hc : 0 < |c| := abs_pos.mpr (mul_ne_zero (by exact_mod_cast hk) (by positivity))
  have hu := hhi.const_mul c
  simp only [← mul_div_assoc,mul_zero] at hu
  have he := sublog_mode (u:=fun T => c*β T) (mul_pos hc ha)
    (hlo.mono fun T hT => by
      rw [abs_mul c (β T)]
      exact mul_le_mul_of_nonneg_left hT hc.le) hu
  apply he.congr'
  filter_upwards [eventually_count_pos] with T hT
  rw [integral_fourier_scaledAngularLaw _ _ hT]
  dsimp [c]
  rw [mul_assoc]

theorem probability_of_haar {β : ℝ → ℝ}
    (h : Tendsto (fun T => scaledAngularLaw (2*Real.pi*β T) T) atTop (𝓝 angularHaar))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      T / (Ncount 0 T:ℝ) * |sharp (β T) T x y| < ε := by
  filter_upwards [eventually_uniform_fractional_zero_count_of_tendsto h
    (show 0 < ε/2 by positivity), eventually_count_pos,eventually_gt_atTop (0:ℝ)]
    with T ht hN hT
  intro x hx y hy
  have hn : 0 < (Ncount 0 T:ℝ) := by exact_mod_cast hN
  have hs (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |T / (Ncount 0 T:ℝ) * M (β T) T u| < ε/2 := by
    rw [M,show T / (Ncount 0 T:ℝ) * ((starCount (β T) T u-(Ncount 0 T:ℝ)*u)/T) =
        starCount (β T) T u / (Ncount 0 T:ℝ) - u by field_simp]
    have he : starCount (β T) T u =
        ((Finset.univ.filter fun i : Copies T => Int.fract (β T*i.1.1.im) < u).card : ℝ) := by
      let s := Finset.univ.filter fun i : Copies T => Int.fract (β T*i.1.1.im) < u
      calc
        _ = ∑ _ ∈ s, (1:ℝ) := by
          unfold s
          rw [Finset.sum_filter]
          rfl
        _ = (s.card:ℝ) := by simp
    rw [he]
    exact ht _ hu
  rw [sharp,← abs_of_nonneg (by positivity : 0 ≤ T/(Ncount 0 T:ℝ)),← abs_mul,mul_sub]
  exact (abs_sub _ _).trans_lt (by linarith [hs x hx,hs y hy])

/-- The frequency need not have a limit. It can approach zero, grow, or change
sign, subject only to the two indicated asymptotic restrictions. -/
theorem moving_probability {α : ℝ → ℝ}
    (hlo : Tendsto (fun T => |α T| * T) atTop atTop)
    (hhi : Tendsto (fun T => α T / Real.log T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      T / (Ncount 0 T:ℝ) * |sharp (α T) T x y| < ε := by
  obtain ⟨A,hA,h⟩ := uniform_grid
  obtain ⟨c,hc,hn⟩ := exists_count_normalization
  let a := ε*c/(24*A)
  have ha : 0 < a := by unfold a; positivity
  let β (T : ℝ) := if a ≤ |α T| then α T else a
  have hβ (T : ℝ) : a ≤ |β T| := by
    unfold β
    split
    · assumption
    · exact le_abs_self _
  have hβ' : Tendsto (fun T => β T / Real.log T) atTop (𝓝 0) := by
    have ht := hhi.abs.add ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul a)
    simp only [abs_zero,mul_zero,add_zero] at ht
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    simp only [β,Real.norm_eq_abs,Function.comp_apply,← div_eq_mul_inv]
    split
    · exact le_add_of_nonneg_right (div_nonneg ha.le (Real.log_pos hT).le)
    rw [abs_of_pos (div_pos ha (Real.log_pos hT))]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hp := probability_of_haar (sublog_haar ha (Eventually.of_forall hβ) hβ') hε
  filter_upwards [hp,hn,eventually_gt_atTop (1:ℝ),eventually_gt_atTop (1/a),
    hlo.eventually (eventually_gt_atTop (1/a)),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with T hb hN ht ht' hq hl
  intro x hx y hy
  by_cases hu : a ≤ |α T|
  · simpa only [β,if_pos hu] using hb x hx y hy
  have ht0 : 0 < T := by linarith
  have hl0 := Real.log_pos ht
  have hq' := (div_lt_iff₀ ha).mp hq
  have hα : 0 < |α T| := by
    by_contra! he
    have hz : |α T| = 0 := le_antisymm he (abs_nonneg _)
    rw [hz,zero_mul,zero_mul] at hq'
    linarith
  have hsize : (1/|α T|+T/(1/|α T|)+1)/T ≤ 3*a := by
    rw [div_le_iff₀ ht0, show T / (1 / |α T|) = T * |α T| by field_simp]
    have h1 : 1/|α T| ≤ a*T := (div_le_iff₀ hα).mpr (by linarith)
    linarith [(div_lt_iff₀ ha).mp ht',mul_le_mul_of_nonneg_left (le_of_not_ge hu) ht0.le]
  have hlog : 1+Real.log (T+4) ≤ 6*Real.log T := by
    have hh := Real.log_le_log (show 0 < T+4 by linarith) (show T+4 ≤ 5*T by linarith)
    rw [Real.log_mul (by norm_num) ht0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num)]
  have hgrid := h T ht.le (1/|α T|) (by positivity) (α T) (by rw [one_div_one_div]) x hx y hy
  rw [mul_div_assoc] at hgrid
  have hj : |sharp (α T) T x y| ≤ A*(6*Real.log T*(3*a)) :=
    hgrid.trans (mul_le_mul_of_nonneg_left (mul_le_mul hlog hsize (by positivity)
      (by positivity)) hA.le)
  refine (mul_le_mul (div_le_div_of_nonneg_left ht0.le (by positivity) hN)
    hj (abs_nonneg _) (by positivity)).trans_lt ?_
  rw [show T / (c*T*Real.log T) * (A*(6*Real.log T*(3*a))) = 3*ε/4 by
    unfold a; field_simp; ring]
  linarith

#print axioms moving_probability

end RiemannResearch.Analysis.FZInterval
