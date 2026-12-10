import RiemannResearch.Analysis.LogarithmicPrimePairFourierLocalization
import RiemannResearch.Analysis.LogarithmicFejerAngularArc
import RiemannResearch.Analysis.LogarithmicFejerPositiveMajorant
import RiemannResearch.Analysis.RadialCosineMass
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational interval masses for the logarithmic prime-pair problem

All interval tests below use ordinary Lebesgue measure in the additive frequency
variable. After unfolding by log X, a fixed rational mesh controls every bounded
cosine frequency. A slowly increasing sequence of compact intervals suffices for
the previously established Fejér tail estimate.

The arithmetic hypothesis concerns the actual centered von Mangoldt polynomial.
Positivity of the uncentered coefficients supplies the needed short-range upper
bound from the interval of unfolded radius 1 / 4.
-/

noncomputable section
open Filter MeasureTheory Set AddCircle
open scoped Topology BigOperators ArithmeticFunction

namespace RiemannResearch.Analysis.LogarithmicPrimePairs
open FractionalFejer RadialCosineMass

/-- Power per additive frequency before rescaling. Both arithmetic sites use the annular cut. -/
def centeredSpectrum (A B X : ℝ) (x : ℝ) : ℝ :=
  ‖polynomial (Finset.Ioc ⌊A*X⌋₊ ⌊B*X⌋₊) (fun n => Λ n - 1) (x : Circle₁)‖^2

private theorem spectrum_cont (A B X : ℝ) : Continuous (centeredSpectrum A B X) :=
  (((continuous_polynomial _ _).norm.pow 2).comp (by fun_prop))

/-- Raw interval mass at an unfolded angular radius, divided by X. -/
def spectralIntervalMass (A B X r : ℝ) : ℝ :=
  (∫ x in -(r/Real.log X)..(r/Real.log X), centeredSpectrum A B X x) / X

/-- The arithmetic input at positive rational radii uses no kernel or lag weights. -/
def RationalSpectralIntervalMass (A B : ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → Tendsto (fun X => spectralIntervalMass A B X q) atTop
    (𝓝 (2*(B-A)*(q : ℝ)))

private def diagonalDensity (A B X : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊A*X⌋₊ ⌊B*X⌋₊, (Λ n-1)^2) / (X*Real.log X)

private def radialDensity (A B X t : ℝ) : ℝ :=
  (centeredSpectrum A B X (t / Real.log X) +
    centeredSpectrum A B X (-(t / Real.log X))) / (X * Real.log X)

private theorem radial_cont (A B X : ℝ) : Continuous (radialDensity A B X) :=
  (((spectrum_cont A B X).comp (continuous_id.div_const _)).add
    ((spectrum_cont A B X).comp (continuous_id.div_const _).neg)).div_const _

/-- Fold a symmetric interval, retaining both orientations and the dilation Jacobian. -/
private theorem fold_interval (f : ℝ → ℝ) (hf : Continuous f) (R : ℝ) {X L : ℝ}
    (hX : X ≠ 0) (hL : L ≠ 0) :
    (∫ t in (0 : ℝ)..R, (f (t/L) + f (-(t/L))) / (X*L)) =
      (∫ x in -(R/L)..(R/L), f x) / X := by
  have ha := intervalIntegral.integral_comp_div (a := 0) (b := R) f hL
  have hb := intervalIntegral.integral_comp_div (a := 0) (b := R) (fun x => f (-x)) hL
  simp only [zero_div, smul_eq_mul] at ha hb
  rw [intervalIntegral.integral_comp_neg f, neg_zero] at hb
  have hc := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-(R/L)) 0) (hf.intervalIntegrable 0 (R/L))
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (f := fun t => f (t / L)) (g := fun t => f (-(t / L)))
    ((hf.comp (continuous_id.div_const _)).intervalIntegrable _ _)
    ((hf.comp (continuous_id.div_const _).neg).intervalIntegrable _ _), ha, hb]
  rw [← hc]
  field_simp
  ring

private theorem integral_radial_eq {X : ℝ} (hX : 1 < X) (A B R : ℝ) :
    (∫ t in (0 : ℝ)..R, radialDensity A B X t) = spectralIntervalMass A B X R :=
  fold_interval _ (spectrum_cont A B X) _ (by linarith) (Real.log_pos hX).ne'

private theorem eventually_primitive_excess {A B : ℝ} (hAB : A < B)
    (hA : 0 < A) (h : RationalSpectralIntervalMass A B) (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) R,
      |∫ y in (0 : ℝ)..t, radialDensity A B X y - 2*diagonalDensity A B X| ≤ ε := by
  let F (X t : ℝ) := ∫ y in (0 : ℝ)..t, radialDensity A B X y
  have hm : ∀ᶠ X : ℝ in atTop, MonotoneOn (F X) (Ici 0) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    intro a ha b hb hab
    apply intervalIntegral.integral_mono_interval le_rfl ha hab _
      ((radial_cont A B X).intervalIntegrable 0 b)
    exact Eventually.of_forall fun t => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by linarith) (Real.log_pos hX).le)
  have hq (q : ℚ) (hq : 0 ≤ q) :
      Tendsto (fun X => F X q) atTop (𝓝 ((2*(B-A))*(q : ℝ))) := by
    rcases eq_or_lt_of_le hq with h0 | hp
    · subst q
      simp [F]
    apply (h q hp).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    exact (integral_radial_eq hX A B _).symm
  have hd : Tendsto (diagonalDensity A B) atTop (𝓝 (B-A)) := annular_centered_diagonal_limit hA hAB
  have hd' := (Metric.tendsto_nhds.1 hd) (ε/(4*((R:ℝ)+1))) (by positivity)
  filter_upwards [eventually_uniform_primitive (by linarith : 0 ≤ 2*(B-A)) hm hq R (half_pos hε),
    hd']
    with X hF hD
  intro t ht
  rw [Real.dist_eq] at hD
  have hmul := (lt_div_iff₀ (by positivity : 0 < 4*((R:ℝ)+1))).mp hD
  have hE : |(diagonalDensity A B X - (B-A)) * (2*t)| ≤ ε/2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (abs_nonneg (diagonalDensity A B X - (B-A)))]
  rw [intervalIntegral.integral_sub ((radial_cont A B X).intervalIntegrable _ _)
    intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change |F X t - t*(2*diagonalDensity A B X)| ≤ _
  calc
    _ = |(F X t - 2*(B-A)*t) - ((diagonalDensity A B X - (B-A))*(2*t))| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith [hF t ht])

/-- The angular Fourier mode is exactly a bounded-frequency cosine probe of the radial excess. -/
theorem localMode_eq_radial_cosine {X R : ℝ} (hX : 1 < X) (hR : 0 ≤ R)
    (hr : R / Real.log X ≤ 1 / 2) (A B : ℝ) (h : ℕ) :
    localMode A B X (chord ((R/Real.log X : ℝ) : Circle₁)) h =
      ∫ t in (0 : ℝ)..R, Real.cos ((2*Real.pi*h/Real.log X)*t) *
        (radialDensity A B X t - 2*diagonalDensity A B X) := by
  let L := Real.log X
  let k := 2*Real.pi*(h : ℝ)
  let f (x : ℝ) := Real.cos (k*x) * centeredPowerExcess A B X (x : Circle₁)
  have hx : 0 < X := by linarith
  have hl : 0 < L := Real.log_pos hX
  have hc : Continuous (fun x : ℝ => centeredPowerExcess A B X (x : Circle₁)) :=
    (spectrum_cont A B X).sub continuous_const
  have hf : Continuous f := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hc
  rw [localMode, cosineMoment, integral_centralArc_eq_interval (div_nonneg hR hl.le) hr]
  simp_rw [fourier_coe_re, Int.cast_natCast]
  change (∫ x in -(R/L)..R/L, f x)/X = _
  rw [← fold_interval f hf R hx.ne' hl.ne']
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [f, k, L, radialDensity, centeredPowerExcess, centeredSpectrum, diagonalDensity]
  rw [mul_neg, Real.cos_neg]
  rw [show 2*Real.pi*(h : ℝ)/Real.log X*t = 2*Real.pi*h*(t/Real.log X) by ring]
  ring

/-- On each fixed compact angular window all lags up to v log X are controlled simultaneously. -/
theorem eventually_localModes_of_intervalMass {A B v : ℝ} (hA : 0 < A) (hAB : A < B)
    (hv : 0 < v) (h : RationalSpectralIntervalMass A B) (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ j ≤ shiftWidth v X,
      |localMode A B X (chord (((R:ℝ)/Real.log X : ℝ) : Circle₁)) j| ≤ ε := by
  let C := 1 + (2*Real.pi*v)*(R:ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [eventually_primitive_excess hAB hA h R (div_pos hε hC),
    eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (2*(R:ℝ))]
    with X hP hX hg
  intro j hj
  have hl := Real.log_pos hX
  have hvj : (j : ℝ) ≤ v * Real.log X :=
    (show (j:ℝ) ≤ (shiftWidth v X : ℝ) by exact_mod_cast hj).trans
      (Nat.floor_le (mul_pos hv hl).le)
  have hk : |2*Real.pi*j/Real.log X| ≤ 2*Real.pi*v := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_left hvj (show 0 ≤ 2*Real.pi by positivity)]
  rw [localMode_eq_radial_cosine hX (Nat.cast_nonneg R) ((div_le_iff₀ hl).mpr (by linarith))]
  apply (abs_cosine_integral_le _ ((radial_cont A B X).sub continuous_const)
    (Nat.cast_nonneg R) _ hP).trans
  calc
    _ ≤ C * (ε/C) := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg R)))
      (div_nonneg hε.le hC.le)
    _ = ε := by field_simp

/-- The raw Fejér energy at width 2 is controlled by the centered spectrum on the
single interval of unfolded radius 1 / 4 and the unweighted Plancherel mass. -/
theorem uncentered_energy_le_quarterMass (A : ℝ) {B X : ℝ} (hB : 0 ≤ B)
    (hX : 1 < X) (hL : 1 ≤ Real.log X) :
    annularEnergy A B 2 X (fun n => Λ n) / (X*(Real.log X)^2) ≤
      64 * (spectralIntervalMass A B X (1 / 4) + B) := by
  let I := Finset.Ioc ⌊A*X⌋₊ ⌊B*X⌋₊
  let L := Real.log X
  let q : ℝ := (1 / 4)/L
  let H := shiftWidth 2 X
  let r := 2*L-(H:ℝ)
  have hx : 0 < X := by linarith
  have hl : 0 < L := Real.log_pos hX
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ 1 / 2 := (div_le_iff₀ hl).mpr (by change 1 ≤ L at hL; linarith)
  have hH : (H:ℝ) ≤ 2*L := Nat.floor_le (by positivity)
  have hH' : 2*L < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : 0 ≤ r := sub_nonneg.mpr hH
  have hr' : r ≤ 1 := by dsimp [r]; linarith
  have hsum : (H:ℝ)+r = 2*L := by dsimp [r]; ring
  have hqH : q*((H:ℝ)+r) ≤ 1 / 2 := by rw [hsum]; dsimp [q]; field_simp; norm_num
  have he := energy_le_single_interval I (fun n => Λ n)
    (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) H hr hr' hq hqH
  rw [hsum] at he
  let f (x : ℝ) := ‖polynomial I (fun _ => 1) (x : Circle₁)‖^2
  let M := ∫ x in -q..q, centeredSpectrum A B X x
  have hf : Continuous f := ((continuous_polynomial I (fun _ => 1)).norm.pow 2).comp (by fun_prop)
  have hplain : (∫ x in -q..q, f x) ≤ (I.card : ℝ) := by
    rw [show (∫ x in -q..q, f x) = ∫ t in centralArc (chord (q : Circle₁)),
      ‖polynomial I (fun _ => 1) t‖^2 ∂haarAddCircle from
        (integral_centralArc_eq_interval hq.le hq'
          (fun t : Circle₁ => ‖polynomial I (fun _ => 1) t‖^2)).symm]
    apply (setIntegral_le_integral
      (((continuous_polynomial I (fun _ => 1)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun t => sq_nonneg _)).trans_eq
    change (∫ t : Circle₁, ‖polynomial I (fun _ => 1) t‖^2 ∂haarAddCircle) = (I.card : ℝ)
    simpa using integral_polynomial_sq I (fun _ => (1 : ℝ))
  have hadd (t : Circle₁) : polynomial I (fun n => Λ n) t =
      polynomial I (fun n => Λ n-1) t + polynomial I (fun _ => 1) t := by
    unfold polynomial
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  have hraw : (∫ x in -q..q, ‖polynomial I (fun n => Λ n) (x : Circle₁)‖^2) ≤
      2*(M+I.card) := by
    calc
      _ ≤ ∫ x in -q..q, 2*(centeredSpectrum A B X x + f x) := by
        apply intervalIntegral.integral_mono_on (by linarith)
          ((((continuous_polynomial I (fun n => Λ n)).norm.pow 2).comp
            (by fun_prop)).intervalIntegrable _ _)
          (((spectrum_cont A B X).add hf).const_mul _ |>.intervalIntegrable _ _)
        intro x _
        change ‖polynomial I (fun n => Λ n) (x : Circle₁)‖^2 ≤
          2*(centeredSpectrum A B X x + f x)
        rw [hadd]
        let z := polynomial I (fun n => Λ n-1) (x : Circle₁)
        let w := polynomial I (fun _ => 1) (x : Circle₁)
        change ‖z+w‖^2 ≤ 2*(‖z‖^2+‖w‖^2)
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans
          (by nlinarith [sq_nonneg (‖z‖-‖w‖)])
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          ((spectrum_cont A B X).intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
        dsimp only [M]
        linarith
  have hi : (I.card : ℝ) ≤ B*X := by
    dsimp [I]
    rw [Nat.card_Ioc]
    exact (show ((⌊B*X⌋₊ - ⌊A*X⌋₊ : ℕ) : ℝ) ≤ ⌊B*X⌋₊ by
      exact_mod_cast Nat.sub_le _ _).trans (Nat.floor_le (mul_nonneg hB hx.le))
  have hc := he.trans (mul_le_mul_of_nonneg_left hraw (by positivity))
  have hM : spectralIntervalMass A B X (1 / 4) = M/X := rfl
  rw [hM]
  change energy H r I (fun n => Λ n) / (X*L^2) ≤ _
  apply (div_le_iff₀ (mul_pos hx (sq_pos_of_pos hl))).2
  calc
    energy H r I (fun n => Λ n) = (q * energy H r I (fun n => Λ n))*(4*L) := by
      dsimp [q]
      field_simp
      <;> ring
    _ ≤ (4*(2*L) * (2*(M + I.card)))*(4*L) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (4*(2*L) * (2*(M + B*X)))*(4*L) := by gcongr
    _ = _ := by field_simp; ring

/-- Bounded mass at a single rational radius supplies the required width-one upper
bound for the actual pair count, including pairs crossing the annular endpoint. -/
theorem eventually_sharp_one_le_quarterMass {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ∀ᶠ X : ℝ in atTop, sharpPairAverage A B 1 X ≤ 32*(spectralIntervalMass A B X (1 / 4)+B) := by
  have hdiff := uncentered_energy_sub_triangle_limit hA hAB (by norm_num : (0:ℝ)<2)
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hdiff.eventually (eventually_gt_nhds (show 0 < 2*(B-A) by linarith))] with X hX hL he
  have ht : 0 ≤ trianglePairAverage A B 1 X := by
    unfold trianglePairAverage
    apply div_nonneg _ (mul_nonneg (by linarith) (Real.log_pos hX).le)
    apply Finset.sum_nonneg
    intro j hj
    have hw : (j : ℝ) ≤ (shiftWidth 1 X : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hj).2
    have hw' := hw.trans (Nat.floor_le (mul_nonneg zero_le_one (Real.log_pos hX).le))
    exact mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ (Real.log_pos hX)).2 hw'))
      (pairBlock_nonneg _ _ _ _)
  have hs := (triangle_increment_bounds A B zero_lt_one (by norm_num : (1:ℝ)<2) hX).1
  have hb := uncentered_energy_le_quarterMass A (hA.trans hAB).le hX hL
  linarith

private theorem growing_choice (P : ℕ → ℝ → Prop) (hP : ∀ n, ∀ᶠ X : ℝ in atTop, P n X) :
    ∃ n : ℝ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ X in atTop, P (n X) X := by
  classical
  choose b hb using fun n => eventually_atTop.1 (hP n)
  let n (X : ℝ) := Nat.findGreatest (fun m => b m ≤ X) ⌊X⌋₊
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (b m), eventually_ge_atTop (m : ℝ)] with X hbX hmX
    exact Nat.le_findGreatest (Nat.le_floor hmX) hbX
  refine ⟨n, hn, ?_⟩
  filter_upwards [hn.eventually_ge_atTop 1] with X hx
  exact hb (n X) X (Nat.findGreatest_of_ne_zero rfl (by omega : n X ≠ 0))

/-- Rational unweighted interval masses imply the full centered Fejér-energy law,
with the upper bound for the exterior supplied by the radius 1 / 4 itself. -/
theorem centered_energy_of_intervalMass {A B u : ℝ}
    (hA : 0 < A) (hAB : A < B) (hu : 0 < u) (h : RationalSpectralIntervalMass A B) :
    Tendsto (fun X => annularEnergy A B u X (fun n => Λ n-1)/(X*(Real.log X)^2))
      atTop (𝓝 ((B-A)*u)) := by
  let δ (n : ℕ) (X : ℝ) := chord ((((n+1 : ℕ) : ℝ)/Real.log X : ℝ) : Circle₁)
  have hP (n : ℕ) : ∀ᶠ X : ℝ in atTop, (0 < δ n X ∧ δ n X ≤ 1) ∧
      (n : ℝ) ≤ δ n X * Real.log X ∧
      |localCovariance A B u X (δ n X)| ≤ 1/((n : ℝ)+1) := by
    let R := n+1
    have hR : 0 < (R:ℝ) := by dsimp [R]; positivity
    let e := (1/((n:ℝ)+1))/(u^2+1)
    have he : 0 < e := by dsimp [e]; positivity
    filter_upwards [eventually_localModes_of_intervalMass hA hAB hu h R he,
      eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (2*(R:ℝ)),
      Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi*(R:ℝ))] with X hm hX hL hg hg'
    have hl := Real.log_pos hX
    have hr := div_pos hR hl
    have hb := angular_chord_bounds hr.le
      ((div_le_iff₀ hl).mpr (by linarith) : (R : ℝ) / Real.log X ≤ 1 / 2)
    have hδ : 0 < δ n X := (by positivity : 0 < 4*((R:ℝ)/Real.log X)).trans_le hb.1
    have hδ' : δ n X ≤ 1 := hb.2.trans (by
      rw [← mul_div_assoc, div_le_iff₀ hl]; linarith)
    have hg'' := mul_le_mul_of_nonneg_right hb.1 hl.le
    rw [mul_assoc, div_mul_cancel₀ _ hl.ne'] at hg''
    have hnr : (n:ℝ) ≤ 4*(R:ℝ) := by dsimp [R]; push_cast; linarith
    refine ⟨⟨hδ,hδ'⟩, hnr.trans hg'', (abs_localCovariance_le_modes hu hX hL hm).trans_eq ?_⟩
    dsimp [e]
    field_simp
  obtain ⟨n, hn, hg⟩ := growing_choice _ hP
  have hn' : Tendsto (fun X => (n X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hgrow : Tendsto (fun X => δ (n X) X * Real.log X) atTop atTop :=
    tendsto_atTop_mono' _ (hg.mono (fun _ hX => hX.2.1)) hn'
  have hz : Tendsto (fun X => 1 / ((n X : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hn'.atTop_add tendsto_const_nhds)
  have hq := h (1 / 4 : ℚ) (by norm_num)
  have hq' : Tendsto (fun X => spectralIntervalMass A B X (1 / 4)) atTop (𝓝 ((B-A)/2)) := by
    convert hq using 1 <;> norm_num
    ring
  have hqm := hq'.eventually_lt_const (by linarith : (B-A)/2 < (B-A)/2+1)
  let S := 32*((B-A)/2+1+B)
  have hS : 0 < S := by dsimp [S]; linarith
  have hs : ∀ᶠ X : ℝ in atTop, sharpPairAverage A B 1 X ≤ S := by
    filter_upwards [eventually_sharp_one_le_quarterMass hA hAB, hqm] with X hb hm
    dsimp [S]
    linarith
  have hδ := hg.mono fun _ hX => hX.1
  exact centered_energy_of_localCovariance_tail hA hAB hu _ hδ hgrow
    (tendsto_centered_offArc_of_sharp_bound hA hAB hS hs hu _ hδ hgrow)
    (squeeze_zero_norm' (hg.mono fun _ hX => hX.2.2) hz)

/-- The sharp arithmetic law follows from the rational interval-mass input at all fixed radii. -/
theorem sharpPairAverage_of_intervalMass {A B d : ℝ}
    (hA : 0 < A) (hAB : A < B) (h : RationalSpectralIntervalMass A B) (hd : 0 < d) :
    Tendsto (sharpPairAverage A B d) atTop (𝓝 ((B - A)*d)) :=
  sharpPairAverage_of_centered_energy hA hAB
    (fun _ hu => centered_energy_of_intervalMass hA hAB hu h) hd

end RiemannResearch.Analysis.LogarithmicPrimePairs
