import RiemannResearch.Analysis.DyadicPrimePeakProfile
import RiemannResearch.Analysis.DyadicCentralShapeEnergy
import RiemannResearch.Analysis.DyadicPrimeAxisWeights
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrated mass of a moving prime peak

The bounded-offset dyadic sinc profile can be integrated on a fixed compact
interval. We retain the Jacobian in the original unfolded frequency u.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder

private def peakDensity (T u : ℝ) : ℝ := (rawPower T u - complexPower T u).re

private def peakProfile (T : ℝ) (p : ℕ) (y : ℝ) : ℝ :=
  primePowerNormalization T p * peakDensity T ((Real.log p+y/T)/Real.log T)

private def sincDensity (y : ℝ) : ℝ := (Real.sinc (y/2))^2/(2*Real.pi)

/-- Signed continuous mass in one unfolded peak window, of half-width R/(T log T). -/
def primeWindowArea (T R : ℝ) (p : ℕ) : ℝ :=
  ∫ u in (Real.log p-R/T)/Real.log T..(Real.log p+R/T)/Real.log T, peakDensity T u

private theorem continuous_peakDensity {T : ℝ} (hT : 1 ≤ T) : Continuous (peakDensity T) := by
  have hr : Continuous (rawPower T) := by
    have he := funext (rawPower_eq_pair_sum hT)
    rw [he]
    unfold ZeroOrdinate.phase
    fun_prop
  exact Complex.continuous_re.comp (hr.sub (continuous_complexPower T))

private theorem uniform_peak_profile {ι : Type*} {l : Filter ι} {T : ι → ℝ} {p : ι → ℕ}
    (hT : Tendsto T l atTop) (hp : ∀ᶠ i in l, (p i).Prime)
    (hc : ∀ᶠ i in l, (p i:ℝ) ≤ (Real.log (T i))^2)
    (hs : Tendsto (fun i => relativePrimeScale (T i) (p i)) l (𝓝 0))
    {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ y : ℝ, |y| ≤ R → |peakProfile (T i) (p i) y-sincDensity y| < ε := by
  classical
  let bad (i : ι) := ∃ y : ℝ, |y| ≤ R ∧ ε ≤ |peakProfile (T i) (p i) y-sincDensity y|
  let y (i : ι) : ℝ := if h : bad i then Classical.choose h else 0
  have witness (i : ι) (h : bad i) :
      |y i| ≤ R ∧ ε ≤ |peakProfile (T i) (p i) (y i)-sincDensity (y i)| := by
    simpa only [y,dif_pos h] using Classical.choose_spec h
  have hy (i : ι) : |y i| ≤ R := by
    by_cases h : bad i
    · exact (witness i h).1
    · simpa only [y,dif_neg h,abs_zero] using hR
  have hshift : ∀ᶠ i in l, |y i / T i| ≤ 1 := by
    filter_upwards [hT.eventually_ge_atTop R,hT.eventually_gt_atTop 0] with i hi ht
    rw [abs_div,abs_of_pos ht,div_le_one ht]
    exact (hy i).trans hi
  have hscale : ∀ᶠ i in l, 0 ≤ relativePrimeScale (T i) (p i) := by
    filter_upwards [(Real.tendsto_log_atTop.comp hT).eventually_ge_atTop 1] with i hi
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.log_nonneg hi) _))
      (by change 1 ≤ Real.log (T i) at hi; linarith)
  have hsmall : Tendsto (fun i => (2+|y i|)*relativePrimeScale (T i) (p i)) l (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using hs.const_mul (2+R))
    · filter_upwards [hscale] with i hi using mul_nonneg (by positivity) hi
    · filter_upwards [hscale] with i hi
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hy i)) hi
  have hpeak := moving_prime_peak_power_profile hT hp hc hshift hsmall
  filter_upwards [Metric.tendsto_nhds.mp hpeak ε hε] with i hi z hz
  by_contra! hbad
  have h := (witness i ⟨z,hz,hbad⟩).2
  exact (not_lt_of_ge h)
    (by simpa only [Real.dist_eq,sub_zero,peakProfile,peakDensity,sincDensity] using hi)

private theorem peak_integral_rescale {T : ℝ} (hT : 1 < T) (R : ℝ) (p : ℕ) :
    (∫ y in -R..R, peakProfile T p y) =
      (p:ℝ)*(Real.log T)^2/(Real.log p)^2 * primeWindowArea T R p := by
  let L := Real.log T
  let v := Real.log (p:ℝ)
  have ht : T ≠ 0 := by linarith
  have hL : L ≠ 0 := (Real.log_pos hT).ne'
  have he (y : ℝ) : (v+y/T)/L = v/L + y/(T*L) := by ring
  have hc := intervalIntegral.integral_comp_add_div (peakDensity T) (mul_ne_zero ht hL)
    (v/L) (a := -R) (b := R)
  simp only [smul_eq_mul,← he] at hc
  change (∫ y in -R..R, primePowerNormalization T p * peakDensity T ((v+y/T)/L)) = _
  rw [intervalIntegral.integral_const_mul,hc]
  have he' : v + -R / T = v - R/T := by ring
  rw [he']
  change primePowerNormalization T p * (T*L*primeWindowArea T R p) = _
  unfold primePowerNormalization
  dsimp [L]
  field_simp [ht]

/-- Local continuous-frequency mass with its exact normalization and sinc integral. -/
theorem moving_prime_window_area {ι : Type*} {l : Filter ι} {T : ι → ℝ} {p : ι → ℕ}
    (hT : Tendsto T l atTop) (hp : ∀ᶠ i in l, (p i).Prime)
    (hs : Tendsto (fun i => relativePrimeScale (T i) (p i)) l (𝓝 0))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun i => (p i:ℝ)*(Real.log (T i))^2/(Real.log (p i))^2 *
      primeWindowArea (T i) R (p i)) l (𝓝 (∫ y in -R..R, (Real.sinc (y/2))^2/(2*Real.pi))) := by
  have hc := prime_below_log_sq hT hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*R+1)
  have hd : 0 < 2*R+1 := by linarith
  have hδ : 0 < δ := div_pos hε hd
  filter_upwards [uniform_peak_profile hT hp hc hs hR hδ,hT.eventually_gt_atTop 1] with i hu hi
  have hraw := continuous_peakDensity hi.le
  have hf : Continuous (peakProfile (T i) (p i)) := by
    unfold peakProfile
    fun_prop
  have hg : Continuous sincDensity := by unfold sincDensity; fun_prop
  change dist _ (∫ y in -R..R, sincDensity y) < ε
  rw [← peak_integral_rescale hi,dist_eq_norm,← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hlen : |R - -R| = 2*R := by rw [abs_of_nonneg (by linarith)]; ring
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
    (f := fun y => peakProfile (T i) (p i) y-sincDensity y) (C := δ) (by
      intro y hy
      rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
      exact (hu y (abs_le.mpr ⟨hy.1.le,hy.2⟩)).le)
  rw [hlen] at hb
  apply hb.trans_lt
  have he : δ*(2*R+1) = ε := div_mul_cancel₀ ε hd.ne'
  linarith

private def areaRatio (T R : ℝ) (p : ℕ) : ℝ :=
  (p:ℝ)*(Real.log T)^2/(Real.log p)^2 * primeWindowArea T R p

private theorem uniform_prime_area {ι : Type*} {l : Filter ι} {T : ι → ℝ} {P : ι → ℕ}
    (hT : Tendsto T l atTop) (hP : ∀ᶠ i in l, 2 ≤ P i)
    (hs : Tendsto (fun i => relativePrimeScale (T i) (P i)) l (𝓝 0))
    {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ primeAxes (P i), |areaRatio (T i) R p -
      (∫ y in -R..R, sincDensity y)| < ε := by
  classical
  let a := ∫ y in -R..R, sincDensity y
  let bad (i : ι) := ∃ p ∈ primeAxes (P i), ε ≤ |areaRatio (T i) R p-a|
  let p (i : ι) : ℕ := if h : bad i then Classical.choose h else 2
  have witness (i : ι) (h : bad i) :
      p i ∈ primeAxes (P i) ∧ ε ≤ |areaRatio (T i) R (p i)-a| := by
    simpa only [p,dif_pos h] using Classical.choose_spec h
  have hpr (i : ι) : (p i).Prime := by
    by_cases h : bad i
    · exact (Finset.mem_filter.mp (witness i h).1).2
    · simpa only [p,dif_neg h] using Nat.prime_two
  have hle : ∀ᶠ i in l, p i ≤ P i := by
    filter_upwards [hP] with i hi
    by_cases h : bad i
    · simpa only [Nat.floor_natCast] using
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (witness i h).1).1).2
    · simpa only [p,dif_neg h] using hi
  have hps : Tendsto (fun i => relativePrimeScale (T i) (p i)) l (𝓝 0) := by
    apply squeeze_zero' _ _ hs
    · filter_upwards [(Real.tendsto_log_atTop.comp hT).eventually_ge_atTop 1] with i hi
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.log_nonneg hi) _))
        (by change 1 ≤ Real.log (T i) at hi; linarith)
    · filter_upwards [hle,(Real.tendsto_log_atTop.comp hT).eventually_ge_atTop 1] with i hi hv
      change 1 ≤ Real.log (T i) at hv
      unfold relativePrimeScale
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast hi)) (pow_nonneg (Real.log_nonneg hv) _))
        (by linarith)
  have hh := moving_prime_window_area hT (Eventually.of_forall hpr) hps hR
  filter_upwards [Metric.tendsto_nhds.mp hh ε hε] with i hi q hq
  by_contra! hbad
  exact (not_lt_of_ge (witness i ⟨q,hq,hbad⟩).2)
    (by simpa only [Real.dist_eq,areaRatio,a,sincDensity] using hi)

/-- Sum of the actual continuous peak-window integrals with the exact prime
weight normalization. The original uniform amplitude cutoff suffices. -/
theorem aggregate_prime_window_area {ι : Type*} {l : Filter ι} {T : ι → ℝ} {P : ι → ℕ}
    (hT : Tendsto T l atTop) (hP : ∀ᶠ i in l, 2 ≤ P i)
    (hs : Tendsto (fun i => relativePrimeScale (T i) (P i)) l (𝓝 0))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun i => (Real.log (T i))^2 * (∑ p ∈ primeAxes (P i), primeWindowArea (T i) R p) /
      (∑ p ∈ primeAxes (P i), (Real.log p)^2/p)) l
      (𝓝 (∫ y in -R..R, (Real.sinc (y/2))^2/(2*Real.pi))) := by
  let a := ∫ y in -R..R, sincDensity y
  let w (p : ℕ) := (Real.log (p:ℝ))^2/p
  have hw (p : ℕ) : 0 ≤ w p := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hP,uniform_prime_area hT hP hs hR (half_pos hε)] with i hPi hu
  let s := primeAxes (P i)
  let W := ∑ p ∈ s, w p
  have htwo : 2 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
    ⟨by decide,by simpa only [Nat.floor_natCast] using hPi⟩, Nat.prime_two⟩
  have hw₂ : 0 < w 2 := by
    have h := Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp [w]; norm_num; positivity
  have hW : 0 < W := hw₂.trans_le (Finset.single_le_sum (fun p _ => hw p) htwo)
  have he : (Real.log (T i))^2 * (∑ p ∈ s, primeWindowArea (T i) R p) =
      ∑ p ∈ s, w p * areaRatio (T i) R p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have h₂ : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpr.one_lt)
    dsimp [w,areaRatio]
    field_simp [h₁.ne',h₂.ne'] <;> ring
  change dist (_ / W) a < ε
  rw [Real.dist_eq,he,show (∑ p ∈ s, w p * areaRatio (T i) R p)/W - a =
    (∑ p ∈ s, w p*(areaRatio (T i) R p-a))/W by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
      change _ = ((∑ p ∈ s, w p*areaRatio (T i) R p)-W*a)/W
      field_simp [hW.ne'],abs_div,abs_of_pos hW]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (div_le_iff₀ hW).2
  calc
    _ ≤ ∑ p ∈ s, |w p*(areaRatio (T i) R p-a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ s, w p*(ε/2) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul,abs_of_nonneg (hw p)]
      exact mul_le_mul_of_nonneg_left (hu p hp).le (hw p)
    _ = _ := by rw [← Finset.sum_mul,mul_comm]

/-- The limiting window profile exhausts one unit in the iterated radius limit. -/
theorem prime_window_sinc_exhaustion :
    Tendsto (fun R : ℝ => ∫ y in -R..R, (Real.sinc (y/2))^2/(2*Real.pi))
      atTop (𝓝 1) := by
  have h := (dyadicPhaseShape_energy
    (show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id)).div_const (2*Real.pi)
  rw [div_self (by positivity : 2*Real.pi ≠ 0)] at h
  simpa only [id_eq,intervalIntegral.integral_div,dyadicPhaseShape_norm_sq] using h

end RiemannResearch.Analysis.DyadicSignedPairRemainder
