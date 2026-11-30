import RiemannResearch.RH.ParetoTransportRate
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The reflected Pareto mark in a moving bulk window

A center is sampled with normalized Lebesgue measure on [T,2T].
Each zero occurrence through 3T can contribute for at most 2R/D units
of physical height, where D is the unfolding factor and R the unfolded
radius. When R/D ≤ T, every observed point in the moving window lies below
3T. This finite-height first-moment estimate requires no process-limit law.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.ReflectedTransport
open RiemannResearch.Analysis ActualZeroOrdinate

/-- Sum of nonnegative marks whose centers are within the physical half-width. -/
def markedWindowSum {ι : Type*} [Fintype ι] (height charge : ι → ℝ)
    (w U : ℝ) : ℝ :=
  ∑ i, (Icc (height i - w) (height i + w)).indicator (fun _ => charge i) U

/-- Direct geometric estimate; the intersection with the center interval
can only shorten the set of centers that see any given mark. -/
theorem integral_markedWindowSum_le {ι : Type*} [Fintype ι]
    (height charge : ι → ℝ) (hcharge : ∀ i, 0 ≤ charge i)
    (a b : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (∫ U in Icc a b, markedWindowSum height charge w U) ≤
      (2*w) * ∑ i, charge i := by
  let band (i : ι) := Icc (height i - w) (height i + w)
  let mark (i : ι) := (band i).indicator (fun _ : ℝ => charge i)
  have hi (i : ι) : IntegrableOn (mark i) (Icc a b) := by
    have hc : IntegrableOn (fun _ : ℝ => charge i) (Icc a b) :=
      continuous_const.continuousOn.integrableOn_Icc
    exact hc.indicator measurableSet_Icc
  have hlen (i : ι) : (∫ U in Icc a b, mark i U) ≤ (2*w)*charge i := by
    change (∫ U in Icc a b, (band i).indicator (fun _ : ℝ => charge i) U) ≤ _
    rw [setIntegral_indicator measurableSet_Icc]
    have hc : IntegrableOn (fun _ : ℝ => charge i) (band i) :=
      continuous_const.continuousOn.integrableOn_Icc
    calc
      _ ≤ ∫ _ in band i, charge i :=
        setIntegral_mono_set hc (ae_of_all _ (fun _ => hcharge i))
          (ae_of_all _ (fun _ hx => hx.2))
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        change volume.real (Icc (height i - w) (height i + w)) * charge i = _
        rw [Real.volume_real_Icc_of_le (by linarith : height i - w ≤ height i + w)]
        ring
  change (∫ U in Icc a b, ∑ i, mark i U) ≤ _
  rw [integral_finsetSum Finset.univ (fun i _ => hi i), Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hlen i)

/-- The finite list uses every zeta occurrence with its analytic multiplicity.
Its mark is the full infinite-coordinate squared radial transport cost. -/
def actualMarkedWindow (H w U : ℝ) : ℝ :=
  markedWindowSum (copyOrdinate H)
    (fun i => ReflectedPareto.radialCost (copyDisplacement H i)) w U

/-- Sampling the bulk center uniformly controls the expected sum of the
squared reflected-to-projected errors by the actual optimal transport cost. -/
theorem actualMarkedWindow_mean_le {T R D : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hD : 0 < D) (hN : 0 < (Ncount 0 (3 * T) : ℝ)) :
    (∫ U in Icc T (2 * T), actualMarkedWindow (3 * T) (R/D) U) / T ≤
      (2*R/(T*D)) * (Ncount 0 (3 * T) : ℝ) * actualWasserstein (3 * T)^2 := by
  let H : ℝ := 3*T
  let N : ℝ := Ncount 0 H
  let S : ℝ := ∑ i : Copies H, ReflectedPareto.radialCost (copyDisplacement H i)
  have hS : 0 ≤ S := Finset.sum_nonneg
    (fun i _ => ReflectedPareto.radialCost_nonneg (copyDisplacement H i))
  have hN' : 0 < N := hN
  have hWS : (actualWasserstein H)^2 = S / N := by
    rw [actualWasserstein_eq]
    exact Real.sq_sqrt (div_nonneg hS hN'.le)
  have hbound := integral_markedWindowSum_le (copyOrdinate H)
    (fun i => ReflectedPareto.radialCost (copyDisplacement H i))
    (fun i => ReflectedPareto.radialCost_nonneg _)
    T (2 * T) (div_nonneg hR hD.le)
  change (∫ U in Icc T (2 * T), actualMarkedWindow H (R/D) U) / T ≤
    (2*R/(T*D)) * N * actualWasserstein H^2
  calc
    _ ≤ (2*(R/D)*S)/T := div_le_div_of_nonneg_right hbound hT.le
    _ = _ := by rw [hWS]; field_simp [hT.ne', hD.ne', hN'.ne']

/-- For widths small enough to remain within the cutoff, the height inclusion
holds for every individual occurrence, independent of multiplicity. -/
theorem markedWindow_height_le {T w U γ : ℝ} (hU : U ∈ Icc T (2 * T))
    (hw : w ≤ T) (hγ : U ∈ Icc (γ - w) (γ + w)) : γ ≤ 3 * T := by
  linarith only [hU.2, hγ.1, hw]

/-- With physical unfolding D(T)=log(T)/(2π), the expected total squared
radial mark in a fixed bulk window is O_R(log(T)^(-4)) under the same Selberg
and edge inputs as the full transport rate. -/
theorem actualMarkedWindow_mean_inverse_log_four {a κ R : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hR : 0 ≤ R)
    (hDens : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2 - κ/Real.log T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (∫ U in Icc T (2 * T), actualMarkedWindow (3 * T)
        (R/(Real.log T/(2*Real.pi))) U) / T ≤ C/(Real.log T)^4 := by
  obtain ⟨K, hK, hdist⟩ := actualWasserstein_inverse_log_sq ha hκ hDens hclear
  have hscale : Tendsto (fun T : ℝ => 3*T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)
  have hcnt := tendsto_count_div_mainTerm.eventually_lt_const (by norm_num : (1:ℝ)<2)
  refine ⟨24*R*K^2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (3:ℝ), hscale.eventually hdist,
      hscale.eventually hcnt, hscale.eventually eventually_count_pos] with T ht hW hNupper hN
  have ht1 : 1<T := by linarith
  have ht0 : 0<T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos ht1
  have hlog3 : Real.log 3 ≤ Real.log T :=
    Real.log_le_log (by norm_num) ht.le
  have hadd : Real.log (3 * T) = Real.log 3 + Real.log T :=
    Real.log_mul (by norm_num) ht0.ne'
  have hlo : Real.log T ≤ Real.log (3 * T) := by
    rw [hadd]
    linarith [Real.log_pos (by norm_num : (1:ℝ)<3)]
  have hhi : Real.log (3 * T) ≤ 2*Real.log T := by rw [hadd]; linarith
  let D := Real.log T / (2*Real.pi)
  let N : ℝ := Ncount 0 (3 * T)
  have hD : 0<D := div_pos hlog (by positivity)
  have hNpos : 0 < N := by
    dsimp [N]
    exact_mod_cast hN
  have hHlog : 0 < Real.log (3 * T) := hlog.trans_le hlo
  change N / (3*T * Real.log (3 * T)/(2*Real.pi)) < 2 at hNupper
  have hNU : N ≤ 12 * (T*D) := by
    have hm : 0 < 3*T * Real.log (3 * T)/(2*Real.pi) := by positivity
    have hh := ((lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp
      (show N < (2*(3 * T)*Real.log (3 * T))/(2*Real.pi) from
        ((div_lt_iff₀ hm).mp hNupper).trans_eq (by ring)))
    calc
      N ≤ (12*T*Real.log T)/(2*Real.pi) := by
        apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).2
        nlinarith only [hh, mul_le_mul_of_nonneg_left hhi (show 0≤6*T by positivity)]
      _ = 12*(T*D) := by dsimp [D]; ring
  have hWlower : 0 ≤ actualWasserstein (3 * T) := Real.sqrt_nonneg _
  have hWupper : actualWasserstein (3 * T) ≤ K/(Real.log T)^2 := by
    apply hW.trans
    apply (div_le_div_iff₀ (sq_pos_of_pos hHlog) (sq_pos_of_pos hlog)).2
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hlog.le hHlog.le).2 hlo) hK
  have hpref : (2*R/(T*D))*N ≤ 24*R := by
    calc
      _ ≤ (2*R/(T*D))*(12*(T*D)) := mul_le_mul_of_nonneg_left hNU (by positivity)
      _ = _ := by field_simp [ht0.ne', hD.ne'] <;> ring
  change (∫ U in Icc T (2 * T), actualMarkedWindow (3 * T) (R/D) U) / T ≤ _
  calc
    _ ≤ (2*R/(T*D))*N * actualWasserstein (3 * T)^2 :=
      actualMarkedWindow_mean_le ht0 hR hD hNpos
    _ ≤ (24*R)*(K/(Real.log T)^2)^2 :=
      mul_le_mul hpref ((sq_le_sq₀ hWlower (by positivity)).2 hWupper)
        (sq_nonneg _) (by positivity)
    _ = _ := by field_simp [hlog.ne'] <;> ring

end RiemannResearch.RH.Pareto.ReflectedTransport
