import RiemannResearch.Analysis.DyadicAggregatePrimeAxis

/-!
# Aggregate spectral laws for actual dyadic zero occurrences

The cutoff is determined by the square of the absolute amplitude error.
It permits `X (log log T)^5 / (log T)^2 → 0` for the aggregate law. The
test functions in the discrete approximation may depend on height.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open MontgomeryPrimeTrace PrimeCountingWindow ActualZeroOrdinate DyadicZeroWasserstein

def aggregateCutoffError (T X : ℝ) : ℝ := horizontalLogRate T ^ 2 * X * Real.log X

private theorem log_pow_div_zero (k : ℕ) :
    Tendsto (fun t : ℝ => (Real.log t)^k/t) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast,Real.rpow_one] using
    (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero

private theorem cutoff_mul_log_sq {T : ℝ} (hL : Real.log T ≠ 0) (X : ℝ) :
    aggregateCutoffError T X * (Real.log T)^2 =
      (Real.log (Real.log T))^4 * X * Real.log X := by
  unfold aggregateCutoffError horizontalLogRate
  field_simp [hL]

/-- The little-o cutoff from the summed square envelope, including its
endpoint logarithmic exponent. -/
theorem aggregate_cutoff_iff {ι : Type*} {l : Filter ι} {T X : ι → ℝ}
    (hT : Tendsto T l atTop) (hX : Tendsto X l atTop) :
    Tendsto (fun i => aggregateCutoffError (T i) (X i)) l (𝓝 0) ↔
      Tendsto (fun i => X i * (Real.log (Real.log (T i)))^5 / (Real.log (T i))^2) l (𝓝 0) := by
  let L := fun i => Real.log (T i)
  let V := fun i => Real.log (X i)
  have hl : Tendsto L l atTop := Real.tendsto_log_atTop.comp hT
  have hv : Tendsto V l atTop := Real.tendsto_log_atTop.comp hX
  have slow := (log_pow_div_zero 5).comp hl
  constructor
  · intro he
    apply squeeze_zero' _ _ (by simpa using he.add slow)
    · filter_upwards [hX.eventually_ge_atTop 1,hl.eventually_ge_atTop 1] with i hx hi
      exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg (Real.log_nonneg hi) _)) (sq_nonneg _)
    · filter_upwards [hX.eventually_ge_atTop 1,hl.eventually_gt_atTop 1] with i hx hi
      let e := Real.log (L i)
      have hL : 0 < L i := by linarith
      have hE : 0 ≤ e := (Real.log_pos hi).le
      have hV : 0 ≤ V i := Real.log_nonneg hx
      have hD : 0 ≤ aggregateCutoffError (T i) (X i) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hV
      change X i * e^5 / (L i)^2 ≤ aggregateCutoffError (T i) (X i) + e^5/L i
      by_cases h : X i ≤ L i
      · have hb : X i*e^5/(L i)^2 ≤ e^5/L i := calc
          _ ≤ L i*e^5/(L i)^2 := by gcongr
          _ = _ := by field_simp [hL.ne']
        linarith
      · have hev : e ≤ V i := Real.log_le_log hL (le_of_not_ge h)
        have hb : X i*e^5/(L i)^2 ≤ aggregateCutoffError (T i) (X i) := by
          apply (div_le_iff₀ (sq_pos_of_pos hL)).2
          rw [cutoff_mul_log_sq hL.ne']
          calc
            _ = (e^4*X i)*e := by ring
            _ ≤ (e^4*X i)*V i := mul_le_mul_of_nonneg_left hev (by positivity)
        exact hb.trans (le_add_of_nonneg_right (div_nonneg (pow_nonneg hE _) hL.le))
  · intro he
    apply squeeze_zero' _ _ (by simpa using he.const_mul 2)
    · filter_upwards [hX.eventually_ge_atTop 1] with i hi
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (Real.log_nonneg hi)
    · filter_upwards [he.eventually_le_const zero_lt_one,hl.eventually_gt_atTop 1,
        (Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 1,hX.eventually_gt_atTop 1]
        with i hi hL hE hX'
      have hL0 : 0 < L i := by linarith
      have hX0 : 0 < X i := by linarith
      have hcap : X i ≤ (L i)^2 := calc
        _ ≤ X i * (Real.log (L i))^5 := le_mul_of_one_le_right hX0.le (one_le_pow₀ hE)
        _ ≤ _ := by simpa [L] using (div_le_iff₀ (sq_pos_of_pos hL0)).mp hi
      have hlog : Real.log (X i) ≤ 2*Real.log (L i) := by
        simpa [Real.log_pow] using Real.log_le_log hX0 hcap
      change aggregateCutoffError (T i) (X i) ≤ 2*(X i*(Real.log (L i))^5/(L i)^2)
      rw [← mul_div_assoc,(le_div_iff₀ (sq_pos_of_pos hL0)),cutoff_mul_log_sq hL0.ne']
      have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (Real.log (L i))^4*X i by positivity)
      change (Real.log (L i))^4 * X i * Real.log (X i) ≤ _
      linarith only [hm]

private theorem cutoff_cap {T X : ℝ} (hL : 0 < Real.log T)
    (he : 1 ≤ Real.log (Real.log T)) (hX : 0 ≤ X) (hv : 1 ≤ Real.log X)
    (h : aggregateCutoffError T X ≤ 1) : X ≤ (Real.log T)^2 := by
  have ha : X ≤ (Real.log (Real.log T))^4*X :=
    le_mul_of_one_le_left hX (one_le_pow₀ he)
  calc
    X ≤ ((Real.log (Real.log T))^4*X)*Real.log X :=
      ha.trans (le_mul_of_one_le_right (by positivity) hv)
    _ = aggregateCutoffError T X * (Real.log T)^2 := (cutoff_mul_log_sq hL.ne' X).symm
    _ ≤ (Real.log T)^2 := by simpa using mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log T))

/-- Discrete total variation approximation, allowing arbitrary subsets of
prime powers and height-dependent bounded tests. -/
theorem aggregate_axis_total_variation {ι : Type*} {l : Filter ι} {T X : ι → ℝ}
    {s : ι → Finset ℕ} (hT : Tendsto T l atTop) (hX : Tendsto X l atTop)
    (hs : ∀ᶠ i in l, s i ⊆ primePowerAxes (X i))
    (hc : Tendsto (fun i => aggregateCutoffError (T i) (X i)) l (𝓝 0)) :
    Tendsto (fun i => (∑ n ∈ s i, |axisMultiplier (T i)*axisSample (T i) n-axisMain n^2|) /
      (Real.log (X i))^2) l (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := aggregate_axis_remainder
  have hl := Real.tendsto_log_atTop.comp hT
  have hv := Real.tendsto_log_atTop.comp hX
  have he := Real.tendsto_log_atTop.comp hl
  have hr : Tendsto (fun i => Real.sqrt (aggregateCutoffError (T i) (X i))) l (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hc
  have hslow := (log_pow_div_zero 6).comp hT
  apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg
    (sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)) _
    (by simpa using ((hr.add hc).add hslow).const_mul C)
  filter_upwards [hT.eventually h,hs,hX.eventually_ge_atTop 2,hv.eventually_ge_atTop 1,
    he.eventually_ge_atTop 1,hl.eventually_gt_atTop 0,hT.eventually_gt_atTop 0,
    hc.eventually_le_const zero_lt_one] with i hh hsub hx hv' he' hL ht hc'
  let H := horizontalLogRate (T i)
  let L := Real.log (T i)
  let V := Real.log (X i)
  let d := aggregateCutoffError (T i) (X i)
  have hV : 0 < V := by change 1 ≤ V at hv'; linarith
  have hx0 : 0 ≤ X i := by linarith
  have hp := hh (X i) hx (s i) hsub
  have hcap := cutoff_cap hL he' hx0 hv' hc'
  have hH : 0 ≤ H := div_nonneg (sq_nonneg _) hL.le
  have he₁ : H*Real.sqrt (X i) ≤ Real.sqrt d := by
    have hsq : (H*Real.sqrt (X i))^2 ≤ d := by
      rw [mul_pow,Real.sq_sqrt hx0]
      exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hx0) hv'
    simpa only [Real.sqrt_sq (mul_nonneg hH (Real.sqrt_nonneg _))] using Real.sqrt_le_sqrt hsq
  have he₂ : (X i)^2*L^2/T i ≤ L^6/T i*V^2 := by
    calc
      _ ≤ (L^2)^2*L^2/T i := by gcongr
      _ = L^6/T i := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hv')
  change _ ≤ C*(Real.sqrt d + d + L^6/T i)
  apply (div_le_iff₀ (sq_pos_of_pos hV)).2
  apply hp.trans
  have hlin := mul_le_mul_of_nonneg_right he₁ (sq_nonneg V)
  have hsum : H*Real.sqrt (X i)*V^2 + H^2*X i*V^3 + (X i)^2*L^2/T i ≤
      (Real.sqrt d+d+L^6/T i)*V^2 := by
    have hd : d*V^2 = H^2*X i*V^3 := by dsimp [d,aggregateCutoffError,H,V]; ring
    nlinarith only [hlin,he₂,hd]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum hC.le

private theorem axis_reference_limit {ι : Type*} {l : Filter ι} {X : ι → ℝ} {s : ι → Finset ℕ}
    (hX : Tendsto X l atTop) (hp : ∀ᶠ i in l, primeAxes (X i) ⊆ s i)
    (hq : ∀ᶠ i in l, s i ⊆ primePowerAxes (X i)) :
    Tendsto (fun i => axisReferenceMass (s i)/(Real.log (X i))^2) l (𝓝 (1/2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := axis_reference_estimate
  have hv := Real.tendsto_log_atTop.comp hX
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa using (tendsto_inv_atTop_zero.comp hv).const_mul C)
  filter_upwards [hp,hq,hX.eventually_ge_atTop 2,hv.eventually_gt_atTop 0] with i h₁ h₂ hxi hi
  let v := Real.log (X i)
  change 0 < v at hi
  change ‖axisReferenceMass (s i)/v^2-1/2‖ ≤ C*v⁻¹
  rw [Real.norm_eq_abs,show axisReferenceMass (s i)/v^2-1/2 =
    (axisReferenceMass (s i)-v^2/2)/v^2 by field_simp [hi.ne'],
    abs_div,abs_of_nonneg (sq_nonneg v)]
  apply (div_le_iff₀ (sq_pos_of_pos hi)).2
  calc
    _ ≤ C*v := h _ hxi _ h₁ h₂
    _ = _ := by field_simp [hi.ne']

/-- The unweighted sum of the real power differences, for primes, all prime
powers, or any intermediate selection, has leading constant 1/(4π). -/
theorem aggregate_prime_axis_law {ι : Type*} {l : Filter ι} {T X : ι → ℝ}
    {s : ι → Finset ℕ} (hT : Tendsto T l atTop) (hX : Tendsto X l atTop)
    (hp : ∀ᶠ i in l, primeAxes (X i) ⊆ s i) (hq : ∀ᶠ i in l, s i ⊆ primePowerAxes (X i))
    (hc : Tendsto (fun i => aggregateCutoffError (T i) (X i)) l (𝓝 0)) :
    Tendsto (fun i => (Real.log (T i)/T i) * (∑ n ∈ s i, axisSample (T i) n) /
      (Real.log (X i))^2) l (𝓝 (1/(4*Real.pi))) := by
  have hw := axis_reference_limit hX hp hq
  have htv := aggregate_axis_total_variation hT hX hq hc
  have hdiff : Tendsto (fun i => (axisMultiplier (T i) * (∑ n ∈ s i, axisSample (T i) n) -
      axisReferenceMass (s i))/(Real.log (X i))^2) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ htv
    apply Eventually.of_forall
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (Real.log (X i))),axisReferenceMass,
      mul_sum,← sum_sub_distrib]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _)
  have hscaled := hdiff.add hw
  have hn := axis_multiplier_normalization.comp hT
  have hh := hscaled.div hn (show (2*Real.pi:ℝ) ≠ 0 by positivity)
  have hval : ((0:ℝ)+1/2)/(2*Real.pi) = 1/(4*Real.pi) := by ring
  rw [hval] at hh
  apply hh.congr'
  filter_upwards [hn.eventually_ne (show (2*Real.pi:ℝ) ≠ 0 by positivity),
    hT.eventually_gt_atTop 1,hX.eventually_gt_atTop 1] with i hm ht hx
  change axisMultiplier (T i) * (T i / Real.log (T i)) ≠ 0 at hm
  have hsc : axisMultiplier (T i) ≠ 0 := left_ne_zero_of_mul hm
  simp only [Pi.div_apply,Function.comp_apply]
  field_simp [hsc,(show T i ≠ 0 by linarith),(Real.log_pos ht).ne',(Real.log_pos hx).ne']
  ring

/-- Comparison with the exact prime-weight sum requested in the unnormalized law. -/
theorem aggregate_prime_axis_equivalent {ι : Type*} {l : Filter ι} {T X : ι → ℝ}
    (hT : Tendsto T l atTop) (hX : Tendsto X l atTop)
    (hc : Tendsto (fun i => aggregateCutoffError (T i) (X i)) l (𝓝 0)) :
    Tendsto (fun i => (∑ p ∈ primeAxes (X i), axisSample (T i) p) /
      ((T i / (2*Real.pi*Real.log (T i))) *
        (∑ p ∈ primeAxes (X i), (Real.log p)^2 / p))) l (𝓝 1) := by
  have hq : ∀ᶠ i in l, primeAxes (X i) ⊆ primePowerAxes (X i) :=
    Eventually.of_forall fun i => primeAxes_subset (X i)
  have hp : ∀ᶠ i in l, primeAxes (X i) ⊆ primeAxes (X i) :=
    Eventually.of_forall fun _ => Subset.rfl
  have hs := aggregate_prime_axis_law hT hX hp hq hc
  have hw := axis_reference_limit hX hp hq
  have hden := hw.div_const (2*Real.pi)
  have hh := hs.div hden (show ((1/2:ℝ)/(2*Real.pi)) ≠ 0 by positivity)
  have he : (1/(4*Real.pi))/((1/2:ℝ)/(2*Real.pi)) = 1 := by field_simp; ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [hT.eventually_gt_atTop 1,hX.eventually_gt_atTop 1,
    hw.eventually_ne (by norm_num : (1/2:ℝ) ≠ 0)] with i ht hx hw'
  rw [← primeAxis_reference_eq]
  have hmass : axisReferenceMass (primeAxes (X i)) ≠ 0 := by
    intro h
    simp [h] at hw'
  simp only [Pi.div_apply]
  field_simp [hmass,(show T i ≠ 0 by linarith),(Real.log_pos ht).ne',(Real.log_pos hx).ne']

/-- Distribution function of the sampled observable in the coordinate
log p / log X. The measure is formed by assigning a mass to each sampled
prime, with the original signed power as weight. -/
theorem prime_axis_log_cdf {ι : Type*} {l : Filter ι} {T X : ι → ℝ}
    (hT : Tendsto T l atTop) (hX : Tendsto X l atTop)
    (hc : Tendsto (fun i => aggregateCutoffError (T i) (X i)) l (𝓝 0))
    {r : ℝ} (hr : 0 ≤ r) (h₁ : r ≤ 1) :
    Tendsto (fun i => (∑ n ∈ primeAxes ((X i)^r), axisSample (T i) n) /
      (∑ n ∈ primeAxes (X i), axisSample (T i) n)) l (𝓝 (r^2)) := by
  rcases hr.eq_or_lt with rfl | hr
  · have hemp : primeAxes 1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hi,hp⟩ := mem_filter.mp hn
      have hh : n ≤ 1 := by simpa using (mem_Ioc.mp hi).2
      exact (not_lt_of_ge hp.two_le) (by omega)
    simp [hemp]
    exact tendsto_const_nhds
  let Y := fun i => (X i)^r
  have hy : Tendsto Y l atTop := (tendsto_rpow_atTop hr).comp hX
  have hcy : Tendsto (fun i => aggregateCutoffError (T i) (Y i)) l (𝓝 0) := by
    apply squeeze_zero' _ _ hc
    · filter_upwards [hy.eventually_ge_atTop 1] with i hi
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (Real.log_nonneg hi)
    · filter_upwards [hX.eventually_ge_atTop 1,hy.eventually_ge_atTop 1] with i hx hY
      have hle : Y i ≤ X i := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx h₁
      unfold aggregateCutoffError
      exact mul_le_mul (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
        (Real.log_le_log (by linarith) hle) (Real.log_nonneg hY)
        (mul_nonneg (sq_nonneg _) (by linarith))
  have hxlaw := aggregate_prime_axis_law hT hX
    (Eventually.of_forall fun i => (Subset.rfl : primeAxes (X i) ⊆ primeAxes (X i)))
    (Eventually.of_forall fun i => primeAxes_subset (X i)) hc
  have hylaw := aggregate_prime_axis_law hT hy
    (Eventually.of_forall fun i => (Subset.rfl : primeAxes (Y i) ⊆ primeAxes (Y i)))
    (Eventually.of_forall fun i => primeAxes_subset (Y i)) hcy
  have hpos : (1/(4*Real.pi):ℝ) ≠ 0 := by positivity
  have hh := (hylaw.const_mul (r^2)).div hxlaw hpos
  rw [mul_div_cancel_right₀ _ hpos] at hh
  apply hh.congr'
  filter_upwards [hT.eventually_gt_atTop 1,hX.eventually_gt_atTop 1] with i ht hx
  have hX0 : 0 < X i := by linarith
  simp only [Pi.div_apply,Y,Real.log_rpow hX0]
  generalize (∑ n ∈ primeAxes ((X i)^r), axisSample (T i) n) = a
  generalize (∑ n ∈ primeAxes (X i), axisSample (T i) n) = b
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb,hr.ne',(Real.log_pos hx).ne',(Real.log_pos ht).ne',
      (show T i ≠ 0 by linarith)] <;> ring

/-- Any proposed spectral model that matches the actual raw prime samples at
this aggregate accuracy inherits their signed separation from the complex row. -/
theorem prime_axis_model_transfer {ι : Type*} {l : Filter ι} {T X : ι → ℝ}
    (hT : Tendsto T l atTop) (hX : Tendsto X l atTop)
    (hc : Tendsto (fun i => aggregateCutoffError (T i) (X i)) l (𝓝 0))
    (model : ι → ℕ → ℝ)
    (hm : Tendsto (fun i => Real.log (T i) / T i *
      (∑ n ∈ primeAxes (X i), (model i n - (rawPower (T i) (axisFrequency (T i) n)).re)) /
      (Real.log (X i)) ^ 2) l (𝓝 0)) :
    Tendsto (fun i => Real.log (T i) / T i *
      (∑ n ∈ primeAxes (X i), (model i n - (complexPower (T i) (axisFrequency (T i) n)).re)) /
      (Real.log (X i))^2) l (𝓝 (1/(4*Real.pi))) := by
  have hs := aggregate_prime_axis_law hT hX
    (Eventually.of_forall fun i => (Subset.rfl : primeAxes (X i) ⊆ primeAxes (X i)))
    (Eventually.of_forall fun i => primeAxes_subset (X i)) hc
  have hh := hm.add hs
  rw [zero_add] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro i
  simp only [axisSample,Complex.sub_re,sum_sub_distrib]
  ring

end RiemannResearch.Analysis.DyadicSignedPairRemainder
