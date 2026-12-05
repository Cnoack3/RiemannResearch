import RiemannResearch.Analysis.GallagherCRTMean

/-! # Gallagher's mean singular series and logarithmic prime counts

For unordered, distinct shifts the unconditional singular-series mean is 1/r!.
Consequently the integer-anchor Poisson theorem requires only an arithmetic
comparison. The comparison concerns actual simultaneous primes at logarithmic
shifts. See Gallagher (1976), https://doi.org/10.1112/S0025579300016442 and
Ford (2011), https://arxiv.org/abs/1108.3861.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.Gallagher
open PrimeTupleCountLaws LogarithmicPrimePairs

private def cutoffRate := 1 / (2 * Real.log 4)
def cutoff (H : ℕ) := shiftWidth cutoffRate H

private theorem cutoffRate_pos : 0 < cutoffRate :=
  div_pos zero_lt_one (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem log_width_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => shiftWidth c n) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

private theorem cutoff_atTop : Tendsto cutoff atTop atTop := log_width_atTop cutoffRate_pos

private theorem period_eq_primorial (y : ℕ) : period (primesThrough y) = primorial y := by
  rw [period, primesThrough, primorial_eq_prod_primesLE]
  exact prod_subtype_of_mem (s := Nat.primesLE y) (p := Nat.Prime) id fun p hp => Nat.prime_of_mem_primesLE hp

private theorem period_sq_le (H : ℕ) (hH : 1 ≤ H) :
    (period (primesThrough (cutoff H)) : ℝ)^2 ≤ H := by
  let Q := period (primesThrough (cutoff H))
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast period_pos _
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hl := Real.log_pos (by norm_num : (1:ℝ)<4)
  have hpr : (Q:ℝ) ≤ (4:ℝ)^(cutoff H) := by
    dsimp [Q]
    rw [period_eq_primorial]
    exact_mod_cast primorial_le_four_pow (cutoff H)
  have hq := Real.log_le_log hQ hpr
  rw [Real.log_pow] at hq
  have hy : (cutoff H:ℝ) ≤ cutoffRate*Real.log H :=
    Nat.floor_le (mul_nonneg cutoffRate_pos.le (Real.log_nonneg hH'))
  have hyl := mul_le_mul_of_nonneg_right hy hl.le
  have he : cutoffRate * Real.log H * Real.log 4 = Real.log H / 2 := by
    dsimp [cutoffRate]; field_simp <;> ring
  rw [he] at hyl
  apply (Real.log_le_log_iff (pow_pos hQ 2) (by linarith : (0:ℝ)<H)).mp
  rw [Real.log_pow]
  change (2:ℝ) * Real.log Q ≤ Real.log H
  linarith

private theorem period_ratio_tendsto :
    Tendsto (fun H : ℕ => (period (primesThrough (cutoff H)):ℝ)/H) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
       Tendsto (fun H : ℕ => 1/Real.sqrt H) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hp : (0:ℝ) < H := by exact_mod_cast (by omega : 0<H)
  have hs := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  have hQ : (period (primesThrough (cutoff H)):ℝ) ≤ Real.sqrt H :=
    Real.le_sqrt_of_sq_le (period_sq_le H hH)
  apply (div_le_div_iff₀ hp hs).mpr
  nlinarith [mul_le_mul_of_nonneg_right hQ hs.le]

theorem logBudget_tendsto (r : ℕ) : Tendsto (fun H => logBudget r H (cutoff H)) atTop (𝓝 0) := by
  have hratio : Tendsto (fun H : ℕ => (cutoff H:ℝ)/Real.log H) atTop (𝓝 cutoffRate) :=
    (tendsto_width_div_log cutoffRate_pos).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun H => Real.log (cutoff H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp cutoff_atTop)
  have h := ((hratio.inv₀ cutoffRate_pos.ne').div_atTop hlog).const_mul ((r:ℝ)^3)
  have hs := (squareTail_tendsto.comp cutoff_atTop).const_mul (2*(r:ℝ)^2+2*r)
  convert h.add hs using 1
  · funext H
    dsimp [logBudget]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  · ring

private theorem headMean_tendsto (r : ℕ) :
    Tendsto (fun H => headMean r H (cutoff H)) atTop (𝓝 (1/(r.factorial:ℝ))) := by
  let q (H : ℕ) := (period (primesThrough (cutoff H)):ℝ)/H
  have hq : Tendsto q atTop (𝓝 0) := period_ratio_tendsto
  have hlow := (((tendsto_const_nhds (x := (1:ℝ))).sub (hq.const_mul ((r:ℝ)+1))).pow r).div_const (r.factorial:ℝ)
  have hupp := (((tendsto_const_nhds (x := (1:ℝ))).add hq).pow r).div_const (r.factorial:ℝ)
  simp only [mul_zero, sub_zero, add_zero, one_pow] at hlow hupp
  have hev : ∀ᶠ H in atTop, ((r:ℝ)+1)*q H ≤ 1 :=
    (hq.const_mul ((r:ℝ)+1)).eventually_le_const (by simp)
  have hb := (hev.and (eventually_ge_atTop 1)).mono (fun _ ⟨hs,hH⟩ =>
    headMean_bounds r _ _ (by omega) hs)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [hb] with H h using (by simpa [q,mul_div_assoc] using h.1)
  · exact hb.mono (fun _ h => h.2)

/-- Gallagher's unconditional mean singular series, in the unordered convention. -/
theorem singular_series_mean (r : ℕ) :
    Tendsto (fun H : ℕ => (∑ D ∈ (Ioc 0 H).powersetCard r, tupleSingularSeries D)/(H:ℝ)^r)
      atTop (𝓝 (1/(r.factorial:ℝ))) := by
  have ht := logBudget_tendsto r
  have hl := (headMean_tendsto r).mul (Real.continuous_exp.continuousAt.tendsto.comp ht.neg)
  have hu := (headMean_tendsto r).mul (Real.continuous_exp.continuousAt.tendsto.comp ht)
  simp only [neg_zero, Real.exp_zero, mul_one] at hl hu
  have bounds : ∀ᶠ H : ℕ in atTop,
      headMean r H (cutoff H)*Real.exp (-logBudget r H (cutoff H)) ≤
        (∑ D ∈ (Ioc 0 H).powersetCard r, tupleSingularSeries D)/(H:ℝ)^r ∧
      (∑ D ∈ (Ioc 0 H).powersetCard r, tupleSingularSeries D)/(H:ℝ)^r ≤
        headMean r H (cutoff H)*Real.exp (logBudget r H (cutoff H)) := by
    filter_upwards [eventually_ge_atTop 1, cutoff_atTop.eventually_ge_atTop (2*r+2)] with H hH hy
    let y := cutoff H
    have hb (D : Finset ℕ) (hD : D ∈ (Ioc 0 H).powersetCard r) :
        headProduct D y*Real.exp (-logBudget r H y) ≤ tupleSingularSeries D ∧
        tupleSingularSeries D ≤ headProduct D y*Real.exp (logBudget r H y) := by
      obtain ⟨hs,hr⟩ := mem_powersetCard.mp hD
      obtain ⟨he,ht⟩ := euler_product_split (by omega : 0<H) hs (by dsimp [y]; omega : 1<y)
        (by dsimp [y]; omega)
      rw [hr, abs_le] at ht
      rw [he]
      have hp : 0 ≤ headProduct D y := prod_nonneg fun p _ => localFactor_nonneg D p
      exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.1) hp,
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hp⟩
    simp only [headMean,div_mul_eq_mul_div, sum_mul]
    exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun D hd => (hb D hd).1) (by positivity),
      div_le_div_of_nonneg_right (sum_le_sum fun D hd => (hb D hd).2) (by positivity)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

theorem logarithmic_main {rate : ℝ} (hrate : 0 ≤ rate) (r : ℕ) :
    Tendsto (fun X : ℕ => ∑ D ∈ (Ioc 0 (shiftWidth rate X)).powersetCard r, tupleMain X D)
      atTop (𝓝 (poissonCoefficient rate r)) := by
  rcases eq_or_lt_of_le hrate with he | hp
  · subst rate
    cases r with
    | zero => simp [shiftWidth,tupleMain,tupleSingularSeries,poissonCoefficient,tendsto_const_nhds]
    | succ r =>
      have he : (∅ : Finset ℕ).powersetCard (r+1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [shiftWidth,he,poissonCoefficient,tendsto_const_nhds]
  have hw := log_width_atTop hp
  have hr := ((tendsto_width_div_log hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow r
  have ht := ((singular_series_mean r).comp hw).mul hr
  have hc : 1/(r.factorial:ℝ)*rate^r = poissonCoefficient rate r := by
    unfold poissonCoefficient
    ring
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [hw.eventually_ge_atTop 1] with X hX
  have hn : (shiftWidth rate X:ℝ) ≠ 0 := by exact_mod_cast (by omega : shiftWidth rate X ≠ 0)
  simp only [Function.comp_apply,Pi.mul_apply,div_pow]
  calc _ = (∑ D ∈ (Ioc 0 (shiftWidth rate X)).powersetCard r, tupleSingularSeries D)/(Real.log X)^r := by field_simp
       _ = _ := by
         rw [sum_div]
         exact sum_congr rfl fun D hd => by simp [tupleMain,(mem_powersetCard.mp hd).2]

/-- The arithmetic comparison between actual prime tuples and their residue-class main term. -/
def ArithmeticComparison (rate : ℝ) : Prop := ∀ r : ℕ, Tendsto (fun X : ℕ =>
  ∑ D ∈ (Ioc 0 (shiftWidth rate X)).powersetCard r,
    |tupleFrequency (Ioc 0 X) (fun _ => shiftWidth rate X) D - tupleMain X D|) atTop (𝓝 0)

theorem poisson_of_arithmetic_comparison {rate : ℝ} (hrate : 0 ≤ rate)
    (h : ArithmeticComparison rate) (k : ℕ) :
    Tendsto (fun X : ℕ => countMass (Ioc 0 X) (fun _ => shiftWidth rate X) k) atTop
      (𝓝 (poissonCoefficient rate k * Real.exp (-rate))) :=
  short_interval_poisson_of_tuple_comparison rate h (logarithmic_main hrate) k

/--
info: 'RiemannResearch.Analysis.Gallagher.singular_series_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms singular_series_mean
/--
info: 'RiemannResearch.Analysis.Gallagher.poisson_of_arithmetic_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms poisson_of_arithmetic_comparison
end RiemannResearch.Analysis.Gallagher
