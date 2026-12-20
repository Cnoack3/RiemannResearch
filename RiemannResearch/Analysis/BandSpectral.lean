/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumFilterBand

/-! # Local spectral averages that suffice for the filtered zero sum

The power is that of the actual unmarked ordinate sum including all copies.
Folding the two frequencies gives a measure on the nonnegative half-line.
The model has a unit atom at zero and density 2 min(α,1). Two arithmetic
inputs suffice. On a fixed interval in [0,1] the upper target is the atom
plus the integral of 2α. On each fixed interval [a,b] above 1 the sole upper
target is 2(b−a). The estimates refer to unweighted integrals and contain
no test width. They require no pointwise limit at any frequency.

A finite partition transfers each interval estimate to continuous positive
weights. The exact tent scaling gives the sine second moment for the full
model, so the band model costs at most the target in ZeroSumFilterBandUpper.
FZEdgeSharp proves the low estimate under RH. The high estimate remains
open. In particular an estimate for
the complex differences of zeros needs a further comparison with this
unmarked power. See Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh,
https://arxiv.org/abs/2501.14545, for the distinction.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MarkedFourierTail TentFourierIntegral TentFourierInversion

/-- Frequency power folded onto the nonnegative half-line. -/
def foldedZeroPower (T x : ℝ) : ℝ :=
  (projectedZeroPower T x + projectedZeroPower T (-x)) / (T * Real.log T / (2 * Real.pi))

private theorem power_cont (T : ℝ) : Continuous (projectedZeroPower T) := by
  unfold projectedZeroPower GaussianSpectralWindows.amplitude GaussianSpectralWindows.phase
  fun_prop

private theorem folded_cont (T : ℝ) : Continuous (foldedZeroPower T) :=
  ((power_cont T).add ((power_cont T).comp continuous_id.neg)).div_const _

private theorem folded_nonneg {T : ℝ} (hT : 1 < T) (x : ℝ) : 0 ≤ foldedZeroPower T x := by
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity))

private theorem tent_as_sinc (r x : ℝ) :
    tentTransform r x = r^2 * Real.sinc (Real.pi * r * x)^2 := by
  by_cases hx : x = 0
  · simp [tentTransform, hx]
  by_cases hr : r = 0
  · simp [tentTransform, hr, hx]
  rw [tentTransform, if_neg hx,
    Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hr) hx)]
  field_simp [Real.pi_ne_zero, hr, hx]

private theorem tent_cont (r : ℝ) : Continuous (tentTransform r) := by
  change Continuous (fun x => tentTransform r x)
  simp_rw [tent_as_sinc]
  fun_prop

private theorem filter_cont (r : ℝ) : Continuous (zeroSumFilter r) :=
  ((tent_cont r).const_mul 8).sub (tent_cont (2*r))

private theorem filter_even (r x : ℝ) : zeroSumFilter r (-x) = zeroSumFilter r x := by
  simp only [zeroSumFilter, tent_as_sinc, mul_neg, Real.sinc_neg]

theorem fold_spectral_integral (B : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (-B)..B, g x) = ∫ x in (0:ℝ)..B, g x + g (-x) := by
  have hn : (∫ x in (-B)..0, g x) = ∫ x in (0:ℝ)..B, g (-x) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := 0) (b := B) g).symm
  have hneg : Continuous (fun x => g (-x)) := hg.comp continuous_id.neg
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hneg.intervalIntegrable _ _),
    ← hn, add_comm (∫ x in (0:ℝ)..B, g x)]
  exact (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)).symm

theorem zeroSumFilterBandEnergy_folded {B : ℝ} (hB : 0 ≤ B) (T r : ℝ) :
    zeroSumFilterBandEnergy T r B =
      ∫ x in (0:ℝ)..B, zeroSumFilter r x * foldedZeroPower T x := by
  let D := T * Real.log T / (2 * Real.pi)
  let g := fun x => zeroSumFilter r x * projectedZeroPower T x
  have hg : Continuous g := (filter_cont r).mul (power_cont T)
  have hs : {x : ℝ | B ≤ |x|}ᶜ = Ioo (-B) B := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, abs_lt, mem_Ioo]
  change (∫ x in {x : ℝ | B ≤ |x|}ᶜ, g x) / D = _
  rw [hs, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -B ≤ B by linarith),
    fold_spectral_integral B g hg, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [g, foldedZeroPower, D]
  rw [filter_even]
  ring

private theorem tent_int (r : ℝ) : Integrable (tentTransform r) :=
  (tentTransform_integrable_complex r).re

private theorem tent_total {r : ℝ} (hr : 0 ≤ r) : (∫ a : ℝ, tentTransform r a) = r := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (μ := volume) (f := tentTransform r)]
  simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    tent, abs_zero, sub_zero, max_eq_left hr] using integral_tentTransform_phase r hr 0

private theorem tent_correction (r : ℝ) :
    (∫ x in (0:ℝ)..1, (1-x) * tentTransform r x) =
      ∫ x in (0:ℝ)..r, (r-x) * Real.sinc (Real.pi*x)^2 := by
  let g := fun x : ℝ => (r-x) * Real.sinc (Real.pi*x)^2
  have hs := intervalIntegral.mul_integral_comp_mul_right (a := (0:ℝ)) (b := 1) (f := g) r
  simp only [zero_mul, one_mul] at hs
  change _ = ∫ x in (0:ℝ)..r, g x
  rw [← hs, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [g]
  rw [tent_as_sinc, show Real.pi * (x*r) = Real.pi*r*x by ring]
  ring

private theorem tent_model {r : ℝ} (hr : 0 ≤ r) :
    tentTransform r 0 + (∫ x : ℝ, tentTransform r x) -
      2 * (∫ x in (0:ℝ)..1, (1-x) * tentTransform r x) = sineWindowEnergy r := by
  rw [tent_total hr, tent_correction, sineWindowEnergy_eq]
  simp only [tentTransform, if_true]
  ring

/-- Exact evaluation of the filter at the model spectrum δ₀+min(|α|,1)dα,
with its compact correction separated from the Lebesgue integral. -/
theorem zeroSumFilter_model {r : ℝ} (hr : 0 ≤ r) :
    zeroSumFilter r 0 + (∫ x : ℝ, zeroSumFilter r x) -
      2 * (∫ x in (0:ℝ)..1, (1-x) * zeroSumFilter r x) =
        8 * sineWindowEnergy r - sineWindowEnergy (2*r) := by
  have hc (q : ℝ) : Continuous (fun x => (1-x) * tentTransform q x) :=
    (continuous_const.sub continuous_id).mul (tent_cont q)
  have he (x : ℝ) : (1-x)*zeroSumFilter r x =
      8*((1-x)*tentTransform r x) - (1-x)*tentTransform (2*r) x := by unfold zeroSumFilter; ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (((hc r).const_mul 8).intervalIntegrable _ _)
    ((hc (2*r)).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  unfold zeroSumFilter
  rw [integral_sub ((tent_int r).const_mul 8) (tent_int (2*r)), integral_const_mul]
  linarith only [tent_model hr, tent_model (show 0 ≤ 2*r by positivity)]

private theorem whole_dominates_half {B : ℝ} (hB : 0 ≤ B) (r : ℝ) :
    2 * (∫ x in (0:ℝ)..B, zeroSumFilter r x) ≤ ∫ x : ℝ, zeroSumFilter r x := by
  have hi : Integrable (zeroSumFilter r) := ((tent_int r).const_mul 8).sub (tent_int (2*r))
  have he := fold_spectral_integral B (zeroSumFilter r) (filter_cont r)
  simp_rw [filter_even, ← two_mul] at he
  rw [intervalIntegral.integral_const_mul] at he
  rw [← he, intervalIntegral.integral_of_le (show -B ≤ B by linarith)]
  exact setIntegral_le_integral hi (ae_of_all _ (zeroSumFilter_nonneg r))

/-- The model's central spike is charged once, on the cell starting at zero. -/
def initialSpectralAtom (a : ℝ) : ℝ := if a = 0 then 1 else 0

/-- Upper bound on the local spectral mass, with the band and cell endpoints fixed. -/
def SpectralIntervalUpper (A B : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, A ≤ a → a < b → b ≤ B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, (∫ x in a..b, foldedZeroPower T x) ≤
      initialSpectralAtom a + (∫ x in a..b, g x) + ε

/-- Unresolved low-frequency upper bound, including the unit mass at zero. -/
def LowZeroPowerUpper : Prop := SpectralIntervalUpper 0 1 (fun x => 2*x)

/-- Unresolved high-frequency upper bound. Each finite frequency interval
above one has target twice its length for the folded power. -/
def HighZeroPowerUpper : Prop :=
  ∀ B : ℝ, 1 ≤ B → SpectralIntervalUpper 1 B (fun _ => 2)

theorem weighted_spectral_upper {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x ∈ Icc A B, 0 ≤ g x)
    (h : SpectralIntervalUpper A B g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (∫ x in A..B, f x * foldedZeroPower T x) ≤
      f A * initialSpectralAtom A + (∫ x in A..B, f x*g x) + ε := by
  have hcharge : 0 ≤ initialSpectralAtom A ∧ initialSpectralAtom A ≤ 1 := by
    unfold initialSpectralAtom
    split_ifs <;> norm_num
  rcases eq_or_lt_of_le hAB with heq | hlt
  · subst B
    exact Eventually.of_forall fun _ => by
      simp only [intervalIntegral.integral_same, add_zero]
      linarith only [he, mul_nonneg (hf0 A) hcharge.1]
  let m := ∫ x in A..B, g x
  have hm : 0 ≤ m := intervalIntegral.integral_nonneg hlt.le hg0
  let d := (ε/2) / (1 + 2*m)
  have hd : 0 < d := div_pos (half_pos he) (by linarith)
  have hd' : d * (1 + 2*m) = ε/2 := div_mul_cancel₀ _ (by linarith only [hm])
  have hu : UniformContinuousOn f (Icc A B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨l, hl, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu d hd
  let F := fun x => (f x + 2*d) * g x
  have hF : Continuous F := (hf.add continuous_const).mul hg
  have hloc (a b : ℝ) (ha : A ≤ a) (hab : a < b) (hb : b ≤ B) (hlen : b-a < l)
      (η : ℝ) (hη : 0 < η) :
      ∀ᶠ T : ℝ in atTop, (∫ x in a..b, f x * foldedZeroPower T x) ≤
        (f a+d) * initialSpectralAtom a + (∫ x in a..b, F x) + η := by
    let c := f a+d
    have hc : 0 < c := add_pos_of_nonneg_of_pos (hf0 a) hd
    have hvar (x : ℝ) (hx : x ∈ Icc a b) : f x ≤ c ∧ c ≤ f x + 2*d := by
      have hdist : dist x a < l := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith only [hx.2, hlen]
      have hh := hclose x ⟨ha.trans hx.1, hx.2.trans hb⟩ a ⟨ha, hab.le.trans hb⟩ hdist
      rw [Real.dist_eq, abs_lt] at hh
      dsimp only [c]
      constructor <;> linarith only [hh.1, hh.2]
    have hmodel : c*(∫ x in a..b, g x) ≤ ∫ x in a..b, F x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab.le ((hg.const_mul c).intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) (fun x hx => mul_le_mul_of_nonneg_right (hvar x hx).2
          (hg0 x ⟨ha.trans hx.1, hx.2.trans hb⟩))
    filter_upwards [h a b ha hab hb (η/c) (div_pos hη hc),
      eventually_gt_atTop (1:ℝ)] with T ht hT
    have hpower : (∫ x in a..b, f x * foldedZeroPower T x) ≤
        c*(∫ x in a..b, foldedZeroPower T x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab.le
        ((hf.mul (folded_cont T)).intervalIntegrable _ _)
        (((folded_cont T).const_mul c).intervalIntegrable _ _)
        (fun x hx => mul_le_mul_of_nonneg_right (hvar x hx).1 (folded_nonneg hT x))
    have hu' := mul_le_mul_of_nonneg_left ht hc.le
    have hec : c*(η/c) = η := by field_simp [hc.ne']
    rw [mul_add, mul_add, hec] at hu'
    change _ ≤ c * initialSpectralAtom a + (∫ x in a..b, F x) + η
    linarith only [hpower, hu', hmodel]
  have hpart (n : ℕ) : ∀ (a b : ℝ), A ≤ a → a < b → b ≤ B →
      b-a < ((n:ℝ)+1)*l →
      ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop,
        (∫ x in a..b, f x * foldedZeroPower T x) ≤
          (f a+d) * initialSpectralAtom a + (∫ x in a..b, F x) + η := by
    induction n with
    | zero =>
      intro a b ha hab hb hlen
      exact hloc a b ha hab hb (by simpa using hlen)
    | succ n ih =>
      intro a b ha hab hb hlen η hη
      let z := (a+b)/2
      have haz : a < z := by dsimp only [z]; linarith
      have hzb : z < b := by dsimp only [z]; linarith
      have hz : initialSpectralAtom z = 0 := if_neg ((hA.trans ha).trans_lt haz).ne'
      rw [Nat.cast_succ] at hlen
      have hhalf : (b-a)/2 < ((n:ℝ)+1)*l := by
        nlinarith only [hlen, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hl.le]
      have hleft := ih a z ha haz (hzb.le.trans hb)
        (by dsimp only [z]; linarith only [hhalf]) _ (half_pos hη)
      have hright := ih z b (ha.trans haz.le) hzb hb
        (by dsimp only [z]; linarith only [hhalf]) _ (half_pos hη)
      filter_upwards [hleft, hright] with T hl' hr'
      rw [hz, mul_zero, zero_add] at hr'
      have hcT : Continuous (fun x => f x * foldedZeroPower T x) := hf.mul (folded_cont T)
      have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcT.intervalIntegrable a z) (hcT.intervalIntegrable z b)
      have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF.intervalIntegrable a z) (hF.intervalIntegrable z b)
      linarith only [hl', hr', hi, hj]
  obtain ⟨n, hn⟩ := exists_nat_gt ((B-A)/l)
  have hlen : B-A < ((n:ℝ)+1)*l := by
    have := (div_lt_iff₀ hl).mp hn
    linarith
  have hscale : (∫ x in A..B, F x) = (∫ x in A..B, f x*g x) + (2*d)*m := by
    simp only [F, add_mul]
    have hfg : Continuous (fun x => f x * g x) := hf.mul hg
    rw [intervalIntegral.integral_add (hfg.intervalIntegrable _ _)
      ((hg.const_mul (2*d)).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  filter_upwards [hpart n A B le_rfl hlt le_rfl hlen _ (half_pos he)] with T ht
  rw [hscale] at ht
  nlinarith only [ht, hd', mul_le_mul_of_nonneg_left hcharge.2 hd.le]

private theorem model_band_le {r B : ℝ} (hr : 0 ≤ r) (hB : 1 ≤ B) :
    zeroSumFilter r 0 + (∫ x in (0:ℝ)..1, zeroSumFilter r x*(2*x)) +
        (∫ x in (1:ℝ)..B, zeroSumFilter r x*2) ≤
      8*sineWindowEnergy r - sineWindowEnergy (2*r) := by
  let f := zeroSumFilter r
  have hf : Continuous f := filter_cont r
  have hc : Continuous (fun x => (1-x)*f x) := (continuous_const.sub continuous_id).mul hf
  have he (x : ℝ) : f x*(2*x) = 2*f x - 2*((1-x)*f x) := by ring
  change f 0 + (∫ x in (0:ℝ)..1, f x*(2*x)) + (∫ x in (1:ℝ)..B, f x*2) ≤ _
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hf.const_mul 2).intervalIntegrable _ _)
    ((hc.const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 B)
  have hu := whole_dominates_half (zero_le_one.trans hB) r
  have hm := zeroSumFilter_model hr
  dsimp only [f] at hi ⊢
  linarith only [hi, hu, hm]

/-- Two local spectral upper bounds give the required filtered upper estimate
at every rational width and every finite radius, including radii above one. -/
theorem zeroSumFilterBandUpper_of_spectralIntervals (hl : LowZeroPowerUpper)
    (hh : HighZeroPowerUpper) : ZeroSumFilterBandUpper := by
  intro q hq B hB ε he
  let f := zeroSumFilter (q:ℝ)
  have hf : Continuous f := filter_cont q
  have hf0 : ∀ x, 0 ≤ f x := zeroSumFilter_nonneg q
  have hg : Continuous (fun x : ℝ => 2*x) := continuous_const.mul continuous_id
  have hlow := weighted_spectral_upper (show (0:ℝ) ≤ 0 from le_rfl) zero_le_one hf hg hf0
    (fun x hx => mul_nonneg (by norm_num) hx.1) hl (half_pos he)
  have hhigh := weighted_spectral_upper zero_le_one hB hf (g := fun _ => 2) continuous_const hf0
    (fun _ _ => by norm_num) (hh B hB) (half_pos he)
  have hr : 0 ≤ (q:ℝ) := by exact_mod_cast hq.le
  have hm := model_band_le hr hB
  filter_upwards [hlow, hhigh] with T hsmall hlarge
  simp only [initialSpectralAtom, if_true, one_ne_zero, if_false,
    mul_zero, mul_one, zero_add] at hsmall hlarge
  have hi : Continuous (fun x => f x * foldedZeroPower T x) := hf.mul (folded_cont T)
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hi.intervalIntegrable 0 1) (hi.intervalIntegrable 1 B)
  rw [zeroSumFilterBandEnergy_folded (zero_le_one.trans hB)]
  dsimp only [f] at hsmall hlarge hs
  linarith only [hsmall, hlarge, hs, hm]

theorem sampledPrimeTrace_of_spectralIntervals (hl : LowZeroPowerUpper) (hh : HighZeroPowerUpper)
    (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => sampledHorizontalArgument T q) atTop (𝓝 (sineGapMass q - q)) :=
  sampledPrimeTrace_of_zeroSumFilterBandUpper
    (zeroSumFilterBandUpper_of_spectralIntervals hl hh) q hq

end RiemannResearch.Analysis.MontgomeryPrimeTrace
