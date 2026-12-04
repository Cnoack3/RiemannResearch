import RiemannResearch.RH.NymanContinuousSpace
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit L² modulus for the physical Nyman generators

Source: user-provided jump-interval argument, December 2026. The integral
is Lebesgue measure on (0,1]. No capacity-saturation premise is used.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.ContinuousNyman

theorem realGenerator_eq_floor_difference (a t : ℝ) :
    realGenerator a t = a * (⌊1 / t⌋ : ℝ) - (⌊a / t⌋ : ℝ) := by
  simp only [realGenerator, Int.fract, div_eq_mul_inv]
  ring

theorem realGenerator_sub_sq_integrable (a b : ℝ) :
    Integrable (fun t => (realGenerator b t - realGenerator a t)^2) intervalMeasure := by
  have hm := (generatorFunction_measurable b).sub (generatorFunction_measurable a)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp
    ((generatorFunction_memLp b).sub (generatorFunction_memLp a))
  simpa only [Pi.sub_apply, generatorFunction, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] using hi

theorem generator_sub_norm_sq_eq_integral (a b : ℝ) :
    ‖generator b - generator a‖ ^ 2 =
      ∫ t, (realGenerator b t - realGenerator a t)^2 ∂intervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (generator b) (generator a), generator_ae a,
    generator_ae b] with t ht ha hb
  rw [ht, Pi.sub_apply, ha, hb, real_inner_self_eq_norm_sq]
  simp only [generatorFunction, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private theorem fract_sub_sq_le_one (x y : ℝ) :
    (Int.fract x - Int.fract y)^2 ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h2 := Int.fract_nonneg y
  have h3 := Int.fract_lt_one y
  nlinarith [sq_nonneg (Int.fract x - Int.fract y)]

private theorem fractGap_sq_integrableOn (a b u v : ℝ) :
    IntegrableOn (fun t => (Int.fract (b/t)-Int.fract (a/t))^2) (Ioc u v) volume := by
  apply (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
    (((measurable_const.div measurable_id).fract.sub
      (measurable_const.div measurable_id).fract).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    change |(Int.fract (b/t)-Int.fract (a/t))^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    exact fract_sub_sq_le_one (b/t) (a/t)

def nymanJumpSum (a b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (Ioc (a/(k:ℝ)) (b/(k:ℝ))).indicator (fun _ => 1) t

private theorem nymanJumpSum_nonneg (a b : ℝ) (N : ℕ) (t : ℝ) :
    0 ≤ nymanJumpSum a b N t := by
  apply Finset.sum_nonneg
  intro k hk
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) t

private theorem nymanJumpSum_one_le {a b t : ℝ} {N k : ℕ}
    (hk : k ∈ Finset.Icc 1 N) (ht : t ∈ Ioc (a/(k:ℝ)) (b/(k:ℝ))) :
    1 ≤ nymanJumpSum a b N t := by
  calc
    1 = (Ioc (a/(k:ℝ)) (b/(k:ℝ))).indicator (fun _ => (1:ℝ)) t :=
      (Set.indicator_of_mem ht (fun _ : ℝ => (1:ℝ))).symm
    _ ≤ nymanJumpSum a b N t := by
      unfold nymanJumpSum
      apply Finset.single_le_sum (f := fun j : ℕ =>
        (Ioc (a/(j:ℝ)) (b/(j:ℝ))).indicator (fun _ : ℝ => (1:ℝ)) t)
      · intro j hj
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
      · exact hk

private theorem fractGap_sq_le_kernel_add_jumps {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ht : b-a ≤ t) :
    (Int.fract (b/t)-Int.fract (a/t))^2 ≤ ((b-a)/t)^2 +
      nymanJumpSum a b ⌊1/(b-a)⌋₊ t := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have ht0 : 0 < t := hd.trans_le ht
  have hdiv : a/t ≤ b/t := div_le_div_of_nonneg_right hab.le ht0.le
  have hstep : b/t ≤ a/t+1 := by
    have h : (b-a)/t ≤ 1 := (div_le_one ht0).mpr ht
    rw [sub_div] at h
    linarith
  have hf0 := Int.floor_mono hdiv
  have hf1 : ⌊b/t⌋ ≤ ⌊a/t⌋+1 := by
    simpa only [Int.floor_add_one] using Int.floor_mono hstep
  have hcases : ⌊b/t⌋ = ⌊a/t⌋ ∨ ⌊b/t⌋ = ⌊a/t⌋+1 := by omega
  rcases hcases with hf | hf
  · have he : Int.fract (b/t)-Int.fract (a/t) = (b-a)/t := by
      simp only [Int.fract, hf]
      ring
    rw [he]
    exact le_add_of_nonneg_right (nymanJumpSum_nonneg _ _ _ _)
  · have hfa : 0 ≤ ⌊a/t⌋ := Int.floor_nonneg.mpr (div_nonneg ha ht0.le)
    have hfb : 0 ≤ ⌊b/t⌋ := le_trans hfa hf0
    let k : ℕ := (⌊b/t⌋).toNat
    have hkz : (k:ℤ) = ⌊b/t⌋ := Int.toNat_of_nonneg hfb
    have hkr : (k:ℝ) = (⌊b/t⌋:ℝ) := by exact_mod_cast hkz
    have hk1 : 1 ≤ k := by
      have h : (1:ℤ) ≤ ⌊b/t⌋ := by omega
      rw [← hkz] at h
      exact_mod_cast h
    have hkpos : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hklo : a/t < (k:ℝ) := by
      rw [hkr, hf]
      push_cast
      exact Int.lt_floor_add_one _
    have hkhi : (k:ℝ) ≤ b/t := by rw [hkr]; exact Int.floor_le _
    have hkle : (k:ℝ) ≤ 1/(b-a) := hkhi.trans
      ((div_le_div_of_nonneg_right hb ht0.le).trans
        (one_div_le_one_div_of_le hd ht))
    have hkN : k ≤ ⌊1/(b-a)⌋₊ := Nat.le_floor hkle
    have hmem : t ∈ Ioc (a/(k:ℝ)) (b/(k:ℝ)) := by
      constructor
      · apply (div_lt_iff₀ hkpos).mpr
        nlinarith [(div_lt_iff₀ ht0).mp hklo]
      · apply (le_div_iff₀ hkpos).mpr
        nlinarith [(le_div_iff₀ ht0).mp hkhi]
    have hj := nymanJumpSum_one_le (Finset.mem_Icc.mpr ⟨hk1,hkN⟩) hmem
    have he : Int.fract (b/t)-Int.fract (a/t) = (b-a)/t-1 := by
      simp only [Int.fract, hf]
      push_cast
      ring
    rw [he]
    nlinarith [div_nonneg hd.le ht0.le]

private theorem nymanJumpSum_integrable (a b : ℝ) (N : ℕ) :
    Integrable (nymanJumpSum a b N) volume := by
  apply integrable_finsetSum
  intro k hk
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))

private theorem nymanJumpSum_integral {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    (∫ t, nymanJumpSum a b N t) = (b-a)*(harmonic N:ℝ) := by
  simp only [nymanJumpSum]
  rw [integral_finsetSum]
  · have he : ∀ k ∈ Finset.Icc 1 N,
        (∫ t, (Ioc (a/(k:ℝ)) (b/(k:ℝ))).indicator (fun _ => (1:ℝ)) t) =
          (b-a)/(k:ℝ) := by
      intro k hk
      have hkpos : (0:ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hab hkpos.le),
        intervalIntegral.integral_const]
      simp only [smul_eq_mul, mul_one]
      ring
    simp_rw [Finset.sum_congr rfl he]
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp [div_eq_mul_inv]
  · intro k hk
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))

private theorem nymanKernel_integrable {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    IntegrableOn (fun t => (d/t)^2) (Ioc d 1) volume := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hd1).mp
  apply ContinuousOn.intervalIntegrable_of_Icc hd1
  apply ContinuousOn.pow
  apply continuousOn_const.div continuousOn_id
  intro t ht
  exact ne_of_gt (hd.trans_le ht.1)

private theorem nymanKernel_integral {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    (∫ t in Ioc d 1, (d/t)^2) = d-d^2 := by
  have hz : (0:ℝ) ∉ uIcc d 1 := by
    rw [uIcc_of_le hd1]
    intro h
    linarith [h.1]
  have hi := integral_zpow (a := d) (b := 1) (n := (-2:ℤ))
    (Or.inr ⟨by norm_num, hz⟩)
  have he : (fun t : ℝ => (d/t)^2) = fun t => d^2*t^(-2:ℤ) := by
    funext t
    simp [div_eq_mul_inv, mul_pow, inv_pow]
  rw [← intervalIntegral.integral_of_le hd1, he,
    intervalIntegral.integral_const_mul, hi]
  norm_num
  field_simp
  <;> ring

private theorem harmonic_floor_inv_le {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    (harmonic ⌊1/d⌋₊:ℝ) ≤ 1 + Real.log (1/d) := by
  have hinv : 1 ≤ 1/d := (le_div_iff₀ hd).mpr (by simpa using hd1)
  have hn : 1 ≤ ⌊1/d⌋₊ := Nat.le_floor (by simpa using hinv)
  have hn0 : (0:ℝ) < ⌊1/d⌋₊ := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_log hn0 (Nat.floor_le (by positivity : 0 ≤ 1/d))
  linarith [harmonic_le_one_add_log ⌊1/d⌋₊]

private theorem fractGap_integral_le {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    (∫ t in Ioc (0:ℝ) 1, (Int.fract (b/t)-Int.fract (a/t))^2) ≤
      (b-a)*(3+Real.log (1/(b-a))) := by
  let d := b-a
  have hd : 0 < d := sub_pos.mpr hab
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  let f := fun t : ℝ => (Int.fract (b/t)-Int.fract (a/t))^2
  have hsmall : (∫ t in Ioc (0:ℝ) d, f t) ≤ d := by
    have h := setIntegral_mono_on (fractGap_sq_integrableOn a b 0 d)
      (integrableOn_const (C := (1:ℝ)) (by simp)) measurableSet_Ioc
      (fun t _ => fract_sub_sq_le_one (b/t) (a/t))
    simpa [← intervalIntegral.integral_of_le hd.le] using h
  have hbig : (∫ t in Ioc d 1, f t) ≤ d + d*(harmonic ⌊1/d⌋₊:ℝ) := by
    have hj := nymanJumpSum_integrable a b ⌊1/d⌋₊
    have hk := nymanKernel_integrable hd hd1
    have h := setIntegral_mono_on (fractGap_sq_integrableOn a b d 1)
      (hk.add hj.integrableOn) measurableSet_Ioc
      (fun t ht => fractGap_sq_le_kernel_add_jumps ha hab hb ht.1.le)
    have hji := setIntegral_le_integral (s := Ioc d 1) hj
      (Filter.Eventually.of_forall (nymanJumpSum_nonneg a b ⌊1/d⌋₊))
    simp only [Pi.add_apply] at h
    rw [integral_add hk hj.integrableOn, nymanKernel_integral hd hd1] at h
    rw [nymanJumpSum_integral hab.le] at hji
    dsimp [d] at *
    nlinarith [sq_nonneg (b-a)]
  have hsplit := setIntegral_union (f := f)
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (fractGap_sq_integrableOn a b 0 d) (fractGap_sq_integrableOn a b d 1)
  rw [Ioc_union_Ioc_eq_Ioc hd.le hd1] at hsplit
  have hh := harmonic_floor_inv_le hd hd1
  have hmul := mul_le_mul_of_nonneg_left hh hd.le
  change (∫ t in Ioc (0:ℝ) 1, f t) ≤ _
  rw [hsplit]
  dsimp [d] at *
  nlinarith

theorem generator_sub_norm_sq_le {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    ‖generator b - generator a‖^2 ≤ 2*(b-a)*(4+Real.log (1/(b-a))) := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have hd1 : b-a ≤ 1 := by linarith
  have hf := fractGap_sq_integrableOn a b 0 1
  have hp : ∀ t : ℝ,
      (realGenerator b t-realGenerator a t)^2 ≤
      2*(Int.fract (b/t)-Int.fract (a/t))^2 + 2*(b-a)^2 := by
    intro t
    have h0 := Int.fract_nonneg (1/t)
    have h1 := (Int.fract_lt_one (1/t)).le
    have hs : ((b-a)*Int.fract (1/t))^2 ≤ (b-a)^2 := by
      nlinarith [mul_nonneg hd.le h0, mul_le_mul_of_nonneg_left h1 hd.le]
    have he : realGenerator b t-realGenerator a t =
        (Int.fract (b/t)-Int.fract (a/t))-(b-a)*Int.fract (1/t) := by
      unfold realGenerator
      ring
    rw [he]
    nlinarith [sq_nonneg ((Int.fract (b/t)-Int.fract (a/t))+(b-a)*Int.fract (1/t))]
  rw [generator_sub_norm_sq_eq_integral]
  have h := integral_mono (realGenerator_sub_sq_integrable a b)
    ((hf.const_mul 2).add (integrable_const (2*(b-a)^2))) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.const_mul 2) (integrable_const _), integral_const_mul] at h
  have hc : (∫ _t : ℝ, 2*(b-a)^2 ∂intervalMeasure) = 2*(b-a)^2 := by
    simp [intervalMeasure]
  rw [hc] at h
  have hg := fractGap_integral_le ha hab hb
  change (∫ t, (Int.fract (b/t)-Int.fract (a/t))^2 ∂intervalMeasure) ≤ _ at hg
  nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.generator_sub_norm_sq_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms generator_sub_norm_sq_eq_integral

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.generator_sub_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms generator_sub_norm_sq_le


/-- Above the cutoff each floor crossing contributes exactly one jump indicator. -/
theorem nymanJumpSum_eq_floor_sub {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ht : b-a ≤ t) :
    nymanJumpSum a b ⌊1/(b-a)⌋₊ t = (⌊b/t⌋ : ℝ) - (⌊a/t⌋ : ℝ) := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have ht0 : 0 < t := hd.trans_le ht
  have hf0 := Int.floor_mono (div_le_div_of_nonneg_right hab.le ht0.le)
  have hf1 : ⌊b/t⌋ ≤ ⌊a/t⌋+1 := by
    have h := (div_le_one ht0).mpr ht
    rw [sub_div] at h
    simpa only [Int.floor_add_one] using Int.floor_mono (show b/t ≤ a/t+1 by linarith)
  have hcross {k : ℕ} (hk : 1 ≤ k)
      (hm : t ∈ Ioc (a/(k:ℝ)) (b/(k:ℝ))) :
      ⌊a/t⌋ < (k:ℤ) ∧ (k:ℤ) ≤ ⌊b/t⌋ := by
    have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
    constructor
    · apply Int.floor_lt.mpr
      push_cast
      exact (div_lt_iff₀ ht0).mpr (by
        simpa only [mul_comm] using (div_lt_iff₀ hk0).mp hm.1)
    · apply Int.le_floor.mpr
      push_cast
      exact (le_div_iff₀ ht0).mpr (by
        simpa only [mul_comm] using (le_div_iff₀ hk0).mp hm.2)
  have hcases : ⌊b/t⌋ = ⌊a/t⌋ ∨ ⌊b/t⌋ = ⌊a/t⌋+1 := by omega
  rcases hcases with hf | hf
  · rw [hf, sub_self]
    apply Finset.sum_eq_zero
    intro j hj
    apply Set.indicator_of_notMem
    intro hjt
    have h := hcross (Finset.mem_Icc.mp hj).1 hjt
    omega
  · have hfb : 0 ≤ ⌊b/t⌋ :=
      (Int.floor_nonneg.mpr (div_nonneg ha ht0.le)).trans hf0
    let k : ℕ := (⌊b/t⌋).toNat
    have hkz : (k:ℤ) = ⌊b/t⌋ := Int.toNat_of_nonneg hfb
    have hkr : (k:ℝ) = (⌊b/t⌋:ℝ) := by exact_mod_cast hkz
    have hk1 : 1 ≤ k := by
      have hfa := Int.floor_nonneg.mpr (div_nonneg ha ht0.le)
      omega
    have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hklo : a/t < (k:ℝ) := by
      rw [hkr, hf]
      push_cast
      exact Int.lt_floor_add_one _
    have hkhi : (k:ℝ) ≤ b/t := by rw [hkr]; exact Int.floor_le _
    have hkN : k ≤ ⌊1/(b-a)⌋₊ := Nat.le_floor (hkhi.trans
      ((div_le_div_of_nonneg_right hb ht0.le).trans (one_div_le_one_div_of_le hd ht)))
    have hmem : t ∈ Ioc (a/(k:ℝ)) (b/(k:ℝ)) := by
      constructor
      · apply (div_lt_iff₀ hk0).mpr
        simpa only [mul_comm] using (div_lt_iff₀ ht0).mp hklo
      · apply (le_div_iff₀ hk0).mpr
        simpa only [mul_comm] using (le_div_iff₀ ht0).mp hkhi
    unfold nymanJumpSum
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)]
    · rw [Set.indicator_of_mem hmem, hf]
      push_cast
      ring
    · intro j hj hjk
      apply Set.indicator_of_notMem
      intro hjt
      have h := hcross (Finset.mem_Icc.mp hj).1 hjt
      omega

/-- The generator gap is its linear floor term minus the exact crossing count. -/
theorem realGenerator_sub_eq_jumpSum {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ht : b-a ≤ t) :
    realGenerator b t - realGenerator a t =
      (b-a) * (⌊1/t⌋ : ℝ) - nymanJumpSum a b ⌊1/(b-a)⌋₊ t := by
  rw [nymanJumpSum_eq_floor_sub ha hab hb ht, realGenerator_eq_floor_difference,
    realGenerator_eq_floor_difference]
  ring

private theorem realGenerator_sub_sq_le_kernel_add_jumps {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (ht : b-a ≤ t) :
    (realGenerator b t - realGenerator a t)^2 ≤ ((b-a)/t)^2 +
      nymanJumpSum a b ⌊1/(b-a)⌋₊ t := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have ht0 : 0 < t := hd.trans_le ht
  have hu0 : 0 ≤ (b-a)/t := div_nonneg hd.le ht0.le
  have hF0 : 0 ≤ (⌊1/t⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (div_nonneg zero_le_one ht0.le)
  have hv0 := mul_nonneg hd.le hF0
  have hv := mul_le_mul_of_nonneg_left (Int.floor_le (1/t)) hd.le
  rw [mul_one_div] at hv
  have hf0 := Int.floor_mono (div_le_div_of_nonneg_right hab.le ht0.le)
  have hf1 : ⌊b/t⌋ ≤ ⌊a/t⌋+1 := by
    have h := (div_le_one ht0).mpr ht
    rw [sub_div] at h
    simpa only [Int.floor_add_one] using Int.floor_mono (show b/t ≤ a/t+1 by linarith)
  have hcases : ⌊b/t⌋ = ⌊a/t⌋ ∨ ⌊b/t⌋ = ⌊a/t⌋+1 := by omega
  rw [realGenerator_sub_eq_jumpSum ha hab hb ht, nymanJumpSum_eq_floor_sub ha hab hb ht]
  rcases hcases with hf | hf
  · rw [hf, sub_self, sub_zero, add_zero]
    exact (sq_le_sq₀ hv0 hu0).mpr hv
  · rw [hf]
    push_cast
    have hmain : ((b-a)*(⌊1/t⌋ : ℝ)-1)^2 ≤ ((b-a)/t)^2 + 1 := by
      linarith [(sq_le_sq₀ hv0 hu0).mpr hv, show
        ((b-a)*(⌊1/t⌋ : ℝ)-1)^2 =
          ((b-a)*(⌊1/t⌋ : ℝ))^2 - 2*((b-a)*(⌊1/t⌋ : ℝ)) + 1 by ring]
    convert hmain using 1 <;> ring

/-- A direct estimate of the staircase gap preserves the leading logarithmic
coefficient in the upper bound. -/
theorem generator_sub_norm_sq_le_sharper {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ‖generator b - generator a‖^2 ≤
      (b-a)*(3+(b-a)+(b-a)^2+Real.log (1/(b-a))) := by
  let d := b-a
  have hd : 0 < d := sub_pos.mpr hab
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  let f := fun t : ℝ => (realGenerator b t - realGenerator a t)^2
  have hf : IntegrableOn f (Ioc (0:ℝ) 1) volume := realGenerator_sub_sq_integrable a b
  have hfs : IntegrableOn f (Ioc (0:ℝ) d) volume :=
    hf.mono_set (fun _ ht => ⟨ht.1, ht.2.trans hd1⟩)
  have hfl : IntegrableOn f (Ioc d 1) volume :=
    hf.mono_set (fun _ ht => ⟨hd.le.trans_lt ht.1, ht.2⟩)
  have hsmall : (∫ t in Ioc (0:ℝ) d, f t) ≤ d*(1+d)^2 := by
    calc
      _ ≤ ∫ _t in Ioc (0:ℝ) d, (1+d)^2 := by
        apply setIntegral_mono_on hfs (integrableOn_const (by simp)) measurableSet_Ioc
        intro t _
        have h0 := Int.fract_nonneg (b/t)
        have h1 := Int.fract_lt_one (b/t)
        have h2 := Int.fract_nonneg (a/t)
        have h3 := Int.fract_lt_one (a/t)
        have h4 := Int.fract_nonneg (1/t)
        have h5 := (Int.fract_lt_one (1/t)).le
        have he : realGenerator b t - realGenerator a t =
            Int.fract (b/t) - Int.fract (a/t) - d*Int.fract (1/t) := by
          unfold realGenerator d
          ring
        have hh : |realGenerator b t - realGenerator a t| ≤ 1+d := by
          rw [he, abs_le]
          constructor <;>
            linarith [mul_nonneg hd.le h4, mul_le_mul_of_nonneg_left h5 hd.le]
        simpa [f, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 1+d)).mpr hh
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_const]
        simp [smul_eq_mul]
  have hj := nymanJumpSum_integrable a b ⌊1/d⌋₊
  have hk := nymanKernel_integrable hd hd1
  have hbig := setIntegral_mono_on hfl (hk.add hj.integrableOn) measurableSet_Ioc
    (fun t (ht : t ∈ Ioc d 1) => realGenerator_sub_sq_le_kernel_add_jumps ha hab hb ht.1.le)
  simp only [Pi.add_apply] at hbig
  rw [integral_add hk hj.integrableOn, nymanKernel_integral hd hd1] at hbig
  have hji := setIntegral_le_integral (s := Ioc d 1) hj
    (Filter.Eventually.of_forall (nymanJumpSum_nonneg a b ⌊1/d⌋₊))
  rw [nymanJumpSum_integral hab.le] at hji
  have hsum := mul_le_mul_of_nonneg_left (harmonic_floor_inv_le hd hd1) hd.le
  have hsplit := setIntegral_union (f := f)
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hfs hfl
  rw [Ioc_union_Ioc_eq_Ioc hd.le hd1] at hsplit
  rw [generator_sub_norm_sq_eq_integral]
  change (∫ t in Ioc (0:ℝ) 1, f t) ≤
    d*(3+d+d^2+Real.log (1/d))
  rw [hsplit]
  calc
    _ ≤ d*(1+d)^2 + (d-d^2 + (b-a)*(harmonic ⌊1/d⌋₊:ℝ)) :=
      add_le_add hsmall (hbig.trans (add_le_add_right hji _))
    _ ≤ d*(1+d)^2 + (d-d^2 + d*(1+Real.log (1/d))) := by
      exact add_le_add_right (add_le_add_right hsum _) _
    _ = _ := by ring

#print axioms nymanJumpSum_eq_floor_sub
#print axioms generator_sub_norm_sq_le_sharper

end RiemannResearch.RH.Burnol.ContinuousNyman
