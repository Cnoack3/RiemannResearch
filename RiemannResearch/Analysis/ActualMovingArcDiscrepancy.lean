/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Arc discrepancy of moving ordinate phases

Arcs are measured in turns and use the convention (a,a+w]. The moment
comparison thickens and shrinks each arc at its starting point. Its analytic
input is the translated counting-window moment obtained from Tsang, Theorem 4
(doi:10.4064/aa-46-4-369-395), as detailed in `RH/ActualHalfPeriodOrdinateMatching.md`.
The one-mode estimate uses the separate Landau bound of Ford--Zaharescu,
Lemma 1, and a Selberg displacement bound.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Lift of the normalized ordinate phase counting measure. Its increment
from a to a+b counts the arc (a,a+b] in turns, including every occurrence. -/
def ordinatePhaseLift (T u s : ℝ) : ℝ :=
  realSum T (fun ρ => (⌊s - u * ρ.im / (2 * Real.pi)⌋ : ℤ)) / Zeta23.Ncount 0 T

theorem ordinatePhaseLift_monotone (T u : ℝ) : Monotone (ordinatePhaseLift T u) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply realSum_mono
  intro ρ _
  exact_mod_cast Int.floor_mono (sub_le_sub_right hab _)

/-- Smoothing the start of an arc. An averaged moment on any unit interval
controls every start, with the explicit factor δ⁻¹ᐟᵖ. It is enough to test
widths up to 1+δ. -/
theorem arc_discrepancy_of_origin_moments {G : ℝ → ℝ} (hG : Monotone G)
    {p : ℕ} (hp : 0 < p) {δ M E : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : 0 ≤ E) (hbudget : M ^ p ≤ δ * E ^ p)
    (hmoment : ∀ a w : ℝ, 0 ≤ w → w ≤ 1 + δ →
      ∫ s in a..a + 1, |G (s + w) - G s - w| ^ p ≤ M ^ p)
    (a w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    |G (a + w) - G a - w| ≤ E + δ := by
  have hlocal (s b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1 + δ) (v : ℝ)
      (hv : 0 ≤ v) (hl : ∀ t ∈ Set.Icc s (s + δ), v ≤ |G (t + b) - G t - b|) : v ≤ E := by
    have hi : IntervalIntegrable (fun t : ℝ => |G (t + b) - G t - b| ^ p) MeasureTheory.volume s (s + 1) := by
      have hGb : Monotone (fun t : ℝ => G (t + b)) := fun _ _ h => hG (by linarith)
      have hbound (t : ℝ) (ht : t ∈ Set.uIcc s (s + 1)) :
          ‖|G (t + b) - G t - b| ^ p‖ ≤
            (|G (s + b)| + |G (s + 1 + b)| + |G s| + |G (s + 1)| + |b|) ^ p := by
        rw [Set.uIcc_of_le (by linarith)] at ht
        have h1 := abs_le.mpr (show - (|G (s + b)| + |G (s + 1 + b)|) ≤ G (t + b) ∧
            G (t + b) ≤ |G (s + b)| + |G (s + 1 + b)| from
          ⟨by linarith [hGb ht.1, neg_abs_le (G (s + b)), abs_nonneg (G (s + 1 + b))],
           by linarith [hGb ht.2, le_abs_self (G (s + 1 + b)), abs_nonneg (G (s + b))]⟩)
        have h2 : |G t| ≤ |G s| + |G (s + 1)| := abs_le.mpr
          ⟨by linarith [hG ht.1, neg_abs_le (G s), abs_nonneg (G (s + 1))],
           by linarith [hG ht.2, le_abs_self (G (s + 1)), abs_nonneg (G s)]⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        apply pow_le_pow_left₀ (abs_nonneg _)
        linarith [abs_sub (G (t + b) - G t) b, abs_sub (G (t + b)) (G t)]
      apply MeasureTheory.IntegrableOn.intervalIntegrable
      let B := (|G (s + b)| + |G (s + 1 + b)| + |G s| + |G (s + 1)| + |b|) ^ p
      have hconst : IntegrableOn (fun _ : ℝ => B) (Set.uIcc s (s + 1)) :=
        integrableOn_const (hs := isCompact_uIcc.measure_lt_top.ne)
      apply MeasureTheory.Integrable.mono' hconst
      · exact ((((hGb.measurable.sub hG.measurable).sub measurable_const).abs.pow_const p).aestronglyMeasurable)
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIcc hbound
    have hs : s ≤ s + δ := by linarith
    have ht : s + δ ≤ s + 1 := by linarith
    have hpow : δ * v ^ p ≤ M ^ p := by
      calc
        _ = ∫ _ in s..s + δ, v ^ p := by simp <;> ring
        _ ≤ ∫ t in s..s + δ, |G (t + b) - G t - b| ^ p := by
          apply intervalIntegral.integral_mono_on hs intervalIntegrable_const
            (hi.mono_set (by rw [Set.uIcc_of_le hs, Set.uIcc_of_le (by linarith : s ≤ s + 1)]
                             exact Set.Icc_subset_Icc_right ht))
          intro t h
          exact pow_le_pow_left₀ hv (hl t h) _
        _ ≤ ∫ t in s..s + 1, |G (t + b) - G t - b| ^ p := by
          apply intervalIntegral.integral_mono_interval le_rfl hs ht _ hi
          exact Filter.Eventually.of_forall (fun _ => pow_nonneg (abs_nonneg _) _)
        _ ≤ _ := hmoment s b hb hb'
    exact le_of_not_gt (fun hvE => (not_lt_of_ge (hpow.trans hbudget))
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hvE hE hp.ne') hδ))
  apply abs_le.mpr
  constructor
  · by_cases hb : w < δ
    · linarith [hG (show a ≤ a + w by linarith [hw.1])]
    by_contra! hf
    let v := w - δ-(G (a + w) - G a)
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have h := hlocal a (w - δ) (by linarith) (by linarith [hw.2]) v hv (by
      intro t ht
      apply le_trans _ (neg_le_abs _)
      dsimp [v]
      linarith [hG ht.1, hG (show t + (w - δ) ≤ a + w by linarith [ht.2])])
    dsimp [v] at h
    linarith
  · by_contra! hf
    let v := G (a + w) - G a - (w + δ)
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have h := hlocal (a - δ) (w + δ) (by linarith [hw.1]) (by linarith [hw.2]) v hv (by
      intro t ht
      apply le_trans _ (le_abs_self _)
      dsimp [v]
      linarith [hG (show t ≤ a by linarith [ht.2]),
        hG (show a + w ≤ t + (w + δ) by linarith [ht.1])])
    dsimp [v] at h
    linarith


/-- Quantitative specialization of the averaged arc bound to the logarithmic
moment order in Tsang's argument. The input is an origin moment, before
taking a supremum over starts. Widths are measured in turns. -/
theorem ordinate_arc_log_over_q {T u q K : ℝ} (hq : 2 ≤ q) (hK : 0 ≤ K)
    {p : ℕ} (hp : 0 < p) (horder : Real.log q ≤ p)
    (hmoment : ∀ a w : ℝ, 0 ≤ w → w ≤ 1 + 1 / q →
      ∫ s in a..a + 1, |ordinatePhaseLift T u (s + w) - ordinatePhaseLift T u s - w| ^ p ≤
        (K * Real.log (2 + q) / q) ^ p)
    (a w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    |ordinatePhaseLift T u (a + w) - ordinatePhaseLift T u a - w| ≤
      (Real.exp 1 * K * Real.log (2 + q) + 1) / q := by
  have hq' : 0 < q := by linarith
  let M := K * Real.log (2 + q) / q
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hK (Real.log_nonneg (by linarith))) hq'.le
  have hpow : q ≤ (Real.exp 1) ^ p := by
    rw [← Real.exp_nat_mul, mul_one]
    simpa [Real.exp_log hq'] using Real.exp_le_exp.mpr horder
  have hbudget : M ^ p ≤ (1 / q) * (Real.exp 1 * M) ^ p := by
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_right hpow (pow_nonneg hM p)
    calc
      M ^ p = (1 / q) * (q * M ^ p) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  have h := arc_discrepancy_of_origin_moments (ordinatePhaseLift_monotone T u)
    hp (one_div_pos.mpr hq') ((div_le_one hq').mpr (by linarith))
    (mul_nonneg (Real.exp_pos _).le hM) hbudget hmoment a w hw
  exact h.trans_eq (by dsimp [M]; ring)

/-- At square-root log frequencies a height-normalized Landau bound and the
Selberg displacement estimate give inverse-log decay for the single Fourier
average. The count lower bound uses its original multiplicities. -/
theorem ordinate_single_mode_sqrtLog_le {T u C a B K n : ℝ}
    (hT : 1 < T) (hC : 0 ≤ C) (ha : 0 < a) (hn : 0 < n)
    (hD : SelbergDensityBound T C a)
    (hband : |u| ≤ 1 / 2 * (a * Real.log T)) (hsqrt : u ^ 2 ≤ B * Real.log T)
    (hlandau : ‖landauSum T u‖ ≤ K * T)
    (hcount : n * T * Real.log T ≤ (Zeta23.Ncount 0 T : ℝ)) :
    ‖ordinateSum T u / (Zeta23.Ncount 0 T : ℂ)‖ ≤
      (K + (2 * C / (a ^ 2 * (1 - (1 / 2 : ℝ) ^ 2))) * B) / (n * Real.log T) := by
  let D := 2 * C / (a ^ 2 * (1 - (1 / 2 : ℝ) ^ 2))
  have hD' : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT' : 0 < T := by linarith
  have hN : 0 < (Zeta23.Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  have hdiff := normalized_ordinate_landau_error_of_selbergDensity_band
    T u C a (1 / 2) hT hC ha (by norm_num) (by norm_num) hband hD
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT'] at hdiff
  have h0 : ‖ordinateSum T u - landauSum T u‖ ≤ D * B * T :=
    (div_le_iff₀ hT').mp (hdiff.trans ((div_le_iff₀ hL).mpr (by
      change D * u ^ 2 ≤ D * B * Real.log T
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsqrt hD')))
  have htot : ‖ordinateSum T u‖ ≤ (K + D * B) * T := by
    have hh := norm_add_le (ordinateSum T u - landauSum T u) (landauSum T u)
    rw [sub_add_cancel] at hh
    linarith
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_div_iff₀ hN (mul_pos hn hL)).mpr
  have hpos : 0 ≤ K + D * B :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans htot) hT'
  calc
    _ ≤ ((K + D * B) * T) * (n * Real.log T) := mul_le_mul_of_nonneg_right htot (by positivity)
    _ = (K + D * B) * (n * T * Real.log T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount hpos


/-- The floor convention counts the right endpoint and excludes the left.
At width one it counts every occurrence exactly once, including ties. -/
theorem ordinatePhaseLift_increment (T u a w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    ordinatePhaseLift T u (a + w) - ordinatePhaseLift T u a =
      realSum T (fun ρ => if 1 ≤ Int.fract (a - u * ρ.im / (2 * Real.pi)) + w then 1 else 0) /
        Zeta23.Ncount 0 T := by
  have hfloor (v : ℝ) : (⌊v + w⌋ : ℝ) - (⌊v⌋ : ℝ) =
      if 1 ≤ Int.fract v + w then 1 else 0 := by
    have he : v + w = Int.fract v + w + (⌊v⌋ : ℝ) := by linarith [Int.fract_add_floor v]
    rw [he, Int.floor_add_intCast, Int.cast_add, add_sub_cancel_right]
    have hl := Int.fract_nonneg v
    have hu := Int.fract_lt_one v
    split_ifs with h
    · have eq : ⌊Int.fract v + w⌋ = (1 : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast h,
        by norm_num; linarith [hw.2]⟩
      rw [eq]; norm_num
    · have eq : ⌊Int.fract v + w⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr
          ⟨by norm_num; linarith [hw.1], by simpa using (lt_of_not_ge h)⟩
      rw [eq]; norm_num
  unfold ordinatePhaseLift realSum
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ _
  rw [← mul_sub]
  congr 1
  dsimp only
  rw [show a + w - u * ρ.im / (2 * Real.pi) = (a - u * ρ.im / (2 * Real.pi)) + w by ring]
  exact hfloor _

/-- Uniformly over moving starts and lengths, an origin moment at logarithmic
order gives Haar arc fractions whenever q tends to infinity. -/
theorem ordinate_arc_uniform_tendsto {q u a w : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hq : Tendsto q atTop atTop) (hw : ∀ᶠ T in atTop, w T ∈ Icc (0 : ℝ) 1)
    (hm : ∀ᶠ T in atTop, ∃ p : ℕ, 0 < p ∧ Real.log (q T) ≤ p ∧
      ∀ s b : ℝ, 0 ≤ b → b ≤ 1 + 1 / q T →
        ∫ v in s..s + 1, |ordinatePhaseLift T (u T) (v + b) - ordinatePhaseLift T (u T) v - b| ^ p ≤
          (K * Real.log (2 + q T) / q T) ^ p) :
    Tendsto (fun T => ordinatePhaseLift T (u T) (a T + w T) -
        ordinatePhaseLift T (u T) (a T) - w T) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hInv := tendsto_inv_atTop_zero.comp hq
  have hshift : Tendsto (fun T => 2 + q T) atTop atTop := tendsto_atTop_add_const_left _ 2 hq
  have hrat : Tendsto (fun T => (2 + q T) / q T) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hInv).add (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [mul_zero, zero_add] at h
    apply h.congr'
    filter_upwards [hq.eventually_gt_atTop 0] with T hT
    change 2 * (q T)⁻¹ + 1 = (2 + q T) / q T
    field_simp
    <;> ring
  have hmain : Tendsto (fun T => Real.log (2 + q T) / q T) atTop (𝓝 0) := by
    have h := (hlog.comp hshift).mul hrat
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hq.eventually_gt_atTop 0] with T hT
    change Real.log (2 + q T) / (2 + q T) * ((2 + q T) / q T) = _
    field_simp
  have hlim := ((tendsto_const_nhds (x := Real.exp 1 * K)).mul hmain).add hInv
  simp only [mul_zero, zero_add] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hm, hw, hq.eventually_ge_atTop 2] with T hm hw hq
  obtain ⟨p, hp, ho, hm⟩ := hm
  rw [Real.norm_eq_abs]
  exact (ordinate_arc_log_over_q hq hK hp ho hm _ _ hw).trans_eq (by change _ = Real.exp 1 * K * (Real.log (2 + q T) / q T) + (q T)⁻¹; ring)


/-- Actual translated window count, in turns of the unwrapped phase. For
positive u its physical height width is 2πw/u. -/
def phaseWindowCount (T u s w : ℝ) : ℝ := realSum T (fun ρ =>
  if s < u * ρ.im / (2 * Real.pi) ∧ u * ρ.im / (2 * Real.pi) ≤ s + w then 1 else 0)

/-- Exact tiling identity, before moment estimation. The integer shifts
must include every preimage of the chosen arc for each label. -/
theorem ordinate_arc_tile_sum (T u a w : ℝ) (hw : 0 ≤ w) (S : Finset ℤ)
    (hcover : ∀ i : Copies T, Finset.Ioc ⌊a - u * copyOrdinate T i / (2 * Real.pi)⌋
      ⌊a + w - u * copyOrdinate T i / (2 * Real.pi)⌋ ⊆ S) :
    ordinatePhaseLift T u (a + w) - ordinatePhaseLift T u a =
      (∑ k ∈ S, phaseWindowCount T u (a - (k : ℝ)) w) / Zeta23.Ncount 0 T := by
  classical
  unfold ordinatePhaseLift phaseWindowCount
  rw [← sub_div]
  simp_rw [realSum_eq_copies]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let z := u * copyOrdinate T i / (2 * Real.pi)
  let A : ℤ := ⌊a - z⌋
  let B : ℤ := ⌊a + w - z⌋
  have hab : A ≤ B := Int.floor_mono (by linarith)
  have het : S.filter (fun k : ℤ => a - (k : ℝ)<z ∧ z ≤ a - (k : ℝ) + w) = Finset.Ioc A B := by
    ext k
    have hh : (a - (k : ℝ)<z ∧ z ≤ a - (k : ℝ) + w) ↔ A<k ∧ k≤B := by
      dsimp [A, B]
      rw [Int.floor_lt, Int.le_floor]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [Finset.mem_filter, Finset.mem_Ioc, hh]
    exact ⟨And.right, fun h => ⟨hcover i (Finset.mem_Ioc.mpr h),h⟩⟩
  change (B : ℝ) - (A : ℝ) = ∑ k ∈ S, (if a - (k : ℝ)<z ∧ z ≤ a - (k : ℝ) + w then (1 : ℝ) else 0)
  rw [← Finset.sum_filter, het, Finset.sum_const, Int.card_Ioc]
  simp only [nsmul_eq_mul, mul_one]
  exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hab)).symm

/-- Averaging translated physical windows over consecutive periods costs
one Jensen factor. The right side integrates over their union. -/
theorem periodized_origin_moment {p M : ℕ} (hp : 0 < p) (hM : 0 < M)
    {a b : ℝ} {f g : ℝ → ℝ}
    (hid : ∀ s ∈ Icc a (a + 1), g s = (∑ k ∈ Finset.range M, f (s + b + k)) / M)
    (hint : ∀ c d, IntervalIntegrable (fun s => |f s| ^ p) volume c d)
    (hig : IntervalIntegrable (fun s => |g s| ^ p) volume a (a + 1)) :
    ∫ s in a..a + 1, |g s| ^ p ≤ (∫ v in (a + b)..(a + b + M), |f v| ^ p) / M := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  let terms (k : ℕ) (s : ℝ) := |f (s + b + k)| ^ p
  have hi (k : ℕ) : IntervalIntegrable (terms k) volume a (a + 1) := by
    have h := (hint (a + (b + k)) (a + 1 + (b + k))).comp_add_right (b + k)
    convert h using 1 <;> first | (funext s; simp [terms, add_assoc]) | ring
  have hpt (s : ℝ) (hs : s ∈ Icc a (a + 1)) :
      |g s| ^ p ≤ (∑ k ∈ Finset.range M, terms k s) / M := by
    rw [hid s hs, abs_div, abs_of_pos hm, div_pow]
    apply (div_le_div_iff₀ (pow_pos hm _) hm).mpr
    have hsum := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range M) (fun k => f (s + b + k))
      (show (1 : ℝ) ≤ p by exact_mod_cast hp)
    have hcast : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.cast_sub hp : ((p - 1 : ℕ) : ℝ) = _).symm
    simp only [Real.rpow_natCast, Finset.card_range, hcast] at hsum
    have hstep := (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) p).trans hsum
    have hfac : (M : ℝ) ^ (p - 1) * M = (M : ℝ) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    calc
      _ ≤ ((M : ℝ) ^ (p - 1) * ∑ k ∈ Finset.range M, terms k s) * M :=
        mul_le_mul_of_nonneg_right hstep hm.le
      _ = _ := by rw [← hfac]; ring
  have hidInt : (∫ s in a..a + 1, (∑ k ∈ Finset.range M, terms k s) / M) =
      (∫ v in (a + b)..(a + b + M), |f v| ^ p) / M := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun k _ => hi k)]
    congr 1
    have hk (k : ℕ) : (∫ s in a..a + 1, terms k s) =
        (∫ v in (a + b + k)..(a + b + ((k + 1 : ℕ) : ℝ)), |f v| ^ p) := by
      simpa [terms, add_assoc, add_comm, add_left_comm] using
        intervalIntegral.integral_comp_add_right (a := a) (b := a + 1) (fun v => |f v| ^ p) (b + k)
    simp_rw [hk]
    simpa using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => a + b + k) (n := M) (fun k _ => hint _ _)
  rw [← hidInt]
  exact intervalIntegral.integral_mono_on (by linarith) hig
    (by simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum (Finset.range M) (fun k _ => hi k)).div_const (M : ℝ)) hpt


/-- A moment for chronological windows on the union of M consecutive
periods gives the moment for the arc origin. The covering hypothesis is
finite geometry and includes duplicate ordinates. -/
theorem ordinate_arc_moment_of_window_moment {T u a w B : ℝ} (hw : 0 ≤ w)
    {p M : ℕ} (hp : 0 < p) (hM : 0 < M) (r : ℤ)
    (hcover : ∀ s ∈ Icc a (a + 1), ∀ i : Copies T,
      Finset.Ioc ⌊s - u * copyOrdinate T i / (2 * Real.pi)⌋
        ⌊s + w - u * copyOrdinate T i / (2 * Real.pi)⌋ ⊆
          (Finset.range M).image (fun k : ℕ => -(r + (k : ℤ))))
    (hint : ∀ c d, IntervalIntegrable (fun v => |(M : ℝ) / Zeta23.Ncount 0 T *
      phaseWindowCount T u v w - w| ^ p) volume c d)
    (hia : IntervalIntegrable (fun s =>
      |ordinatePhaseLift T u (s + w) - ordinatePhaseLift T u s - w| ^ p) volume a (a + 1))
    (hwin : (∫ v in (a + r)..(a + r + M), |(M : ℝ) / Zeta23.Ncount 0 T *
      phaseWindowCount T u v w - w| ^ p) ≤ M * B) :
    (∫ s in a..a + 1, |ordinatePhaseLift T u (s + w) - ordinatePhaseLift T u s - w| ^ p) ≤ B := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  apply (periodized_origin_moment hp hM (b := (r : ℝ)) _ hint hia).trans
    ((div_le_iff₀ hm).mpr (by linarith only [hwin]))
  intro s hs
  rw [ordinate_arc_tile_sum _ _ _ _ hw _ (hcover s hs),Finset.sum_image]
  · simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, sub_neg_eq_add,← add_assoc,
      Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hm.ne']
    <;> ring
  · intro i _ j _ he
    exact_mod_cast (add_left_cancel (neg_injective he) : (i : ℤ)=(j : ℤ))

/-- At the actual half-period q = π log(T)/|u|, a single logarithmic-order
translated-window moment suffices uniformly over all arc starts and lengths.
The integer tiles cover all preimages of the arc. -/
theorem ordinate_arc_of_translated_count_moments {T u K : ℝ} (hK : 0 ≤ K)
    (p : ℕ) (hp : 0 < p) (hq : 2 ≤ Real.pi * Real.log T / |u|)
    (ho : Real.log (Real.pi * Real.log T / |u|) ≤ p)
    (hwin : let q := Real.pi * Real.log T / |u|
      ∀ a w : ℝ, 0 ≤ w → w ≤ 1 + 1 / q → ∃ (M : ℕ) (r : ℤ), 0 < M ∧
        (∀ s ∈ Icc a (a + 1), ∀ i : Copies T,
          Finset.Ioc ⌊s - u * copyOrdinate T i / (2 * Real.pi)⌋
            ⌊s + w - u * copyOrdinate T i / (2 * Real.pi)⌋ ⊆
            (Finset.range M).image (fun k : ℕ => -(r + (k : ℤ)))) ∧
        (∀ c d, IntervalIntegrable (fun v => |(M : ℝ) / Zeta23.Ncount 0 T *
          phaseWindowCount T u v w - w| ^ p) volume c d) ∧
        IntervalIntegrable (fun s => |ordinatePhaseLift T u (s + w) - ordinatePhaseLift T u s - w| ^ p)
          volume a (a + 1) ∧
        (∫ v in (a + r)..(a + r + M), |(M : ℝ) / Zeta23.Ncount 0 T * phaseWindowCount T u v w - w| ^ p) ≤
          M * (K * Real.log (2 + q) / q) ^ p)
    (a w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    let q := Real.pi * Real.log T / |u|
    |ordinatePhaseLift T u (a + w) - ordinatePhaseLift T u a - w| ≤
      (Real.exp 1 * K * Real.log (2 + q) + 1) / q := by
  apply ordinate_arc_log_over_q hq hK hp ho _ a w hw
  intro s b hb hb'
  obtain ⟨M, r, hM, hcover, hint, hia, hm⟩ := hwin s b hb hb'
  exact ordinate_arc_moment_of_window_moment hb hp hM r hcover hint hia hm

/-- Bounding the nearest-prime-power main term and the two Ford--Zaharescu
error terms on π ≤ v ≤ log(T)/8. The estimate below is stated after the
usual division of their uncentered sum by exp(v/2). -/
theorem eventually_landau_height_bound_of_fz_envelope {C : ℝ} (hC : 0 ≤ C)
    (hFZ : ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| → |u| ≤ Real.log T / 8 →
      ‖landauSum T u‖ ≤ C * (T * (1 + |u|) * Real.exp (-|u| / 2) +
        Real.exp (|u| / 2) * (Real.log (2 * T) + |u|) ^ 2 +
        Real.exp (-|u| / 2) * Real.log (2 * T) / |u|)) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| → |u| ≤ Real.log T / 8 →
      ‖landauSum T u‖ ≤ (14 * C) * T := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hFZ, hlog, eventually_gt_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hFZ hlog hT hL
  intro u hπ hu
  let v := |u|
  let L := Real.log T
  have hv : 1 ≤ v := by linarith [Real.pi_gt_three]
  have hT' : 0 < T := by linarith
  have hL' : 0 ≤ L := by linarith
  have h2 : Real.log (2 * T) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hT'.ne']
    change Real.log 2 + Real.log T ≤ 2 * Real.log T
    linarith [Real.log_le_log (by norm_num : (0 : ℝ)<2) hT.le]
  have hpol : L ≤ T ^ (1 / 4 : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hL',abs_of_pos (Real.rpow_pos_of_pos hT' _),L] using hlog
  have hweight : (1 + v) * Real.exp (-v / 2) ≤ 2 := by
    rw [show - v / 2 = -(v / 2) by ring, Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp (v / 2)]
  have hroot : Real.exp (v / 2) ≤ T ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hT']
    exact Real.exp_le_exp.mpr (by change v ≤ L / 8 at hu; dsimp [L] at * ; linarith)
  have hscale : T ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ)) ^ 2 = T := by
    rw [← Real.rpow_mul_natCast hT'.le,← Real.rpow_add hT']
    norm_num
  have hmid : Real.exp (v / 2) * (Real.log (2 * T) + v) ^ 2 ≤ 9 * T := by
    have hh : 0 ≤ Real.log (2 * T) + v := by
      linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * T)]
    have hp := pow_le_pow_left₀ hh (show Real.log (2 * T) + v ≤ 3 * T ^ (1 / 4 : ℝ) by linarith) 2
    calc
      _ ≤ T ^ (1 / 2 : ℝ) * (3 * T ^ (1 / 4 : ℝ)) ^ 2 := mul_le_mul hroot hp (sq_nonneg _) (by positivity)
      _ = 9 * (T ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ)) ^ 2) := by ring
      _ = _ := by rw [hscale]
  have htail : Real.exp (-v / 2) * Real.log (2 * T) / v ≤ 2 * T := by
    apply (div_le_iff₀ (by linarith : 0<v)).mpr
    have he : Real.exp (-v / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      _ ≤ 1 * Real.log (2 * T) := mul_le_mul_of_nonneg_right he (Real.log_nonneg (by linarith))
      _ ≤ 2 * T := by linarith [Real.log_le_sub_one_of_pos hT']
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hv
  have hmain := mul_le_mul_of_nonneg_left hweight hT'.le
  apply (hFZ u hπ hu).trans
  change C * (T * (1 + v) * Real.exp (-v / 2) + Real.exp (v / 2) * (Real.log (2 * T) + v) ^ 2 +
    Real.exp (-v / 2) * Real.log (2 * T) / v) ≤ _
  have hh : T * (1 + v) * Real.exp (-v / 2) + Real.exp (v / 2) * (Real.log (2 * T) + v) ^ 2 +
      Real.exp (-v / 2) * Real.log (2 * T) / v ≤ 14 * T := by
    rw [mul_assoc T (1 + v)]
    linarith
  exact (mul_le_mul_of_nonneg_left hh hC).trans_eq (by ring)

end RiemannResearch.Analysis.ActualZeroOrdinate
