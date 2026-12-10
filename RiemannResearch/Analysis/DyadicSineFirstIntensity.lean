import RiemannResearch.Analysis.DyadicSinePrefix
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# First factorial intensity in a dyadic physical window

An affine change of variables for each actual occurrence gives a shifted
dyadic count. Its uniformly normalized intensity converges to one on every
fixed compact set. This proves the first order of Arias de Reyna and Rodgers,
Theorem 2(i), https://arxiv.org/abs/2311.13441.
-/
noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AriasRodgersHeight
open MontgomeryPositiveGap

/-- Uniform first-intensity density for bounded positive or negative unfolded shifts. -/
theorem shifted_dyadic_intensity_uniform (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, |x| ≤ R →
      |(Ncount (T + x / unfoldingScale T) (2*T + x / unfoldingScale T) : ℝ) /
        (T * unfoldingScale T) - 1| < ε := by
  have hscale : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hbase : Tendsto (fun T : ℝ => (Ncount T (2*T) : ℝ) / (T * unfoldingScale T))
      atTop (𝓝 1) := by
    have h := DyadicZeroWasserstein.dyadic_mass_limit.mul_const (2 * Real.pi)
    rw [show (1 / (2 * Real.pi)) * (2 * Real.pi) = (1 : ℝ) by field_simp [Real.pi_ne_zero]] at h
    apply h.congr
    intro T
    simp only [DyadicZeroWasserstein.mass, unfoldingScale, div_eq_mul_inv, mul_inv_rev,
      inv_inv]
    ring
  obtain ⟨A, hA, hloc⟩ := RvM.zetaZeroConfig_local_count
  have hA0 : 0 ≤ A := by linarith
  have hhalf : 0 < ε/2 := by linarith
  filter_upwards [eventually_ge_atTop (2:ℝ), hscale.eventually_gt_atTop 0,
    hscale.eventually_ge_atTop R, hscale.eventually_gt_atTop (12*A/ε),
    (Metric.tendsto_nhds.mp hbase) (ε/2) hhalf] with T hT hL hR hlarge hb
  rw [Real.dist_eq] at hb
  intro x hx
  let s := x / unfoldingScale T
  have hs : |s| ≤ 1 := by
    rw [show |s| = |x| / unfoldingScale T by simp [s,abs_div, abs_of_pos hL]]
    exact (div_le_one hL).mpr (hx.trans hR)
  have hs' := abs_le.mp hs
  let F := fun u : ℝ => (Ncount 0 u : ℝ)
  have hF {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      (Ncount u v : ℝ) = F v - F u := by
    have he := congrArg ((↑) : ℕ → ℝ) (Ncount_add (a := 0) (b := u) (c := v) hu huv)
    push_cast at he
    dsimp [F]
    linarith
  have rise {v w : ℝ} (hv₀ : 0 ≤ v) (hv : v ≤ 2*T) (hw : v ≤ w) (hw' : w ≤ v+1) :
      |F w - F v| ≤ 3*A*T := by
    rw [← hF hv₀ hw, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmono : (Ncount v w : ℝ) ≤ Ncount v (v+1) := by
      exact_mod_cast Ncount_mono (a := v) (c := v) le_rfl hw'
    have hl := hloc v
    simp only [zetaZeroConfig_N, abs_of_nonneg hv₀] at hl
    have hlog : Real.log (v+3) ≤ 3*T :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc
      _ ≤ (Ncount v (v+1) : ℝ) := hmono
      _ ≤ A * Real.log (v+3) := hl
      _ ≤ A*(3*T) := mul_le_mul_of_nonneg_left hlog hA0
      _ = _ := by ring
  have hend (v : ℝ) (hv₀ : T ≤ v) (hv₁ : v ≤ 2*T) :
      |F (v+s) - F v| ≤ 3*A*T := by
    by_cases h : 0 ≤ s
    · exact rise (by linarith) hv₁ (by linarith) (by linarith [hs'.2])
    · rw [abs_sub_comm]
      exact rise (by linarith [hs'.1]) (by linarith) (by linarith) (by linarith [hs'.1])
  have hd :
      |(Ncount (T+s) (2*T+s) : ℝ) - Ncount T (2*T)| ≤ 6*A*T := by
    rw [hF (u := T+s) (v := 2*T+s) (by linarith [hs'.1]) (by linarith),
      hF (u := T) (v := 2*T) (by linarith) (by linarith)]
    have hu := abs_le.mp (hend (2*T) (by linarith) le_rfl)
    have hl := abs_le.mp (hend T le_rfl (by linarith))
    exact abs_le.mpr ⟨by linarith [hu.1, hl.2], by linarith [hu.2, hl.1]⟩
  have hpT : 0 < T := by linarith
  have hden : 0 < T * unfoldingScale T := mul_pos hpT hL
  have hbig := (div_lt_iff₀ hε).mp hlarge
  have hsmall : 6*A*T < (ε/2) * (T * unfoldingScale T) := by
    have hi : 6*A < (ε/2) * unfoldingScale T := by nlinarith only [hbig]
    calc
      _ < ((ε/2) * unfoldingScale T) * T := mul_lt_mul_of_pos_right hi hpT
      _ = _ := by ring
  change |(Ncount (T+s) (2*T+s) : ℝ)/(T*unfoldingScale T) - 1| < ε
  calc
    _ ≤ |(Ncount (T+s) (2*T+s) : ℝ)/(T*unfoldingScale T) -
          (Ncount T (2*T) : ℝ)/(T*unfoldingScale T)| +
         |(Ncount T (2*T) : ℝ)/(T*unfoldingScale T) - 1| := abs_sub_le _ _ _
    _ < ε/2 + ε/2 := by
      apply add_lt_add _ hb
      rw [← sub_div, abs_div, abs_of_pos hden]
      exact (div_lt_iff₀ hden).mpr (hd.trans_lt hsmall)
    _ = ε := by ring

end RiemannResearch.Analysis.AriasRodgersHeight

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AriasRodgersHeight
open MontgomeryPositiveGap ActualZeroOrdinate ThreePrimeFirstGap

private def singletonLabel : ℤ ≃ (Fin 1 ↪ ℤ) where
  toFun j := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩
  invFun e := e 0
  left_inv _ := rfl
  right_inv e := by ext i; exact congrArg e (Subsingleton.elim 0 i)

/-- The first factorial test sums over signed occurrence ranks, with repetitions. -/
theorem first_factorial_rank_sum (f : ℝ → ℝ) (T t : ℝ) :
    physicalTest (k := 0) (fun v => f (v 0)) T t = ∑' j : ℤ, f (scaledPosition T t j) := by
  unfold physicalTest
  rw [← singletonLabel.tsum_eq]
  rfl

/-- Uniform physical height, all positive occurrence ranks including ties.
The dual shifted dyadic count includes its upper endpoint. -/
theorem first_factorial_shifted_count_integrable (f : ℝ → ℝ) (hi : Integrable f)
    {R T : ℝ} (hbox : ∀ x, f x ≠ 0 → |x| ≤ R) (hT : 1 < T)
    (hfar : R / unfoldingScale T < T) :
    (∫ t, physicalTest (k := 0) (fun v => f (v 0)) T t ∂heightMeasure T) =
    (∫ x, f x * (Ncount (T + x / unfoldingScale T) (2*T + x / unfoldingScale T) : ℝ))
      / (T * unfoldingScale T) := by
  classical
  let L := unfoldingScale T
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have hTp : 0 < T := zero_lt_one.trans hT
  let B := 2*T + R/L
  let n := Ncount 0 B
  have hsum (t : ℝ) (ht : t ∈ Icc T (2*T)) :
      physicalTest (k := 0) (fun v => f (v 0)) T t =
      ∑ j ∈ Finset.range n, f (L * (ordinate j - t)) := by
    unfold physicalTest
    rw [← singletonLabel.tsum_eq]
    change (∑' z : ℤ, f (L * (signedOrdinate z - t))) = _
    let S := (Finset.range n).image Int.ofNat
    rw [tsum_eq_sum (s := S)]
    · change (∑ z ∈ (Finset.range n).image Int.ofNat, f (L * (signedOrdinate z - t))) = _
      rw [Finset.sum_image Int.ofNat_injective.injOn]
      rfl
    · intro z hz
      by_contra hn
      have ha := abs_le.mp (hbox _ hn)
      have hlow : -R/L ≤ signedOrdinate z - t := (div_le_iff₀ hL).mpr (by linarith [ha.1])
      have hu : signedOrdinate z - t ≤ R/L := (le_div_iff₀ hL).mpr (by linarith [ha.2])
      change R/L < T at hfar
      have hpos : 0 < signedOrdinate z := by rw [neg_div] at hlow; linarith [ht.1]
      cases z with
      | ofNat j =>
          change ordinate j - t ≤ R/L at hu
          have hj : ordinate j ≤ B := by dsimp [B]; linarith [ht.2]
          exact hz (Finset.mem_image.mpr
            ⟨j,Finset.mem_range.mpr ((ordinate_le_iff_count j B).mp hj),rfl⟩)
      | negSucc j =>
          obtain ⟨U, hU, hE⟩ := exists_cutoff_ordinate j
          have hp : 0 < ordinate j := by rw [hE]; exact (cutoffOrdinate_bounds hU).1
          change 0 < -ordinate j at hpos
          linarith
  let W := fun j : ℕ => Ico (L * ordinate j - L*(2*T)) (L * ordinate j - L*T)
  have hchange (j : ℕ) :
      (∫ t in T..2*T, f (L*(ordinate j - t))) = L⁻¹ * ∫ x, (W j).indicator f x := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_comp_sub_mul f hL.ne', smul_eq_mul,
      intervalIntegral.integral_of_le (by nlinarith [mul_pos hL hTp]),
      integral_indicator measurableSet_Ico]
    congr 1
    apply setIntegral_congr_set
    exact Ico_ae_eq_Ioc.symm
  have hpwise (x : ℝ) : (∑ j ∈ Finset.range n, (W j).indicator f x) =
      f x * (Ncount (T+x/L) (2*T+x/L) : ℝ) := by
    by_cases hx : f x = 0
    · simp [Set.indicator_apply, hx]
    let u := Ncount 0 (T+x/L)
    let v := Ncount 0 (2*T+x/L)
    have hxB := abs_le.mp (hbox x hx)
    have hlu : -R/L ≤ x/L := div_le_div_of_nonneg_right hxB.1 hL.le
    have hxu : x/L ≤ R/L := div_le_div_of_nonneg_right hxB.2 hL.le
    change R/L < T at hfar
    have ha0 : 0 ≤ T+x/L := by rw [neg_div] at hlu; linarith
    have hUV : u ≤ v := Ncount_mono le_rfl (by linarith : T+x/L ≤ 2*T+x/L)
    have hVN : v ≤ n := Ncount_mono le_rfl (by dsimp [B]; linarith : 2*T+x/L ≤ B)
    have hcount := Ncount_add (a := 0) (b := T+x/L) (c := 2*T+x/L) ha0 (by linarith)
    change v = u + Ncount (T+x/L) (2*T+x/L) at hcount
    have hW (j : ℕ) : x ∈ W j ↔ j ∈ Finset.Ico u v := by
      change L*ordinate j - L*(2*T) ≤ x ∧ x < L*ordinate j-L*T ↔ _
      rw [Finset.mem_Ico]
      have hj1 := ordinate_le_iff_count j (T+x/L)
      have hj2 := ordinate_le_iff_count j (2*T+x/L)
      change (ordinate j ≤ T+x/L ↔ j < u) at hj1
      change (ordinate j ≤ 2*T+x/L ↔ j < v) at hj2
      have hd : L * (x/L) = x := by field_simp
      constructor
      · rintro ⟨h1,h2⟩
        refine ⟨le_of_not_gt (fun hj => ?_), hj2.mp ?_⟩
        · have hh := mul_le_mul_of_nonneg_left (hj1.mpr hj) hL.le
          nlinarith
        · apply le_of_not_gt; intro hh
          have hh' := mul_lt_mul_of_pos_left hh hL
          nlinarith
      · rintro ⟨h1,h2⟩
        have hh := mul_le_mul_of_nonneg_left (hj2.mpr h2) hL.le
        have hj : T+x/L < ordinate j := lt_of_not_ge (fun he => (not_lt_of_ge h1) (hj1.mp he))
        have hh' := mul_lt_mul_of_pos_left hj hL
        constructor <;> nlinarith
    have hfilt : (Finset.range n).filter (fun j => j ∈ Finset.Ico u v) = Finset.Ico u v := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    simp only [Set.indicator_apply, hW, ← Finset.sum_filter, hfilt, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, show v-u=Ncount (T+x/L) (2*T+x/L) by omega, mul_comm]
  rw [expected_eq_intervalMean hTp]
  have hfirst : (∫ t in T..2*T, physicalTest (k := 0) (fun v => f (v 0)) T t) =
      ∫ t in T..2*T, ∑ j ∈ Finset.range n, f (L*(ordinate j-t)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : T ≤ 2*T)]
    exact hsum
  rw [hfirst, intervalIntegral.integral_finsetSum]
  · simp_rw [hchange]
    have hI : (∫ x : ℝ, ∑ j ∈ Finset.range n, (W j).indicator f x) =
        ∫ x, f x * (Ncount (T+x/L) (2*T+x/L) : ℝ) :=
      integral_congr_ae (ae_of_all _ hpwise)
    rw [← Finset.mul_sum, ← integral_finsetSum (Finset.range n)
      (f := fun j => (W j).indicator f) (fun j _ => hi.indicator measurableSet_Ico), hI]
    change L⁻¹ * _ / T = _ / (T*L)
    ring
  · intro j _
    have hiL (a b : ℝ) : IntervalIntegrable (fun x => f (L*x)) volume a b := by
      have hh : IntervalIntegrable f volume (a*L) (b*L) := hi.intervalIntegrable
      simpa [hL.ne'] using hh.comp_mul_left (c := L)
    simpa only [sub_sub_cancel] using
      (hiL (ordinate j - T) (ordinate j - 2*T)).comp_sub_left (ordinate j)

/-- Continuous probes are an immediate specialization of the integrable identity. -/
theorem first_factorial_shifted_count (f : ℝ → ℝ) (hc : Continuous f) (hi : Integrable f)
    {R T : ℝ} (hbox : ∀ x, f x ≠ 0 → |x| ≤ R) (hT : 1 < T)
    (hfar : R / unfoldingScale T < T) :
    (∫ t, physicalTest (k := 0) (fun v => f (v 0)) T t ∂heightMeasure T) =
    (∫ x, f x * (Ncount (T + x / unfoldingScale T) (2*T + x / unfoldingScale T) : ℝ))
      / (T * unfoldingScale T) :=
  first_factorial_shifted_count_integrable f hi hbox hT hfar

end RiemannResearch.Analysis.AriasRodgersHeight

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AriasRodgersHeight
open MontgomeryPositiveGap ActualZeroOrdinate ThreePrimeFirstGap

/-- First intensity on every compactly supported integrable probe, including indicators. -/
theorem first_factorial_integrable_tendsto (f : ℝ → ℝ) (hi : Integrable f)
    (hs : HasCompactSupport f) :
    Tendsto (fun T => ∫ t, physicalTest (k := 0) (fun v => f (v 0)) T t ∂heightMeasure T)
      atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨S, hS⟩ := (show IsCompact (tsupport f) from hs).isBounded.exists_norm_le
  let R := max S 0
  have hR : 0 ≤ R := le_max_right _ _
  have hbox (x : ℝ) (hx : f x ≠ 0) : |x| ≤ R := by
    have hx' : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from hx)
    exact (show |x| ≤ S by simpa only [Real.norm_eq_abs] using hS x hx').trans (le_max_left _ _)
  have hscale : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := ∫ x, ‖f x‖
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  let δ := ε / (B+1)
  have hd : 0 < δ := div_pos hε (by linarith)
  filter_upwards [shifted_dyadic_intensity_uniform R hd, eventually_gt_atTop (1:ℝ),
    hscale.eventually_gt_atTop R] with T hbound hT hLT
  let L := unfoldingScale T
  have hL : 0 < L := lt_of_le_of_lt hR hLT
  have hfar : R/L < T := ((div_lt_one hL).mpr hLT).trans hT
  let F := fun a x : ℝ => (Ncount 0 (a + x/L) : ℝ)
  have hm (a : ℝ) : Monotone (F a) := by
    intro x y h
    change (Ncount 0 (a + x / L) : ℝ) ≤ (Ncount 0 (a + y / L) : ℝ)
    exact_mod_cast Ncount_mono (a := 0) (c := 0) le_rfl
      (show a + x / L ≤ a + y / L by linarith [div_le_div_of_nonneg_right h hL.le])
  let G := fun x : ℝ => (F (2*T) x-F T x)/(T*L)
  have hG : Measurable G := ((hm (2*T)).measurable.sub (hm T).measurable).div_const _
  have hactual (x : ℝ) (hx : f x ≠ 0) :
      (Ncount (T+x/L) (2*T+x/L) : ℝ) / (T*L) = G x := by
    have hlo := div_le_div_of_nonneg_right (abs_le.mp (hbox x hx)).1 hL.le
    rw [neg_div] at hlo
    have he := congrArg ((↑) : ℕ → ℝ)
      (Ncount_add (a := 0) (b := T+x/L) (c := 2*T+x/L) (by linarith) (by linarith))
    push_cast at he
    have hcount : (Ncount (T+x/L) (2*T+x/L) : ℝ) = F (2*T) x - F T x := by
      dsimp [F]; linarith
    rw [hcount] <;> rfl
  have hpoint (x : ℝ) : ‖f x * (G x - 1)‖ ≤ ‖f x‖ * δ := by
    by_cases hx : f x = 0
    · simp [hx]
    · have hb := hbound x (hbox x hx)
      change |(Ncount (T+x/L) (2*T+x/L) : ℝ)/(T*L) - 1| < δ at hb
      rw [hactual x hx] at hb
      rw [norm_mul, Real.norm_eq_abs (G x - 1)]
      exact mul_le_mul_of_nonneg_left hb.le (norm_nonneg _)
  have hierr : Integrable (fun x => f x * (G x - 1)) :=
    (hi.norm.mul_const δ).mono'
      (hi.aestronglyMeasurable.mul (hG.sub measurable_const).aestronglyMeasurable)
      (ae_of_all _ hpoint)
  have heq (x : ℝ) : f x * (Ncount (T+x/L) (2*T+x/L) : ℝ) / (T*L) =
      f x * (G x - 1) + f x := by
    by_cases hx : f x = 0
    · simp [hx]
    · rw [mul_div_assoc, hactual x hx]; ring
  rw [Real.dist_eq, first_factorial_shifted_count_integrable f hi hbox hT hfar, ← integral_div]
  change |(∫ x, f x * (Ncount (T+x/L) (2*T+x/L) : ℝ) / (T*L)) - ∫ x, f x| < ε
  simp_rw [heq]
  rw [integral_add hierr hi, add_sub_cancel_right, ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le (hi.norm.mul_const δ) (ae_of_all _ hpoint)
  rw [integral_mul_const] at hb
  apply hb.trans_lt
  change B * δ < ε
  have he : (B+1)*δ = ε := by dsimp [δ]; field_simp [show B+1 ≠ 0 by linarith]
  linarith [hd]
/-- Actual first intensity of every relatively compact Borel set in unfolded
coordinates. No regularity assumption on the boundary of the set is needed. -/
theorem first_factorial_borel (B K : Set ℝ) (hB : MeasurableSet B)
    (hK : IsCompact K) (hBK : B ⊆ K) :
    Tendsto (fun T => ∫ t, physicalTest (k := 0)
      (fun v => B.indicator (fun _ : ℝ => (1:ℝ)) (v 0)) T t ∂heightMeasure T)
      atTop (𝓝 (volume.real B)) := by
  classical
  let f := B.indicator (fun _ : ℝ => (1:ℝ))
  have hi : Integrable f := (integrable_indicator_iff hB).mpr
    (integrableOn_const ((measure_mono hBK).trans_lt hK.measure_lt_top).ne)
  have hs : HasCompactSupport f := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    apply hBK
    by_contra h
    exact hx (Set.indicator_of_notMem h _)
  have hmass : (∫ x, f x) = volume.real B := by
    change (∫ x, B.indicator (1 : ℝ → ℝ) x ∂volume) = volume.real B
    exact integral_indicator_one hB
  rw [← hmass]
  exact first_factorial_integrable_tendsto f hi hs

/-- The continuous compact-probe first intensity comparison. -/
theorem first_factorial_mean_tendsto_integral (f : ℝ → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f) :
    Tendsto (fun T => ∫ t, physicalTest (k := 0) (fun v => f (v 0)) T t ∂heightMeasure T)
      atTop (𝓝 (∫ x, f x)) :=
  first_factorial_integrable_tendsto f (hc.integrable_of_hasCompactSupport hs) hs

/-- A singleton sine Gram matrix has determinant one. -/
theorem sineIntegral_singleton (g : ℝ → ℝ) :
    sineIntegral (k := 0) (fun v => g (v 0)) = ∫ x, g x := by
  change (∫ x : Fin 1 → ℝ, g (x 0) *
    Matrix.det (Matrix.of fun i j : Fin 1 => Real.sinc (Real.pi * (x i - x j)))) = _
  simp only [Matrix.det_unique, Matrix.of_apply, sub_self, mul_zero, Real.sinc_zero, mul_one]
  exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' g

/-- The order-one statement of the physical GUE comparison is unconditional. -/
theorem first_sineRemainder_tendsto_zero (f : (Fin 1 → ℝ) → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f) : Tendsto (sineRemainder f) atTop (𝓝 0) := by
  let e := Homeomorph.funUnique (Fin 1) ℝ
  let g := f ∘ e.symm
  have he : (fun v : Fin 1 → ℝ => g (v 0)) = f := by
    funext v
    change f (e.symm (e v)) = f v
    rw [e.symm_apply_apply]
  have hm := first_factorial_mean_tendsto_integral g (hc.comp e.symm.continuous)
    (hs.comp_homeomorph e.symm)
  have hI := sineIntegral_singleton g
  rw [he] at hI hm
  rw [← hI] at hm
  change Tendsto (fun T : ℝ => (∫ t, physicalTest f T t ∂heightMeasure T) - sineIntegral f)
    atTop (𝓝 0)
  rw [← sub_self (sineIntegral f)]
  exact hm.sub tendsto_const_nhds

/-- info: 'RiemannResearch.Analysis.AriasRodgersHeight.first_sineRemainder_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_sineRemainder_tendsto_zero

end RiemannResearch.Analysis.AriasRodgersHeight
