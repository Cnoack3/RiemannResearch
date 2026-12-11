import RiemannResearch.Analysis.WeightedCollisionRates
import RiemannResearch.Analysis.ActualDyadicInghamDetectorEquivalence
import RiemannResearch.Analysis.FiniteStrictTailSecondMoment
import RiemannResearch.Analysis.ActualZeroHorizontalMomentRate

/-! # Weighted ties under uniform density and count-moment estimates

The density estimate and Fujii input are hypotheses. We integrate the
uniform tail before taking a limit. Interpolating it with the actual
distinct-root count gives a quantitative improvement under HMH.

Sources for the analytic inputs: Ford and Zaharescu, Lemma 2 (Selberg
slope 1/4), https://www.ford126.web.illinois.edu/wwwpapers/fz.pdf and
Arias de Reyna and Rodgers, Corollary 35 (A = 2, k = 3, via Fujii),
https://arxiv.org/abs/2311.13441. Neither input is postulated as an axiom.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology BigOperators Asymptotics
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate GLSSHorizontalThirdMoment
open ContourWindowExclusion MontgomeryPositiveGap MontgomeryLocalMass

/-- Normalized exponential profile, including zero displacement. -/
theorem weightedCollisionRatio_le_exponential {T k C : ℝ} (ht : 1 < T)
    (hn : 0 < Ncount 0 T) (hk : 0 < k) (hc : 0 ≤ C)
    (hp : ∀ d ∈ Icc (0 : ℝ) (1 / 2),
      (omittedCollisions T (outsideStrip d) : ℝ) / (Ncount 0 T : ℝ) ≤
        C * Real.exp (-k * Real.log T * d)) :
    weightedCollisionRatio T * (Real.log T)^2 ≤ 2*C / k^2 := by
  have hN : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
  have hl := Real.log_pos ht
  have h : weightedCollisions T ≤ 2 * (C * (Ncount 0 T : ℝ)) / (k * Real.log T)^2 := by
    apply FiniteStrictTail.secondMoment_le_exponential_tail
      (tiedRootPairs T) (copyPairRadius T) (1 / 2)
      (C * (Ncount 0 T : ℝ)) (k * Real.log T) (by norm_num)
      (by positivity) (by positivity) (fun e _ => copyPairRadius_mem T e)
    intro d hd
    rw [tiedRootPairs_tail]
    exact ((div_le_iff₀ hN).mp (hp d hd)).trans_eq (by rw [neg_mul]; ring)
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hN.le)
    (sq_nonneg (Real.log T))).trans_eq (by field_simp)

theorem weightedCollisionRatio_selberg_fujii {a : ℝ} (ha : 0 < a)
    (hd : UniformSelbergDensity a) (hf : FujiiThirdMomentAt 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      weightedCollisionRatio T * (Real.log T)^2 ≤ K := by
  obtain ⟨C, hc, hp⟩ := omittedCollisions_selberg_exponential hd hf
  refine ⟨2*C / (a / 2)^2, by positivity, ?_⟩
  filter_upwards [hp, eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T h ht hn
  exact weightedCollisionRatio_le_exponential ht hn (half_pos ha) hc h

/-- A positive uniform density slope by itself still leaves one row
logarithm. No Fujii hypothesis occurs here. -/
theorem weightedCollisionRatio_selberg {a : ℝ} (ha : 0 < a)
    (hd : UniformSelbergDensity a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, weightedCollisionRatio T * Real.log T ≤ K := by
  obtain ⟨B,hB,hr⟩ := exists_actual_cauchy_row_bound
  obtain ⟨A,hA,hp⟩ := eventually_normalized_strictTail_of_uniformSelberg a hd
  refine ⟨8*B*A / a^2, by positivity, ?_⟩
  filter_upwards [hp, eventually_count_pos, eventually_ge_atTop (3 : ℝ)] with T h hn ht
  have ht1 : 1 < T := by linarith
  have hT : 0 < T := by linarith
  have hL := Real.log_pos ht1
  have hlog : Real.log (T+3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by positivity) (by nlinarith only [ht])
      _ = _ := by rw [Real.log_mul hT.ne' hT.ne']; ring
  have he (d : ℝ) (hdd : d ∈ Icc (0 : ℝ) (1 / 2)) :
      (omittedCollisions T (outsideStrip d) : ℝ) / (Ncount 0 T : ℝ) ≤
        (4*B*A*Real.log T) * Real.exp (-a * Real.log T * d) := by
    have hi := omittedCollisions_le_two_rows T (outsideStrip d) (fun _ => hr T hT.le _)
    rw [← outside_label_count] at hi
    have hj := hi.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog hB.le)
      (mul_nonneg (by norm_num) (strictTail_nonneg T d)))
    calc
      _ ≤ 2 * strictTail T d * (B * (2 * Real.log T)) / (Ncount 0 T : ℝ) :=
        div_le_div_of_nonneg_right hj (Nat.cast_nonneg _)
      _ = (4 * B * Real.log T) * (strictTail T d / (Ncount 0 T : ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (h d hdd)
        (show 0 ≤ 4 * B * Real.log T by positivity)).trans_eq (by rw [neg_mul]; ring)
  have hs := weightedCollisionRatio_le_exponential ht1 hn ha (by positivity) he
  apply le_of_mul_le_mul_right _ hL
  rw [mul_assoc, ← sq]
  exact hs.trans_eq (by ring)

/-- The actual mass of corrected ties can replace part of the uniform
exponential constant. This bound is uniform in the cut and in its tie count. -/
theorem weightedCollisionRatio_selberg_fujii_ties {a : ℝ} (ha : 0 < a)
    (hd : UniformSelbergDensity a) (hf : FujiiThirdMomentAt 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      weightedCollisionRatio T * (Real.log T)^2 ≤
        K * Real.sqrt ((distinctZeroCollision T : ℝ) / (Ncount 0 T : ℝ)) := by
  obtain ⟨C, hc, hp⟩ := omittedCollisions_selberg_exponential hd hf
  refine ⟨2 * Real.sqrt C / (a / 4)^2, by positivity, ?_⟩
  filter_upwards [hp, eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T h ht hn
  let r := (distinctZeroCollision T : ℝ) / (Ncount 0 T : ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have he (d : ℝ) (hdd : d ∈ Icc (0 : ℝ) (1 / 2)) :
      (omittedCollisions T (outsideStrip d) : ℝ) / (Ncount 0 T : ℝ) ≤
        (Real.sqrt C * Real.sqrt r) * Real.exp (-(a / 4) * Real.log T * d) := by
    let x := (omittedCollisions T (outsideStrip d) : ℝ) / (Ncount 0 T : ℝ)
    have hx : 0 ≤ x := by unfold x; positivity
    have hxr : x ≤ r := by
      have hi := distinctZeroCollision_eq_retained_add_omitted T (outsideStrip d)
      have hj : omittedCollisions T (outsideStrip d) ≤ distinctZeroCollision T := by omega
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg _)
    calc
      x = Real.sqrt (x * x) := (Real.sqrt_mul_self hx).symm
      _ ≤ Real.sqrt ((C * Real.exp (-(a / 2) * Real.log T * d)) * r) :=
        Real.sqrt_le_sqrt (mul_le_mul (h d hdd) hxr hx (by positivity))
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ C * Real.exp (-(a / 2) * Real.log T * d)),
          Real.sqrt_mul hc, ← Real.exp_half,
          show -(a / 2) * Real.log T * d / 2 = -(a / 4) * Real.log T * d by ring]
        ring
  exact (weightedCollisionRatio_le_exponential ht hn (by positivity : 0 < a / 4)
    (by positivity) he).trans_eq (by unfold r; ring)

theorem logSquared_weightedCollisionRatio_of_hmh {a : ℝ} (ha : 0 < a)
    (hd : UniformSelbergDensity a) (hf : FujiiThirdMomentAt 2)
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ))) :
    Tendsto (fun T => weightedCollisionRatio T * (Real.log T)^2) atTop (𝓝 0) := by
  obtain ⟨K, _, hk⟩ := weightedCollisionRatio_selberg_fujii_ties ha hd hf
  have hc : Tendsto (fun T : ℝ => (distinctZeroCollision T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
    apply (correctedTieStopLoss_div_count_of_hmh hm (fun _ => 1)
      (Eventually.of_forall fun _ => zero_lt_one)).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T ht hn
    rw [correctedTieStopLoss_eq ht hn zero_lt_one]
  have hl := hc.sqrt.const_mul K
  rw [Real.sqrt_zero, mul_zero] at hl
  exact squeeze_zero' (Eventually.of_forall fun T =>
    mul_nonneg (weightedCollisionRatio_nonneg T) (sq_nonneg _)) hk hl

theorem logSquared_weightedCollisionRatio_of_sparse_second {a : ℝ} (ha : 0 < a)
    (hd : UniformSelbergDensity a) (hf : FujiiThirdMomentAt 2) (h : SparseSecondUpper) :
    Tendsto (fun T => weightedCollisionRatio T * (Real.log T)^2) atTop (𝓝 0) :=
  logSquared_weightedCollisionRatio_of_hmh ha hd hf (hmh_and_density_of_sparse_second h).1

theorem weightedCollisionRatio_ingham_oneLog (hd : DyadicInghamOneLog)
    (hf : FujiiThirdMomentAt 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      weightedCollisionRatio T * (Real.log T)^2 ≤ K :=
  weightedCollisionRatio_selberg_fujii (by norm_num : 0 < (4 / 3 : ℝ))
    (uniformSelbergDensity_four_thirds_of_dyadic_ingham_one_log hd) hf

theorem weightedCollisionRatio_detector (hd : DyadicInghamDetectorExcess)
    (hf : FujiiThirdMomentAt 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      weightedCollisionRatio T * (Real.log T)^2 ≤ K :=
  weightedCollisionRatio_ingham_oneLog
    (DyadicInghamBand.detectorExcess_iff_oneLog_and_cap.mp hd).1 hf

end RiemannResearch.Analysis.PrimeCountingWindow
