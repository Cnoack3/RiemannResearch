import RiemannResearch.Analysis.InterpolatedPrimeWordEnergy
import RiemannResearch.Analysis.RoundedFourierHatBox
import RiemannResearch.Analysis.MontgomeryThreePrimeFMZCriterion
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Quantitative reconstruction of positive gaps from noncentral mixed words

Interpolating adjacent ordinate powers controls curvature. Comparing the
interpolated and nearest-node integrals by integration by parts controls the
variation of the Fourier weight. The collision subtraction is exact at every
height. Removing the central node has a separate signed cost.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped FourierTransform SchwartzMap ContDiff
namespace RiemannResearch.Analysis.RoundedFourierCellParseval
open ActualInfinitePrimeTorus ActualZeroOrdinate ActualZeroCollisionCertificate
open MontgomeryAllPairWordRounding OrdinateCollisionCertificate

private theorem weighted_mesh_difference {T h : ℝ} {w : ℝ → ℝ} (hw : Integrable w) :
    let A := fun k : ℤ => ‖ordinateSum T ((k : ℝ) * h)‖ ^ 2
    let C := (actualCollision T : ℝ)
    (∫ v, w v * (meshBlend h A (Real.log T * v) - C)) -
        (∫ v, w v * (A (round (Real.log T * v / h)) - C)) =
      ∫ v, w v * linearMinusNearest A (Real.log T * v / h) := by
  intro A C
  let φ := fun v : ℝ => Real.log T * v
  let L := fun v : ℝ => meshBlend h A (φ v)
  let R := fun v : ℝ => A (round (φ v / h))
  have hφ : Measurable φ := measurable_const.mul measurable_id
  have hL : Measurable L := (meshBlend_measurable h A).comp hφ
  have hR : Measurable R := by
    apply (measurable_of_countable A).comp
    simp_rw [round_eq]
    exact Int.measurable_floor.comp ((hφ.div_const h).add_const _)
  let N := (Ncount 0 T : ℝ) ^ 2
  have hA (k : ℤ) : |A k| ≤ N := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ordinateSum_le_count T _) 2
  have hLm (v : ℝ) : |L v| ≤ N := by
    let t := cellFraction h (φ v)
    let k := lowerIndex h (φ v)
    have ht := cellFraction_bounds h (φ v)
    change |(1 - t) * A k + t * A (k + 1)| ≤ N
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (by exact sub_nonneg.mpr ht.2 : 0 ≤ 1 - t),
      abs_of_nonneg (by exact ht.1 : 0 ≤ t)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hA k) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hA (k + 1)) ht.1)).trans_eq (by ring)
  have hInt (g : ℝ → ℝ) (hg : Measurable g) (hb : ∀ v, |g v| ≤ N) :
      Integrable (fun v => w v * (g v - C)) :=
    hw.mul_bdd (hg.sub_const C).aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      change ‖g v - C‖ ≤ N + |C|
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hb v) le_rfl))
  change (∫ v, w v * (L v - C)) - (∫ v, w v * (R v - C)) = _
  rw [← integral_sub (hInt L hL hLm) (hInt R hR fun v => hA _)]
  apply integral_congr_ae
  filter_upwards with v
  change w v * (L v - C) - w v * (R v - C) = w v * (L v - R v)
  ring

/-- Finite nearest-grid reconstruction with a second-order curvature term
and the first derivative of the Fourier weight. -/
theorem rounded_positiveTest_derivative_bound {T h : ℝ} (hT : 1 < T) (hh : 0 < h)
    {w w' f : ℝ → ℝ} (hw : Integrable w) (hd : ∀ v, HasDerivAt w (w' v) v)
    (hc : Continuous w') (hi : Integrable w')
    (hinv : ∀ d, f (Real.log T / (2 * Real.pi) * d) =
      ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    let N := (Ncount 0 T : ℝ)
    let D := T * Real.log T / (2 * Real.pi)
    |actualPositiveTest T f - roundedFourierTest T h w| ≤
      (∫ v, |w v|) * (N ^ 2 - (actualCollision T : ℝ)) * (T * h) ^ 2 / (8 * D) +
        min (N ^ 2) (N * ((Ncount 0 T - 1 : ℕ) : ℝ) * (T * h)) *
          (h / Real.log T) * (∫ v, |w' v|) / (16 * D) := by
  intro N D
  let A := fun k : ℤ => ‖ordinateSum T ((k : ℝ) * h)‖ ^ 2
  let C := (actualCollision T : ℝ)
  let I := (∫ v, w v * (meshBlend h A (Real.log T * v) - C)) / (2 * D)
  have ha := actual_integrated_meshBlend_error hT hh hw hinv
  have hb := actual_linearMinusNearest_le hT hh hw hd hc hi
  have hr : roundedFourierTest T h w =
      (∫ v, w v * (A (round (Real.log T * v / h)) - C)) / (2 * D) := by
    simp only [roundedFourierTest, A, C, D, actual_occurrenceAmplitude, Complex.normSq_eq_norm_sq,
      actualCollision]
  have he : I - roundedFourierTest T h w =
      (∫ v, w v * linearMinusNearest A (Real.log T * v / h)) / (2 * D) := by
    rw [hr]
    dsimp only [I]
    rw [← sub_div, weighted_mesh_difference hw]
  rw [show actualPositiveTest T f - roundedFourierTest T h w =
    (actualPositiveTest T f - I) + (I - roundedFourierTest T h w) by ring]
  apply (abs_add_le ..).trans (add_le_add ha ?_)
  rw [he]
  exact hb

/-- Nearest-node three-prime FMZ reconstruction, including the cost of
deleting the zero cell. The statistic contains the full collision term. -/
theorem noncentralFMZ_positiveTest_derivative_bound {p q r : Nat.Primes}
    (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r) {a b : ℤ} {T : ℝ} (hT : 1 < T)
    (hh : 0 < meshFrequency p q r a b) {w w' f : ℝ → ℝ} {B : ℝ}
    (hw : Integrable w) (hd : ∀ v, HasDerivAt w (w' v) v) (hc : Continuous w')
    (hi : Integrable w') (hB : ∀ v, |w v| ≤ B)
    (hinv : ∀ d, f (Real.log T / (2 * Real.pi) * d) =
      ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    let h := meshFrequency p q r a b
    let N := (Ncount 0 T : ℝ)
    let D := T * Real.log T / (2 * Real.pi)
    |actualPositiveTest T f - noncentralFMZStatistic p q r a b T w (f 0)| ≤
      (∫ v, |w v|) * (N ^ 2 - (actualCollision T : ℝ)) * (T * h) ^ 2 / (8 * D) +
        min (N ^ 2) (N * ((Ncount 0 T - 1 : ℕ) : ℝ) * (T * h)) *
          (h / Real.log T) * (∫ v, |w' v|) / (16 * D) +
        B * (h / Real.log T) * N ^ 2 / (2 * D) := by
  intro h N D
  have hT0 := zero_lt_one.trans hT
  have hD : 0 < D := div_pos (mul_pos hT0 (Real.log_pos hT)) (by positivity)
  have hf : f 0 = ∫ v, w v := by simpa using hinv 0
  have hz := abs_central_cellMass_le hT hh w hB
  have hZ : |centralWordContribution T h w| ≤ B * (h / Real.log T) * N ^ 2 / (2 * D) := by
    change |cellMass (roundedOrder T h) w 0 * N ^ 2 / (2 * D)| ≤ _
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg N), abs_of_pos (show 0 < 2 * D by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) (by positivity)
  have hr := rounded_positiveTest_derivative_bound hT hh hw hd hc hi hinv
  rw [← nonconstantHaarStatistic_eq_noncentralFMZStatistic hpq hqr hh.ne' hT0.ne',
    nonconstantHaarStatistic_eq_sub T _ hw, ← roundedFourierTest_eq_signedHaarStatistic _ _ hw hf]
  change |actualPositiveTest T f - (roundedFourierTest T h w - centralWordContribution T h w)| ≤ _
  rw [show actualPositiveTest T f - (roundedFourierTest T h w - centralWordContribution T h w) =
    (actualPositiveTest T f - roundedFourierTest T h w) + centralWordContribution T h w by ring]
  exact (abs_add_le ..).trans (add_le_add hr hZ)

/-- The handoff's order T h for the nearest mixed-word statistic, uniformly
in the moving integer orders, with the three sources of error explicit. -/
theorem eventually_noncentralFMZ_positiveTest_le {p q r : Nat.Primes}
    (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r) {a b : ℝ → ℤ}
    (hmesh : ∀ᶠ T in atTop, 0 < meshFrequency p q r (a T) (b T) ∧
      meshFrequency p q r (a T) (b T) ≤ 1 / T ^ 3)
    {w w' f : ℝ → ℝ} {B : ℝ} (hw : Integrable w)
    (hd : ∀ v, HasDerivAt w (w' v) v) (hc : Continuous w') (hi : Integrable w')
    (hB : ∀ v, |w v| ≤ B)
    (hinv : ∀ T d, f (Real.log T / (2 * Real.pi) * d) =
      ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    ∀ᶠ T in atTop, |actualPositiveTest T f - noncentralFMZStatistic p q r (a T) (b T) T w (f 0)| ≤
      ((∫ v, |w v|) / (4 * Real.pi) + (∫ v, |w' v|) / (8 * Real.pi) + B / Real.pi) *
        (T * meshFrequency p q r (a T) (b T)) := by
  have hcount := tendsto_count_div_mainTerm.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ)<2))
  filter_upwards [hmesh, hcount, eventually_gt_atTop (1 : ℝ)] with T hm hcountT hT
  let h := meshFrequency p q r (a T) (b T)
  let N := (Ncount 0 T : ℝ)
  let D := T * Real.log T / (2 * Real.pi)
  let W := ∫ v, |w v|
  let V := ∫ v, |w' v|
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hD : 0 < D := by dsimp [D]; positivity
  have hh : 0 < h := hm.1
  have hN : N ≤ 2 * D := ((div_lt_iff₀ hD).mp hcountT).le
  have hN2 : N ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hW : 0 ≤ W := integral_nonneg fun _ => abs_nonneg _
  have hV : 0 ≤ V := integral_nonneg fun _ => abs_nonneg _
  have hB0 := (abs_nonneg (w 0)).trans (hB 0)
  have hcurv : W * (N ^ 2 - (actualCollision T : ℝ)) * (T * h) ^ 2 / (8 * D) ≤ W / (4 * Real.pi) * (T * h) := by
    have h₁ := mul_le_mul_of_nonneg_right hm.2 (show 0 ≤ T ^ 2 * Real.log T by positivity)
    have h₂ : h * (T ^ 2 * Real.log T) ≤ 1 := by
      apply h₁.trans
      have hlog := Real.log_le_sub_one_of_pos ht
      calc
        (1 / T ^ 3) * (T ^ 2 * Real.log T) = Real.log T / T := by field_simp
        _ ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
    calc
      _ ≤ W * (2 * D) ^ 2 * (T * h) ^ 2 / (8 * D) := by
        gcongr
        exact (sub_le_self _ (Nat.cast_nonneg _)).trans hN2
      _ = (W / (4 * Real.pi) * (T * h)) * (h * (T ^ 2 * Real.log T)) := by
        dsimp [D]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h₂
  have hdiff : min (N ^ 2) (N * ((Ncount 0 T - 1 : ℕ) : ℝ) * (T * h)) *
      (h / Real.log T) * V / (16 * D) ≤ V / (8 * Real.pi) * (T * h) := by
    calc
      _ ≤ (2 * D) ^ 2 * (h / Real.log T) * V / (16 * D) := by
        have hh : 0 ≤ h := hm.1.le
        gcongr
        exact (min_le_left _ _).trans hN2
      _ = _ := by dsimp [D]; field_simp; ring
  have hcentral : B * (h / Real.log T) * N ^ 2 / (2 * D) ≤ B / Real.pi * (T * h) := by
    calc
      _ ≤ B * (h / Real.log T) * (2 * D) ^ 2 / (2 * D) := by
        have hh : 0 ≤ h := hm.1.le
        gcongr
      _ = _ := by dsimp [D]; field_simp
  apply (noncentralFMZ_positiveTest_derivative_bound hpq hqr hT hm.1 hw hd hc hi hB (hinv T)).trans
  exact (add_le_add (add_le_add hcurv hdiff) hcentral).trans_eq (by dsimp [W, V, h]; ring)

/-- Every even smooth compactly supported real test satisfies the moving
nearest-cell bridge with a constant depending only on that test. -/
theorem compact_smooth_noncentralFMZ_bridge {p q r : Nat.Primes}
    (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r) {a b : ℝ → ℤ}
    (hmesh : ∀ᶠ T in atTop, 0 < meshFrequency p q r (a T) (b T) ∧
      meshFrequency p q r (a T) (b T) ≤ 1 / T ^ 3)
    (f : ℝ → ℝ) (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f)
    (he : ∀ x, f (-x) = f x) :
    let w := fun v : ℝ => (𝓕 (fun x => (f x : ℂ)) v).re
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T in atTop,
      |actualPositiveTest T f - noncentralFMZStatistic p q r (a T) (b T) T w (f 0)| ≤
        K * (T * meshFrequency p q r (a T) (b T)) := by
  intro w
  let g := (hf.comp_left (show Complex.ofRealCLM 0 = 0 from rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)
  let W : 𝓢(ℝ, ℂ) := 𝓕 g
  let V := SchwartzMap.derivCLM ℝ ℂ W
  let w' := fun v : ℝ => (V v).re
  let B := ∫ x, ‖(f x : ℂ)‖
  obtain ⟨hw, hinv⟩ := MontgomeryEvenFourierTests.compact_smooth_even_fourier_test f hf hs he
  have hd (v : ℝ) : HasDerivAt w (w' v) v := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt v (W.hasDerivAt v)
  have hc : Continuous w' := Complex.continuous_re.comp V.continuous
  have hi : Integrable w' := V.integrable.re
  have hB (v : ℝ) : |w v| ≤ B := abs_re_fourier_le_integral_norm f v
  have hW : 0 ≤ ∫ x : ℝ, |w x| := integral_nonneg fun x => abs_nonneg (w x)
  have hV : 0 ≤ ∫ x : ℝ, |w' x| := integral_nonneg fun x => abs_nonneg (w' x)
  have hB0 := (abs_nonneg (w 0)).trans (hB 0)
  refine ⟨_, ?_, eventually_noncentralFMZ_positiveTest_le hpq hqr hmesh hw hd hc hi hB hinv⟩
  positivity

end RiemannResearch.Analysis.RoundedFourierCellParseval
