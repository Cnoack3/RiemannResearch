import RiemannResearch.RH.BurnolRadialJensen
import RiemannResearch.Analysis.FirstOrdinateHeightBudget
import RiemannResearch.RH.RealZetaNonvanishing
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect

/-!
# Height certificates for Burnol's finite-circle means

The explicit small height uses the repository's signed first-ordinate
certificate. The large-height specialization has the positive-ordinate
theorem of Platt and Trudgian, https://doi.org/10.1112/blms.12460, as
an explicit hypothesis.
-/

noncomputable section
open scoped ComplexConjugate
namespace RiemannResearch.RH.Burnol

/-- The disk tangent to the height bound uses the constraint
`re ρ < 1` as well as the imaginary part. -/
theorem height_ratio_lt_factorSq (ρ : RightZero) {H : ℝ} (hH : 0 ≤ H)
    (hh : H < |(ρ : ℂ).im|) : H^2 / (1 + H^2) < factorSq ρ := by
  have hs : H^2 < (ρ : ℂ).im^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ hH (abs_nonneg _)).mpr hh
  have hb := ρ.property.1.2.2
  rw [factorSq, div_lt_div_iff₀ (by positivity) (normSq_pos_of_half_lt ρ.property.2),
    normSq_one_sub, Complex.normSq_apply]
  nlinarith only [hs, sq_nonneg ((ρ : ℂ).re-1), mul_nonneg (sq_nonneg H) (sub_nonneg.mpr hb.le)]

/-- A verified height excludes every zero of the disk function throughout
each closed disk satisfying the stated rational inequality. -/
theorem diskZeta_ne_zero_of_height {H r : ℝ} (hH : 0 ≤ H) (hr1 : r < 1)
    (hcut : r^2 * (1+H^2) ≤ H^2) (hheight : ∀ ρ : RightZero, H < |(ρ : ℂ).im|)
    {z : ℂ} (hz : ‖z‖ ≤ r) : diskZeta z ≠ 0 := by
  intro he
  obtain ⟨ρ, rfl⟩ := exists_rightZero_of_diskZeta_zero (hz.trans_lt hr1) he
  have hs := height_ratio_lt_factorSq ρ hH (hheight ρ)
  have hcut' := (le_div_iff₀ (by positivity : 0 < 1+H^2)).mpr hcut
  rw [norm_diskCoordinate] at hz
  have hf := factor_pos (rightZero_ne_zero ρ) (rightZero_ne_one ρ)
  have hsq := (sq_le_sq₀ hf.le (hf.le.trans hz)).mpr hz
  rw [factor_sq] at hsq
  exact (not_lt_of_ge (hsq.trans hcut')) hs

/-- The signed logarithmic mean vanishes exactly throughout this interval
of radii, including either endpoint when it satisfies the disk bound. -/
theorem jensenMean_zero_of_height {H r : ℝ} (hH : 0 ≤ H) (hr : 0 ≤ r) (hr1 : r < 1)
    (hcut : r^2 * (1+H^2) ≤ H^2) (hheight : ∀ ρ : RightZero, H < |(ρ : ℂ).im|) :
    jensenMean r = 0 := by
  have han := analyticOnNhd_diskZeta_closedBall (by rwa [abs_of_nonneg hr] : |r| < 1)
  have hz (z : ℂ) (hz : z ∈ Metric.closedBall 0 |r|) : diskZeta z ≠ 0 :=
    diskZeta_ne_zero_of_height hH hr1 hcut hheight
      (by simpa only [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg hr] using hz)
  simpa [jensenMean] using han.circleAverage_log_norm_of_ne_zero hz

/-- An interval of exact zero means from the six-prime and two-line
certificates. This includes the radius 3/4 and all dyadic radii through
`1 - 2⁻⁹`. -/
theorem jensenMean_zero_through_660_div_661 {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 660/661) :
    jensenMean r = 0 := by
  apply jensenMean_zero_of_height (H := 1817/100) (by norm_num) hr (hu.trans_lt (by norm_num))
  · have hs := (sq_le_sq₀ hr (by norm_num : (0:ℝ) ≤ 660/661)).mpr hu
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (by norm_num)
  intro ρ
  by_contra! hh
  have hc := (RiemannResearch.Analysis.FirstOrdinateHeightBudget.simple_critical_through_1817_div_100
    ⟨(ρ : ℂ), ρ.property.1⟩ hh).2
  exact (ne_of_gt ρ.property.2) hc

private theorem height_of_positive_verification {H : ℝ}
    (hv : ∀ s : ℂ, Zeta23.IsNontrivialZero s → 0 < s.im → s.im ≤ H → s.re = 1/2)
    (ρ : RightZero) : H < |(ρ : ℂ).im| := by
  by_contra! hh
  have hne : (ρ : ℂ).im ≠ 0 := by
    intro hi
    have he : (((ρ : ℂ).re : ℝ) : ℂ) = (ρ : ℂ) := Complex.ext rfl (by simpa using hi.symm)
    exact riemannZeta_ofReal_ne_zero _ ρ.property.1.2.1 ρ.property.1.2.2.ne
      (by rw [he]; exact ρ.property.1.1)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hcon : Zeta23.IsNontrivialZero (conj (ρ : ℂ)) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Zeta23.riemannZeta_conj (rightZero_ne_one ρ), ρ.property.1.1, map_zero]
      · simpa using ρ.property.1.2.1
      · simpa using ρ.property.1.2.2
    have he := hv _ hcon (by simpa using hneg) (by simpa [abs_of_neg hneg] using hh)
    exact (ne_of_gt ρ.property.2) (by simpa using he)
  · exact (ne_of_gt ρ.property.2) (hv _ ρ.property.1 hpos (by simpa [abs_of_pos hpos] using hh))

/-- Platt–Trudgian's published positive-height verification suffices for
the agenda's eighty-third dyadic radius. -/
theorem jensenMean_dyadic83_of_height
    (hv : ∀ s : ℂ, Zeta23.IsNontrivialZero s → 0 < s.im →
      s.im ≤ 3000000000000 → s.re = 1/2) :
    jensenMean (1 - 1/(2:ℝ)^83) = 0 := by
  exact jensenMean_zero_of_height (H := 3000000000000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (height_of_positive_verification hv)

/--
info: 'RiemannResearch.RH.Burnol.jensenMean_zero_through_660_div_661' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jensenMean_zero_through_660_div_661
/--
info: 'RiemannResearch.RH.Burnol.jensenMean_dyadic83_of_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jensenMean_dyadic83_of_height

end RiemannResearch.RH.Burnol
