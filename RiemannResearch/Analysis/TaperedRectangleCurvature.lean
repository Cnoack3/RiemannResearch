import RiemannResearch.Analysis.TaperedRectangleCount

/-! Symmetric height differences of the actual tapered contour.
See TAPERED_CURVATURE.md for the signed Euler refinement and grid criterion. -/
noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryFormFactor

def bend (f : ℝ → ℝ) (T h : ℝ) := (f (T + h) - 2 * f T + f (T - h)) / h
def tent (T h y : ℝ) := max 0 (1 - |y - T| / h)
def triMass (T h : ℝ) := realSum (T + h) (fun z => tent T h z.im)
def rectBend (T h u : ℝ) := bend (fun t => taperedRectangle t u) T h

theorem area_extend {t b : ℝ} (ht : t ≤ b) :
    taperArea t = realSum b (fun z => max 0 (t - z.im)) := by
  classical
  unfold taperArea realSum
  have sub : cutoff t ⊆ cutoff b := by
    intro z hz
    obtain ⟨a, c, d⟩ := mem_cutoff.mp hz
    exact mem_cutoff.mpr ⟨a, c, d.trans ht⟩
  calc
    _ = ∑ z ∈ cutoff t, (zeroMult z : ℝ) * max 0 (t - z.im) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [max_eq_right (sub_nonneg.mpr (mem_cutoff.mp hz).2.2)]
    _ = _ := by
      refine Finset.sum_subset sub fun z hz hn => ?_
      obtain ⟨a, c, _⟩ := mem_cutoff.mp hz
      have hl : t < z.im := lt_of_not_ge fun d => hn (mem_cutoff.mpr ⟨a, c, d⟩)
      rw [max_eq_left (sub_nonpos.mpr hl.le), mul_zero]

theorem ramp_bend (T y : ℝ) {h : ℝ} (hh : 0 < h) :
    (max 0 (T + h - y) - 2 * max 0 (T - y) + max 0 (T - h - y)) / h = tent T h y := by
  unfold tent
  rw [show 1 - |y - T| / h = (h - |y - T|) / h by rw [sub_div, div_self hh.ne'],
    show max 0 ((h - |y - T|) / h) = max 0 (h - |y - T|) / h by
      by_cases a : 0 ≤ h - |y - T|
      · rw [max_eq_right a, max_eq_right (div_nonneg a hh.le)]
      · rw [max_eq_left (le_of_not_ge a), max_eq_left (div_nonpos_of_nonpos_of_nonneg
          (le_of_not_ge a) hh.le), zero_div]]
  by_cases hy : y ≤ T
  · rw [abs_of_nonpos (by linarith : y - T ≤ 0), max_eq_right (by linarith : 0 ≤ T + h - y),
      max_eq_right (by linarith : 0 ≤ T - y)]
    by_cases hl : y ≤ T - h
    · rw [max_eq_right (by linarith : 0 ≤ T - h - y), max_eq_left (by linarith : h - -(y - T) ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : T - h - y ≤ 0), max_eq_right (by linarith : 0 ≤ h - -(y - T))]
      ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ y - T), max_eq_left (by linarith : T - y ≤ 0),
      max_eq_left (by linarith : T - h - y ≤ 0), show T + h - y = h - (y - T) by ring]
    ring

theorem bend_area (T : ℝ) {h : ℝ} (hh : 0 < h) :
    bend taperArea T h = triMass T h := by
  unfold bend triMass
  rw [area_extend (le_refl (T + h)), area_extend (by linarith : T ≤ T + h),
    area_extend (by linarith : T - h ≤ T + h)]
  unfold realSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  rw [← ramp_bend T z.im hh]
  ring

theorem rectBend_two (rh : RiemannHypothesis) {T h u : ℝ}
    (hh : 0 < h) (ht : 1 ≤ T - h) (hu : 0 < u) :
    (rectBend T h u - taperDecay u * rectBend T h 0) / (1 - taperDecay u) = triMass T h := by
  rw [← bend_area T hh]
  unfold rectBend bend
  rw [← taperedRectangle_two_of_RH rh (by linarith : 1 ≤ T + h) hu,
      ← taperedRectangle_two_of_RH rh (by linarith : 1 ≤ T) hu,
      ← taperedRectangle_two_of_RH rh ht hu]
  ring

theorem rectBend_signed (rh : RiemannHypothesis) {T h u : ℝ}
    (hh : 0 < h) (ht : 1 ≤ T - h) (hu : 0 ≤ u) :
    rectBend T h u = triMass T h - taperDecay u * bend (fun t => taperedTail t 0) T h := by
  rw [← bend_area T hh]
  unfold rectBend bend
  dsimp only
  rw [taperedRectangle_exact_of_RH rh (by linarith : 1 ≤ T + h) hu,
    taperedRectangle_exact_of_RH rh (by linarith : 1 ≤ T) hu,
    taperedRectangle_exact_of_RH rh ht hu]
  ring

theorem rectBend_error (rh : RiemannHypothesis) {T h u : ℝ}
    (hh : 0 < h) (ht : 1 ≤ T - h) (hu : 0 ≤ u) :
    |rectBend T h u - triMass T h| ≤ taperDecay u / (2 * Real.pi) := by
  have e (y : ℝ) (hy : 1 ≤ y) :
      taperedRectangle y u + taperedTail y u = taperArea y :=
    (tapered_rectangle_identity hy hu).trans (taperedMass_eq_area_of_RH rh y u)
  have a := abs_le.mp (taperedTail_increment (by linarith : T ≤ T + h) u)
  have b := abs_le.mp (taperedTail_increment (by linarith : T - h ≤ T) u)
  rw [← bend_area T hh]
  unfold rectBend bend
  rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
  rw [show taperDecay u / (2 * Real.pi) * h = 2 * (taperDecay u * (h / (4 * Real.pi))) by ring]
  rw [show T + h - T = h by ring] at a
  rw [show T - (T - h) = h by ring] at b
  constructor <;> linarith only
    [a.1, a.2, b.1, b.2, e _ ht, e T (by linarith), e (T + h) (by linarith)]

theorem triMass_lower {T h δ : ℝ} {z : ℂ} (hh : 0 < h) (hd : δ < h)
    (hz : z ∈ cutoff z.im) (hy : |z.im - T| ≤ δ) :
    (zeroMult z : ℝ) * (1 - δ / h) ≤ triMass T h := by
  have hm := mem_cutoff.mp hz
  have hz' : z ∈ cutoff (T + h) := mem_cutoff.mpr ⟨hm.1, hm.2.1, by linarith [(abs_le.mp hy).2]⟩
  unfold triMass realSum
  refine le_trans ?_ (Finset.single_le_sum (f := fun w : ℂ => (zeroMult w : ℝ) * tent T h w.im)
    (fun w _ => mul_nonneg (by positivity) (le_max_left _ _)) hz')
  exact mul_le_mul_of_nonneg_left
    (le_max_of_le_right (sub_le_sub_left (div_le_div_of_nonneg_right hy hh.le) _)) (by positivity)

theorem simple_of_triMass {T h δ : ℝ} {z : ℂ} (hh : 0 < h) (hd : δ < h)
    (hz : z ∈ cutoff z.im) (hy : |z.im - T| ≤ δ)
    (hc : triMass T h < 2 * (1 - δ / h)) : zeroMult z = 1 := by
  have hp := multiplicity_pos hz
  by_contra hn
  have hm : (2 : ℝ) ≤ zeroMult z := by exact_mod_cast (show 2 ≤ zeroMult z by omega)
  exact hc.not_ge ((mul_le_mul_of_nonneg_right hm
    (sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by linarith)))).trans (triMass_lower hh hd hz hy))

theorem simple_of_rectBend (rh : RiemannHypothesis) {T h δ u : ℝ} {z : ℂ}
    (hh : 0 < h) (ht : 1 ≤ T - h) (hu : 0 ≤ u) (hd : δ < h)
    (hz : z ∈ cutoff z.im) (hy : |z.im - T| ≤ δ)
    (hc : rectBend T h u + taperDecay u / (2 * Real.pi) < 2 * (1 - δ / h)) : zeroMult z = 1 := by
  apply simple_of_triMass hh hd hz hy
  linarith [(abs_le.mp (rectBend_error rh hh ht hu)).1]

theorem simple_of_grid (rh : RiemannHypothesis) {z : ℂ} (hz : z ∈ cutoff z.im)
    {T h : ℝ} (hh : 0 < h) (ht : 1 ≤ T - h) (hy : |z.im - T| ≤ h / 4)
    (hc : rectBend T h 0 < 4 / 3) : zeroMult z = 1 := by
  apply simple_of_rectBend rh hh ht (le_refl 0) (by linarith : h / 4 < h) hz hy
  have hp : taperDecay 0 / (2 * Real.pi) < 1 / 6 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith only [Real.pi_gt_three, taperDecay_le_one (le_refl 0)]
  rw [show h / 4 / h = 1 / 4 by apply (div_eq_iff hh.ne').mpr; ring]
  linarith

theorem bend_noise (f g : ℝ → ℝ) {T h a b c : ℝ} (hh : 0 < h)
    (ha : |g (T - h) - f (T - h)| ≤ a) (hb : |g T - f T| ≤ b)
    (hc : |g (T + h) - f (T + h)| ≤ c) :
    |bend g T h - bend f T h| ≤ (a + 2 * b + c) / h := by
  rw [bend, bend, ← sub_div, abs_div, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

private theorem finite_sep (T : ℝ) (s : Finset ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ s, w.im ≠ T → r ≤ |w.im - T| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r, hr, hs⟩ := ih
    by_cases e : a.im = T
    · refine ⟨r, hr, ?_⟩
      intro w hw hn
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact (hn e).elim
      exact hs w hw hn
    · refine ⟨min r |a.im - T|, lt_min hr (abs_pos.mpr (sub_ne_zero.mpr e)), ?_⟩
      intro w hw hn
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (hs w hw hn)

theorem triMass_isolate (rh : RiemannHypothesis) {z : ℂ} (hz : z ∈ cutoff z.im) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h < r →
      1 ≤ z.im - h ∧ triMass z.im h = (zeroMult z : ℝ) := by
  classical
  obtain ⟨a, b, _⟩ := mem_cutoff.mp hz
  have ht := one_lt_im_of_positive_zero a b
  obtain ⟨r, hr, hs⟩ := finite_sep z.im (cutoff (z.im + 1))
  have line := (cofinal_fejer_critical_line_iff.symm.trans
    cofinal_fejer_critical_line_iff_RH).mpr rh
  refine ⟨min r (min 1 (z.im - 1)), lt_min hr (lt_min one_pos (sub_pos.mpr ht)), ?_⟩
  intro h hh he
  obtain ⟨h₁, h₂, h₃⟩ := (lt_min_iff.mp he).imp_right lt_min_iff.mp
  refine ⟨by linarith, ?_⟩
  have hz' : z ∈ cutoff (z.im + h) := mem_cutoff.mpr ⟨a, b, by linarith⟩
  unfold triMass realSum
  rw [Finset.sum_eq_single_of_mem z hz']
  · simp [tent]
  intro w hw hn
  have ne : w.im ≠ z.im := fun e =>
    hn (Complex.ext ((line _ w hw).trans (line _ z hz).symm) e)
  obtain ⟨d, f, g⟩ := mem_cutoff.mp hw
  have hl := hs w (mem_cutoff.mpr ⟨d, f, by linarith⟩) ne
  have hu : 1 ≤ |w.im - z.im| / h := (le_div_iff₀ hh).mpr (by linarith)
  simp only [tent, max_eq_left (sub_nonpos.mpr hu), mul_zero]

theorem rectBend_round (rh : RiemannHypothesis) {z : ℂ} (hz : z ∈ cutoff z.im) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h < r → ∀ u : ℝ, 0 ≤ u →
      round (rectBend z.im h u) = (zeroMult z : ℤ) := by
  obtain ⟨r, hr, hs⟩ := triMass_isolate rh hz
  refine ⟨r, hr, ?_⟩
  intro h hh he u hu
  obtain ⟨ht, hm⟩ := hs h hh he
  have ha := rectBend_error rh hh ht hu
  rw [hm] at ha
  have hl : taperDecay u / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith only [Real.pi_gt_three, taperDecay_le_one hu]
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp (ha.trans_lt hl)
  rw [round_eq_iff, mem_Ico, Int.cast_natCast]
  constructor <;> linarith

def rectCover : Prop :=
  ∀ y : ℝ, 1 < y → ∃ T h δ u : ℝ, 0 < h ∧ 1 ≤ T - h ∧ 0 ≤ u ∧ |y - T| < δ ∧
    δ < h ∧ rectBend T h u + taperDecay u / (2 * Real.pi) < 2 * (1 - δ / h)

theorem simple_of_rectCover (rh : RiemannHypothesis) (hc : rectCover)
    {z : ℂ} (hz : z ∈ cutoff z.im) : zeroMult z = 1 := by
  obtain ⟨a, b, _⟩ := mem_cutoff.mp hz
  obtain ⟨_, _, _, _, hh, ht, hu, hy, hd, he⟩ := hc _ (one_lt_im_of_positive_zero a b)
  exact simple_of_rectBend rh hh ht hu hd hz hy.le he

#print axioms rectBend_two
#print axioms rectBend_round
#print axioms simple_of_rectCover

end RiemannResearch.Analysis.PrimeCountingWindow
