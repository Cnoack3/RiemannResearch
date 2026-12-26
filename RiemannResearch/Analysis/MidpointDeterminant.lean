import RiemannResearch.Analysis.MidpointDetector
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.SixLineZeroWindow
import RiemannResearch.Analysis.RunResidualWindow
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilSpectralPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A strict decrease and a signed determinant for the Chebyshev midpoint rows

Source: the user's determinant question. The six-line zero-window theorem
provides two separated squared distances at every real center. These give
an explicit lower bound on the fourth moment and survive any one quadratic
correction. All rows are built from the actual Chebyshev coefficients.
The global arithmetic sign condition remains open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.MidpointDetector
open PrimeMultiplicity

/-- A scale for the contribution of a zero at distance at most 34. -/
def reserve (n : ℕ) : ℝ := (1 / 1157 : ℝ) ^ (n + 3)

theorem reserve_pos (n : ℕ) : 0 < reserve n := by unfold reserve; positivity

private theorem band (t a : ℝ) (ha : 18 ≤ a) :
    ∃ ρ : NontrivialZero, a - 4 < |t - ρ.val.im| ∧ |t - ρ.val.im| < a + 4 := by
  obtain ⟨z,hz,h⟩ := SixLineGap.exists_zero_within_four (|t| + a)
    (by linarith [abs_nonneg t])
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hl hu
    refine ⟨⟨z,hz⟩, ?_⟩
    change a - 4 < |t - z.im| ∧ |t - z.im| < a + 4
    rw [abs_of_neg (by linarith : t - z.im < 0)]
    constructor <;> linarith
  · rw [abs_of_nonpos ht] at hl hu
    have hz' : IsNontrivialZero (1 - z) :=
      (RiemannResearch.RH.WeilExplicitFormula.actualZeroOneSub ⟨z,hz⟩).property
    refine ⟨⟨1 - z,hz'⟩, ?_⟩
    change a - 4 < |t - (1 - z).im| ∧ |t - (1 - z).im| < a + 4
    rw [Complex.sub_im, Complex.one_im, abs_of_pos (by linarith : 0 < t - (0 - z.im))]
    constructor <;> linarith

/-- One of the two bands survives the polynomial, uniformly in its coefficient. -/
theorem surviving_zero (t c : ℝ) :
    ∃ ρ : NontrivialZero, 196 ≤ (t - ρ.val.im) ^ 2 ∧
      (t - ρ.val.im) ^ 2 ≤ 1156 ∧
      1/64 ≤ (1 - c * (t - ρ.val.im) ^ 2) ^ 2 := by
  rcases le_total c (1/576) with hc | hc
  · obtain ⟨ρ,hl,hu⟩ := band t 18 le_rfl
    have hd := sq_abs (t - ρ.val.im)
    have hx : (t - ρ.val.im) ^ 2 ≤ 484 := by nlinarith [abs_nonneg (t - ρ.val.im)]
    refine ⟨ρ, by nlinarith, by linarith, ?_⟩
    have h : 1/8 ≤ 1 - c * (t - ρ.val.im) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (t - ρ.val.im))]
    nlinarith
  · obtain ⟨ρ,hl,hu⟩ := band t 30 (by norm_num)
    have hd := sq_abs (t - ρ.val.im)
    have hx : 676 ≤ (t - ρ.val.im) ^ 2 := by nlinarith
    refine ⟨ρ, by linarith, by nlinarith, ?_⟩
    have h : 1 - c * (t - ρ.val.im) ^ 2 ≤ -(1/8) := by
      linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (t - ρ.val.im))]
    nlinarith

private theorem factor_lower {a d D : ℝ} (ha : 1 ≤ a) (hd : d ^ 2 ≤ D) :
    1/(1+D) ≤ kernel a d := by
  have hp : 0 < a := by linarith
  have hd0 := (sq_nonneg d).trans hd
  have h : 1 ≤ a ^ 2 := by nlinarith
  rw [kernel, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h hd0]

theorem term_lower (n : ℕ) (t : ℝ) (ρ : NontrivialZero) {D : ℝ}
    (hd : (t - ρ.val.im) ^ 2 ≤ D) :
    (zeroMult ρ.val : ℝ) * (1 / (1 + D)) ^ (n + 3) ≤ term (n + 2) 1 t ρ := by
  have hd0 := (sq_nonneg _).trans hd
  have hw (j : ℕ) : (1 / (1 + D)) ^ j ≤ window j (t - ρ.val.im) := by
    induction j with
    | zero => simp [window]
    | succ j ih =>
      rw [window, pow_succ]
      exact mul_le_mul ih (factor_lower (width_bounds _).1.le hd) (by positivity)
        (le_trans (by positivity) ih)
  rw [pow_succ, ← mul_assoc, term]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hw (n + 2)) (Nat.cast_nonneg _))
    (factor_lower le_rfl hd) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) (hw _)))

private theorem mass_lower (n : ℕ) (t : ℝ) (ρ : NontrivialZero)
    (hd : (t - ρ.val.im) ^ 2 ≤ 1156) :
    reserve n ≤ term (n + 2) 1 t ρ := by
  have hm : (1 : ℝ) ≤ zeroMult ρ.val := by
    exact_mod_cast zetaSeam.one_le_mult ρ.val ρ.property
  have h := term_lower n t ρ hd
  rw [show (1 : ℝ) + 1156 = 1157 by norm_num] at h
  exact le_trans (le_mul_of_one_le_left (reserve_pos n).le hm) h

/-- The determinant denominator has a uniform, positive lower bound. -/
theorem fourth_lower (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    38416 * reserve n ≤ fourth (samples coeff t) n := by
  obtain ⟨ρ,hl,hu,_⟩ := surviving_zero t 0
  have hs := fourth_sum rh t n
  rw [← hs.tsum_eq]
  refine le_trans ?_ (hs.summable.le_tsum ρ (fun σ _ =>
    mul_nonneg (by positivity) (term_nonneg _ _ _ _)))
  have hp : 38416 ≤ (t - ρ.val.im) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    nlinarith
  exact mul_le_mul hp (mass_lower n t ρ hu) (reserve_pos n).le (by positivity)

theorem fourth_pos (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    0 < fourth (samples coeff t) n :=
  lt_of_lt_of_le (mul_pos (by norm_num) (reserve_pos n)) (fourth_lower rh t n)

private theorem mass_step (j : ℕ) (t : ℝ) (ρ : NontrivialZero) :
    term (j + 1) 1 t ρ = term j 1 t ρ * kernel (width (j + 1)) (t - ρ.val.im) := by
  simp only [term, window]
  ring

private theorem factor_upper (j : ℕ) (d : ℝ) :
    kernel (width j) d ≤ 1 := by
  have hp : 0 < width j := by linarith [(width_bounds j).1]
  rw [kernel, div_le_iff₀ (by positivity)]
  linarith [sq_nonneg d]

/-- The decrease is uniform in the trial coefficient, even when it depends on n. -/
theorem score_drop (rh : RiemannHypothesis) (t c : ℝ) (n : ℕ) :
    reserve n / 128 ≤ score (samples coeff t) n c - score (samples coeff t) (n + 1) c := by
  have hs := (score_sum rh t n c).sub (score_sum rh t (n + 1) c)
  obtain ⟨ρ,hl,hu,hc⟩ := surviving_zero t c
  rw [← hs.tsum_eq]
  refine le_trans ?_ (hs.summable.le_tsum ρ ?_)
  · have hf : kernel (width (n + 3)) (t - ρ.val.im) ≤ 1/2 := by
      obtain ⟨h1,h2⟩ := width_bounds (n + 3)
      have hp : 0 < width (n + 3) := by linarith
      rw [kernel, div_le_iff₀ (by positivity)]
      nlinarith
    rw [← mul_sub, mass_step (n + 2) t ρ, ← mul_one_sub]
    have hk := mul_le_mul (mass_lower n t ρ hu)
      (show 1/2 ≤ 1 - kernel (width (n + 3)) (t - ρ.val.im) by linarith)
      (by norm_num) (term_nonneg _ _ _ _)
    have hp := reserve_pos n
    have h := mul_le_mul hc hk (by positivity) (sq_nonneg _)
    linarith only [h]
  · intro σ _
    rw [← mul_sub, mass_step (n + 2) t σ, ← mul_one_sub]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (term_nonneg _ _ _ _)
      (sub_nonneg.mpr (factor_upper _ _)))

theorem sharpen_drop (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    reserve n / 128 ≤ sharpen coeff t n - sharpen coeff t (n + 1) := by
  let R := samples coeff t
  let c := second R n / fourth R n
  have hd := score_drop rh t c n
  rw [optimal _ (n + 1) (fourth_pos rh t (n + 1)) c] at hd
  rw [sharpen_eq coeff t n]
  change reserve n / 128 ≤ score R n c - (R (n + 1 + 2) -
    second R (n + 1) ^ 2 / fourth R (n + 1))
  exact hd.trans (sub_le_sub_left (le_add_of_nonneg_right
    (mul_nonneg (fourth_pos rh t (n + 1)).le (sq_nonneg _))) _)

theorem sharpen_strictAnti (rh : RiemannHypothesis) (t : ℝ) :
    StrictAnti (sharpen coeff t) := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  linarith [sharpen_drop rh t n, reserve_pos n]

/-- A finite optimum strictly exceeds the central multiplicity. -/
theorem mult_lt_sharpen (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    (zeroMult (line t) : ℝ) < sharpen coeff t n :=
  (mult_le_sharpen rh t (n + 1)).trans_lt (sharpen_strictAnti rh t (Nat.lt_succ_self n))

/-- The determinant in the question, oriented to be positive for a passing row. -/
def margin (t : ℝ) (n : ℕ) : ℝ :=
  let R := samples coeff t
  second R n ^ 2 - (R (n + 2) - 2) * fourth R n

theorem margin_eq (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    margin t n = (2 - sharpen coeff t n) * fourth (samples coeff t) n := by
  have hb := fourth_pos rh t n
  unfold margin sharpen
  dsimp only
  field_simp
  ring

theorem margin_pos_iff (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    0 < margin t n ↔ sharpen coeff t n < 2 := by
  rw [margin_eq rh, mul_pos_iff_of_pos_right (fourth_pos rh t n), sub_pos]

/-- Even the stated negative tolerance forces strict success at the next order. -/
theorem pass_next (rh : RiemannHypothesis) (t : ℝ) (n : ℕ)
    (h : -(300 * reserve n ^ 2) ≤ margin t n) :
    0 < margin t (n + 1) := by
  have hb := fourth_pos rh t n
  have hp := reserve_pos n
  have hd := mul_le_mul (sharpen_drop rh t n) (fourth_lower rh t n)
    (by positivity) (by linarith [sharpen_drop rh t n])
  rw [margin_eq rh] at h
  rw [margin_pos_iff rh, ← sub_pos, ← mul_pos_iff_of_pos_right hb]
  nlinarith only [h, hd, sq_pos_of_pos hp]

/-- A fully arithmetic predicate with the two signs stated separately. -/
def passes (t : ℝ) (n : ℕ) : Prop :=
  let R := samples coeff t
  0 < fourth R n ∧ (R (n + 2) - 2) * fourth R n < second R n ^ 2

theorem passes_iff (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    passes t n ↔ 0 < margin t n := by
  simp only [passes, margin, sub_pos, and_iff_right (fourth_pos rh t n)]

theorem passes_mono (rh : RiemannHypothesis) {t : ℝ} {n j : ℕ}
    (hp : passes t n) (hnj : n ≤ j) : passes t j :=
  (passes_iff rh t j).mpr ((margin_pos_iff rh t j).mpr
    (((sharpen_strictAnti rh t).antitone hnj).trans_lt
      ((margin_pos_iff rh t n).mp ((passes_iff rh t n).mp hp))))

theorem eventually_passes (rh : RiemannHypothesis) (t : ℝ)
    (h : zeroMult (line t) ≤ 1) : ∀ᶠ n in atTop, passes t n := by
  have ht : (zeroMult (line t) : ℝ) < 2 := by
    exact_mod_cast (show zeroMult (line t) < 2 by omega)
  filter_upwards [(sharpen_limit rh t).eventually (gt_mem_nhds ht)] with n hn
  exact (passes_iff rh t n).mpr ((margin_pos_iff rh t n).mpr hn)

theorem regular_passes (rh : RiemannHypothesis) (t : ℝ)
    (hz : riemannZeta (line t) ≠ 0) : ∀ᶠ n in atTop, passes t n := by
  apply eventually_passes rh
  have h1 : line t ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    norm_num [line] at this
  have ha := riemannZeta_analyticOnNhd_compl_one (line t) h1
  simp [zeroMult, ha.analyticOrderAt_eq_zero.mpr hz]

/-- The low-height input is the project's proved prime residual window. -/
theorem low_passes (rh : RiemannHypothesis) (t : ℝ)
    (ht : |t| ≤ 22423 / 1000) : ∀ᶠ n in atTop, passes t n := by
  by_cases hz : riemannZeta (line t) = 0
  · have h : IsNontrivialZero (line t) := ⟨hz, by norm_num [line], by norm_num [line]⟩
    exact eventually_passes rh t
      (PrimeRuns.simple_critical_through_22423_div_1000 ⟨line t, h⟩ ht).1.le
  exact regular_passes rh t hz

theorem multiple_obstruction (rh : RiemannHypothesis) (t : ℝ) (n : ℕ)
    (hm : 2 ≤ zeroMult (line t)) : margin t n < -(300 * reserve n ^ 2) := by
  by_contra! he
  have hq := (margin_pos_iff rh _ _).mp (pass_next rh t n he)
  have hm' : (2 : ℝ) ≤ zeroMult (line t) := by exact_mod_cast hm
  exact (hm'.trans (mult_le_sharpen rh t _)).not_gt hq

theorem determinant_iff (rh : RiemannHypothesis) :
    (∀ t : ℝ, ∃ n : ℕ, passes t n) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  simp_rw [passes_iff rh, margin_pos_iff rh]
  exact (arithmetic_iff rh).symm.trans (inf_iff rh)

/-- It suffices to reach a small negative margin once at each high center.
The criterion does not assert that these arithmetic witnesses exist. -/
theorem tolerance_iff (rh : RiemannHypothesis) :
    (∀ t : ℝ, 22423 / 1000 < |t| → ∃ n : ℕ, -(300 * reserve n ^ 2) ≤ margin t n) ↔
      Real.exp (-2) < ⨅ t : ℝ, detector t := by
  rw [inf_iff rh, ← determinant_iff rh]
  constructor
  · intro h t
    rcases le_or_gt |t| (22423 / 1000) with ht | ht
    · exact (low_passes rh t ht).exists
    obtain ⟨n, hn⟩ := h t ht
    exact ⟨n + 1, (passes_iff rh _ _).mpr (pass_next rh t n hn)⟩
  · intro h t _
    obtain ⟨n, hn⟩ := h t
    exact ⟨n, le_trans (neg_nonpos.mpr (by positivity)) ((passes_iff rh _ _).mp hn).le⟩

/-- In every bounded height range, all but a finite set of centers pass.
This statement alone cannot exclude even one multiple zero. -/
theorem exceptional_finite (rh : RiemannHypothesis) (T : ℝ) :
    {t : ℝ | |t| ≤ T ∧ ¬ ∃ n : ℕ, passes t n}.Finite := by
  refine ((zetaSeam.finite_window (-T - 1) T).image Complex.im).subset ?_
  rintro t ⟨ht, hf⟩
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hz : riemannZeta (line t) = 0 := by
    by_contra hn
    exact hf (regular_passes rh t hn).exists
  have he : IsNontrivialZero (line t) := ⟨hz, by norm_num [line], by norm_num [line]⟩
  exact ⟨line t, ⟨he, show -T - 1 < t by linarith, hu⟩, rfl⟩

/-- The optimal coefficient in the quadratic correction. -/
def slope (t : ℝ) (n : ℕ) : ℝ :=
  second (samples coeff t) n / fourth (samples coeff t) n

/-- A four-row identity. No spectral sums are needed for this step. -/
theorem gain_eq (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    sharpen coeff t n - sharpen coeff t (n + 1) =
      second (samples coeff t) n * (slope t (n + 1) - slope t n) := by
  let R := samples coeff t
  have hd : R (n + 2) - R (n + 3) =
      second R (n + 1) / fourth R (n + 1) * (second R n - second R (n + 1)) := by
    have hb : fourth R (n + 1) ≠ 0 := (fourth_pos rh t (n + 1)).ne'
    rw [div_mul_eq_mul_div, eq_div_iff hb]
    unfold fourth second
    ring
  change (R (n + 2) - second R n ^ 2 / fourth R n) -
    (R (n + 3) - second R (n + 1) ^ 2 / fourth R (n + 1)) =
    second R n * (second R (n + 1) / fourth R (n + 1) - second R n / fourth R n)
  linear_combination hd

theorem second_pos (rh : RiemannHypothesis) (t : ℝ) (n : ℕ) :
    0 < second (samples coeff t) n := by
  have hd := score_drop rh t 0 n
  simp only [score, mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hd
  have hp : 0 < samples coeff t (n + 2) - samples coeff t (n + 3) :=
    lt_of_lt_of_le (div_pos (reserve_pos n) (by norm_num)) hd
  have hw : 0 < width (n + 3) := by linarith [(width_bounds (n + 3)).1]
  have he : 0 < second (samples coeff t) (n + 1) := mul_pos (sq_pos_of_pos hw) hp
  have hb := fourth_pos rh t (n + 1)
  change 0 < width (n + 3) ^ 2 * (second (samples coeff t) n -
    second (samples coeff t) (n + 1)) at hb
  exact he.trans (sub_pos.mp (pos_of_mul_pos_right hb (sq_nonneg _)))

theorem slope_strictMono (rh : RiemannHypothesis) (t : ℝ) : StrictMono (slope t) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h := sub_pos.mpr (sharpen_strictAnti rh t (Nat.lt_succ_self n))
  rw [gain_eq rh] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (second_pos rh t n).le)

/-- Cumulative improvement is determined by the arithmetic rows. -/
theorem gain_sum (rh : RiemannHypothesis) (t : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, second (samples coeff t) j * (slope t (j + 1) - slope t j) =
      sharpen coeff t 0 - sharpen coeff t N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← gain_eq rh]
    ring

theorem gain_threshold (rh : RiemannHypothesis) (t : ℝ) (N : ℕ) :
    passes t N ↔ sharpen coeff t 0 - 2 <
      ∑ j ∈ Finset.range N, second (samples coeff t) j * (slope t (j + 1) - slope t j) := by
  rw [passes_iff rh, margin_pos_iff rh, gain_sum rh]
  exact (sub_lt_sub_iff_left _).symm

private theorem band_score (rh : RiemannHypothesis) (t c : ℝ) (n : ℕ)
    (S : Finset NontrivialZero) {D r : ℝ} (hD : 0 ≤ D)
    (h : ∀ ρ ∈ S, (t - ρ.val.im) ^ 2 ≤ D ∧ r ^ 2 ≤ (1 - c * (t - ρ.val.im) ^ 2) ^ 2) :
    (∑ ρ ∈ S, (zeroMult ρ.val : ℝ)) * (1 / (1 + D)) ^ (n + 3) * r ^ 2 ≤
      score (samples coeff t) n c := by
  have hs := score_sum rh t n c
  rw [← hs.tsum_eq, Finset.sum_mul, Finset.sum_mul]
  refine le_trans ?_ (hs.summable.sum_le_tsum S (fun σ _ =>
    mul_nonneg (sq_nonneg _) (term_nonneg _ _ _ _)))
  refine Finset.sum_le_sum fun ρ hρ => ?_
  obtain ⟨hd,hr⟩ := h ρ hρ
  rw [mul_comm _ (r ^ 2)]
  exact mul_le_mul hr (term_lower n t ρ hd) (by positivity) (sq_nonneg _)

/-- Two separated sets of squared distances force a lower bound for
the optimized row. Multiplicities count in both sets. -/
theorem two_bands (rh : RiemannHypothesis) (t : ℝ) (n : ℕ)
    (S T : Finset NontrivialZero) {a b D M : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ D)
    (hs : ∀ ρ ∈ S, (t - ρ.val.im) ^ 2 ≤ a)
    (ht : ∀ ρ ∈ T, b ≤ (t - ρ.val.im) ^ 2 ∧ (t - ρ.val.im) ^ 2 ≤ D)
    (hS : M ≤ ∑ ρ ∈ S, (zeroMult ρ.val : ℝ))
    (hT : M ≤ ∑ ρ ∈ T, (zeroMult ρ.val : ℝ)) :
    M * (1 / (1 + D)) ^ (n + 3) * ((b - a) / (b + a)) ^ 2 ≤ sharpen coeff t n := by
  have hp : 0 < b + a := by linarith
  have hD : 0 ≤ D := by linarith
  let c := second (samples coeff t) n / fourth (samples coeff t) n
  rw [sharpen_eq]
  have hr : 0 ≤ (b - a) / (b + a) := div_nonneg (by linarith) hp.le
  rcases le_total c (2 / (b + a)) with hc | hc
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ (1 / (1 + D)) ^ (n + 3)))
      (sq_nonneg _)) (band_score rh t c n S hD ?_)
    intro ρ hρ
    have hx := hs ρ hρ
    have hq := mul_le_mul hc hx (sq_nonneg _) (by positivity)
    have he : (b - a) / (b + a) ≤ 1 - c * (t - ρ.val.im) ^ 2 := by
      have hid : (b - a) / (b + a) = 1 - 2 / (b + a) * a := by field_simp; ring
      linarith
    exact ⟨by linarith, pow_le_pow_left₀ hr he _⟩
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ (1 / (1 + D)) ^ (n + 3)))
      (sq_nonneg _)) (band_score rh t c n T hD ?_)
    intro ρ hρ
    obtain ⟨hx,hx'⟩ := ht ρ hρ
    have hq := mul_le_mul hc hx (by linarith) ((by positivity : 0 ≤ 2/(b+a)).trans hc)
    have he : (b - a) / (b + a) ≤ -(1 - c * (t - ρ.val.im) ^ 2) := by
      have hid : (b - a) / (b + a) = 2 / (b + a) * b - 1 := by field_simp; ring
      linarith
    exact ⟨hx', by simpa only [neg_sq] using pow_le_pow_left₀ hr he 2⟩

end RiemannResearch.Analysis.MidpointDetector
