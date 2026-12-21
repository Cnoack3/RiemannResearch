import RiemannResearch.RH.ParetoGramTransport
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A horizontal doubling test for uniqueness of labelled transport

Motivation: the Compact Orbit Gram multiplicity formula in ParetoGramTransport.
The analytic method uses the local factorization by the order of vanishing,
as in ParetoShiftedZetaCompactWindow. Comparing two positive offsets replaces
a condition on unknown labels with inequalities for values of the zeta function.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.RH.Pareto.GramTransport
open RiemannResearch.Analysis ActualZeroOrdinate

variable {T : ℝ}

/-!
## A test directly on two vertical lines

Near a point of order m, changing the horizontal offset from h to 2h costs
a factor tending to 2^m. On a compact height interval, the same upper
bound with any strictly positive slack is uniform in the height.  Thus the
test below requires neither a list of zeros nor an inversion of a matrix.
-/

open Set
open scoped Topology

def point (t h : ℝ) : ℂ := 1 / 2 + (t : ℂ) * Complex.I + (h : ℂ)

@[simp] theorem point_re (t h : ℝ) : (point t h).re = 1 / 2 + h := by simp [point]
@[simp] theorem point_im (t h : ℝ) : (point t h).im = t := by simp [point]

theorem point_ne_one (a : ℝ) : point a 0 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

private theorem point_factor (a : ℝ) :
    ∃ g : ℂ → ℂ, ContinuousAt g (point a 0) ∧ g (point a 0) ≠ 0 ∧
    ∀ᶠ z in 𝓝 (point a 0),
      riemannZeta z = (z - point a 0) ^ (zeroMult (point a 0)) * g z := by
  have ha := analyticAt_riemannZeta (point_ne_one a)
  obtain ⟨g,hg,hg₀,hfac⟩ := ha.analyticOrderAt_ne_top.mp
    (analyticOrderAt_riemannZeta_ne_top (point_ne_one a))
  exact ⟨g, hg.continuousAt, hg₀, hfac⟩

private theorem point_double_dist (t a h : ℝ) :
    ‖point t (2*h) - point a 0‖ ≤ 2 * ‖point t h - point a 0‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, point_re, point_im]
  nlinarith [sq_nonneg (t - a)]

/-- The exact vertical-line ratio at every fixed ordinate, including nonzeros. -/
theorem doubling_limit (a : ℝ) :
    Tendsto (fun h : ℝ => ‖riemannZeta (point a (2*h))‖ / ‖riemannZeta (point a h)‖)
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ zeroMult (point a 0))) := by
  obtain ⟨g,hg,hg₀,hfac⟩ := point_factor a
  have ht (k : ℝ) : Tendsto (fun h : ℝ => point a (k*h)) (𝓝[>] 0) (𝓝 (point a 0)) := by
    have hc : Continuous (fun h : ℝ => point a (k*h)) := by unfold point; fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h₁ : Tendsto (fun h : ℝ => point a h) (𝓝[>] 0) (𝓝 (point a 0)) := by
    simpa using ht 1
  have h₂ := ht 2
  have hn := norm_ne_zero_iff.mpr hg₀
  have hu := ((hg.tendsto.comp h₂).norm.div (hg.tendsto.comp h₁).norm hn).const_mul
    ((2 : ℝ) ^ zeroMult (point a 0))
  rw [div_self hn, mul_one] at hu
  apply hu.congr'
  filter_upwards [h₁.eventually hfac, h₂.eventually hfac, self_mem_nhdsWithin] with h e₁ e₂ hp
  change 0 < h at hp
  have hd (u : ℝ) : point a u - point a 0 = (u : ℂ) := by simp [point]
  simp only [Function.comp_apply, Pi.div_apply]
  rw [e₁,e₂,hd,hd,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,
    abs_of_pos (by positivity : 0 < 2*h),mul_pow]
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')]

/-- Local uniform upper estimate when the multiplicity is within budget. -/
theorem local_doubling {a c : ℝ} (hc : (2 : ℝ) ^ zeroMult (point a 0) < c) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,0), ‖riemannZeta (point p.1 (2*p.2))‖ ≤
      c * ‖riemannZeta (point p.1 p.2)‖ := by
  obtain ⟨g,hg,hg₀,hfac⟩ := point_factor a
  have ht (k : ℝ) : Tendsto (fun p : ℝ × ℝ => point p.1 (k*p.2))
      (𝓝 (a,0)) (𝓝 (point a 0)) := by
    have hct : Continuous (fun p : ℝ × ℝ => point p.1 (k*p.2)) := by unfold point; fun_prop
    simpa using (hct.tendsto (a,0))
  have h₁ : Tendsto (fun p : ℝ × ℝ => point p.1 p.2)
      (𝓝 (a,0)) (𝓝 (point a 0)) := by simpa using ht 1
  have h₂ := ht 2
  have hm := (hg.tendsto.comp h₂).norm.const_mul ((2 : ℝ) ^ zeroMult (point a 0))
  have hn := (hg.tendsto.comp h₁).norm.const_mul c
  have hlt := hm.eventually_lt hn (mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr hg₀))
  filter_upwards [h₁.eventually hfac,h₂.eventually hfac,hlt] with p e₁ e₂ h
  simp only [Function.comp_apply] at h
  rw [e₁,e₂,norm_mul,norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ (2 * ‖point p.1 p.2 - point a 0‖) ^ zeroMult (point a 0) *
        ‖g (point p.1 (2*p.2))‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (point_double_dist _ _ _) _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, mul_comm ((2 : ℝ) ^ _), mul_assoc, mul_left_comm c]
      exact mul_le_mul_of_nonneg_left h.le (by positivity)

/-- Only two lines strictly to the right of the critical line enter this test. -/
def LineBound (T c h : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ‖riemannZeta (point t (2*h))‖ ≤ c * ‖riemannZeta (point t h)‖

theorem uniform_doubling {c : ℝ}
    (h : ∀ t ∈ Icc 0 T, (2 : ℝ) ^ zeroMult (point t 0) < c) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), LineBound T c u := by
  let S := {p : ℝ × ℝ | ‖riemannZeta (point p.1 (2*p.2))‖ ≤
    c * ‖riemannZeta (point p.1 p.2)‖}
  have hs : Icc 0 T ×ˢ ({0} : Set ℝ) ⊆ interior S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (local_doubling (h x hx))
  obtain ⟨u,v,_,hv,hu,h0,huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hs
  have hv0 : v ∈ 𝓝 (0 : ℝ) := hv.mem_nhds (h0 (mem_singleton 0))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hv0] with x hx
  intro t ht
  have htx := interior_subset (huv (show (t,x) ∈ u ×ˢ v from ⟨hu ht, hx⟩))
  exact htx

theorem unique_doubling (rh : RiemannHypothesis) {c : ℝ} (hc : 2 < c)
    (hu : Unique T) : ∀ᶠ u in 𝓝[>] (0 : ℝ), LineBound T c u := by
  apply uniform_doubling
  intro t ht
  by_cases hz : riemannZeta (point t 0) = 0
  · have ht' : 0 < t := by
      rcases ht.1.eq_or_lt with he | hpos
      · subst t
        have hn := RiemannResearch.RH.riemannZeta_ofReal_ne_zero (1/2) (by norm_num)
          (by norm_num)
        exact False.elim (hn (by simpa [point] using hz))
      · exact hpos
    have hr : point t 0 ∈ cutoff T := by
      apply mem_cutoff.mpr
      refine ⟨⟨hz, ?_, ?_⟩, ?_, ?_⟩
      · norm_num
      · norm_num
      · simpa using ht'
      · simpa using ht.2
    rw [(unique_iff rh T).mp hu _ hr, pow_one]
    exact hc
  · have h0 := (analyticAt_riemannZeta (point_ne_one t)).analyticOrderAt_eq_zero.mpr hz
    simpa [zeroMult,h0] using (show (1 : ℝ) < c by linarith)

/-- A sparse sequence of successful offsets, with any fixed factor strictly
below four, already forces uniqueness. -/
theorem unique_of_doubling (rh : RiemannHypothesis) {c : ℝ} (hc : c < 4)
    (h : ∃ᶠ u in 𝓝[>] (0 : ℝ), LineBound T c u) : Unique T := by
  rw [unique_iff rh]
  intro ρ hρ
  obtain ⟨hz,hp,hle⟩ := mem_cutoff.mp hρ
  have he : point ρ.im 0 = ρ := by
    apply Complex.ext <;> simp [RH_implies_on_line rh hz]
  by_contra hn
  have hm : 2 ≤ zeroMult ρ := by have := multiplicity_pos hρ; omega
  have hgt : max c 0 < (2 : ℝ) ^ zeroMult (point ρ.im 0) := by
    rw [he]
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
    norm_num
    exact hc
  obtain ⟨u,hu,hr⟩ := (h.and_eventually ((doubling_limit ρ.im).eventually_const_lt hgt)).exists
  have hq := hu ρ.im ⟨hp.le,hle⟩
  have hpos : 0 < ‖riemannZeta (point ρ.im u)‖ := by
    by_contra! hbad
    have hzero := le_antisymm hbad (norm_nonneg _)
    simp only [hzero,div_zero] at hr
    exact (le_max_right c 0).not_gt hr
  exact ((div_le_iff₀ hpos).mpr hq).not_gt ((le_max_left _ _).trans_lt hr)

theorem unique_iff_doubling (rh : RiemannHypothesis) {c : ℝ}
    (hc : 2 < c) (hc' : c < 4) :
    Unique T ↔ ∃ᶠ h in 𝓝[>] (0 : ℝ), LineBound T c h :=
  ⟨fun hu => (unique_doubling rh hc hu).frequently, unique_of_doubling rh hc'⟩

/-- A test for every nontrivial zero using only zeta values off the line. -/
theorem simple_iff_doubling (rh : RiemannHypothesis) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
    ∃ᶠ T : ℝ in atTop, ∃ᶠ h in 𝓝[>] (0 : ℝ), LineBound T 3 h := by
  rw [← cofinal_unique_iff_simple rh]
  exact frequently_congr (Eventually.of_forall fun _ =>
    unique_iff_doubling rh (by norm_num) (by norm_num))

/-- A multiple zero violates the factor-three test on an entire interval of
width h for every sufficiently small h. The bound 17/5 comes from the two
squared distances at distance h/2 in the vertical direction. -/
theorem multiple_interval {a : ℝ} (hm : 2 ≤ zeroMult (point a 0)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t-a| ≤ h/2 →
      3 * ‖riemannZeta (point t h)‖ < ‖riemannZeta (point t (2*h))‖ := by
  obtain ⟨g,hg,hg₀,hfac⟩ := point_factor a
  let b := ‖g (point a 0)‖
  have hb : 0 < b := norm_pos_iff.mpr hg₀
  have hgood : ∀ᶠ z in 𝓝 (point a 0), 19*b/20 < ‖g z‖ ∧ ‖g z‖ < 21*b/20 :=
    (hg.norm.eventually (lt_mem_nhds (show 19*b/20 < b by linarith))).and
      (hg.norm.eventually (gt_mem_nhds (show b < 21*b/20 by linarith)))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hfac.and hgood)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < δ/3 by positivity))] with h hp hh
  change 0 < h at hp
  change h < δ / 3 at hh
  intro t ht
  have he (x : ℝ) : ‖point t x - point a 0‖ ^ 2 = x^2 + (t-a)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, point_re, point_im]
    ring
  have ht' : (t-a)^2 ≤ (h/2)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have near (x : ℝ) (hx : x^2 ≤ 4*h^2) : point t x ∈ Metric.ball (point a 0) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [he x]
  obtain ⟨e₁,_,h₁⟩ := hball (near h (by nlinarith))
  obtain ⟨e₂,h₂,_⟩ := hball (near (2*h) (by nlinarith))
  have hd : 183/100 * ‖point t h - point a 0‖ ≤ ‖point t (2*h) - point a 0‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,he,he]
    nlinarith
  have hn : 0 < ‖point t h - point a 0‖ := by nlinarith [he h, norm_nonneg (point t h - point a 0)]
  have hq : 3 * ‖g (point t h)‖ < (183/100 : ℝ) ^ zeroMult (point a 0) * ‖g (point t (2*h))‖ := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 183/100) hm) (norm_nonneg _))
    linarith
  rw [e₁,e₂,norm_mul,norm_mul,norm_pow,norm_pow]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hd (zeroMult (point a 0))) (norm_nonneg _))
  rw [mul_pow, mul_left_comm (3 : ℝ), mul_comm ((183/100 : ℝ) ^ _), mul_assoc]
  exact mul_lt_mul_of_pos_left hq (pow_pos hn _)

/-- Equally spaced midpoint samples, with one extra half-step allowed above T. -/
def GridBound (T h : ℝ) : Prop :=
  ∀ k : ℕ, (k + (1 : ℝ)/2)*h ≤ T + h/2 →
    ‖riemannZeta (point ((k + (1 : ℝ)/2)*h) (2*h))‖ ≤
      3 * ‖riemannZeta (point ((k + (1 : ℝ)/2)*h) h)‖

theorem unique_of_grid (rh : RiemannHypothesis)
    (hg : ∃ᶠ h in 𝓝[>] (0 : ℝ), GridBound T h) : Unique T := by
  rw [unique_iff rh]
  intro ρ hρ
  obtain ⟨hz,hp,hT⟩ := mem_cutoff.mp hρ
  have he : point ρ.im 0 = ρ := by
    apply Complex.ext <;> simp [RH_implies_on_line rh hz]
  by_contra hn
  have hm : 2 ≤ zeroMult (point ρ.im 0) := by
    rw [he]
    have := multiplicity_pos hρ
    omega
  obtain ⟨h,hh,hhp,hbad⟩ :=
    (hg.and_eventually (eventually_mem_nhdsWithin.and (multiple_interval hm))).exists
  change 0 < h at hhp
  let k := ⌊ρ.im / h⌋₊
  have hl : k * h ≤ ρ.im := (le_div_iff₀ hhp).mp (Nat.floor_le (by positivity))
  have hu : ρ.im < (k+1 : ℝ) * h := (div_lt_iff₀ hhp).mp (Nat.lt_floor_add_one _)
  exact (hbad ((k + (1 : ℝ)/2)*h) (abs_le.mpr ⟨by linarith,by linarith⟩)).not_ge
    (hh k (by linarith))

theorem simple_iff_grid (rh : RiemannHypothesis) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
    ∃ᶠ T : ℝ in atTop, ∃ᶠ h in 𝓝[>] (0 : ℝ), GridBound T h := by
  constructor
  · intro hs
    apply Eventually.frequently
    refine Eventually.of_forall fun T => ?_
    have hu := (unique_iff rh (T+1)).mpr fun ρ hρ => hs ρ (mem_cutoff.mp hρ).1
    apply Eventually.frequently
    filter_upwards [unique_doubling rh (by norm_num : (2 : ℝ) < 3) hu,
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))]
        with h htest hp hsmall
    change 0 < h at hp
    change h < 2 at hsmall
    intro k hk
    exact htest _ ⟨by positivity, by linarith⟩
  · intro h
    exact (cofinal_unique_iff_simple rh).mp (h.mono fun _ hT => unique_of_grid rh hT)

/-- Heights at which horizontal doubling exceeds the factor three. -/
def bad (T h : ℝ) : Set ℝ :=
  {t | t ∈ Icc 0 T ∧ 3 * ‖riemannZeta (point t h)‖ < ‖riemannZeta (point t (2*h))‖}

open MeasureTheory

/-- One exceptional root forces at least h of bad heights. The extra unit at
the right endpoint keeps the complete interval for a root exactly at T. -/
theorem volume_floor (rh : RiemannHypothesis) (hn : ¬ Unique T) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ENNReal.ofReal h ≤ volume (bad (T+1) h) := by
  rw [unique_iff rh] at hn
  push Not at hn
  obtain ⟨ρ,hρ,hm⟩ := hn
  obtain ⟨hz,hp,hT⟩ := mem_cutoff.mp hρ
  have he : point ρ.im 0 = ρ := by
    apply Complex.ext <;> simp [RH_implies_on_line rh hz]
  have htwo : 2 ≤ zeroMult (point ρ.im 0) := by
    rw [he]
    have := multiplicity_pos hρ
    omega
  filter_upwards [multiple_interval htwo, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with h hh h₀ h₁
  change h < ρ.im at h₀
  change h < 1 at h₁
  have hsub : Icc (ρ.im - h/2) (ρ.im + h/2) ⊆ bad (T+1) h := by
    intro t ht
    obtain ⟨ht₀,ht₁⟩ := ht
    exact ⟨⟨by linarith,by linarith⟩, hh t (abs_le.mpr ⟨by linarith,by linarith⟩)⟩
  have hl := measure_mono (μ := volume) hsub
  rwa [Real.volume_Icc, show ρ.im + h/2 - (ρ.im - h/2) = h by ring] at hl

/-- An averaged, one-sided test. Intervals of bad heights are allowed,
provided their total length is strictly below the indicated absolute scale. -/
theorem simple_iff_volume (rh : RiemannHypothesis) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
    ∃ᶠ T : ℝ in atTop, ∃ᶠ h in 𝓝[>] (0 : ℝ),
      volume (bad (T+1) h) < ENNReal.ofReal h := by
  constructor
  · intro hs
    apply Eventually.frequently
    refine Eventually.of_forall fun T => ?_
    have hu := (unique_iff rh (T+1)).mpr fun ρ hρ => hs ρ (mem_cutoff.mp hρ).1
    apply Eventually.frequently
    filter_upwards [unique_doubling rh (by norm_num : (2 : ℝ) < 3) hu,
      self_mem_nhdsWithin] with h htest hp
    have he : bad (T+1) h = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun t ht => (htest t ht.1).not_gt ht.2
    rw [he, measure_empty]
    exact ENNReal.ofReal_pos.mpr hp
  · intro h
    apply (cofinal_unique_iff_simple rh).mp
    apply h.mono
    intro T hT
    by_contra hn
    obtain ⟨u,hu,hf⟩ := (hT.and_eventually (volume_floor rh hn)).exists
    exact hu.not_ge hf

end RiemannResearch.RH.Pareto.GramTransport
