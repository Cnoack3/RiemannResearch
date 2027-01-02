import RiemannResearch.Analysis.TwoPrimeContourLimit
import RiemannResearch.Analysis.TwoPrimeContourSections
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

/-!
# Finite-scale estimates for the two-prime contour

The endpoint is a simple zero of the actual section radicand. At any one
scale with a certified error smaller than half a mass gap, the finite
decision equals the corresponding exact criterion. The error certificate
is an explicit input. No vanishing of the arithmetic area is assumed here.
-/

noncomputable section
open MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.TwoPrimeContour

/-- Abscissa in the rescaled w-plane, without the translation by two. -/
def lineTip (m : ℕ) : ℝ := 1 / (diskRatio (2 * (m - 1)) - 1) - 2

theorem lineTip_data {m : ℕ} (hm : 2 ≤ m) :
    0 < lineTip m ∧ lineRatio m (lineTip m) =
      (lineTip m + 3)^2 / (lineTip m + 2)^2 := by
  let d := diskRatio (2 * (m - 1))
  have hn : 1 ≤ 2 * (m - 1) := by omega
  have hd : 1 < d := one_lt_diskRatio hn
  have hp : d^(2 * (m - 1)) = 4 / 3 := diskRatio_pow hn
  have hd' : d ≤ 4 / 3 := by
    rw [← hp]
    exact (pow_one d).symm.le.trans (pow_le_pow_right₀ hd.le hn)
  let x := lineTip m
  have hx : 0 < x := by
    change 0 < 1 / (d - 1) - 2
    exact sub_pos.mpr ((lt_div_iff₀ (by linarith : 0 < d - 1)).mpr (by linarith))
  have he : x + 3 = d * (x + 2) := by
    have hh : (d - 1) * (x + 2) = 1 := by
      change (d - 1) * (1 / (d - 1) - 2 + 2) = 1
      rw [sub_add_cancel, mul_one_div_cancel (by linarith : d - 1 ≠ 0)]
    linarith
  have hm0 : m ≠ 0 := by omega
  have hr : (x + 3)^2 / (x + 2)^2 = d^2 := by
    rw [he, mul_pow, mul_div_cancel_right₀ _ (by positivity : (x + 2)^2 ≠ 0)]
  have hh : 4 * (x + 3)^2 / (3 * (x + 2)^2) = (d^2)^m := by
    calc
      _ = (4 / 3) * ((x + 3)^2 / (x + 2)^2) := by rw [div_mul_div_comm]
      _ = _ := by
        rw [hr, ← hp, pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  refine ⟨hx, ?_⟩
  change lineRatio m x = _
  rw [lineRatio, hh, Real.pow_rpow_inv_natCast (sq_nonneg d) hm0]
  exact hr.symm

theorem lineRatio_deriv {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lineRatio m) (-2 * lineRatio m x / ((m : ℝ) * (x+2) * (x+3))) x := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2 := ((hasDerivAt_id' x).add_const (2 : ℝ)).pow 2
  have h3 := ((hasDerivAt_id' x).add_const (3 : ℝ)).pow 2
  have h := (h3.const_mul 4).div (h2.const_mul 3) (by dsimp; positivity)
  have hp : 0 < 4 * (x+3)^2 / (3 * (x+2)^2) := by positivity
  have hd := h.rpow_const (p := (m : ℝ)⁻¹) (Or.inl hp.ne')
  convert hd using 1 <;> try rfl
  simp only [lineRatio, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [Real.rpow_sub_one hp.ne']
  field_simp
  ring

def tipSpeed (m : ℕ) (x : ℝ) : ℝ :=
  2 * ((m : ℝ) - 1) * (x+2) * (x+3) / ((m : ℝ) * (2*x+5))

/-- The moving endpoint is a simple zero, including order two. -/
theorem lineRadicand_simple_tip {m : ℕ} (hm : 2 ≤ m) :
    0 < lineTip m ∧ lineRadicand m (lineTip m) = 0 ∧
    HasDerivAt (lineRadicand m) (-tipSpeed m (lineTip m)) (lineTip m) ∧
    0 < tipSpeed m (lineTip m) := by
  let x := lineTip m
  obtain ⟨hx, hc⟩ := lineTip_data hm
  change 0 < x at hx
  change lineRatio m x = (x + 3)^2 / (x + 2)^2 at hc
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have h0 : (x+3)^2 - lineRatio m x * (x+2)^2 = 0 := by
    rw [hc, div_mul_cancel₀ _ (by positivity : (x+2)^2 ≠ 0), sub_self]
  have hd := sub_pos.mpr (one_lt_lineRatio (by omega : 1 ≤ m) hx.le)
  refine ⟨hx, ?_, ?_, ?_⟩
  · change lineRadicand m x = 0
    rw [lineRadicand, h0, zero_div]
  · have h2 := ((hasDerivAt_id' x).add_const (2 : ℝ)).pow 2
    have h3 := ((hasDerivAt_id' x).add_const (3 : ℝ)).pow 2
    have h := lineRatio_deriv hm hx
    have hh := (h3.sub (h.mul h2)).div (h.sub_const 1) hd.ne'
    change HasDerivAt (lineRadicand m) (-tipSpeed m x) x
    convert hh using 1 <;> try rfl
    simp only [tipSpeed, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one]
    rw [h0]
    simp only [zero_mul, sub_zero]
    have hd' : lineRatio m x - 1 = (2*x+5)/(x+2)^2 := by
      rw [hc]
      field_simp
      ring
    rw [hd', hc]
    field_simp
    ring
  · change 0 < tipSpeed m x
    have hmp : 0 < (m : ℝ) - 1 := sub_pos.mpr hm'
    unfold tipSpeed
    positivity

/-- At small nonzero offsets the absolute radicand dominates a linear function. -/
theorem lineRadicand_near_tip {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, tipSpeed m (lineTip m) / 2 * |t| ≤
      |lineRadicand m (lineTip m + t)| := by
  obtain ⟨_, he, hd, hp⟩ := lineRadicand_simple_tip hm
  have ht := hd.tendsto_slope_zero
  filter_upwards [ht.eventually (gt_mem_nhds
    (show -tipSpeed m (lineTip m) < -(tipSpeed m (lineTip m) / 2) by linarith)),
    self_mem_nhdsWithin] with t hu hne
  change t ≠ 0 at hne
  change t⁻¹ * (lineRadicand m (lineTip m + t) - lineRadicand m (lineTip m)) <
    -(tipSpeed m (lineTip m) / 2) at hu
  rw [he, sub_zero, ← div_eq_inv_mul] at hu
  apply (le_div_iff₀ (abs_pos.mpr hne)).mp
  rw [← abs_div]
  exact le_trans (by linarith : tipSpeed m (lineTip m) / 2 ≤
    -(lineRadicand m (lineTip m + t) / t)) (neg_le_abs _)

/-- Exact area of the radial layer for the off-line disk. -/
theorem disk_layer_area (z : ℂ) {R e : ℝ} (he : 0 ≤ e) (hr : e ≤ R) :
    volume.real (ball z (R+e) \ ball z (R-e)) = 4 * Real.pi * R * e := by
  have hb (r : ℝ) (h : 0 ≤ r) : volume.real (ball z r) = Real.pi * r^2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal h, ENNReal.coe_toReal, NNReal.coe_real_pi]
    <;> ring
  rw [measureReal_sdiff (ball_subset_ball (by linarith : R-e ≤ R+e))
    measurableSet_ball measure_ball_lt_top.ne, hb _ (by linarith), hb _ (by linarith)]
  ring

/-- Numerical remainder after cancelling the common linear term. -/
theorem extrapolate_area {A Ah Ah2 c V h : ℝ}
    (h1 : |Ah - A - h * c| ≤ V * h ^ 2)
    (h2 : |Ah2 - A - h / 2 * c| ≤ V * (h / 2) ^ 2) :
    |2 * Ah2 - Ah - A| ≤ 3 / 2 * V * h ^ 2 := by
  obtain ⟨a,b⟩ := abs_le.mp h1
  obtain ⟨c,d⟩ := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform perturbations of a signed test can only change area in its thin band. -/
theorem area_error_of_band {D : Set ℂ} {F G : ℂ → ℝ} {ε K : ℝ}
    (hD : volume D ≠ ∞) (hclose : ∀ w ∈ D, |F w - G w| ≤ ε)
    (hband : volume.real {w ∈ D | |G w| ≤ ε} ≤ K * ε) :
    |volume.real {w ∈ D | F w < 0} - volume.real {w ∈ D | G w < 0}| ≤ K * ε := by
  let S := {w ∈ D | F w < 0}
  let T := {w ∈ D | G w < 0}
  let U := {w ∈ D | |G w| ≤ ε}
  have hu : U ⊆ D := fun _ hw => hw.1
  have hs : S ⊆ D := fun _ hw => hw.1
  have ht : T ⊆ D := fun _ hw => hw.1
  have hst : S ⊆ T ∪ U := by
    intro w hw
    by_cases h : G w < 0
    · exact Or.inl ⟨hw.1,h⟩
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hclose w hw.1)
    exact Or.inr ⟨hw.1,abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.2]⟩⟩
  have hts : T ⊆ S ∪ U := by
    intro w hw
    by_cases h : F w < 0
    · exact Or.inl ⟨hw.1,h⟩
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hclose w hw.1)
    exact Or.inr ⟨hw.1,abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.2]⟩⟩
  have h1 := (measureReal_mono (μ := volume) hst
    (ne_top_of_le_ne_top hD (measure_mono (Set.union_subset ht hu)))).trans
      (measureReal_union_le T U)
  have h2 := (measureReal_mono (μ := volume) hts
    (ne_top_of_le_ne_top hD (measure_mono (Set.union_subset hs hu)))).trans
      (measureReal_union_le S U)
  change volume.real U ≤ K * ε at hband
  change |volume.real S - volume.real T| ≤ K * ε
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At any one certified scale the midpoint separates the two cases. -/
theorem midpoint_test {A B lo hi E : ℝ} (herr : |A - B| ≤ E)
    (hgap : 2 * E < hi - lo) (hd : B ≤ lo ∨ hi ≤ B) :
    A < (lo + hi) / 2 ↔ B < hi := by
  obtain ⟨hl,hu⟩ := abs_le.mp herr
  rcases hd with h | h
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith

open Zeta23 Zeta23.ThmE TiltedPrimeOrdinate UnifiedPrimeOrdinate TwoPrimeMesh
theorem rh_iff_finite_spots (r h E : ℂ → ℝ)
    (cert : ∀ p : ℂ, 1 / 2 < p.re → p.re < 1 →
      |spotArea p (r p) (h p) - areaAtom p| ≤ E p ∧ E p < 6 * Real.pi) :
    RiemannHypothesis ↔ ∀ p : ℂ, 1 / 2 < p.re → p.re < 1 →
      spotArea p (r p) (h p) < 6 * Real.pi := by
  rw [rh_iff_areaAtom]
  refine forall_congr' fun p => imp_congr_right fun hl => imp_congr_right fun hu => ?_
  obtain ⟨he,hg⟩ := cert p hl hu
  have hd : areaAtom p ≤ 0 ∨ 12 * Real.pi ≤ areaAtom p := by
    rw [areaAtom_eq hl.le hu]
    split
    · rename_i hz
      right
      simpa only [hl.ne'] using off_profile_lower (zetaSeam.one_le_mult p hz)
    · exact Or.inl le_rfl
  have ht := midpoint_test he (by linarith : 2 * E p < 12 * Real.pi - 0) hd
  rw [show (0 + 12 * Real.pi) / 2 = 6 * Real.pi by ring] at ht
  exact ht.symm

private theorem profile_growth (l : Prop) [Decidable l] {m n : ℕ}
    (hm : 1 ≤ m) (hn : m < n) : profileArea l m < profileArea l n := by
  by_cases hl : l
  · simpa [hl] using line_profile_strict hm hn
  · simpa [hl] using off_profile_strict hm hn

theorem simple_iff_finite_spots (r h E : ℂ → ℝ)
    (cert : ∀ p : ℂ, 1 / 2 ≤ p.re → p.re < 1 →
      |spotArea p (r p) (h p) - areaAtom p| ≤ E p ∧
      2 * E p < profileArea (p.re = 1 / 2) 2 - profileArea (p.re = 1 / 2) 1) :
    Silent.SimpleZeros ↔ ∀ p : ℂ, 1 / 2 ≤ p.re → p.re < 1 →
      spotArea p (r p) (h p) <
        (profileArea (p.re = 1 / 2) 1 + profileArea (p.re = 1 / 2) 2) / 2 := by
  rw [simple_iff_areaAtom]
  refine forall_congr' fun p => imp_congr_right fun hl => imp_congr_right fun hu => ?_
  obtain ⟨he,hg⟩ := cert p hl hu
  symm
  apply midpoint_test he hg
  rw [areaAtom_eq hl hu]
  split
  · rename_i hz
    have hm := zetaSeam.one_le_mult p hz
    rcases hm.eq_or_lt with ht | ht
    · exact Or.inl (by rw [← ht])
    · right
      rcases (show 2 ≤ zeroMult p by omega).eq_or_lt with ht' | ht'
      · rw [← ht']
      · exact (profile_growth _ (by decide : 1 ≤ 2) ht').le
  · exact Or.inl ENNReal.toReal_nonneg

/-- Within the certified error budget the finite-scale test on a symmetric box
is equivalent to the arithmetic condition. -/
theorem signedBox_iff_finite {R b h E : ℝ} (hb : b < 1) (hc : ClearOuter R b)
    (herr : |volume.real (negativeSet R b h) / h^2 -
      ∑ s ∈ areaZeros R b, profileArea (s.re = 1 / 2) (zeroMult s)| ≤ E)
    (hE : E < profileArea True 2) :
    SignedBox R b ↔ volume.real (negativeSet R b h) / h^2 < profileArea True 2 := by
  constructor
  · intro hs
    rw [signedBox_iff hb, escapes_iff hb] at hs
    have hz (s : ℂ) (h : s ∈ areaZeros R b) :
        profileArea (s.re = 1 / 2) (zeroMult s) = 0 := by
      obtain ⟨hbox, hzero⟩ := mem_areaZeros.mp h
      obtain ⟨he,hm⟩ := hs s hbox hzero
      rw [le_antisymm hm (zetaSeam.one_le_mult s hzero)]
      simpa [he] using line_profile_one
    rw [Finset.sum_eq_zero hz, sub_zero] at herr
    exact ((le_abs_self _).trans herr).trans_lt hE
  · intro ha
    rw [signedBox_iff_limit_lt hb hc, (negative_area_limit hb hc).limUnder_eq]
    linarith [(abs_le.mp herr).1]

namespace FiniteScale
open scoped Pointwise

-- Same localization as TwoPrimeContourLimit, retaining the equality before passing to limits.
def areaRadius (s : ℂ) : ℝ := 24 * (zeroMult s : ℝ) + 2

def piece (R b h : ℝ) (s : ℂ) : Set ℂ :=
  negativeSet R b h ∩ closedBall s (areaRadius s * h)

def zoom (R b : ℝ) (s : ℂ) (h : ℝ) : Set ℂ :=
  (fun w : ℂ => s + h • w) ⁻¹' piece R b h s

private theorem zoom_real {R b h : ℝ} (hp : 0 < h) (s : ℂ) :
    volume.real (zoom R b s h) = volume.real (piece R b h s) / h ^ 2 := by
  rw [measureReal_def, measureReal_def]
  change (volume ((h • ·) ⁻¹' ((s + ·) ⁻¹' piece R b h s))).toReal = _
  rw [Measure.addHaar_preimage_smul volume hp.ne', measure_preimage_add,
    Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by positivity), mul_comm, div_eq_mul_inv]

private theorem apart (s t : ℂ) (hne : s ≠ t) (r : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, r * h + areaRadius t * h < dist s t := by
  have hc : ContinuousAt (fun h : ℝ => r * h + areaRadius t * h) 0 := by fun_prop
  exact mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds (by
    simpa using dist_pos.mpr hne)))


theorem area_split {R b : ℝ} (hb : b < 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, volume.real (negativeSet R b h) / h ^ 2 =
      ∑ s ∈ areaZeros R b, volume.real (zoom R b s h) := by
  classical
  have hd : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s ∈ areaZeros R b, ∀ t ∈ areaZeros R b,
      s ≠ t → areaRadius s * h + areaRadius t * h < dist s t := by
    refine (eventually_all_finset _).mpr fun s _ => (eventually_all_finset _).mpr fun t _ => ?_
    by_cases he : s = t
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    exact (apart s t he (areaRadius s)).mono fun _ hh _ => hh
  filter_upwards [hd, strip_locate (R := R) hb, negative_measurable (R := R) hb,
    self_mem_nhdsWithin]
    with h ha hf hm hp
  have he : negativeSet R b h = ⋃ s ∈ areaZeros R b, piece R b h s := by
    ext z
    rw [Set.mem_iUnion₂]
    constructor
    · intro hz
      obtain ⟨s,hs,hzs,_,hr⟩ := hf z hz.1 hz.2.le
      exact ⟨s,mem_areaZeros.mpr ⟨hs,hzs⟩, hz, by
        rw [mem_closedBall,dist_eq_norm]; exact hr⟩
    · rintro ⟨s,_,hz⟩
      exact hz.1
  have hd' : (areaZeros R b : Set ℂ).PairwiseDisjoint (piece R b h) := by
    intro s hs t ht hne
    apply Set.disjoint_left.mpr
    intro z hzs hzt
    apply (ha s hs t ht hne).not_ge
    apply (dist_triangle s z t).trans
    rw [dist_comm s]
    exact add_le_add (mem_closedBall.mp hzs.2) (mem_closedBall.mp hzt.2)
  have hfin (s : ℂ) (_ : s ∈ areaZeros R b) : volume (piece R b h s) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_closedBall_lt_top)
  rw [he, measureReal_biUnion_finset hd' (fun _ _ => hm.inter measurableSet_closedBall) hfin,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => (zoom_real hp s).symm

/-- Quantitative transfer. The analytic inputs are uniform error of the
normalized germ and linear control of the limiting profile band. -/
theorem negative_area_rate_of_bands {R b : ℝ} (hb : b < 1) (B K : ℂ → ℝ)
    (cert : ∀ s ∈ areaZeros R b, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ (D : Set ℂ) (F : ℂ → ℝ), volume D ≠ ∞ ∧
        zoom R b s h = {w ∈ D | F w < 0} ∧
        profileRegion (s.re = 1 / 2) (zeroMult s) =
          {w ∈ D | areaProfile (s.re = 1 / 2) (zeroMult s) w < 0} ∧
        (∀ w ∈ D, |F w - areaProfile (s.re = 1 / 2) (zeroMult s) w| ≤ B s * h) ∧
        volume.real {w ∈ D | |areaProfile (s.re = 1 / 2) (zeroMult s) w| ≤ B s * h} ≤
          K s * (B s * h)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, |volume.real (negativeSet R b h) / h ^ 2 -
      ∑ s ∈ areaZeros R b, profileArea (s.re = 1 / 2) (zeroMult s)| ≤
      (∑ s ∈ areaZeros R b, K s * B s) * h := by
  filter_upwards [area_split (R := R) hb, (eventually_all_finset _).mpr cert] with h hs ht
  rw [hs, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro s hmem
  obtain ⟨D,F,hD,hz,hp,hc,hbnd⟩ := ht s hmem
  rw [hz, profileArea, hp, mul_assoc (K s)]
  exact area_error_of_band hD hc hbnd

end FiniteScale

run_cmd do
  for decl in [``lineTip_data,
      ``lineRatio_deriv,
      ``lineRadicand_simple_tip,
      ``midpoint_test,
      ``rh_iff_finite_spots,
      ``simple_iff_finite_spots,
      ``area_error_of_band,
      ``extrapolate_area,
      ``disk_layer_area,
      ``signedBox_iff_finite,
      ``lineRadicand_near_tip,
      ``FiniteScale.area_split,
      ``FiniteScale.negative_area_rate_of_bands] do
    for ax in (← Lean.collectAxioms decl) do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {ax}"

end RiemannResearch.Analysis.TwoPrimeContour
