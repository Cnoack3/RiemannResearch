import RiemannResearch.Analysis.SignedMellinContourCurvature
import RiemannResearch.Analysis.CoshTaylorRemainder
import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed prime passage difference at a prescribed zeta ordinate

Both arrays use the same prime-cosine rows at the supplied ordinate. One common
row increment comes from the inclusive signed Landau contour, the other from
its decoded unmarked phases. The strip contracts from the left as the array
grows. At its upper edge all occurrences, including reflected ties, are kept.

The normalized difference converges to the quadratic horizontal energy of the
entire height fiber. A vanishing subsequence for every anchor is equivalent to
RH. Neither zero marks nor a limiting random field enter either row increment.

Source: the Proof Desk fixed-zero passage question (December 2026). The common
row increment and the signed contour curvature are reused from the imported
modules. The Airy scaling convention is that of Dauvergne--Ortmann--Virág,
Theorem 1.3, https://arxiv.org/abs/1812.00309. No Airy limit is used.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.FixedZeroContourPassage
open ActualZeroOrdinate PrimePhasePassage PrimeCountingWindow
open LowFrequencyMellinPrimeDetector ZeroOrdinate

/-- The same positive parameter serves as strip width and Mellin frequency. -/
def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private theorem width_tendsto : Tendsto width atTop (𝓝 0) := by
  have hge (n : ℕ) : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h

private theorem width_punctured : Tendsto width atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨width_tendsto, Eventually.of_forall (fun n => (width_pos n).ne')⟩

private def edgeScale (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1/6 : ℝ)

/-- Centered height at the origin of the prime-row passage with normalized tilt v.
There are n+1 rows, so the construction also makes sense at index zero. -/
def edgeHeight (n : ℕ) (t v : ℝ) : ℝ :=
  edgeScale n * (passage (fun (i : Fin (n+1)) x =>
    primeRow ((n+1)^3) t i.val x + v / edgeScale n * x) 0 1 - 2 * Real.sqrt (n+1))

private theorem edgeHeight_sub (n : ℕ) (t x y : ℝ) :
    edgeHeight n t x - edgeHeight n t y = x-y := by
  let w (i : Fin (n+1)) := primeRow ((n+1)^3) t i.val
  have hw (i : Fin (n+1)) : Continuous (w i) := by unfold w primeRow; fun_prop
  have hshift (v : ℝ) : passage (fun i s => w i s + v / edgeScale n * s) 0 1 =
      passage w 0 1 + v / edgeScale n := by
    simpa only [mul_one, mul_zero, sub_zero] using
      passage_add_common (Nat.zero_lt_succ n) w hw (fun s => v / edgeScale n * s)
        (by fun_prop) 0 1
  have hs : edgeScale n ≠ 0 := by unfold edgeScale; positivity
  unfold edgeHeight
  change edgeScale n * (passage (fun i s => w i s + x / edgeScale n * s) 0 1 - _) -
    edgeScale n * (passage (fun i s => w i s + y / edgeScale n * s) 0 1 - _) = _
  rw [hshift x,hshift y]
  field_simp [hs]
  ring

/-- Twice the real strip reading divided by the squared frequency. -/
def stripReading (P : ℝ → ℝ → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  2 * ((P t (width n)).re - (P (t-width n) (width n)).re) / (width n)^2

/-- Both coefficients are read from primes using the ordinate alone. -/
def difference (n : ℕ) (ρ : ℂ) : ℝ :=
  edgeHeight n ρ.im (stripReading (markedPrimePrefix 1) n ρ.im) -
  edgeHeight n ρ.im (stripReading (decodedPhaseSum 1) n ρ.im)

/-- The unamplified contour difference in the same half-open strip. -/
def stripResidual (n : ℕ) (t : ℝ) : ℝ :=
  ((markedPrimePrefix 1 t (width n)).re - (markedPrimePrefix 1 (t-width n) (width n)).re) -
  ((decodedPhaseSum 1 t (width n)).re - (decodedPhaseSum 1 (t-width n) (width n)).re)

theorem stripResidual_eq (n : ℕ) (ρ : ℂ) :
    stripResidual n ρ.im = (width n)^2 / 2 * difference n ρ := by
  rw [difference,edgeHeight_sub]
  unfold stripReading stripResidual
  field_simp [(width_pos n).ne']

def window (n : ℕ) (t : ℝ) : Finset ℂ := cutoff t \ cutoff (t - width n)

def fiber (t : ℝ) : Finset ℂ := (cutoff t).filter (fun z => z.im = t)

def mass (z : ℂ) : ℝ := (zeroMult z : ℝ) * (z.re - 1 / 2)^2

def energy (t : ℝ) : ℝ := ∑ z ∈ fiber t, mass z

def term (u : ℝ) (z : ℂ) : ℝ :=
  (zeroMult z : ℝ) * Real.cos (u*z.im) * (2*((Real.cosh (u*(z.re-1 / 2))-1)/u^2))

private theorem prefix_expansion (t u : ℝ) :
    2 * ((markedPrimePrefix 1 t u).re - (decodedPhaseSum 1 t u).re) / u^2 =
      ∑ z ∈ cutoff t, term u z := by
  have hb := ActualZeroReciprocalConstant.cutoff_one_empty
  have hr : (markedPrimePrefix 1 t u - decodedPhaseSum 1 t u).re =
      realSum t (fun z => Real.cos (u*z.im) * (Real.cosh (u*(z.re-1 / 2))-1)) := by
    classical
    rw [markedPrimePrefix_eq_landauSum (by norm_num) hb, decodedPhaseSum_eq (by norm_num) hb,
      exact_signed_correction, sub_sub_cancel, coshCorrection, sum_eq_copies, realSum_eq_copies,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.sub_im, Complex.ofReal_im, Complex.one_im, sub_self, mul_zero, sub_zero]
    simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [← Complex.sub_re, hr, realSum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  unfold term
  ring

/-- Exact for every n, including both endpoint conventions and multiplicity. -/
theorem difference_eq_window (n : ℕ) (ρ : ℂ) :
    difference n ρ = ∑ z ∈ window n ρ.im, term (width n) z := by
  rw [difference, edgeHeight_sub, stripReading, stripReading]
  let t := ρ.im
  let u := width n
  have hs : cutoff (t-u) ⊆ cutoff t :=
    ActualZeroCoshMass.cutoff_subset_of_le (by dsimp [u]; linarith [width_pos n])
  calc
    _ = 2 * ((markedPrimePrefix 1 t u).re - (decodedPhaseSum 1 t u).re) / u^2 -
        2 * ((markedPrimePrefix 1 (t-u) u).re - (decodedPhaseSum 1 (t-u) u).re) / u^2 := by
      dsimp [t,u]; ring
    _ = _ := by
      rw [prefix_expansion,prefix_expansion]
      exact (Finset.sum_sdiff_eq_sub (f := term u) hs).symm

/-- The fixed ordinate is retained even when several complex zeros share it. -/
theorem eventually_window_eq_fiber (t : ℝ) : ∀ᶠ n : ℕ in atTop, window n t = fiber t := by
  classical
  have hsep : ∀ᶠ n : ℕ in atTop, ∀ z ∈ cutoff t, z.im < t → z.im ≤ t-width n := by
    apply (Finset.eventually_all (cutoff t)).mpr
    intro z _
    by_cases hzt : z.im < t
    · have hd : 0 < t-z.im := by linarith
      filter_upwards [width_tendsto.eventually_lt_const hd] with n hn _
      linarith
    · exact Eventually.of_forall (fun _ h => (hzt h).elim)
  filter_upwards [hsep] with n hn
  ext z
  rw [window, Finset.mem_sdiff, fiber, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hnot⟩
    obtain ⟨hzeta,hp,hle⟩ := mem_cutoff.mp hz
    refine ⟨hz,?_⟩
    by_contra hne
    exact hnot (mem_cutoff.mpr ⟨hzeta,hp,hn z hz (lt_of_le_of_ne hle hne)⟩)
  · rintro ⟨hz, he⟩
    refine ⟨hz,?_⟩
    intro hm
    have hle := (mem_cutoff.mp hm).2.2
    linarith [width_pos n]

/-- The positive fourth-order Taylor tail at unit comparison frequency. -/
def tailCost (t : ℝ) : ℝ :=
  ∑ z ∈ fiber t, (zeroMult z : ℝ) * (2 * Real.coshTaylorRemainder 1 (z.re-1 / 2))

private def scaledTail (u : ℝ) (z : ℂ) : ℝ :=
  (zeroMult z : ℝ) * (2 * Real.coshTaylorRemainder 1 (u*(z.re-1 / 2)) / u^2)

private theorem taylor_one (x : ℝ) :
    Real.coshTaylorRemainder 1 x = Real.cosh x - 1 - x^2 / 2 := by
  norm_num [Real.coshTaylorRemainder,Real.coshTaylorHead,Real.coshTaylorTerm,
    Finset.sum_range_succ,Nat.factorial]
  ring

private theorem term_eq_taylor {u : ℝ} (hu : u ≠ 0) (z : ℂ) :
    term u z = Real.cos (u*z.im) * (mass z + scaledTail u z) := by
  unfold term mass scaledTail
  rw [taylor_one]
  field_simp [hu]
  ring

private theorem scaledTail_bound {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) (z : ℂ) :
    scaledTail u z ≤ u^2 * ((zeroMult z : ℝ) * (2 * Real.coshTaylorRemainder 1 (z.re-1 / 2))) := by
  have hr : Real.coshTaylorRemainder 1 (u*(z.re-1 / 2)) ≤
      u^4 * Real.coshTaylorRemainder 1 (z.re-1 / 2) :=
    Real.coshTaylorRemainder_mul_le 1 u (z.re-1 / 2) hu.le h1
  calc
    _ ≤ (zeroMult z : ℝ) * (2 * (u^4 * Real.coshTaylorRemainder 1 (z.re-1 / 2)) / u^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr (by norm_num)) (sq_nonneg u)) (Nat.cast_nonneg _)
    _ = _ := by field_simp [hu.ne']

/-- Once the anchored ordinate is isolated, its common phase persists and
the error after removing the horizontal quadratic energy is O(width²).
Before multiplying by 2/width² this is a fourth-order bound. -/
theorem eventually_phase_error_bound (ρ : ℂ) :
    ∀ᶠ n : ℕ in atTop, |difference n ρ - Real.cos (width n * ρ.im) * energy ρ.im| ≤
      (width n)^2 * tailCost ρ.im := by
  classical
  filter_upwards [eventually_window_eq_fiber ρ.im] with n hn
  let u := width n
  have hu : 0 < u := width_pos n
  have h1 : u ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let S := ∑ z ∈ fiber ρ.im, scaledTail u z
  have hs : 0 ≤ S := Finset.sum_nonneg (fun z _ =>
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num)
      (Real.coshTaylorRemainder_nonneg 1 _)) (sq_nonneg _)))
  have hcost : S ≤ u^2 * tailCost ρ.im := by
    rw [tailCost,Finset.mul_sum]
    exact Finset.sum_le_sum (fun z _ => scaledTail_bound hu h1 z)
  have he : difference n ρ = Real.cos (u*ρ.im) * (energy ρ.im + S) := by
    rw [difference_eq_window,hn]
    dsimp only [energy,S]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    exact (term_eq_taylor hu.ne' z).trans (by rw [(Finset.mem_filter.mp hz).2])
  change |difference n ρ - Real.cos (u*ρ.im) * energy ρ.im| ≤ _
  rw [he,mul_add,add_sub_cancel_left,abs_mul,abs_of_nonneg hs]
  have hc : |Real.cos (u*ρ.im)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  exact (mul_le_of_le_one_left hs hc).trans hcost

private theorem term_limit (z : ℂ) : Tendsto (fun n => term (width n) z) atTop (𝓝 (mass z)) := by
  have hm : Tendsto (fun n : ℕ => width n * z.im) atTop (𝓝 0) := by
    simpa only [zero_mul] using width_tendsto.mul_const z.im
  have hc : Tendsto (fun n : ℕ => Real.cos (width n * z.im)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using
      (Real.continuous_cos.tendsto (0 : ℝ)).comp hm
  have hh : Tendsto (fun n => (Real.cosh (width n * (z.re - 1 / 2)) - 1) / (width n)^2)
      atTop (𝓝 ((z.re - 1 / 2)^2 / 2)) := by
    simpa only [Function.comp_def] using
      (tendsto_normalized_cosh_sub_one (z.re - 1 / 2)).comp width_punctured
  have hv : (zeroMult z : ℝ) * 1 * (2 * ((z.re - 1 / 2)^2 / 2)) = mass z := by
    unfold mass
    ring
  rw [← hv]
  exact (hc.const_mul (zeroMult z : ℝ)).mul (hh.const_mul 2)

/-- The full sequence resolves exactly the mark energy at the anchored height. -/
theorem difference_tendsto_energy (ρ : ℂ) :
    Tendsto (fun n => difference n ρ) atTop (𝓝 (energy ρ.im)) := by
  apply (tendsto_finsetSum (fiber ρ.im) (fun z _ => term_limit z)).congr'
  filter_upwards [eventually_window_eq_fiber ρ.im] with n hn
  rw [difference_eq_window, hn]

/-- The raw signed contour difference really does tend to zero at every anchor. -/
theorem stripResidual_tendsto_zero (ρ : ℂ) :
    Tendsto (fun n => stripResidual n ρ.im) atTop (𝓝 0) := by
  simpa [stripResidual_eq] using
    ((width_tendsto.pow 2).div_const 2).mul (difference_tendsto_energy ρ)

/-- Its surviving quadratic coefficient, including the error on this very sequence. -/
theorem stripResidual_quadratic_remainder (ρ : ℂ) :
    Tendsto (fun n => (stripResidual n ρ.im - (width n)^2 / 2 * energy ρ.im) / (width n)^2)
      atTop (𝓝 0) := by
  have h := ((difference_tendsto_energy ρ).sub_const (energy ρ.im)).div_const 2
  simp only [sub_self,zero_div] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change (difference n ρ - energy ρ.im) / 2 =
    (stripResidual n ρ.im - (width n)^2 / 2 * energy ρ.im) / (width n)^2
  rw [stripResidual_eq n ρ]
  field_simp [(width_pos n).ne'] <;> ring

private theorem mass_nonneg (z : ℂ) : 0 ≤ mass z :=
  mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem self_mem_fiber {ρ : ℂ} (hz : IsNontrivialZero ρ) (hp : 0 < ρ.im) :
    ρ ∈ fiber ρ.im := Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz,hp,le_rfl⟩,rfl⟩

theorem energy_zero_iff (t : ℝ) : energy t = 0 ↔ ∀ z ∈ fiber t, z.re = 1 / 2 := by
  constructor
  · intro he z hz
    have hle : mass z ≤ energy t := Finset.single_le_sum (fun q _ => mass_nonneg q) hz
    have ho : 0 < (zeroMult z : ℝ) :=
      Nat.cast_pos.mpr (multiplicity_pos (Finset.mem_filter.mp hz).1)
    by_contra hne
    have hpos : 0 < mass z := mul_pos ho (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · intro h
    exact Finset.sum_eq_zero (fun z hz => by simp [mass,h z hz])

theorem eventually_zero_of_critical_fiber (ρ : ℂ) (h : ∀ z ∈ fiber ρ.im, z.re = 1 / 2) :
    ∀ᶠ n : ℕ in atTop, difference n ρ = 0 := by
  filter_upwards [eventually_window_eq_fiber ρ.im] with n hn
  rw [difference_eq_window, hn]
  exact Finset.sum_eq_zero (fun z hz => by simp [term,h z hz])

/-- A height with at most one distinct complex zero has exact eventual cancellation,
regardless of analytic multiplicity. Reflection stays in the same height fiber. -/
theorem eventually_zero_of_fiber_card_le_one (ρ : ℂ) (hs : (fiber ρ.im).card ≤ 1) :
    ∀ᶠ n : ℕ in atTop, difference n ρ = 0 := by
  apply eventually_zero_of_critical_fiber
  intro z hz
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hz
  have href : reflect z ∈ fiber ρ.im := Finset.mem_filter.mpr
    ⟨reflect_mem hm,(reflect_im z).trans ht⟩
  have he := congrArg Complex.re (Finset.card_le_one.mp hs z hz (reflect z) href)
  rw [reflect_re] at he
  linarith

/-- Reflection doubles the mass witness of an off-line anchor. -/
theorem twice_anchor_mass_le_energy {ρ : ℂ} (hz : IsNontrivialZero ρ) (hp : 0 < ρ.im) :
    2 * mass ρ ≤ energy ρ.im := by
  classical
  by_cases hc : ρ.re = 1/2
  · have he : 0 ≤ energy ρ.im := Finset.sum_nonneg (fun z _ => mass_nonneg z)
    simpa [mass,hc] using he
  have hm := self_mem_fiber hz hp
  have refl : reflect ρ ∈ fiber ρ.im := Finset.mem_filter.mpr
    ⟨reflect_mem (Finset.mem_filter.mp hm).1, reflect_im ρ⟩
  have hne : ρ ≠ reflect ρ := by
    intro he
    have hh := congrArg Complex.re he
    rw [reflect_re] at hh
    exact hc (by linarith)
  have hsub : ({ρ,reflect ρ} : Finset ℂ) ⊆ fiber ρ.im := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hm,refl⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=mass) hsub (fun z _ _ => mass_nonneg z)
  rw [Finset.sum_pair hne] at hsum
  have hmass : mass (reflect ρ) = mass ρ := by
    rw [mass,mass,zetaSeam.mult_reflect ρ hz,reflect_re]
    ring
  rw [hmass] at hsum
  simpa only [two_mul,energy] using hsum

/-- Take cρ equal to the positive analytic order. The lower bound then needs no
error at all once the strip is sufficiently thin. -/
theorem eventually_anchor_lower {ρ : ℂ} (hz : IsNontrivialZero ρ) (hp : 0 < ρ.im) :
    ∀ᶠ n : ℕ in atTop, (zeroMult ρ : ℝ) * (ρ.re-1 / 2)^2 ≤ difference n ρ := by
  have h := twice_anchor_mass_le_energy hz hp
  by_cases he : energy ρ.im = 0
  · have hm : mass ρ = 0 := by linarith [mass_nonneg ρ]
    filter_upwards [eventually_zero_of_critical_fiber ρ ((energy_zero_iff _).mp he)] with n hn
    change mass ρ ≤ _
    rw [hn,hm]
  · have hpE : 0 < energy ρ.im := lt_of_le_of_ne
      (Finset.sum_nonneg (fun z _ => mass_nonneg z)) (Ne.symm he)
    have hlt : mass ρ < energy ρ.im := by linarith
    exact ((difference_tendsto_energy ρ).eventually_const_lt hlt).mono (fun _ h' => h'.le)

/-- Decay on any one unbounded subsequence is already equivalent to the
criticality of every complex zero at this ordinate. -/
theorem vanishing_subsequence_iff (ρ : ℂ) :
    (∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun j => difference (k j) ρ) atTop (𝓝 0)) ↔
      ∀ z ∈ fiber ρ.im, z.re = 1 / 2 := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact (energy_zero_iff _).mp (tendsto_nhds_unique ((difference_tendsto_energy ρ).comp hk) h)
  · intro h
    refine ⟨id,tendsto_id,?_⟩
    simpa only [id_eq, (energy_zero_iff _).mpr h] using difference_tendsto_energy ρ

/-- A genuine unconditional zero difference on the prime-certified prefix. -/
theorem difference_zero_through_certified_height (n : ℕ) (ρ : ℂ) (h : ρ.im ≤ 1007 / 50) :
    difference n ρ = 0 := by
  rw [difference_eq_window]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hv,hp,hle⟩ := mem_cutoff.mp (Finset.mem_sdiff.mp hz).1
  have hcrit : z.re = 1 / 2 := by
    apply (XiEvenGridZeroWindow.simple_critical_through_1007_div_50 ⟨z,hv⟩ ?_).2
    change |z.im| ≤ 1007/50
    rw [abs_of_pos hp]
    exact hle.trans h
  simp [term,hcrit]

theorem all_anchor_decay_iff_RH :
    (∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im →
      ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun j => difference (k j) ρ) atTop (𝓝 0)) ↔
      RiemannHypothesis := by
  have hall : (∀ T : ℝ, ∀ z ∈ cutoff T, z.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  constructor
  · intro h
    apply hall.mp
    intro T ρ hρ
    obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hρ
    exact (vanishing_subsequence_iff ρ).mp (h ρ hz hp) ρ (self_mem_fiber hz hp)
  · intro h ρ _ _
    apply (vanishing_subsequence_iff ρ).mpr
    intro z hz
    exact hall.mpr h ρ.im z (Finset.mem_filter.mp hz).1

/-- Fold a lower-half-plane anchor by conjugation before reading the positive-height
contour. The two row arrays still use only the absolute ordinate. -/
def upperRepresentative (ρ : ℂ) : ℂ :=
  if 0 ≤ ρ.im then ρ else conj ρ

private theorem upper_re (ρ : ℂ) : (upperRepresentative ρ).re = ρ.re := by
  unfold upperRepresentative
  split <;> simp

private theorem upper_im (ρ : ℂ) : (upperRepresentative ρ).im = |ρ.im| := by
  unfold upperRepresentative
  split
  next h => exact (abs_of_nonneg h).symm
  next h => simp only [Complex.conj_im, abs_of_neg (lt_of_not_ge h)]

private theorem upper_is_zero {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    IsNontrivialZero (upperRepresentative ρ) := by
  unfold upperRepresentative
  split
  · exact hz
  · refine ⟨?_,hz.2.1,hz.2.2⟩
    rw [_root_.riemannZeta_conj,hz.1,map_zero]

private theorem upper_im_pos {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    0 < (upperRepresentative ρ).im := by
  rw [upper_im,abs_pos]
  intro h
  have he : ρ = (ρ.re : ℂ) := by apply Complex.ext <;> simp [h]
  exact RiemannResearch.RH.riemannZeta_ofReal_ne_zero ρ.re hz.2.1 hz.2.2.ne
    ((congrArg riemannZeta he).symm.trans hz.1)

/-- Passage statistic for every nontrivial zero, with either sign of the ordinate. -/
def twoSidedDifference (n : ℕ) (ρ : ℂ) : ℝ := difference n (upperRepresentative ρ)

theorem twoSided_limit (ρ : ℂ) :
    Tendsto (fun n => twoSidedDifference n ρ) atTop (𝓝 (energy |ρ.im|)) := by
  simpa only [twoSidedDifference,upper_im] using difference_tendsto_energy (upperRepresentative ρ)

/-- One and the same positive constant works at every nontrivial zero, without
requiring either an ordinate sign or a uniform threshold in n. -/
theorem eventually_unit_lower_at_every_zero {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    ∀ᶠ n : ℕ in atTop, (ρ.re-1/2)^2 ≤ twoSidedDifference n ρ := by
  have h := upper_is_zero hz
  have hp := upper_im_pos hz
  have hmult : (1 : ℝ) ≤ (zeroMult (upperRepresentative ρ) : ℝ) := by
    exact_mod_cast multiplicity_pos (mem_cutoff.mpr ⟨h,hp,le_rfl⟩)
  filter_upwards [eventually_anchor_lower h hp] with n hn
  rw [upper_re] at hn
  exact (le_mul_of_one_le_left (sq_nonneg _) hmult).trans hn

theorem twoSided_vanishing_subsequence_iff (ρ : ℂ) :
    (∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun j => twoSidedDifference (k j) ρ)
      atTop (𝓝 0)) ↔ ∀ z ∈ fiber |ρ.im|, z.re = 1/2 := by
  simpa only [twoSidedDifference,upper_im] using vanishing_subsequence_iff (upperRepresentative ρ)

theorem all_zero_decay_iff_RH :
    (∀ ρ : ℂ, IsNontrivialZero ρ →
      ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun j => twoSidedDifference (k j) ρ)
        atTop (𝓝 0)) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply all_anchor_decay_iff_RH.mp
    intro ρ hρ hp
    simpa only [twoSidedDifference,upperRepresentative,if_pos hp.le] using h ρ hρ
  · intro h ρ hρ
    exact all_anchor_decay_iff_RH.mpr h (upperRepresentative ρ) (upper_is_zero hρ) (upper_im_pos hρ)


/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.difference_eq_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference_eq_window

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.eventually_phase_error_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_phase_error_bound

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.difference_tendsto_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference_tendsto_energy

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.stripResidual_tendsto_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripResidual_tendsto_zero

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.stripResidual_quadratic_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripResidual_quadratic_remainder

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.eventually_zero_of_fiber_card_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_zero_of_fiber_card_le_one

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.twice_anchor_mass_le_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twice_anchor_mass_le_energy

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.eventually_anchor_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_anchor_lower

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.vanishing_subsequence_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vanishing_subsequence_iff

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.difference_zero_through_certified_height' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference_zero_through_certified_height

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.all_anchor_decay_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_anchor_decay_iff_RH

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.twoSided_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoSided_limit

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.eventually_unit_lower_at_every_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_unit_lower_at_every_zero

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.twoSided_vanishing_subsequence_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoSided_vanishing_subsequence_iff

/-- info: 'RiemannResearch.Analysis.FixedZeroContourPassage.all_zero_decay_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_zero_decay_iff_RH

end RiemannResearch.Analysis.FixedZeroContourPassage
