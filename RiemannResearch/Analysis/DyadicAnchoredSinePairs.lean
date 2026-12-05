/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second factorial sine law seen from a dyadic zero occurrence

Fix the first label in (T,2T], translate it to zero, and delete precisely that
label. The partner ranges over the same block. We divide by the number of
anchors. All the other labels at the anchor height remain. Symmetric compact
tests of the resulting signed gap coordinate are sufficient by exchange of
labels. The order-two sine assumption below is a hypothesis on actual zeros.

Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441, Theorem 2(i)
and §5.2 motivate the sine determinant and the distinction between physical
and occurrence sampling. Goldston, Lee, Schettler and Suriajaya,
https://doi.org/10.1112/mtk.70127, §§5–8 supply the count terminology and
reflection argument. The input here includes distinct-label pairs at gap zero.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicAnchoredSinePairs
open ActualZeroOrdinate MontgomeryPositiveGap

/-- Distinct roots in the dyadic block. Each subsequent sum uses their analytic orders. -/
def block (T : ℝ) : Finset ℂ := cutoff (2*T) \ cutoff T

/-- Count of occurrence labels over a set of roots. -/
def mass (S : Finset ℂ) : ℝ := ∑ z ∈ S, (zeroMult z : ℝ)

/-- The inner sum is taken relative to the outer anchor. -/
def pairSum (S U : Finset ℂ) (K : ℝ → ℝ) : ℝ :=
  ∑ z ∈ S, ∑ w ∈ U, (zeroMult z : ℝ) * zeroMult w * K (w.im-z.im)

@[simp] theorem mass_cutoff (T : ℝ) : mass (cutoff T) = (Ncount 0 T : ℝ) := by
  simp [mass,count_eq_sum]

theorem subcut {s t : ℝ} (h : s ≤ t) : cutoff s ⊆ cutoff t := by
  intro z hz
  obtain ⟨hz, hp, hs⟩ := mem_cutoff.mp hz
  exact mem_cutoff.mpr ⟨hz,hp,hs.trans h⟩

theorem mass_sdiff {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    mass (cutoff t \ cutoff s) = (Ncount s t : ℝ) := by
  have h := Finset.sum_sdiff (f := fun z : ℂ => (zeroMult z : ℝ)) (subcut hst)
  change mass _ + mass (cutoff s) = mass (cutoff t) at h
  rw [mass_cutoff, mass_cutoff, Ncount_add hs hst, Nat.cast_add] at h
  linarith only [h]

theorem block_mass {T : ℝ} (ht : 0 ≤ T) :
    mass (block T) = (Ncount T (2*T) : ℝ) :=
  mass_sdiff ht (by linarith)

theorem anchor_intensity_one :
    Tendsto (fun T : ℝ => mass (block T) / (T * unfoldingScale T)) atTop (𝓝 1) := by
  have h := DyadicZeroWasserstein.dyadic_mass_limit.mul_const (2*Real.pi)
  rw [show (1/(2*Real.pi))*(2*Real.pi)=(1:ℝ) by field_simp [Real.pi_ne_zero]] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [block_mass hT]
  simp only [DyadicZeroWasserstein.mass,unfoldingScale,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem scale_pos {T : ℝ} (ht : 1 < T) : 0 < unfoldingScale T :=
  div_pos (Real.log_pos ht) (by positivity)

theorem scale_grow : Tendsto unfoldingScale atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2*Real.pi)

theorem block_mass_pos : ∀ᶠ T : ℝ in atTop, 0 < mass (block T) := by
  filter_upwards [anchor_intensity_one.eventually_const_lt zero_lt_one, eventually_gt_atTop (1:ℝ)]
    with T h ht
  exact (div_pos_iff_of_pos_right (mul_pos (zero_lt_one.trans ht) (scale_pos ht))).mp h

/-- Anchor uniformly by occurrence and remove its self-pair. The argument of f is signed. -/
def anchoredTest (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (pairSum (block T) (block T) (fun d => f (unfoldingScale T * d)) -
    mass (block T) * f 0) / mass (block T)

/-- The occurrence label includes the copy index of its root. -/
abbrev Label (S : Finset ℂ) := (z : ↥S) × Fin (zeroMult z.1)

private theorem label_sum (S : Finset ℂ) (f : ℂ → ℝ) :
    (∑ z ∈ S, (zeroMult z:ℝ)*f z) = ∑ i : Label S, f i.1.1 := by
  classical
  simp [Label, Fintype.sum_sigma, nsmul_eq_mul,
    ← Finset.sum_attach S (fun z => (zeroMult z:ℝ)*f z)]

theorem label_card (S : Finset ℂ) : (Fintype.card (Label S):ℝ) = mass S := by
  simpa [mass] using (label_sum S (fun _ => 1)).symm

/-- Uniform-label interpretation of the reduced pair functional.
At a multiple root the remaining copies are present in the inner sum. -/
theorem anchoredTest_eq_uniform_labels (T : ℝ) (f : ℝ → ℝ) :
    anchoredTest T f = (∑ i : Label (block T), ∑ j ∈ Finset.univ.erase i,
      f (unfoldingScale T*(j.1.1.im-i.1.1.im))) / (Fintype.card (Label (block T)):ℝ) := by
  classical
  let S := block T
  let k := fun z y : ℂ => f (unfoldingScale T*(y.im-z.im))
  have hs : pairSum S S (fun d => f (unfoldingScale T*d)) =
      ∑ i : Label S, ∑ j : Label S, k i.1.1 j.1.1 := by
    unfold pairSum
    simp only [mul_assoc,← Finset.mul_sum]
    change (∑ z ∈ S, (zeroMult z:ℝ) * (∑ y ∈ S, (zeroMult y:ℝ)*k z y)) = _
    rw [label_sum]
    simp_rw [label_sum]
  have he (i : Label S) : (∑ j : Label S, k i.1.1 j.1.1) =
      (∑ j ∈ Finset.univ.erase i, k i.1.1 j.1.1) + f 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [k]
  rw [anchoredTest,hs]
  simp only [he,Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,label_card]
  dsimp only [S,k]
  rw [add_sub_cancel_right]

/-- The unit-intensity reduced Palm intensity equals the two-point determinant at (0,u). -/
def sineDensity (u : ℝ) : ℝ := 1 - Real.sinc (Real.pi*u)^2

theorem anchored_determinant (u : ℝ) :
    Matrix.det !![(1:ℝ), Real.sinc (Real.pi*(0-u)); Real.sinc (Real.pi*(u-0)), 1] =
      sineDensity u := by
  simp [Matrix.det_fin_two,sineDensity,pow_two]

/-- The even continuous compact tests of the anchored second factorial law.
An even test is specified by its profile on the nonnegative half-line. -/
def DyadicGUE2 : Prop :=
  ∀ (f : ℝ → ℝ) (b : ℝ), Continuous f → 0 < b → (∀ u, b ≤ u → f u = 0) →
    Tendsto (fun T => anchoredTest T (fun d => f |d|)) atTop
      (𝓝 (2 * ∫ u in (0:ℝ)..b, f u * sineDensity u))

/-- Strict forward neighbors, with both labels in the dyadic block. -/
def forwardMean (T q : ℝ) : ℝ :=
  anchoredTest T (fun d => if 0 < d ∧ d ≤ q then 1 else 0)

/-- Other occurrence labels at the anchor's own height. -/
def tieMean (T : ℝ) : ℝ := anchoredTest T (fun d => if d = 0 then 1 else 0)

def box (q d : ℝ) : ℝ := if |d| ≤ q then 1 else 0

def boxMean (T q : ℝ) : ℝ := anchoredTest T (box q)

@[simp] theorem boxMean_zero (T : ℝ) : boxMean T 0 = tieMean T := by
  unfold boxMean tieMean box
  simp

theorem pairSum_mono {S U : Finset ℂ} {f g : ℝ → ℝ} (h : ∀ d, f d ≤ g d) :
    pairSum S U f ≤ pairSum S U g := by
  apply Finset.sum_le_sum
  intro z _
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem pairSum_const (S U : Finset ℂ) : pairSum S U (fun _ => 1) = mass S * mass U := by
  simp only [pairSum, mass, mul_one, Finset.sum_mul, Finset.mul_sum]
  first | rfl | exact Finset.sum_comm

theorem pairSum_neg (S U : Finset ℂ) (f : ℝ → ℝ) :
    pairSum S U (fun d => f (-d)) = pairSum U S f := by
  unfold pairSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro z _
  simp only [neg_sub,mul_comm (zeroMult z : ℝ) (zeroMult w : ℝ)]

theorem pairSum_add (S U : Finset ℂ) (f g : ℝ → ℝ) :
    pairSum S U (fun d => f d + g d) = pairSum S U f + pairSum S U g := by
  simp only [pairSum,mul_add, Finset.sum_add_distrib]

theorem box_sum_split (S : Finset ℂ) (L : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    pairSum S S (fun d => box q (L*d)) =
      pairSum S S (fun d => if L*d = 0 then 1 else 0) +
        2 * pairSum S S (fun d => if 0 < L*d ∧ L*d ≤ q then 1 else 0) := by
  let a := fun d : ℝ => if L*d = 0 then (1:ℝ) else 0
  let b := fun d : ℝ => if 0 < L*d ∧ L*d ≤ q then (1:ℝ) else 0
  have hx : (fun d => box q (L*d)) = (fun d => (a d + b d) + b (-d)) := by
    funext d
    simp only [a,b,mul_neg]
    generalize L*d = u
    rcases lt_trichotomy u 0 with hn|he|hp
    · simp [box,abs_of_neg hn,hn,hn.ne,not_lt.mpr hn.le]
    · simp [box,he,hq]
    · simp [box,abs_of_pos hp,hp,hp.ne',not_lt.mpr hp.le]
  rw [hx,pairSum_add,pairSum_add, pairSum_neg]
  change _ = pairSum S S a + 2 * pairSum S S b
  ring

/-- Exactly one anchor copy was deleted. Equal-height companions occur in the first term. -/
theorem boxMean_eq_ties_add_twice_forward (T : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    boxMean T q = tieMean T + 2 * forwardMean T q := by
  unfold boxMean tieMean forwardMean anchoredTest
  rw [box_sum_split _ _ hq]
  simp only [box, abs_zero, if_pos hq, ite_true, lt_self_iff_false, false_and, ite_false]
  ring

theorem mass_nonneg (S : Finset ℂ) : 0 ≤ mass S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- The atom includes multiplicity at the anchor even before reflection is used. -/
theorem tieMean_nonneg (T : ℝ) : 0 ≤ tieMean T := by
  unfold tieMean anchoredTest
  simp only [ite_true, mul_one]
  apply div_nonneg _ (mass_nonneg _)
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro z hz
  have h : (1:ℝ) ≤ zeroMult z := by
    exact_mod_cast multiplicity_pos (Finset.mem_sdiff.mp hz).1
  let f := fun w : ℂ => (zeroMult z : ℝ) * zeroMult w *
    (if unfoldingScale T * (w.im-z.im) = 0 then 1 else 0)
  have he : (zeroMult z : ℝ) ≤ f z := by simp [f]; nlinarith only [h]
  exact he.trans (Finset.single_le_sum (f:=f)
    (by intro w _; dsimp [f]; split_ifs <;> positivity) hz)

theorem boxMean_mono (T : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    boxMean T a ≤ boxMean T b := by
  unfold boxMean anchoredTest
  have h (q : ℝ) (hq : 0 ≤ q) : box q 0 = 1 := by simp [box,hq]
  rw [h a ha,h b (ha.trans hab)]
  apply div_le_div_of_nonneg_right _ (mass_nonneg _)
  apply sub_le_sub_right
  apply pairSum_mono
  intro d
  unfold box
  split_ifs <;> linarith



private def ramp (a b x : ℝ) : ℝ := min 1 (max 0 ((b-x)/(b-a)))

private theorem ramp_one {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 1 :=
  min_eq_left (((one_le_div₀ (sub_pos.mpr hab)).mpr (by linarith)).trans (le_max_right _ _))

private theorem ramp_zero {a b : ℝ} (hab : a < b) (x : ℝ) (hx : b ≤ x) : ramp a b x = 0 := by
  rw [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le)]
  norm_num

private theorem ramp_nonneg (a b x : ℝ) : 0 ≤ ramp a b x := le_min zero_le_one (le_max_left _ _)

private theorem density_nonneg (u : ℝ) : 0 ≤ sineDensity u := by
  have h := (sq_le_sq₀ (abs_nonneg (Real.sinc (Real.pi*u))) zero_le_one).mpr
    (Real.abs_sinc_le_one (Real.pi*u))
  simpa [sineDensity,sub_nonneg,sq_abs] using h

private theorem ramp_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    let v := ∫ u in (0:ℝ)..b, ramp a b u * sineDensity u
    sineGapMass a ≤ v ∧ v ≤ sineGapMass b := by
  have hi : Continuous (fun u => ramp a b u * sineDensity u) := by unfold ramp sineDensity; fun_prop
  have hρ : Continuous sineDensity := by unfold sineDensity; fun_prop
  have he : (∫ u in (0:ℝ)..a, ramp a b u * sineDensity u) = sineGapMass a := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro u hu
    simp [ramp_one hab hu.2,sineDensity]
  have hcap := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hi.intervalIntegrable 0 a) (hi.intervalIntegrable a b)
  rw [he] at hcap
  refine ⟨?_,intervalIntegral.integral_mono_on (ha.trans hab.le) (hi.intervalIntegrable 0 b)
    (hρ.intervalIntegrable 0 b) (fun u _ => ?_)⟩
  · have hn := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hab.le
      (fun u => mul_nonneg (ramp_nonneg a b u) (density_nonneg u))
    linarith only [hn,hcap]
  · exact mul_le_of_le_one_left (density_nonneg u) (min_le_left _ _)

private theorem anchoredTest_le_of_eq_zero (T : ℝ) (f g : ℝ → ℝ) (hz : f 0 = g 0)
    (hle : ∀ d, f d ≤ g d) : anchoredTest T f ≤ anchoredTest T g := by
  unfold anchoredTest
  rw [hz]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (pairSum_mono (fun d => hle _)) _) (mass_nonneg _)

private theorem ramp_sandwich (T : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    boxMean T a ≤ anchoredTest T (fun u => ramp a b |u|) ∧
      anchoredTest T (fun u => ramp a b |u|) ≤ boxMean T b := by
  have hz : ramp a b 0 = 1 := ramp_one hab ha
  constructor
  · apply anchoredTest_le_of_eq_zero T _ _ (by simp [box,ha,hz])
    intro d
    by_cases h : |d| ≤ a
    · simp [box,h,ramp_one hab h]
    · simpa [box,h] using ramp_nonneg a b |d|
  · apply anchoredTest_le_of_eq_zero T _ _ (by simp [box,ha.trans hab.le,hz])
    intro d
    by_cases h : |d| ≤ b
    · simp only [box,if_pos h]; exact min_le_left _ _
    · simp [box,h,ramp_zero hab _ (le_of_not_ge h)]

/-- Continuous-test convergence gives the closed window even at width zero. -/
theorem boxMean_tendsto (h : DyadicGUE2) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => boxMean T q) atTop (𝓝 (2*sineGapMass q)) := by
  have rampLim (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :=
    h (ramp a b) b (by unfold ramp; fun_prop) (ha.trans_lt hab) (ramp_zero hab)
  apply tendsto_order.2
  constructor
  · intro y hy
    rcases eq_or_lt_of_le hq with rfl | hq'
    · simp [sineGapMass] at hy
      exact Eventually.of_forall fun T => by rw [boxMean_zero]; exact hy.trans_le (tieMean_nonneg T)
    let a := max 0 (q - (2*sineGapMass q - y)/4)
    have ha : 0 ≤ a := le_max_left _ _
    have haq : a < q := max_lt hq' (by linarith)
    have hnear : q - (2*sineGapMass q - y)/4 ≤ a := le_max_right _ _
    have hb := (ramp_bounds ha haq).1
    have hL := (sineGapMass_increment_bounds haq.le).2
    have he : y < 2 * ∫ u in (0:ℝ)..q, ramp a q u * sineDensity u := by linarith
    filter_upwards [(rampLim a q ha haq).eventually_const_lt he] with T hT
    exact hT.trans_le (ramp_sandwich T ha haq).2
  · intro y hy
    let b := q + (y - 2*sineGapMass q)/4
    have hqb : q < b := by dsimp [b]; linarith
    have hb := (ramp_bounds hq hqb).2
    have hL := (sineGapMass_increment_bounds hqb.le).2
    have hdiff : b-q = (y-2*sineGapMass q)/4 := by dsimp [b]; ring
    have he : 2 * (∫ u in (0:ℝ)..b, ramp q b u * sineDensity u) < y := by linarith
    filter_upwards [(rampLim q b hq hqb).eventually_lt_const he] with T hT
    exact (ramp_sandwich T hq hqb).1.trans_lt hT

/-- The second factorial test retains the ties, whose limiting mass is zero. -/
theorem tieMean_tendsto_zero (h : DyadicGUE2) : Tendsto tieMean atTop (𝓝 0) := by
  simpa [sineGapMass] using boxMean_tendsto h (le_refl 0)

/-- The expected number of strict forward neighbors of a uniform dyadic anchor. -/
theorem forwardMean_tendsto_sine (h : DyadicGUE2) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => forwardMean T q) atTop (𝓝 (sineGapMass q)) := by
  have hh := ((boxMean_tendsto h hq).sub (tieMean_tendsto_zero h)).div_const 2
  rw [show (2*sineGapMass q-0)/2 = sineGapMass q by ring] at hh
  apply hh.congr
  intro T
  rw [boxMean_eq_ties_add_twice_forward T hq]
  ring

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.block_mass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms block_mass

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.anchor_intensity_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anchor_intensity_one

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.anchored_determinant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anchored_determinant

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.anchoredTest_eq_uniform_labels'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anchoredTest_eq_uniform_labels

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.boxMean_eq_ties_add_twice_forward'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxMean_eq_ties_add_twice_forward

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.boxMean_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxMean_tendsto

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.tieMean_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tieMean_tendsto_zero

/--
info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.forwardMean_tendsto_sine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forwardMean_tendsto_sine

end RiemannResearch.Analysis.DyadicAnchoredSinePairs
