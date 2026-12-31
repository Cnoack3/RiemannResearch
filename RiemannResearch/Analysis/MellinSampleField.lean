import RiemannResearch.Analysis.MellinSampleOscillation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative control for the Poisson field

Source: *Mellin sampling at zeta ordinates*, pp. 3–4.
Labels may coincide. Summability at the origin suffices for two real
derivatives at every point and bounds on the unit interval.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleOscillation
open MellinSampleDecay

def atom (a x : ℝ) := 1 / (π * (1 + (x-a) ^ 2))
def first (a x : ℝ) := -(2*(x-a)) / (π * (1 + (x-a) ^ 2) ^ 2)
def second (a x : ℝ) := (6*(x-a) ^ 2-2) / (π * (1 + (x-a) ^ 2) ^ 3)

theorem atom_deriv (a x : ℝ) : HasDerivAt (atom a) (first a x) x := by
  have h : HasDerivAt (fun y => 1 + (y-a) ^ 2) (0 + 2*(x-a) ^ 1*1) x :=
    (hasDerivAt_const x 1).add (((hasDerivAt_id' x).sub_const a).pow 2)
  have g := (hasDerivAt_const x 1).div (h.const_mul π) (by positivity)
  rw [show first a x = (0 * (π * (1+(x-a) ^ 2)) -
      1 * (π * (0+2*(x-a) ^ 1*1))) / (π * (1+(x-a) ^ 2)) ^ 2 by
    unfold first
    field_simp
    ring]
  exact g

theorem first_deriv (a x : ℝ) : HasDerivAt (first a) (second a x) x := by
  have h : HasDerivAt (fun y => 1 + (y-a) ^ 2) (0 + 2*(x-a) ^ 1*1) x :=
    (hasDerivAt_const x 1).add (((hasDerivAt_id' x).sub_const a).pow 2)
  have g := (((hasDerivAt_id' x).sub_const a).const_mul 2).neg.div
    ((h.pow 2).const_mul π) (by change π * (1 + (x-a) ^ 2) ^ 2 ≠ 0; positivity)
  rw [show second a x = (-(2*1) * (π * (1+(x-a) ^ 2) ^ 2) -
      -(2*(x-a)) * (π * (2 * (1+(x-a) ^ 2) ^ 1 * (0+2*(x-a) ^ 1*1)))) /
      (π * (1+(x-a) ^ 2) ^ 2) ^ 2 by
    unfold second
    field_simp
    ring]
  exact g

theorem atom_pos (a x : ℝ) : 0 < atom a x := by unfold atom; positivity

theorem first_le (a x : ℝ) : |first a x| ≤ atom a x := by
  unfold first atom
  rw [abs_div, abs_of_pos (by positivity : 0 < π * (1 + (x-a) ^ 2) ^ 2), abs_neg]
  have h : |2*(x-a)| ≤ 1 + (x-a) ^ 2 := abs_le.mpr (by
    constructor <;> nlinarith [sq_nonneg (x-a-1), sq_nonneg (x-a+1)])
  field_simp
  linarith

theorem second_le (a x : ℝ) : |second a x| ≤ 6 * atom a x := by
  unfold second atom
  rw [abs_div, abs_of_pos (by positivity : 0 < π * (1 + (x-a) ^ 2) ^ 3)]
  have h : |6*(x-a) ^ 2-2| ≤ 6 * (1 + (x-a) ^ 2) ^ 2 := abs_le.mpr (by
    constructor <;> nlinarith [sq_nonneg ((x-a) ^ 2),sq_nonneg (x-a)])
  field_simp
  linarith

theorem atom_le {x R : ℝ} (hx : |x| ≤ R) (a : ℝ) :
    atom a x ≤ (2 + 2 * R ^ 2) * atom a 0 := by
  unfold atom
  have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hs
  field_simp
  nlinarith [sq_nonneg (a-2*x), sq_nonneg (x-a), mul_nonneg (sq_nonneg R) (sq_nonneg (x-a))]

variable {ι : Type*} (A : ι → ℝ)

def potential (x : ℝ) := ∑' i, atom (A i) x
def gradient (x : ℝ) := ∑' i, first (A i) x
def curvature (x : ℝ) := ∑' i, second (A i) x

variable {A} (ha : Summable (fun i => atom (A i) 0))

private theorem atom_in {R x : ℝ} (hx : x ∈ Ioo (-R) R) (a : ℝ) :
    atom a x ≤ (2 + 2 * R ^ 2) * atom a 0 :=
  atom_le (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) _

include ha

theorem potential_deriv (x : ℝ) : HasDerivAt (potential A) (gradient A x) x := by
  let R := |x| + 1
  have hR : 0 < R := by unfold R; positivity
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  exact hasDerivAt_tsum_of_isPreconnected (g := fun i => atom (A i)) (g' := fun i => first (A i))
    (ha.mul_left (2+2*R ^ 2)) isOpen_Ioo isPreconnected_Ioo (fun _ y _ => atom_deriv _ y)
    (fun i y hy => by
      rw [Real.norm_eq_abs]
      exact (first_le _ _).trans (atom_in hy _))
    ⟨neg_lt_zero.mpr hR, hR⟩ ha hx

theorem gradient_deriv (x : ℝ) : HasDerivAt (gradient A) (curvature A x) x := by
  let R := |x| + 1
  have hR : 0 < R := by unfold R; positivity
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have hp : Summable (fun i => first (A i) 0) :=
    .of_norm_bounded ha fun i => by rw [Real.norm_eq_abs]; exact first_le _ _
  exact hasDerivAt_tsum_of_isPreconnected (g := fun i => first (A i))
    (g' := fun i => second (A i)) ((ha.mul_left (2+2*R ^ 2)).mul_left 6)
    isOpen_Ioo isPreconnected_Ioo (fun _ y _ => first_deriv _ y)
    (fun i y hy => by
      rw [Real.norm_eq_abs]
      exact (second_le _ _).trans (mul_le_mul_of_nonneg_left (atom_in hy _) (by norm_num)))
    ⟨neg_lt_zero.mpr hR, hR⟩ hp hx

theorem curvature_continuous : Continuous (curvature A) := by
  apply continuous_iff_continuousAt.2
  intro x
  let R := |x| + 1
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have hc : ContinuousOn (curvature A) (Ioo (-R) R) := by
    apply continuousOn_tsum (f := fun i => second (A i)) _
      ((ha.mul_left (2+2*R ^ 2)).mul_left 6)
    · intro i y hy
      rw [Real.norm_eq_abs]
      exact (second_le _ _).trans (mul_le_mul_of_nonneg_left (atom_in hy _) (by norm_num))
    · intro i
      unfold second
      exact (by fun_prop (disch := intro x; positivity) :
        Continuous (fun x : ℝ => (6*(x-A i) ^ 2-2) / (π * (1 + (x-A i) ^ 2) ^ 3))).continuousOn
  exact hc.continuousAt (isOpen_Ioo.mem_nhds hx)

theorem field_bound {K : ℝ} (hK : potential A 0 ≤ K) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    potential A x ≤ 24 * K ∧ |gradient A x| ≤ 24 * K ∧ |curvature A x| ≤ 24 * K := by
  have h₁ : Summable (fun i => 24 * atom (A i) 0) := ha.mul_left _
  have h₂ : ∑' i, 24 * atom (A i) 0 ≤ 24 * K := by
    rw [ha.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hK (by norm_num)
  have h₃ (f : ι → ℝ) (hb : ∀ i, |f i| ≤ 6 * atom (A i) x) :
      |∑' i, f i| ≤ 24 * K := by
    have hb' (i : ι) : ‖f i‖ ≤ 24 * atom (A i) 0 := by
      rw [Real.norm_eq_abs]
      have h := atom_le (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) (A i)
      linarith [hb i]
    have hsum : Summable f := .of_norm_bounded h₁ hb'
    have hsum' : Summable (fun i => ‖f i‖) := hsum.norm
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum').trans ((hsum'.tsum_le_tsum hb' h₁).trans h₂)
  refine ⟨(le_abs_self _).trans (h₃ (fun i => atom (A i) x) ?_),
    h₃ (fun i => first (A i) x) ?_, h₃ _ (fun i => second_le _ _)⟩
  · intro i
    rw [abs_of_pos (atom_pos _ _)]
    linarith [atom_pos (A i) x]
  · intro i
    linarith [first_le (A i) x,atom_pos (A i) x]

/-- The sole geometric condition still needed in the good event is (3). -/
theorem poisson_good_event {u β : ℝ} (hu : 0 < u) (hL : 1 < log u)
    (hl : 8 ≤ log (log u)) (hb : β ≤ 1 / 24)
    (hbig : (24 * 24) ^ 2 + 48 * log (1 + exp (4 * π)) ≤ log u)
    (hK : potential A 0 ≤ cutoff (log u))
    (hflat : volume.real {x | x ∈ Ioc (0 : ℝ) 1 ∧ |gradient A x| ≤ exp (-log u / 4)} ≤
      exp (-β * (log u / cutoff (log u)))) :
    |shifted (potential A) u| ≤ (2 + 24 + 24 ^ 2) * oscillation β (log u) :=
  good_event hu hL hl (by norm_num : (0 : ℝ) ≤ 24) hb hbig
    (potential_deriv ha) (gradient_deriv ha) (curvature_continuous ha) (field_bound ha hK) hflat

omit ha in
private theorem far_nonneg {a x : ℝ} (ha' : 2 < |a|) (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 ≤ second a x := by
  have hy : 1 ≤ |x-a| := by
    have h := abs_sub_le (0 : ℝ) x a
    rw [zero_sub, abs_neg, zero_sub, abs_neg, abs_of_pos hx.1] at h
    linarith [hx.2]
  have hy' := pow_le_pow_left₀ (by norm_num) hy 2
  rw [sq_abs] at hy'
  exact div_nonneg (by nlinarith) (by positivity)

omit ha in
private theorem far_lower {a x R : ℝ} (ha' : 2 < |a|) (hb : |a| ≤ R)
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    1 / (25 * π * R ^ 4) ≤ second a x := by
  have hR : 1 < R := by linarith
  have hR' : 0 < R := by linarith
  have hy : 1 ≤ |x-a| := by
    have h := abs_sub_le (0 : ℝ) x a
    rw [zero_sub, abs_neg, zero_sub, abs_neg, abs_of_pos hx.1] at h
    linarith [hx.2]
  have hu : |x-a| ≤ 2*R := by
    have h := abs_sub x a
    rw [abs_of_pos hx.1] at h
    linarith [hx.2]
  have hy' := pow_le_pow_left₀ (by norm_num) hy 2
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hy' hu'
  have h : 1 + (x-a) ^ 2 ≤ 5 * R ^ 2 := by nlinarith
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  calc
    _ ≤ 1 / (π * (1 + (x-a) ^ 2) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]
    _ ≤ _ := by
      unfold second
      field_simp
      linarith

theorem curvature_lower {R : ℝ} (hfar : ∀ i, 2 < |A i|) (hwindow : ∃ i, |A i| ≤ R)
    (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : 1 / (25 * π * R ^ 4) ≤ curvature A x := by
  obtain ⟨i,hi⟩ := hwindow
  have hs : Summable (fun j => second (A j) x) := by
    refine Summable.of_norm_bounded ((ha.mul_left (2+2*(1:ℝ) ^ 2)).mul_left 6) (fun j => ?_)
    rw [Real.norm_eq_abs]
    exact (second_le _ _).trans (mul_le_mul_of_nonneg_left
      (atom_le (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩) _) (by norm_num))
  exact (far_lower (hfar i) hi hx).trans (hs.le_tsum _ (fun j _ => far_nonneg (hfar j) hx))

theorem far_flat {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hfar : ∀ i, 2 < |A i|) (hwindow : ∃ i, |A i| ≤ R) :
    volume.real {x | x ∈ Ioc (0 : ℝ) 1 ∧ |gradient A x| ≤ δ} ≤ 100 * π * R ^ 4 * δ := by
  let E := {x | x ∈ Ioc (0 : ℝ) 1 ∧ |gradient A x| ≤ δ}
  rcases E.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · change volume.real E ≤ _
    rw [h, measureReal_empty]
    positivity
  have hb (a b : ℝ) (ha' : a ∈ E) (hb' : b ∈ E) (hab : a < b) :
      b-a ≤ 50 * π * R ^ 4 * δ := by
    obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (gradient A) (curvature A) hab
      (fun z _ => (gradient_deriv ha z).continuousAt.continuousWithinAt)
      (fun z _ => gradient_deriv ha z)
    have hc := curvature_lower ha hfar hwindow t
      ⟨ha'.1.1.trans ht.1, (ht.2.trans_le hb'.1.2).le⟩
    rw [h, div_le_div_iff₀ (by positivity) (sub_pos.mpr hab), one_mul] at hc
    have hu : gradient A b - gradient A a ≤ 2 * δ := by
      linarith [(abs_le.mp ha'.2).1, (abs_le.mp hb'.2).2]
    exact hc.trans ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring))
  let B := 50 * π * R ^ 4 * δ
  have hb0 : 0 ≤ B := by unfold B; positivity
  have hsub : E ⊆ Icc (x - B) (x + B) := by
    intro y hy
    rcases lt_trichotomy x y with h | rfl | h
    · have h' : y-x ≤ B := hb x y hx hy h
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · have h' : x-y ≤ B := hb y x hy hx h
      exact ⟨by linarith, by linarith⟩
  apply (measureReal_mono hsub (by simp [Real.volume_Icc])).trans
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  unfold B
  exact le_of_eq (by ring)

theorem far_good_event {u β : ℝ} (hu : 0 < u) (hL : 1 < log u)
    (hl : 8 ≤ log (log u)) (hb : β ≤ 1 / 24)
    (hbig : (24 * 24) ^ 2 + 48 * log (1 + exp (4 * π)) ≤ log u)
    (hK : potential A 0 ≤ cutoff (log u))
    (hfar : ∀ i, 2 < |A i|) (hwindow : ∃ i, |A i| ≤ radius (log u)) :
    |shifted (potential A) u| ≤ (2 + 24 + 24 ^ 2) * oscillation β (log u) := by
  apply poisson_good_event ha hu hL hl hb hbig hK
  refine (far_flat ha (R := radius (log u)) (by unfold radius; positivity)
    (Real.exp_pos _).le hfar hwindow).trans ?_
  have hπ : 100 * π ≤ exp (log u / 8) := by
    have he : 0 ≤ log (1 + exp (4 * π)) := log_nonneg (by linarith [Real.exp_pos (4*π)])
    linarith [Real.add_one_le_exp (log u / 8), Real.pi_lt_four]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ
    (show 0 ≤ radius (log u) ^ 4 by positivity)) (Real.exp_pos _).le).trans

  unfold radius
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hk := (scale_bounds hL hl).1
  have ht : 0 ≤ log u / cutoff (log u) := div_nonneg (by linarith) (by linarith)
  have hh : log u / cutoff (log u) ≤ log u := div_le_self (by linarith) (by linarith)
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hb ht]

omit ha

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Geometric input only on the event with at least one nearby label.
No regularity data are required for the derivatives of the phase. -/
def Geometric (X : MellinSampleDecay.Field Ω) (β : ℝ) : Prop :=
  ∀ᶠ u : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂(X.μ T),
    ω ∉ X.crowd T (cutoff (log u)) → ω ∉ X.hole T (radius (log u)) →
      ∃ (ι : Type) (A : ι → ℝ), X.H T ω = potential A ∧
        Summable (fun i => atom (A i) 0) ∧ (∃ i, |A i| ≤ radius (log u)) ∧
        ((∃ i, |A i| ≤ 2) →
          volume.real {x | x ∈ Ioc (0 : ℝ) 1 ∧ |gradient A x| ≤ exp (-log u / 4)} ≤
            exp (-β * (log u / cutoff (log u))))

theorem field_oscillation (X : MellinSampleDecay.Field Ω) {C β : ℝ}
    (hC : 602 ≤ C) (hb : β ≤ 1 / 24) (hg : Geometric X β) :
    ∀ᶠ u : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂(X.μ T),
      ω ∉ X.crowd T (cutoff (log u)) → ω ∉ X.hole T (radius (log u)) →
        |shifted (X.H T ω) u| ≤ C * oscillation β (log u) := by
  have hlog : Tendsto (fun u => log (log u)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hg, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop 8), Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop ((24 * 24) ^ 2 + 48 * log (1 + exp (4 * π))))] with u hu h0 h1 h2 h3
  filter_upwards [hu] with T hT
  filter_upwards [hT] with ω hω hc hh
  obtain ⟨ι,A,he,hs,hw,hf⟩ := hω hc hh
  have hK : potential A 0 ≤ cutoff (log u) := by
    rw [← he]
    exact not_lt.mp hc
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show 2 + 24 + 24 ^ 2 ≤ C by linarith) (by unfold oscillation; positivity))
  by_cases hn : ∃ i, |A i| ≤ 2
  · exact poisson_good_event hs h0 h1 h2 hb h3 hK (hf hn)
  · push Not at hn
    exact far_good_event hs h0 h1 h2 hb h3 hK hn hw

end RiemannResearch.Analysis.MellinSampleOscillation
