/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualConreyBaluyotDensity
import RiemannResearch.Analysis.ActualSelbergInghamSwitch
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.SelbergContactEnvelope
import RiemannResearch.Analysis.SelbergDyadicRectangles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform moving slopes and near-saturation of dyadic rectangles

Source: the Compact Orbit question allowing any fixed slope in (1,8/7).
All counts include analytic multiplicity. The moving slope uses the exact
first contact. The obstruction to a fixed improvement uses genuine bins.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Bin extraction with arbitrary horizontal mesh and slope at a single height. -/
theorem selbergRectangle_le_of_density {T a C : ℝ} (ht : 1 < T)
    (hd : SelbergDensityBound T C a) {h : ℝ} (hh : 0 < h) (k : ℕ)
    (hk : k * h ≤ Real.log T / 2) :
    selbergRectangle T h k ≤ C * (T * Real.log T) * Real.exp (-a * (k * h)) := by
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hσ : 1 / 2 + k * h / Real.log T ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨le_add_of_nonneg_right (by positivity), by
      have hu := (div_le_iff₀ hl).mpr (show k * h ≤ (1 / 2) * Real.log T by linarith)
      linarith⟩
  have hwin : rightInclusiveWindow (T / 2) T (1 / 2 + k * h / Real.log T) ≤
      rightInclusiveCount T (1 / 2 + k * h / Real.log T) := by
    rw [rightInclusiveWindow_eq_sub (show T / 2 ≤ T by linarith)]
    exact sub_le_self _ (rightInclusiveCount_nonneg _ _)
  rw [selbergDensityBound_iff_exp T C a ht0] at hd
  have hc := hd _ hσ
  rw [add_sub_cancel_left, show -(a * Real.log T) * (k * h / Real.log T) =
    -a * (k * h) by field_simp, mul_assoc C T] at hc
  exact (sub_le_self _ (rightInclusiveWindow_nonneg _ _ _)).trans (hwin.trans hc)

/-- Capping at b is optional in the proof. Here b can be any prescribed
upper slope in (1,8/7]. M is the logarithm of the allowed constant loss. -/
def adaptiveSlope (b M T : ℝ) : ℝ :=
  min b (1 + M / (selbergTransitionDisplacement 1 T * Real.log T))

/-- One uniform constant works for all bins, meshes and caps, at every
admissible real height. The gain over one is strictly positive. -/
theorem adaptive_rectangle_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ T ≥ 2, 1 < Real.log T → ∀ M : ℝ, 0 < M →
      ∀ b ∈ Ioc (1 : ℝ) (8 / 7), 1 < adaptiveSlope b M T ∧
      ∀ h > 0, ∀ k : ℕ, k * h ≤ Real.log T / 2 →
        selbergRectangle T h k ≤ K * Real.exp M * (T * Real.log T) *
          Real.exp (-adaptiveSlope b M T * (k * h)) := by
  obtain ⟨K,hK,h⟩ := actual_selberg_through_contact
  refine ⟨K,hK,?_⟩
  intro T ht hl M hm b hb
  let x := selbergTransitionDisplacement 1 T * Real.log T
  have hx : 0 < x := mul_pos (selbergTransitionDisplacement_root zero_lt_one hl).1
    (zero_lt_one.trans hl)
  have ha : 1 < adaptiveSlope b M T :=
    lt_min hb.1 (lt_add_of_pos_right 1 (div_pos hm hx))
  refine ⟨ha, ?_⟩
  intro h' hh k hk
  have hc := (first_contact_improvement hl).1
  have hs := h T ht hl (adaptiveSlope b M T)
    ⟨ha.le, (min_le_left _ _).trans (hb.2.trans (by linarith only [hc]))⟩
  have he : (adaptiveSlope b M T - 1) * x ≤ M :=
    (le_div_iff₀ hx).mp (sub_le_iff_le_add'.mpr (min_le_right _ _))
  refine (selbergRectangle_le_of_density (by linarith : 1 < T) hs hh k hk).trans ?_
  have hl' : 0 < Real.log T := by linarith
  have ht' : 0 < T := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hK.le) (by positivity)) (by positivity)

/-- The precise asymptotic gain at any fixed logarithmic tolerance. -/
theorem adaptiveSlope_limit {b : ℝ} (hb : 1 < b) (M : ℝ) :
    Tendsto (fun T => (adaptiveSlope b M T - 1) * Real.log (Real.log T))
      atTop (𝓝 (M / 6)) := by
  have hq := selbergTransitionDisplacement_div_logRatio_tendsto zero_lt_one (by norm_num)
  norm_num at hq
  have hd := (tendsto_const_nhds (x := M)).div hq (by norm_num)
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).add
    (hd.div_atTop (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  rw [add_zero] at hs
  apply hd.congr'
  filter_upwards [hs.eventually_lt_const hb, Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with T h hl
  have hl' := Real.log_pos hl
  have hL := zero_lt_one.trans hl
  have hr := (selbergTransitionDisplacement_root zero_lt_one hl).1
  have hh : M / (selbergTransitionDisplacement 1 T /
      (Real.log (Real.log T) / Real.log T)) / Real.log (Real.log T) =
      M / (selbergTransitionDisplacement 1 T * Real.log T) := by field_simp
  change 1 + M / (selbergTransitionDisplacement 1 T /
      (Real.log (Real.log T) / Real.log T)) / Real.log (Real.log T) < b at h
  rw [hh] at h
  rw [adaptiveSlope, min_eq_right h.le, add_sub_cancel_left, Pi.div_apply]
  field_simp

/-- If a fixed slope fails, arbitrarily late violations must occur at
arbitrarily large strikes, with an explicit upper edge from the curved bound. -/
theorem selberg_rectangle_witness {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) (8 / 7))
    (hf : ¬ UniformSelbergDensity a) {C : ℝ} (hc : 0 < C) (A H : ℝ) :
    ∃ T : ℝ, H ≤ T ∧ 1 < Real.log T ∧ (∃ m : ℕ, T = (2 : ℝ) ^ m) ∧
    ∃ k : ℕ, A < k ∧ (k : ℝ) ≤ Real.log T / 2 ∧
      (4 - 3 * a) * k < 6 * Real.log (Real.log T) ∧
      C * (T * Real.log T) * Real.exp (-a * k) < selbergRectangle T 1 k := by
  let M := (a - 1) * max A 0
  have ha' : 0 < a := zero_lt_one.trans ha.1
  have hb : 0 < 4 - 3 * a := by linarith only [ha.2]
  have hm : 0 ≤ M := mul_nonneg (sub_nonneg.mpr ha.1.le) (le_max_right _ _)
  have hv := mt (uniformSelbergDensity_iff_dyadic_rectangles ha' (by linarith only [ha.2])
    zero_lt_one M).mpr hf
  let U := max (max H 2) (Real.exp 1)
  have hu : 1 < U := (by norm_num : (1 : ℝ) < 2).trans_le
    ((le_max_right _ _).trans (le_max_left _ _))
  have hbad : ¬ ∀ T : ℝ, 2 * U ≤ T → (∃ m : ℕ, T = (2 : ℝ) ^ m) →
      ∀ k : ℕ, (k : ℝ) ≤ Real.log T / 2 → M < selbergLogCost a T (k / Real.log T) →
      selbergRectangle T 1 k ≤ C * (T * Real.log T) * Real.exp (-a * k) := by
    intro h
    apply hv
    exact ⟨C, U, hc.le, hu, by simpa only [mul_one] using h⟩
  push Not at hbad
  obtain ⟨T, ht, hdy, k, hk, hw, he⟩ := hbad
  have hu' : U < T := by linarith only [hu, ht]
  have hl : 1 < Real.log T := Real.lt_log_iff_exp_lt (by linarith only [hu, hu'] : 0 < T)
    |>.mpr (lt_of_le_of_lt (le_max_right _ _) hu')
  have hl' := zero_lt_one.trans hl
  have hs : 1 < T := by linarith only [hu, hu']
  have hk' : (0 : ℝ) < k := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg k)
    simp only [selbergLogCost, hz, zero_div, zero_mul, mul_zero] at hw
    exact (not_lt_of_ge hm) hw
  let d := (k : ℝ) / Real.log T
  have hd : d ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hk' hl', (div_le_iff₀ hl').mpr (by linarith only [hk])⟩
  obtain ⟨hx,hy⟩ := (selbergLogCost_gt_iff hs hd.1).mp hw
  dsimp only [d] at hx hy
  rw [div_mul_cancel₀ _ hl'.ne'] at hx hy
  have hleft : A < k := lt_of_le_of_lt (le_max_left _ _) (lt_of_mul_lt_mul_left hx
    (sub_nonneg.mpr ha.1.le))
  have hright := (inghamOneLogSlope_compare_transition ha' hl hd).1.mp
    (sub_pos.mp (pos_of_mul_pos_left (hm.trans_lt hy) hk'.le))
  let r := selbergTransitionDisplacement a T
  let u := Real.log (Real.log T) / Real.log T
  have hp : 0 < u := div_pos (Real.log_pos hl) hl'
  obtain ⟨hr,hroot⟩ := selbergTransitionDisplacement_root ha' hl
  change 0 < r at hr
  change 2 * a * r ^ 2 + (4 - 3 * a + 8 * u) * r - 6 * u = 0 at hroot
  have hbound : (4 - 3 * a) * d < 6 * u := by
    have hle : (4 - 3 * a) * r ≤ 6 * u := by
      linarith only [hroot, mul_pos hp hr, mul_pos ha' (sq_pos_of_pos hr)]
    exact (mul_lt_mul_of_pos_left hright hb).trans_le hle
  refine ⟨T, le_trans ((le_max_left _ _).trans (le_max_left _ _)) hu'.le, hl, hdy,
    k, hleft, hk, ?_, he⟩
  simpa only [d, u, ← mul_div_assoc, div_lt_div_iff_of_pos_right hl'] using hbound

/-- Per-strike logarithm of the mass after removing the height factor.
The characterization below only uses this at positive mass and positive strike. -/
def rectangleRate (T : ℝ) (k : ℕ) : ℝ :=
  Real.log (selbergRectangle T 1 k / (T * Real.log T)) / k

private theorem rate_bound {a : ℝ} (ha : UniformSelbergDensity a)
    (T : ℕ → ℝ) (k : ℕ → ℕ) (ht : Tendsto T atTop atTop)
    (hk : Tendsto (fun n => (k n : ℝ)) atTop atTop)
    (h : ∀ n, (k n : ℝ) ≤ Real.log (T n) / 2 ∧ 0 < selbergRectangle (T n) 1 (k n)) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (-a)) ∧
      ∀ᶠ n in atTop, rectangleRate (T n) (k n) ≤ f n := by
  obtain ⟨C,H,hc,hh,hs⟩ := ha
  have hc' : 0 < C + 1 := by linarith
  refine ⟨fun n => Real.log (C + 1) / k n - a, ?_, ?_⟩
  · simpa using (hk.const_div_atTop (Real.log (C + 1))).sub_const a
  filter_upwards [ht.eventually (eventually_ge_atTop H),
    hk.eventually (eventually_gt_atTop 0)] with n hT hK
  have ht' := hh.trans_le hT
  have hp := mul_pos (zero_lt_one.trans ht') (Real.log_pos ht')
  have hb := selbergRectangle_le_of_density ht' (hs _ hT) zero_lt_one (k n)
    (by simpa using (h n).1)
  rw [mul_one, mul_right_comm C] at hb
  have hu : selbergRectangle (T n) 1 (k n) / (T n * Real.log (T n)) ≤
      (C + 1) * Real.exp (-a * k n) := by
    apply (div_le_iff₀ hp).mpr
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hp.le)
  have hu' := Real.log_le_log (div_pos (h n).2 hp) hu
  rw [Real.log_mul hc'.ne' (Real.exp_pos _).ne', Real.log_exp] at hu'
  unfold rectangleRate
  apply (div_le_iff₀ hK).mpr
  rw [sub_mul, div_mul_cancel₀ _ hK.ne']
  linarith only [hu']

/-- Failure for *every* admissible fixed slope is equivalent to one
near-saturating sequence of actual rectangles. Its upper edge is
(6+o(1)) log log T, its strike escapes, and its log rate is exactly -1. -/
theorem no_fixed_gain_iff_rectangle_sequence :
    (¬ ∃ a ∈ Ioo (1 : ℝ) (8 / 7), UniformSelbergDensity a) ↔
    ∃ (T : ℕ → ℝ) (k : ℕ → ℕ), Tendsto T atTop atTop ∧
      Tendsto (fun n => (k n : ℝ)) atTop atTop ∧
      (∀ n, (∃ m : ℕ, T n = (2 : ℝ) ^ m) ∧ (k n : ℝ) ≤ Real.log (T n) / 2 ∧
        (1 - 3 / ((n : ℝ) + 8)) * k n < 6 * Real.log (Real.log (T n)) ∧
        0 < selbergRectangle (T n) 1 (k n)) ∧
      Tendsto (fun n => rectangleRate (T n) (k n)) atTop (𝓝 (-1)) := by
  constructor
  · intro hf
    let a := fun n : ℕ => 1 + 1 / ((n : ℝ) + 8)
    have ha (n : ℕ) : a n ∈ Ioo (1 : ℝ) (8 / 7) := by
      refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
      have hlt : 1 / ((n : ℝ) + 8) < 1 / 7 :=
        one_div_lt_one_div_of_lt (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      unfold a
      linarith
    choose T ht hlog hdy k hk hstrip hedge hlower using fun n : ℕ =>
      selberg_rectangle_witness (ha n) (fun h => hf ⟨a n, ha n, h⟩)
        zero_lt_one (n : ℝ) (n + 2 : ℝ)
    have hT : Tendsto T atTop atTop :=
      tendsto_atTop_mono (fun n => (by linarith only [ht n] : (n : ℝ) ≤ T n))
          tendsto_natCast_atTop_atTop
    have hK : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => (hk n).le) tendsto_natCast_atTop_atTop
    have hp (n : ℕ) : 0 < T n * Real.log (T n) :=
      mul_pos (by linarith only [ht n, Nat.cast_nonneg (α := ℝ) n]) (zero_lt_one.trans (hlog n))
    have hr (n : ℕ) : 0 < selbergRectangle (T n) 1 (k n) :=
      lt_trans (mul_pos (mul_pos zero_lt_one (hp n)) (Real.exp_pos _)) (hlower n)
    refine ⟨T,k,hT,hK,fun n => ⟨hdy n,hstrip n,?_,hr n⟩,?_⟩
    · rw [show 1 - 3 / ((n : ℝ) + 8) = 4 - 3 * a n by unfold a; ring]
      exact hedge n
    obtain ⟨f,hf',hu⟩ := rate_bound uniformSelbergDensity_one T k hT hK
      (fun n => ⟨hstrip n, hr n⟩)
    have hlim : Tendsto a atTop (𝓝 1) := by
      have hv : Tendsto (fun n : ℕ => (n : ℝ) + 8) atTop atTop :=
        tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num))
          tendsto_natCast_atTop_atTop
      simpa only [add_zero] using (hv.const_div_atTop 1).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim.neg hf' ?_ hu
    apply Eventually.of_forall
    intro n
    have hpos := (Nat.cast_nonneg (α := ℝ) n).trans_lt (hk n)
    have h := hlower n
    rw [one_mul, mul_comm, ← lt_div_iff₀ (hp n)] at h
    have h' := Real.log_le_log (Real.exp_pos _) h.le
    rw [Real.log_exp] at h'
    exact (le_div_iff₀ hpos).mpr h'
  · rintro ⟨T,k,ht,hk,h,hl⟩ ⟨a,ha,hs⟩
    obtain ⟨f,hf,hu⟩ := rate_bound hs T k ht hk (fun n => ⟨(h n).2.1, (h n).2.2.2⟩)
    exact (not_le_of_gt (neg_lt_neg ha.1)) (le_of_tendsto_of_tendsto hl hf hu)

/-- Fixed slope one and every smaller slope, simultaneously for all
meshes and cells. Neither dyadic height nor an upper strike cutoff is needed. -/
theorem uniform_rectangles_through_one :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ 2, ∀ h > 0, ∀ k : ℕ, ∀ a : ℝ, a ≤ 1 →
      selbergRectangle T h k ≤ C * (T * Real.log T) * Real.exp (-a * (k * h)) := by
  obtain ⟨C,hc,hs⟩ := uniformSelbergDensity_one.all_heights_ge_two zero_le_one (by norm_num)
  refine ⟨C,hc,?_⟩
  intro T ht h hh k a ha
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hwin : rightInclusiveWindow (T / 2) T (1 / 2 + k * h / Real.log T) ≤
      rightInclusiveCount T (1 / 2 + k * h / Real.log T) := by
    rw [rightInclusiveWindow_eq_sub (show T / 2 ≤ T by linarith)]
    exact sub_le_self _ (rightInclusiveCount_nonneg _ _)
  have hd := hs T ht (1 / 2 + k * h / Real.log T) (le_add_of_nonneg_right (by positivity))
  rw [mul_assoc C, selberg_power_kernel_eq_exp T 1 _ ht0, add_sub_cancel_left,
    show -(1 * Real.log T) * (k * h / Real.log T) = -1 * (k * h) by field_simp,
    ← mul_assoc C] at hd
  refine (sub_le_self _ (rightInclusiveWindow_nonneg _ _ _)).trans (hwin.trans (hd.trans ?_))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ha) (by positivity))) (by positivity)

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.uniform_rectangles_through_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_rectangles_through_one

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.no_fixed_gain_iff_rectangle_sequence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_fixed_gain_iff_rectangle_sequence

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selberg_rectangle_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selberg_rectangle_witness

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.adaptive_rectangle_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptive_rectangle_bound

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.adaptiveSlope_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adaptiveSlope_limit

end RiemannResearch.Analysis.ActualZeroOrdinate
