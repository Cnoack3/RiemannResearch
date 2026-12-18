/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive interpolation of the oriented cosine kernel on one pair

The actual zero-count normalization supplies three phase intervals.
Strict positivity of the resulting credit remains a separate question.
-/

noncomputable section
namespace RiemannResearch.Analysis.OneOrdinate

/-- Quadratic interpolation at moments 1, 0 and 1/2. -/
def phaseWt (a b c : ℝ) := (1/2 + b*c) / ((a-b)*(a-c))

set_option maxHeartbeats 800000 in
theorem phase_weights {a b c : ℝ}
    (ha₀ : -1 ≤ a) (ha : a ≤ -9/10) (hb₀ : -1/10 ≤ b) (hb : b ≤ 1/10)
    (hc : 9/10 ≤ c) (hc₁ : c ≤ 1) :
    0 < phaseWt a b c ∧ 0 < phaseWt b a c ∧ 0 < phaseWt c a b ∧
    phaseWt a b c + phaseWt b a c + phaseWt c a b = 1 ∧
    phaseWt a b c * a + phaseWt b a c * b + phaseWt c a b * c = 0 ∧
    phaseWt a b c * a^2 + phaseWt b a c * b^2 + phaseWt c a b * c^2 = 1/2 := by
  have hab : a < b := by linarith
  have hac : a < c := by linarith
  have hbc : b < c := by linarith
  have h₁ : 0 < 1/2 + b*c := by
    nlinarith only [hc₁, mul_nonneg (show 0 ≤ b + 1/10 by linarith) (show 0 ≤ c by linarith)]
  have h₂ : 1/2 + a*c < 0 := by
    nlinarith only [hc, mul_nonneg (show 0 ≤ -9/10 - a by linarith) (show 0 ≤ c by linarith)]
  have h₃ : 0 < 1/2 + a*b := by
    nlinarith only [ha₀, mul_nonneg (show 0 ≤ -a by linarith) (show 0 ≤ 1/10 - b by linarith)]
  unfold phaseWt
  refine ⟨div_pos h₁ (mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr hac)),
    div_pos_of_neg_of_neg h₂ (mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hbc)),
    div_pos h₃ (mul_pos (sub_pos.mpr hac) (sub_pos.mpr hbc)), ?_, ?_, ?_⟩
  all_goals
    field_simp [sub_ne_zero.mpr hab.ne, sub_ne_zero.mpr hac.ne, sub_ne_zero.mpr hbc.ne,
      sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hac.ne', sub_ne_zero.mpr hbc.ne'] <;> ring

/-- Here u,v are the two logarithms and the anchor is 2/(v-u). -/
def pairCos (u v g r s : ℝ) := Real.cos (2*g / (2/(v-u)) + (g*r-g*s))

theorem pairCos_angle (u v g r s : ℝ) :
    pairCos u v g r s = Real.cos (g*(v-u) + (g*r-g*s)) := by
  unfold pairCos
  rw [div_div_eq_mul_div]
  congr 1
  ring

/-- The same three positive weights make both diagonals and the reverse
edge vanish, and the forward edge has weight one. -/
theorem phase_edges (u v g h k : ℝ)
    (ha : Real.cos (g*(v-u)) ≤ -9/10)
    (hb₀ : -1/10 ≤ Real.cos (h*(v-u))) (hb : Real.cos (h*(v-u)) ≤ 1/10)
    (hc : 9/10 ≤ Real.cos (k*(v-u))) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z = 1 ∧
      let edge := fun r s => x*pairCos u v g r s + y*pairCos u v h r s + z*pairCos u v k r s
      edge u u = 0 ∧ edge v v = 0 ∧ edge u v = 1 ∧ edge v u = 0 := by
  obtain ⟨hx,hy,hz,hs,hm,hq⟩ :=
    phase_weights (Real.neg_one_le_cos _) ha hb₀ hb hc (Real.cos_le_one _)
  refine ⟨_,_,_,hx,hy,hz,hs,?_⟩
  dsimp only
  simp only [pairCos_angle, sub_self, add_zero]
  refine ⟨hm,hm,?_,?_⟩
  · have f (t : ℝ) : t*(v-u) + (t*u-t*v) = 0 := by ring
    simpa only [f, Real.cos_zero, mul_one] using hs
  · have f (t : ℝ) : t*(v-u) + (t*v-t*u) = 2*(t*(v-u)) := by ring
    simp only [f, Real.cos_two_mul]
    nlinarith only [hs,hq]

#print axioms phase_edges


open Filter Real ActualZeroOrdinate Zeta23

/-- Riemann--von Mangoldt supplies a positive zero in each fixed
proportional interval at all sufficiently large scales. -/
theorem proportional_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ T : ℝ in atTop, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ a*T < ρ.im ∧ ρ.im ≤ b*T := by
  have hb : 0 < b := ha.trans hab
  let c := 1 / (2 * Real.pi)
  have hc : 0 < c := by unfold c; positivity
  let A := (2*a+b)/3*c
  let B := (a+2*b)/3*c
  have hA : c < A / a := by
    rw [lt_div_iff₀ ha]
    unfold A
    nlinarith [mul_pos (sub_pos.mpr hab) hc]
  have hB : B / b < c := by
    rw [div_lt_iff₀ hb]
    unfold B
    nlinarith [mul_pos (sub_pos.mpr hab) hc]
  have hAB : A < B := mul_lt_mul_of_pos_right (by linarith) hc
  have hB0 : 0 < B := by unfold B; positivity
  have ta : Tendsto (fun T : ℝ => a*T) atTop atTop := tendsto_id.const_mul_atTop ha
  have tb : Tendsto (fun T : ℝ => b*T) atTop atTop := tendsto_id.const_mul_atTop hb
  filter_upwards [ta.eventually (eventually_count_le_log_of_lt hA),
    tb.eventually (eventually_count_ge_log_of_lt hB),ta.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (0:ℝ)] with T h1 h2 h3 hT
  have ht : a*T < b*T := mul_lt_mul_of_pos_right hab hT
  have hlt : (Ncount 0 (a*T) : ℝ) < (Ncount 0 (b*T) : ℝ) := by
    calc
      _ ≤ _ := h1
      _ = A*T*log (a*T) := by field_simp
      _ < B*T*log (a*T) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hAB hT) (log_pos h3)
      _ ≤ B*T*log (b*T) := mul_le_mul_of_nonneg_left
        (log_le_log (by positivity) ht.le) (by positivity)
      _ = B/b*(b*T)*log (b*T) := by field_simp
      _ ≤ _ := h2
  by_contra h
  have he : cutoff (a*T) = cutoff (b*T) := by
    apply Finset.ext
    intro ρ
    rw [mem_cutoff_iff_zeta,mem_cutoff_iff_zeta]
    refine ⟨fun hρ => ⟨hρ.1,hρ.2.1,hρ.2.2.trans ht.le⟩,fun hρ => ⟨hρ.1,hρ.2.1,?_⟩⟩
    exact le_of_not_gt fun hh => h ⟨ρ,hρ.1,hh,hρ.2.2⟩
  rw [count_eq_sum,count_eq_sum (b*T),he] at hlt
  exact lt_irrefl _ hlt

theorem zero_near_phase {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ (a+1)*T ∧
      |cos (ρ.im / T) - cos a| < 1/10 := by
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (Real.continuous_cos.continuousAt
    (x := a)) (1/10) (by norm_num)
  let e := min (δ/2) 1
  have he : 0 < e := lt_min (by positivity) zero_lt_one
  have hd : e < δ := (min_le_left _ _).trans_lt (by linarith)
  have he1 : e ≤ 1 := min_le_right _ _
  filter_upwards [proportional_zero ha (show a < a+e by linarith),
    eventually_gt_atTop (0:ℝ)] with T h hT
  obtain ⟨ρ,hρ,hl,hu⟩ := h
  refine ⟨ρ,hρ,(mul_pos ha hT).trans hl,hu.trans
    (mul_le_mul_of_nonneg_right (by linarith) hT.le),?_⟩
  have h₁ := (lt_div_iff₀ hT).mpr hl
  have h₂ := (div_le_iff₀ hT).mpr hu
  rw [← Real.dist_eq]
  apply hc
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A bounded-height actual zero occurrence. -/
def zeroBelow (T : ℝ) (ρ : ℂ) := riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ (2*π+1)*T

/-- All pairs with sufficiently small positive log gap, with a height
bound linear in the reciprocal gap. No hypothesis on multiplicities. -/
theorem actual_pair_edges :
    ∀ᶠ T : ℝ in atTop, ∀ u v : ℝ, v-u = 1/T →
    ∃ g h k : ℂ, zeroBelow T g ∧ zeroBelow T h ∧ zeroBelow T k ∧
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z = 1 ∧
      let edge := fun r s => x*pairCos u v g.im r s + y*pairCos u v h.im r s +
        z*pairCos u v k.im r s
      edge u u = 0 ∧ edge v v = 0 ∧ edge u v = 1 ∧ edge v u = 0 := by
  filter_upwards [zero_near_phase pi_pos,zero_near_phase (half_pos pi_pos),
    zero_near_phase (show 0 < 2*π by positivity),eventually_gt_atTop (0:ℝ)]
    with T hg hh hk hT
  intro u v huv
  obtain ⟨g,hg₁,hg₂,hg₃,ha⟩ := hg
  obtain ⟨h,hh₁,hh₂,hh₃,hb⟩ := hh
  obtain ⟨k,hk₁,hk₂,hk₃,hc⟩ := hk
  refine ⟨g,h,k,⟨hg₁,hg₂,hg₃.trans (mul_le_mul_of_nonneg_right (by linarith [pi_pos]) hT.le)⟩,
    ⟨hh₁,hh₂,hh₃.trans (mul_le_mul_of_nonneg_right (by linarith [pi_pos]) hT.le)⟩,
    ⟨hk₁,hk₂,hk₃⟩,?_⟩
  rw [cos_pi,abs_lt] at ha
  rw [cos_pi_div_two,abs_lt] at hb
  rw [cos_two_pi,abs_lt] at hc
  apply phase_edges
  all_goals rw [huv,mul_one_div]; linarith

theorem log_pair_scale :
    Tendsto (fun r : ℝ => 1 / (log (r+2) - log r)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hd : 0 < log (r+2) - log r := sub_pos.mpr (log_lt_log hr (by linarith))
  have hl := log_le_sub_one_of_pos (show 0 < (r+2)/r by positivity)
  rw [log_div (by positivity) hr.ne'] at hl
  have he := (le_div_iff₀ hr).mp (show log (r+2) - log r + 1 ≤ (r+2)/r by linarith)
  rw [le_div_iff₀ hd]
  change r / 2 * _ ≤ _
  nlinarith
#print axioms actual_pair_edges
#print axioms log_pair_scale
end RiemannResearch.Analysis.OneOrdinate
