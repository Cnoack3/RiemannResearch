import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform small sets on bounded windows

Source: user-provided argument, Prime Windows and Fixed Zeros, §3 (statement).
We use a real-variable induction in place of divided differences. If derivative
k+1 is large, derivative k can be small only on one interval of length 4δ.
The other two intervals inherit a bound with one less derivative.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace RiemannResearch.Analysis

/-- Successive real derivatives, indexed starting at the function itself. -/
def DerivativeTower (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ k x, HasDerivAt (f k) (f (k+1) x) x

namespace DerivativeTower
variable {f : ℕ → ℝ → ℝ}

theorem increment (hf : DerivativeTower f) (k : ℕ) {x y : ℝ} (h : x < y) :
    ∃ z ∈ Ioo x y, |f k y - f k x| = |f (k+1) z| * (y-x) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (f k) (f (k+1)) h
    (fun u _ => (hf k u).continuousAt.continuousWithinAt) (fun u _ => hf k u)
  refine ⟨z,hz,?_⟩
  rw [he, abs_div, abs_of_pos (sub_pos.mpr h), div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]

theorem sublevel (hf : DerivativeTower f) (k : ℕ) {a b c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hl : ∀ x ∈ Icc a b, c ≤ |f k x|) :
    volume {x ∈ Icc a b | |f 0 x| < c * δ^k} ≤ ENNReal.ofReal (4^k * 2 * δ) := by
  induction k generalizing a b c with
  | zero =>
    have hem : {x ∈ Icc a b | |f 0 x| < c * δ^0} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,hh⟩
      simp only [pow_zero, mul_one] at hh
      exact (hl x hx).not_gt hh
    rw [hem,measure_empty]
    exact bot_le
  | succ k ih =>
    let S := fun l r => {x ∈ Icc l r | |f 0 x| < c * δ^(k+1)}
    have step (l r : ℝ) (h : ∀ x ∈ Icc l r, c*δ ≤ |f k x|) :
        volume (S l r) ≤ ENNReal.ofReal (4^k * 2 * δ) := by
      simpa only [S, pow_succ', ← mul_assoc] using ih (mul_pos hc hδ) h
    by_cases hx : ∃ x ∈ Icc a b, |f k x| < c*δ
    · obtain ⟨x,hx,hx'⟩ := hx
      have sep (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : 2*δ ≤ v-u) :
          2*(c*δ) ≤ |f k v| + |f k u| := by
        obtain ⟨z,hz,he⟩ := hf.increment k (show u < v by linarith)
        refine le_trans ?_ (abs_sub _ _)
        rw [he]
        have hh := hl z ⟨hu.trans hz.1.le,hz.2.le.trans hv⟩
        nlinarith [mul_le_mul hh huv (by positivity) (hc.le.trans hh)]
      have left := step a (x-2*δ) (by
        intro y hy
        linarith only [hx',sep y x hy.1 hx.2 (by linarith [hy.2])])
      have right := step (x+2*δ) b (by
        intro y hy
        linarith only [hx',sep x y hx.1 hy.2 (by linarith [hy.1])])
      have sub : S a b ⊆ (S a (x-2*δ) ∪ S (x+2*δ) b) ∪ Icc (x-2*δ) (x+2*δ) := by
        rintro y ⟨hy,hm⟩
        rcases le_total y (x-2*δ) with h|h
        · exact Or.inl (Or.inl ⟨⟨hy.1,h⟩,hm⟩)
        rcases le_total (x+2*δ) y with h'|h'
        · exact Or.inl (Or.inr ⟨⟨h',hy.2⟩,hm⟩)
        exact Or.inr ⟨h,h'⟩
      apply (measure_mono sub).trans
      apply (measure_union_le _ _).trans
      apply (add_le_add ((measure_union_le _ _).trans (add_le_add left right)) le_rfl).trans
      rw [Real.volume_Icc, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=k)) hδ.le]
    · push Not at hx
      exact (step a b hx).trans (ENNReal.ofReal_le_ofReal (by
        rw [pow_succ]
        nlinarith [show 0 < (4:ℝ)^k * δ by positivity]))

/-- On every sufficiently late window, a derivative of possibly varying
order at most m is large. A uniform upper bound on the next derivatives
gives a finite subdivision independent of the position of the window. -/
theorem windows (hf : DerivativeTower f) {m : ℕ} {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B)
    (hu : ∀ k ≤ m, ∀ t : ℝ, 0 ≤ t → |f (k+1) t| ≤ B)
    (hl : ∀ᶠ t in atTop, ∃ k ≤ m, 2*c ≤ |f k t|) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      volume {x ∈ Icc t (t+2) | |f 0 x| < c * δ^m} ≤ ENNReal.ofReal (C*δ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 hl
  let h := c/B
  have hp : 0 < h := div_pos hc hB
  obtain ⟨N,hN⟩ := exists_nat_gt (2/h)
  have hh : 2 < (N:ℝ)*h := (div_lt_iff₀ hp).mp hN
  have hn : 0 < (N:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (N:ℝ)*h) hp.le
  refine ⟨((N:ℝ)+1)*(4^m*2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  intro δ hδ hδ'
  let S := fun a b => {x ∈ Icc a b | |f 0 x| < c * δ^m}
  have piece (a : ℝ) (ha : t ≤ a) :
      volume (S a (a+h)) ≤ ENNReal.ofReal (4^m * 2 * δ) := by
    obtain ⟨k,hk,hk'⟩ := hT a (ht.trans ha)
    have low (x : ℝ) (hx : x ∈ Icc a (a+h)) : c ≤ |f k x| := by
      rcases hx.1.eq_or_lt with rfl|hlt
      · linarith
      obtain ⟨z,hz,he⟩ := hf.increment k hlt
      have key := mul_le_mul (hu k hk z ((ht0.trans ha).trans hz.1.le))
        (show x-a ≤ h by linarith [hx.2]) (sub_nonneg.mpr hlt.le) hB.le
      rw [show B*h = c by unfold h; field_simp, ← he] at key
      linarith [abs_sub_abs_le_abs_sub (f k a) (f k x),abs_sub_comm (f k a) (f k x)]
    have sub : S a (a+h) ⊆ {x ∈ Icc a (a+h) | |f 0 x| < c*δ^k} :=
      fun _ hx => ⟨hx.1,hx.2.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hδ.le hδ' hk) hc.le)⟩
    exact (measure_mono sub).trans ((hf.sublevel k hc hδ low).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; norm_num)))
  have bound (n : ℕ) : volume (S t (t+n*h)) ≤ ENNReal.ofReal (((n:ℝ)+1)*(4^m*2)*δ) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
      exact (measure_mono (show S t t ⊆ S t (t+h) from fun _ hx =>
        ⟨⟨hx.1.1,hx.1.2.trans (le_add_of_nonneg_right hp.le)⟩,hx.2⟩)).trans (piece t le_rfl)
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      have sub : S t (t+n*h+h) ⊆ S t (t+n*h) ∪ S (t+n*h) (t+n*h+h) := by
        rintro x ⟨hx,he⟩
        rcases le_total x (t+n*h) with hu'|hu'
        · exact Or.inl ⟨⟨hx.1,hu'⟩,he⟩
        · exact Or.inr ⟨⟨hu',hx.2⟩,he⟩
      apply (measure_mono sub).trans
      apply (measure_union_le _ _).trans
      apply (add_le_add ih (piece _ (le_add_of_nonneg_right (by positivity)))).trans
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (measure_mono (show S t (t+2) ⊆ S t (t+N*h) from fun _ hx =>
    ⟨⟨hx.1.1, hx.1.2.trans (by linarith)⟩,hx.2⟩)).trans (bound N)

end DerivativeTower
end RiemannResearch.Analysis
