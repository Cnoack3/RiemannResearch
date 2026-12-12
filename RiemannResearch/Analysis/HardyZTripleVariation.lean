import RiemannResearch.Analysis.HardyZTwoSidedTaylor
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Variation of the squared curvature at three zeros

Project onto a norming real functional at the evaluation point before
using Rolle twice. A packing lemma lets the same variation budget pay
for at most three cells at a time, with two boundary terms.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f v w z : ℝ → E} {a b c x y t : ℝ}

def variationDensity (w z : ℝ → E) (u : ℝ) : ℝ := 2 * ‖w u‖ * ‖z u‖

omit [NormedSpace ℝ E] in
theorem variation_cont (hw : Continuous w) (hz : Continuous z) :
    Continuous (variationDensity w z) :=
  (continuous_const.mul hw.norm).mul hz.norm

private theorem projected_rolle (L : E →L[ℝ] ℝ) (hf : ∀ u, HasDerivAt f (v u) u)
    (hab : a < b) (he : L (f a) = L (f b)) :
    ∃ u ∈ Ioo a b, L (v u) = 0 := by
  have hd (u : ℝ) : HasDerivAt (fun r => L (f r)) (L (v u)) u :=
    L.hasFDerivAt.comp_hasDerivAt u (hf u)
  exact exists_hasDerivAt_eq_zero hab
    (continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)).continuousOn
    he (fun u _ => hd u)

private theorem projected_variation (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hw : ∀ u, HasDerivAt w (z u) u) (hz : Continuous z) (hxy : x ≤ y) :
    |(L (w y)) ^ 2 - (L (w x)) ^ 2| ≤ ∫ u in x..y, variationDensity w z u := by
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun u => (hw u).continuousAt
  have hd (u : ℝ) : HasDerivAt (fun t => (L (w t)) ^ 2)
      (2 * L (w u) * L (z u)) u := by
    have hl : HasDerivAt (fun t => L (w t)) (L (z u)) u :=
      L.hasFDerivAt.comp_hasDerivAt u (hw u)
    have hd' := hl.pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd'
    exact hd'
  have hi : Continuous (fun u => 2 * L (w u) * L (z u)) :=
    (continuous_const.mul (L.continuous.comp hc)).mul (L.continuous.comp hz)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hi.intervalIntegrable x y)
  rw [← he, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hxy).trans
  apply intervalIntegral.integral_mono_on hxy (hi.norm.intervalIntegrable x y)
    ((variation_cont hc hz).intervalIntegrable x y)
  intro u _
  have hn (p : E) : ‖L p‖ ≤ ‖p‖ :=
    (L.le_opNorm p).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  change ‖2 * L (w u) * L (z u)‖ ≤ 2 * ‖w u‖ * ‖z u‖
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hn _) (by norm_num)) (hn _)
    (norm_nonneg _) (by positivity)

private theorem variation_from_point (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hw : ∀ u, HasDerivAt w (z u) u) (hz : Continuous z)
    (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    (L (w t)) ^ 2 ≤ (L (w x)) ^ 2 + ∫ u in a..b, variationDensity w z u := by
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun u => (hw u).continuousAt
  have hm {r s : ℝ} (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) :
      |(L (w s)) ^ 2 - (L (w r)) ^ 2| ≤ ∫ u in a..b, variationDensity w z u :=
    (projected_variation L hL hw hz hrs).trans
      (intervalIntegral.integral_mono_interval hr hrs hs
        (Filter.Eventually.of_forall fun u => by
          change 0 ≤ 2 * ‖w u‖ * ‖z u‖
          positivity) ((variation_cont hc hz).intervalIntegrable _ _))
  rcases le_total x t with h|h
  · linarith only [(abs_le.mp (hm hx.1 h ht.2)).2]
  · linarith only [(abs_le.mp (hm ht.1 h hx.2)).1]

theorem curvature_from_left (hw : ∀ u, HasDerivAt w (z u) u) (hz : Continuous z)
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 ≤ ‖w a‖ ^ 2 + ∫ u in a..b, variationDensity w z u := by
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (w t)
  have h := variation_from_point L hL hw hz ht (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hl : |L (w a)| ≤ ‖w a‖ := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have he' : L (w t) = ‖w t‖ := by simpa using he
  rw [he'] at h
  apply h.trans
  exact add_le_add (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2) le_rfl

/-- The three zero locations need no lower separation. -/
theorem curvature_three (hf : ∀ u, HasDerivAt f (v u) u)
    (hv : ∀ u, HasDerivAt v (w u) u) (hw : ∀ u, HasDerivAt w (z u) u)
    (hz : Continuous z) (ht : t ∈ Icc a b) (hax : a ≤ x) (hxy : x < y) (hyc : y < c)
    (hcb : c ≤ b) (hx : f x = 0) (hy : f y = 0) (hc : f c = 0) :
    ‖w t‖ ^ 2 ≤ ∫ u in a..b, variationDensity w z u := by
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (w t)
  obtain ⟨r, hr, h₁⟩ := projected_rolle L hf hxy (by rw [hx, hy])
  obtain ⟨s, hs, h₂⟩ := projected_rolle L hf hyc (by rw [hy, hc])
  obtain ⟨p, hp, h₃⟩ := projected_rolle L hv (hr.2.trans hs.1) (h₁.trans h₂.symm)
  have hm : p ∈ Icc a b :=
    ⟨hax.trans (hr.1.le.trans hp.1.le), hp.2.le.trans (hs.2.le.trans hcb)⟩
  have h := variation_from_point L hL hw hz ht hm
  simpa [he, h₃] using h

private theorem last_positive (u : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, u i) ≤ 0 ∨
    ∃ j < n, 0 < u j ∧ (∑ i ∈ Finset.range n, u i) ≤
      (∑ i ∈ Finset.range j, u i) + u j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt (u n) 0 with h|h
    · rcases ih with h₀|⟨i, hi, hp, he⟩
      · exact Or.inl (add_nonpos h₀ h)
      · exact Or.inr ⟨i, by omega, hp, (add_le_of_nonpos_right h).trans he⟩
    · exact Or.inr ⟨n, by omega, h, le_rfl⟩

/-- Remove the last three positive entries at a time. Charges of
arbitrary sign are allowed, so all original sums can telescope. -/
theorem pack_three (u V : ℕ → ℝ) (n : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (hv : ∀ i ≤ n, 0 ≤ V i)
    (hb : ∀ i < n, ∀ m ≤ n, i < m → u i ≤ A + V m)
    (ht : ∀ i j k m, i < j → j < k → k < m → m ≤ n →
      0 < u i → 0 < u j → 0 < u k → u i + u j + u k ≤ 3 * (V m - V i)) :
    (∑ i ∈ Finset.range n, u i) ≤ 2 * A + 3 * V n := by
  suffices he : ∀ m ≤ n, (∑ i ∈ Finset.range m, u i) ≤ 2 * A + 3 * V m from he n le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hp := hv m hm
    rcases last_positive u m with h₀|⟨k, hk, h₁, ek⟩
    · linarith
    have bk := hb k (by omega) m hm hk
    rcases last_positive u k with h₀|⟨j, hj, h₂, ej⟩
    · linarith
    have bj := hb j (by omega) m hm (by omega)
    rcases last_positive u j with h₀|⟨i, hi, h₃, ei⟩
    · linarith
    linarith only [ek, ej, ei, ht i j k m hi hj hk hm h₃ h₂ h₁,
      ih i (by omega) (by omega)]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.curvature_from_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvature_from_left

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.curvature_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvature_three

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.pack_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pack_three

end RiemannResearch.Analysis.CriticalSignDetector
