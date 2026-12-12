import RiemannResearch.Analysis.HardyZIntegerCertificate

/-!
# A second moment bound for the slopes lost by the integer detector

The root in a cell may be arbitrarily close to either endpoint. A whole
cluster is charged to a single integral. We square only after summing its
slopes, so the local multiplicity never multiplies the error.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

variable {a b r h B : ℝ}

theorem Weight.cont_w (W : Weight) : Continuous W.w :=
  continuous_iff_continuousAt.mpr fun t => (W.dw t).continuousAt

theorem Weight.left_linear (W : Weight) (ha : a ≤ r) (hr : W.F r = 0) :
    (r - a) * ‖W.v r‖ ≤ ‖W.F a‖ + (r - a) * ∫ t in a..r, ‖W.w t‖ := by
  have he := weighted_second_identity W.df W.dv W.cont_w a r a
  change _ = (r - a) • W.v r - W.F r - ((a - a) • W.v a - W.F a) at he
  rw [sub_self, zero_smul, hr, sub_zero, zero_sub, sub_neg_eq_add] at he
  have hn := norm_sub_le ((r - a) • W.v r + W.F a) (W.F a)
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ha), ← he] at hn
  rw [add_comm]
  apply hn.trans
  refine add_le_add ?_ le_rfl
  apply (intervalIntegral.norm_integral_le_integral_norm ha).trans
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ha
    (((continuous_id.sub continuous_const).smul W.cont_w).norm.intervalIntegrable _ _)
    ((continuous_const.mul W.cont_w.norm).intervalIntegrable _ _)
  intro t ht
  change ‖(t - a) • W.w t‖ ≤ (r - a) * ‖W.w t‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub ht.2 le_rfl) (norm_nonneg _)

def Weight.errorDensity (W : Weight) (h t : ℝ) : ℝ := ‖W.w t‖ + h / 2 * ‖W.z t‖

theorem Weight.cont_error (W : Weight) (h : ℝ) : Continuous (W.errorDensity h) :=
  W.cont_w.norm.add (continuous_const.mul W.continuous.norm)

theorem Weight.error_integral (W : Weight) (h a b : ℝ) :
    (∫ t in a..b, W.errorDensity h t) =
      (∫ t in a..b, ‖W.w t‖) + h / 2 * ∫ t in a..b, ‖W.z t‖ := by
  unfold errorDensity
  rw [intervalIntegral.integral_add (W.cont_w.norm.intervalIntegrable a b)
    ((show Continuous (fun t => h / 2 * ‖W.z t‖) from
      continuous_const.mul W.continuous.norm).intervalIntegrable a b),
    intervalIntegral.integral_const_mul]

/-- If a sign change failed the test, every interior zero obeys this
bound, without any condition on its relative position in the cell. -/
theorem Weight.missed_slope (W : Weight) (hr : r ∈ Ioc a b) (hz : W.F r = 0)
    (hp : pulse a b = 1) (hm : W.hit a b = 0) (hh : b - a ≤ h) :
    ‖W.v r‖ ≤ ∫ t in a..b, W.errorDensity h t := by
  have ha := W.left_linear hr.1.le hz
  have hb := (abs_le.mp (right_linear_error W.df W.dv W.cont_w hr.2 hz)).1
  change -_ ≤ ‖W.F b‖ - _ at hb
  have hc : 2 * (‖W.F a‖ + ‖W.F b‖) ≤ W.cost a b := by
    by_contra! he
    have := W.hit_of_sum hp he
    linarith
  unfold cost at hc
  have ht := sub_pos.mpr (hr.1.trans_le hr.2)
  have hl : 0 ≤ ∫ t in a..r, ‖W.w t‖ :=
    intervalIntegral.integral_nonneg hr.1.le (fun _ _ => norm_nonneg _)
  have hu : 0 ≤ ∫ t in r..b, ‖W.w t‖ :=
    intervalIntegral.integral_nonneg hr.2 (fun _ _ => norm_nonneg _)
  have hk : 0 ≤ ∫ t in a..b, ‖W.z t‖ :=
    intervalIntegral.integral_nonneg (hr.1.le.trans hr.2) (fun _ _ => norm_nonneg _)
  rw [W.error_integral, ← intervalIntegral.integral_add_adjacent_intervals
    (W.cont_w.norm.intervalIntegrable a r) (W.cont_w.norm.intervalIntegrable r b)]
  apply le_of_mul_le_mul_left _ ht
  linarith only [ha, hb, hc, mul_nonneg (sub_nonneg.mpr hr.2) hl,
    mul_nonneg (sub_nonneg.mpr hr.1.le) hu, mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr hh) hk)]

/-- Summing over any finite cluster, with no choice of an enumeration. -/
theorem Weight.cluster (W : Weight) (s : Finset ℝ) (hs : 2 ≤ s.card)
    (hz : ∀ r ∈ s, W.F r = 0) (hi : ∀ r ∈ s, r ∈ Ioc a b) :
    (∑ r ∈ s, ‖W.v r‖) ≤ ∫ t in a..b, ‖W.w t‖ := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simp at hs
  | insert x s hlt ih =>
    have hn : x ∉ s := fun hx => (hlt x hx).false
    rw [Finset.card_insert_of_notMem hn] at hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let y := s.max' hne
    have hy : y ∈ s := Finset.max'_mem s hne
    have hyx := hlt y hy
    have hys : y ∈ insert x s := Finset.mem_insert_of_mem hy
    have hxs := Finset.mem_insert_self x s
    have hay := (hi y hys).1.le
    have hxb := (hi x hxs).2
    have hv := endpoint_slopes_le W.df W.dv W.cont_w hyx (hz y hys) (hz x hxs)
    have hm {u : ℝ} (hau : a ≤ u) (huy : u ≤ y) :
        (∫ t in u..x, ‖W.w t‖) ≤ ∫ t in a..b, ‖W.w t‖ :=
      intervalIntegral.integral_mono_interval hau (huy.trans hyx.le) hxb
        (Eventually.of_forall fun t => norm_nonneg _) (W.cont_w.norm.intervalIntegrable a b)
    rw [Finset.sum_insert hn]
    by_cases h : 2 ≤ s.card
    · have he := ih h (fun r h => hz r (Finset.mem_insert_of_mem h))
        (b := y) (fun r h => ⟨(hi r (Finset.mem_insert_of_mem h)).1, Finset.le_max' s r h⟩)
      apply le_trans _ (hm le_rfl hay)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (W.cont_w.norm.intervalIntegrable a y) (W.cont_w.norm.intervalIntegrable y x)]
      linarith only [hv, he, norm_nonneg (W.v y)]
    · have he : s = {y} := by
        apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hy) ?_).symm
        rw [Finset.card_singleton]
        omega
      rw [he, Finset.sum_singleton, add_comm]
      exact hv.trans (hm hay le_rfl)

/-- Exact remainder for the quadratic integral bound. -/
theorem square_remainder {g : ℝ → ℝ} (hg : Continuous g) (a b c : ℝ) :
    (∫ t in a..b, (g t - c) ^ 2) =
      (∫ t in a..b, (g t) ^ 2) - 2 * c * (∫ t in a..b, g t) + (b - a) * c ^ 2 := by
  have he : (fun t => (g t - c) ^ 2) =
      fun t => (g t) ^ 2 - 2 * c * g t + c ^ 2 := by funext t; ring
  have h₁ : Continuous (fun t => (g t) ^ 2) := hg.pow 2
  have h₂ : Continuous (fun t => 2 * c * g t) := continuous_const.mul hg
  have h₃ : Continuous (fun t => (g t) ^ 2 - 2 * c * g t) := h₁.sub h₂
  rw [he, intervalIntegral.integral_add (h₃.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_sub
    (h₁.intervalIntegrable a b) (h₂.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]

theorem integral_square_bound {g : ℝ → ℝ} (hg : Continuous g) (hab : a < b) (hh : b - a ≤ h) :
    (∫ t in a..b, g t) ^ 2 ≤ h * ∫ t in a..b, (g t) ^ 2 := by
  let c := (∫ t in a..b, g t) / (b - a)
  have hp := sub_pos.mpr hab
  have hc : (b - a) * c = ∫ t in a..b, g t := mul_div_cancel₀ _ hp.ne'
  have hv : 0 ≤ ∫ t in a..b, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => sq_nonneg _)
  rw [square_remainder hg, ← hc] at hv
  apply le_trans _ (mul_le_mul_of_nonneg_right hh
    (intervalIntegral.integral_nonneg (μ := volume) hab.le (fun t _ => sq_nonneg (g t))))
  rw [← hc]
  linarith only [mul_nonneg hp.le hv]

def Weight.capped (W : Weight) (B r : ℝ) := min (B ^ 2) (‖W.v r‖ ^ 2)

theorem Weight.capped_sum (W : Weight) (s : Finset ℝ) (B : ℝ) :
    (∑ r ∈ s, W.capped B r) ≤ (∑ r ∈ s, ‖W.v r‖) ^ 2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r hr
  apply (min_le_right _ _).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun t => ‖W.v t‖)
    (fun _ _ => norm_nonneg _) hr) (norm_nonneg _)

/-- Include every member of the cluster in the loss, even for a cell
that is credited with a hit. The singleton case needs only a pulse. -/
theorem Weight.cell_slopes (W : Weight) (s : Finset ℝ) (B : ℝ)
    (hab : a < b) (hh : b - a ≤ h) (hi : ∀ r ∈ s, r ∈ Ioc a b)
    (hz : ∀ r ∈ s, W.F r = 0) (hp : s.card = 1 → pulse a b = 1) :
    (∑ r ∈ s, W.capped B r) ≤ B ^ 2 * W.hit a b +
      h * ∫ t in a..b, (W.errorDensity h t) ^ 2 := by
  have hh₀ : 0 ≤ h := (sub_nonneg.mpr hab.le).trans hh
  have e := integral_square_bound (W.cont_error h) hab hh
  have hv : 0 ≤ h * ∫ t in a..b, (W.errorDensity h t) ^ 2 :=
    (sq_nonneg _).trans e
  by_cases ht : s.card = 1 ∧ W.hit a b = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp ht.1
    rw [Finset.sum_singleton, ht.2, mul_one]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hv)
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (W.hit_nonneg a b)))
  apply le_trans (W.capped_sum s B)
  apply le_trans _ e
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  rcases lt_trichotomy s.card 1 with he|he|he
  · rw [Finset.card_eq_zero.mp (by omega : s.card = 0), Finset.sum_empty]
    exact intervalIntegral.integral_nonneg hab.le (fun t _ => by unfold errorDensity; positivity)
  · have hm := (W.hit_binary a b).resolve_right fun h => ht ⟨he, h⟩
    have hp' := hp he
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp he
    rw [Finset.sum_singleton]
    exact W.missed_slope (hi x (by simp)) (hz x (by simp)) hp' hm hh
  · rw [W.error_integral]
    exact (W.cluster s he hz hi).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hab.le (fun t _ => norm_nonneg _))))

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.missed_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.missed_slope

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.cluster' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.cluster

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.square_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms square_remainder

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.cell_slopes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.cell_slopes

end RiemannResearch.Analysis.CriticalSignDetector
