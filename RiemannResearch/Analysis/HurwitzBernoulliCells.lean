import RiemannResearch.Analysis.HurwitzEulerMaclaurin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Cell means and the signed fourth-order Euler–Maclaurin correction

Source: user-provided cell averaging argument for the first moment.
We use clamped polynomial primitives to retain the exact curvature term.
For b = t(1-t), the second derivatives of b² and b² + 2b³ are
2 - 12b and 2 - 60b². The first identity also works before taking norms.
-/

noncomputable section
open Set MeasureTheory Filter Topology
namespace RiemannResearch.Analysis.HurwitzEulerMaclaurin

def cellB (a x : ℝ) : ℝ := (x - a) * (1 - (x - a))
private def K (a d x : ℝ) : ℝ := cellB a x ^ 2 + d * cellB a x ^ 3
private def D (a d x : ℝ) : ℝ :=
  (2 * cellB a x + 3 * d * cellB a x ^ 2) * (1 - 2 * (x - a))

private theorem derivB (a x : ℝ) :
    HasDerivAt (cellB a) (1 - 2 * (x - a)) x := by
  have h := (hasDerivAt_id' x).sub_const a
  convert! h.mul (h.const_sub 1) using 1
  ring

private theorem derivK (a d x : ℝ) : HasDerivAt (K a d) (D a d x) x := by
  have h := derivB a x
  convert! (h.pow 2).add ((h.pow 3).const_mul d) using 1
  unfold D
  ring

private theorem derivD (a d x : ℝ) :
    HasDerivAt (D a d) (2 + (6*d-12)*cellB a x - 30*d*cellB a x^2) x := by
  have h := derivB a x
  convert! ((h.const_mul 2).add ((h.pow 2).const_mul (3*d))).mul
    ((((hasDerivAt_id' x).sub_const a).const_mul 2).const_sub 1) using 1
  simp only [Pi.add_apply, Pi.pow_apply]
  unfold cellB
  ring

private theorem ends (a d : ℝ) :
    K a d a = 0 ∧ K a d (a+1) = 0 ∧ D a d a = 0 ∧ D a d (a+1) = 0 := by
  simp [K, D, cellB]

private theorem shape {j : ℕ} {d C : ℝ}
    (h : (j = 1 ∧ d = 0 ∧ C = 12) ∨ (j = 2 ∧ d = 2 ∧ C = 60)) (a x : ℝ) :
    HasDerivAt (D a d) (2 - C * cellB a x ^ j) x := by
  convert! derivD a d x using 1
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> ring

/-- Both sharp cell means for twice differentiable convex weights. -/
theorem convex_cell_mean {a : ℝ} {f g h : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a (a+1), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ uIcc a (a+1), HasDerivAt g (h x) x)
    (hi : IntervalIntegrable h volume a (a+1))
    (hh : ∀ x ∈ Icc a (a+1), 0 ≤ h x)
    {j : ℕ} {c : ℝ} (hj : (j = 1 ∧ c = 6) ∨ (j = 2 ∧ c = 30)) :
    (∫ x in a..a+1, cellB a x ^ j * f x) ≤ (∫ x in a..a+1, f x) / c := by
  obtain ⟨d, hd, hc, hs⟩ : ∃ d : ℝ, 0 ≤ d ∧ 0 < c ∧
      ((j = 1 ∧ d = 0 ∧ 2*c = 12) ∨ (j = 2 ∧ d = 2 ∧ 2*c = 60)) := by
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  have fc : ContinuousOn f (uIcc a (a+1)) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have gi : IntervalIntegrable g volume a (a+1) :=
    (show ContinuousOn g (uIcc a (a+1)) from fun x hx =>
      (hg x hx).continuousAt.continuousWithinAt).intervalIntegrable
  have p := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := a+1) (fun x _ => derivK a d x) hg
    (by apply ContinuousOn.intervalIntegrable; unfold D cellB; fun_prop) hi
  have r := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := a+1) (fun x _ => shape hs a x) hf
    (by apply ContinuousOn.intervalIntegrable; unfold cellB; fun_prop) gi
  obtain ⟨e,f₁,g₁,h₁⟩ := ends a d
  simp only [e,f₁,g₁,h₁,zero_mul,sub_zero,zero_sub] at p r
  have hp : 0 ≤ ∫ x in a..a+1, K a d x * h x := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    have hb : 0 ≤ cellB a x := mul_nonneg (sub_nonneg.mpr hx.1) (by linarith [hx.2])
    exact mul_nonneg (by unfold K; positivity) (hh x hx)
  simp only [sub_mul, mul_assoc] at r
  have ib : IntervalIntegrable (fun x => cellB a x ^ j * f x) volume a (a+1) :=
    ((show ContinuousOn (fun x => cellB a x ^ j) (uIcc a (a+1)) by
      unfold cellB; fun_prop).mul fc).intervalIntegrable
  rw [intervalIntegral.integral_sub (fc.intervalIntegrable.const_mul 2)
    ((ib.const_mul c).const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at r
  apply (le_div_iff₀ hc).mpr
  linarith

theorem power_cell_mean {a p : ℝ} (ha : 0 < a) (hp : p ≤ 0)
    {j : ℕ} {c : ℝ} (hj : (j = 1 ∧ c = 6) ∨ (j = 2 ∧ c = 30)) :
    (∫ x : ℝ in a..a+1, cellB a x ^ j * x ^ p) ≤ (∫ x : ℝ in a..a+1, x ^ p) / c := by
  have hx : ∀ x ∈ uIcc a (a+1), 0 < x := by
    rw [uIcc_of_le (by linarith)]
    exact fun _ h => ha.trans_le h.1
  refine convex_cell_mean (g := fun x => p * x ^ (p-1))
    (h := fun x => p * ((p-1)*x ^ (p-1-1))) ?_ ?_ ?_ ?_ hj
  · exact fun x h => Real.hasDerivAt_rpow_const (Or.inl (hx x h).ne')
  · exact fun x h => (Real.hasDerivAt_rpow_const (Or.inl (hx x h).ne')).const_mul _
  · apply ContinuousOn.intervalIntegrable
    intro x h
    exact (continuousAt_const.mul (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (hx x h).ne')))).continuousWithinAt
  · intro x h
    exact mul_nonneg_of_nonpos_of_nonpos hp
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (ha.trans_le h.1).le _))

private def integrand (q : ℝ) (s : ℂ) (j : ℕ) (x : ℝ) :=
  (bernoulliRemainder (x-q) : ℂ) ^ j * (x : ℂ) ^ (-s-2)

private theorem intg {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : -1 < s.re) (j : ℕ) :
    IntegrableOn (integrand q s j) (Ioi q) := by
  apply (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 2 < -1) hq).mono'
  · unfold integrand
    exact (((Complex.measurable_ofReal.comp
      (measurable_bernoulliRemainder.comp (measurable_id.sub_const q))).pow_const j).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hp := hq.trans (show q < x from hx)
    unfold integrand
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hp]
    norm_num only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _)
      (pow_le_one₀ (abs_nonneg _) ((abs_bernoulliRemainder_le _).trans (by norm_num)))

private theorem intI {q u v : ℝ} {α : Type} [NormedAddCommGroup α] {f : ℝ → α}
    (h : IntegrableOn f (Ioi q)) (hu : q ≤ u) (hv : u ≤ v) :
    IntervalIntegrable f volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv]
  exact h.mono_set (fun _ hx => lt_of_le_of_lt hu hx.1)

private theorem cell_norm {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : -1 < s.re)
    {j : ℕ} {c : ℝ} (hj : (j = 1 ∧ c = 6) ∨ (j = 2 ∧ c = 30)) (n : ℕ) :
    ‖∫ x in q+n..q+n+1, integrand q s j x‖ ≤
      (∫ x : ℝ in q+n..q+n+1, x ^ (-s.re-2)) / c := by
  have ha : 0 < q + (n:ℝ) := by positivity
  refine (intervalIntegral.norm_integral_le_integral_norm
    (by linarith : q + (n:ℝ) ≤ q+n+1)).trans ?_
  refine le_trans (le_of_eq ?_) (power_cell_mean ha (by linarith) hj)
  apply intervalIntegral.integral_congr_uIoo
  intro x hx
  rw [uIoo_of_lt (by linarith)] at hx
  have hp := ha.trans hx.1
  unfold integrand
  dsimp only
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, bernoulliRemainder_on_cell q n hx,
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1.le)
      (by linarith [hx.2]))]
  simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
  unfold cellB
  ring

private theorem moment_bound {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : -1 < s.re)
    {j : ℕ} {c : ℝ} (hj : (j = 1 ∧ c = 6) ∨ (j = 2 ∧ c = 30)) :
    ‖∫ x in Ioi q, integrand q s j x‖ ≤ q ^ (-s.re-1) / (c * (s.re+1)) := by
  have he : -s.re - 2 < -1 := by linarith
  have hi := intg hq hs j
  have hr := integrableOn_Ioi_rpow_of_lt he hq
  have seq : Tendsto (fun n : ℕ => q + (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop q tendsto_natCast_atTop_atTop
  refine le_trans (le_of_tendsto_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi q hi seq).norm
    ((intervalIntegral_tendsto_integral_Ioi q hr seq).div_const c) ?_) (le_of_eq ?_)
  · apply Eventually.of_forall
    intro n
    change ‖∫ x in q..q+n, integrand q s j x‖ ≤ (∫ x : ℝ in q..q+n, x ^ (-s.re-2)) / c
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := le_add_of_nonneg_right (a := q) (Nat.cast_nonneg n)
      have h1 : q+(n:ℝ) ≤ q+n+1 := by linarith
      rw [Nat.cast_succ, ← add_assoc,
        ← intervalIntegral.integral_add_adjacent_intervals (intI hi le_rfl hn) (intI hi hn h1),
        ← intervalIntegral.integral_add_adjacent_intervals (intI hr le_rfl hn) (intI hr hn h1),
        add_div]
      exact (norm_add_le _ _).trans (add_le_add ih (cell_norm hq hs hj n))
  · rw [integral_Ioi_rpow_of_lt he hq, show -s.re-2+1 = -s.re-1 by ring]
    rw [show -s.re-1 = -(s.re+1) by ring]
    rw [neg_div_neg_eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring

theorem norm_remainderIntegral_six {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : -1 < s.re) :
    ‖remainderIntegral q s‖ ≤ q ^ (-s.re-1) / (6 * (s.re+1)) := by
  simpa only [integrand, pow_one, remainderIntegral] using
    moment_bound hq hs (j := 1) (c := 6) (Or.inl ⟨rfl,rfl⟩)

private theorem cpowD {x : ℝ} (hx : 0 < x) (z : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
  by_cases hz : z = 0
  · subst z
    simpa using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hz

private theorem correction_cell {q : ℝ} (hq : 0 < q) (s : ℂ) (n : ℕ) :
    2 * (∫ x in q+n..q+n+1, integrand q s 0 x) +
      12 * (∫ x in q+n..q+n+1, integrand q s 1 x) =
    (s+2)*(s+3) * (∫ x in q+n..q+n+1, integrand q (s+2) 2 x) := by
  let a : ℝ := q+n
  let f := fun x : ℝ => (x:ℂ)^(-s-2)
  let g := fun x : ℝ => (-s-2) * (x:ℂ)^(-s-2-1)
  let h := fun x : ℝ => (s+2)*(s+3) * (x:ℂ)^(-(s+2)-2)
  have hp : ∀ x ∈ uIcc a (a+1), 0 < x := by
    rw [uIcc_of_le (by linarith)]
    exact fun _ hx => lt_of_lt_of_le (by unfold a; positivity) hx.1
  have hf : ∀ x ∈ uIcc a (a+1), HasDerivAt f (g x) x :=
    fun x hx => cpowD (hp x hx) _
  have hg : ∀ x ∈ uIcc a (a+1), HasDerivAt g (h x) x := by
    intro x hx
    convert! (cpowD (hp x hx) (-s-2-1)).const_mul (-s-2) using 1
    unfold h
    rw [show -s-2-1-1 = -(s+2)-2 by ring]
    ring
  have hi : IntervalIntegrable h volume a (a+1) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (continuousAt_const.mul
      (cpowD (hp x hx) (-(s+2)-2)).continuousAt).continuousWithinAt
  have fc : ContinuousOn f (uIcc a (a+1)) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have gi : IntervalIntegrable g volume a (a+1) :=
    (show ContinuousOn g (uIcc a (a+1)) from fun x hx =>
      (hg x hx).continuousAt.continuousWithinAt).intervalIntegrable
  have p := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := a+1) (fun x _ => (derivK a 0 x).ofReal_comp) hg
    (by apply ContinuousOn.intervalIntegrable; unfold D cellB; fun_prop) hi
  have r := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := a+1) (fun x _ => (derivD a 0 x).ofReal_comp) hf
    (by apply ContinuousOn.intervalIntegrable; unfold cellB; fun_prop) gi
  obtain ⟨e,f₁,g₁,h₁⟩ := ends a 0
  simp only [e,f₁,g₁,h₁,Complex.ofReal_zero,zero_mul,sub_zero,zero_sub] at p r
  rw [r, neg_neg] at p
  have eqB (x : ℝ) (hx : x ∈ uIoo a (a+1)) :
      (bernoulliRemainder (x-q):ℂ) = -(cellB a x:ℂ) := by
    rw [uIoo_of_lt (by linarith)] at hx
    rw [bernoulliRemainder_on_cell q n hx]
    unfold cellB a
    push_cast
    ring
  have e₁ : (∫ x in q+n..q+n+1, integrand q s 1 x) =
      ∫ x in a..a+1, -(cellB a x:ℂ) * f x := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    simp only [integrand, pow_one, eqB x hx, f]
  rw [e₁]
  simp only [integrand, pow_zero, one_mul]
  change 2 * (∫ x in a..a+1, f x) + _ = _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (fc.intervalIntegrable.const_mul _)
      (by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.const_mul
        exact ContinuousOn.mul (by unfold cellB; fun_prop) fc),
    ← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ (p.symm.trans ?_)
  · apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring
  · apply intervalIntegral.integral_congr_uIoo
    intro x hx
    dsimp only
    rw [eqB x hx]
    unfold K h
    push_cast
    ring


def fourthIntegral (q : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi q, (bernoulliRemainder (x-q) : ℂ)^2 * (x:ℂ)^(-(s+2)-2)

theorem norm_fourthIntegral_le {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : -1 < s.re) :
    ‖fourthIntegral q s‖ ≤ q ^ (-s.re-3) / (30 * (s.re+3)) := by
  have h := moment_bound hq (s := s+2) (by simp; linarith) (j := 2) (c := 30)
    (Or.inr ⟨rfl,rfl⟩)
  refine h.trans_eq ?_
  simp
  ring_nf

theorem signed_correction {q : ℝ} (hq : 0 < q) {s : ℂ} (hs : -1 < s.re) :
    2 * ((q:ℂ)^(-s-1) / (s+1)) + 12 * remainderIntegral q s =
    (s+2)*(s+3) * fourthIntegral q s := by
  have i₀ := intg hq hs 0
  have i₁ := intg hq hs 1
  have i₂ := intg hq (s := s+2) (by simp; linarith) 2
  have seq : Tendsto (fun n : ℕ => q + (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop q tendsto_natCast_atTop_atTop
  have lim := ((intervalIntegral_tendsto_integral_Ioi q i₀ seq).const_mul (2:ℂ)).add
    ((intervalIntegral_tendsto_integral_Ioi q i₁ seq).const_mul (12:ℂ))
  have lr := (intervalIntegral_tendsto_integral_Ioi q i₂ seq).const_mul ((s+2)*(s+3))
  have h := tendsto_nhds_unique (lim.congr' (show ∀ᶠ n : ℕ in atTop,
      2 * (∫ x in q..q+n, integrand q s 0 x) + 12 * (∫ x in q..q+n, integrand q s 1 x) =
      (s+2)*(s+3) * (∫ x in q..q+n, integrand q (s+2) 2 x) from by
    apply Eventually.of_forall
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : q ≤ q+(n:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      have h1 : q+(n:ℝ) ≤ q+n+1 := by linarith
      rw [Nat.cast_succ, ← add_assoc,
        ← intervalIntegral.integral_add_adjacent_intervals (intI i₀ le_rfl hn) (intI i₀ hn h1),
        ← intervalIntegral.integral_add_adjacent_intervals (intI i₁ le_rfl hn) (intI i₁ hn h1),
        ← intervalIntegral.integral_add_adjacent_intervals (intI i₂ le_rfl hn) (intI i₂ hn h1)]
      linear_combination ih + correction_cell hq s n)) lr
  simp only [integrand, pow_zero, one_mul, pow_one] at h
  rw [integral_Ioi_cpow_of_lt (a := -s-2) (by simp; linarith) hq,
    show -s-2+1 = -s-1 by ring, show -s-1 = -(s+1) by ring, neg_div_neg_eq] at h
  rw [show -s-1 = -(s+1) by ring]
  exact h

end RiemannResearch.Analysis.HurwitzEulerMaclaurin
