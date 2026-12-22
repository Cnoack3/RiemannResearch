/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedMixedExpansion
import RiemannResearch.Analysis.TiltedBandwidth
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.FZCoarseTube
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reverse implication for the ordered tilted test

Source: Section 4 of THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md.
The probe has arbitrary fixed order. The unit interval estimate counts
labels, including all repetitions.
-/
noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate
open ActualZeroOrdinate UnifiedPrimeOrdinate PrimeTupleCountLaws

def box (T t : ℝ) : Finset (Copies T) :=
  univ.filter (fun i => t-1/2 < copyOrdinate T i ∧ copyOrdinate T i ≤ t-1/2+1)

theorem box_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 4 ≤ T → ∀ i : Copies T,
      ((box T (copyOrdinate T i)).card : ℝ) ≤ B * Real.log T := by
  obtain ⟨C,hC,h⟩ := local_zero_count
  refine ⟨C*2,by linarith,?_⟩
  intro T hT i
  let t := copyOrdinate T i
  have ht : 0 < t ∧ t ≤ T := (mem_cutoff.mp i.1.property).2
  have h₁ : |t-1/2| ≤ T+1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hl := Real.log_le_log (by positivity : 0 < |t-1/2|+3)
    (by nlinarith : |t-1/2|+3 ≤ T^2)
  rw [Real.log_pow] at hl
  push_cast at hl
  have he : ((box T t).card : ℝ) ≤ Ncount (t-1/2) (t-1/2+1) := by
    have h₀ := FZInterval.unit_count_le T (t-1/2)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h₀
    exact h₀
  exact he.trans ((h _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (by linarith)))

theorem response_bound (p : Probe) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ i : Copies T,
      response p T i ≤ A * (Real.log T)^p.k := by
  classical
  obtain ⟨B,hB,h⟩ := box_bound
  obtain ⟨C₀,hC₀⟩ := p.compact.exists_bound_of_continuousOn p.continuous.continuousOn
  obtain ⟨R,hR⟩ := p.compact.isBounded.exists_norm_le
  let C := |C₀| + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1+B^p.k*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop (4*Real.pi*R)] with T hT hl hr
  intro i
  let W := box T (copyOrdinate T i)
  let S := ((tuples p T).filter (fun v => v 0 = i)).filter (fun v => test p T v ≠ 0)
  let emb : (Fin p.k → ↥W) → Fin (p.k+1) → Copies T :=
    fun w => Fin.cons i (fun j => (w j).val)
  have hS : S ⊆ univ.image emb := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have he := (mem_filter.mp hv).2
    let x (j : Fin p.k) := Real.log T / (2*Real.pi) *
      (copyOrdinate T (v j.succ) - copyOrdinate T (v 0))
    have hnx := hR x (subset_tsupport p.f (show x ∈ Function.support p.f from hv'))
    have hw (j : Fin p.k) : v j.succ ∈ W := by
      have hx := (norm_le_pi_norm x j).trans hnx
      rw [Real.norm_eq_abs] at hx
      unfold x at hx
      rw [he, abs_mul, abs_of_pos (div_pos (by linarith) (by positivity) :
        0 < Real.log T / (2*Real.pi)), div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hx
      have hh : |copyOrdinate T (v j.succ) - copyOrdinate T i| < 1/2 := by
        by_contra! hf
        nlinarith only [hx,hr,mul_le_mul_of_nonneg_left hf (show 0 ≤ Real.log T by linarith)]
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hh
      exact mem_filter.mpr ⟨mem_univ _,by constructor <;> linarith⟩
    refine mem_image.mpr ⟨fun j => ⟨_,hw j⟩,mem_univ _,?_⟩
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa [emb] using he.symm
    · simp [emb]
  have hcard : S.card ≤ W.card^p.k := by
    simpa [Fintype.card_fun] using (card_le_card hS).trans card_image_le
  have hc : (S.card : ℝ) ≤ (B * Real.log T)^p.k :=
    (show (S.card : ℝ) ≤ (W.card : ℝ)^p.k by exact_mod_cast hcard).trans
      (pow_le_pow_left₀ (by positivity) (h T hT i) _)
  have hsum : ∑ v ∈ S, test p T v ≤ ∑ _v ∈ S, C := by
    refine sum_le_sum fun v hv => ?_
    have hh := (mem_filter.mp hv).2
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (hC₀ _ (subset_tsupport p.f hh)).trans ((le_abs_self _).trans (by unfold C; linarith))
  rw [sum_const, nsmul_eq_mul] at hsum
  have he : response p T i = 1 + ∑ v ∈ S, test p T v := by
    unfold S response
    conv_rhs => rw [sum_filter]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : test p T v = 0 <;> simp [hv]
  rw [he, add_mul, one_mul]
  refine add_le_add (one_le_pow₀ hl) (hsum.trans ?_)
  refine (mul_le_mul_of_nonneg_right hc hC.le).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem polylog_count (k : ℕ) :
    Tendsto (fun t : ℝ => Real.log t ^ k / (Ncount 0 t : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => Real.log t ^ k / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_pow_atTop (1:ℝ) k (by norm_num)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_count_ge_log, eventually_gt_atTop (0:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (16*Real.pi)] with t hn ht hl
  have hlog : 0 ≤ Real.log t := (by positivity : 0 ≤ 16*Real.pi).trans hl
  have htn : t ≤ (Ncount 0 t : ℝ) := by
    refine le_trans ?_ hn
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hl ht.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) ht htn

theorem exp_sum_bound {ι : Type*} [Fintype ι] (u : ι → ℝ)
    {A : ℝ} (hn : 0 < (Fintype.card ι : ℝ))
    (hu : ∀ i, |u i| ≤ A / (Fintype.card ι : ℝ)) (hA : A / (Fintype.card ι : ℝ) ≤ 1) :
    (∑ i, Real.exp (u i)) ≤ (Fintype.card ι : ℝ) + (∑ i, u i) +
      A^2 / (Fintype.card ι : ℝ) * Real.exp 1 / 2 := by
  let N := (Fintype.card ι : ℝ)
  have hi (i : ι) : Real.exp (u i) ≤ 1 + u i + (A/N)^2 * Real.exp 1 / 2 := by
    refine (exp_quadratic _).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num)))
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ((hu i).trans hA)) (Real.exp_pos _).le (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
  refine (sum_le_sum fun i _ => hi i).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  unfold N
  exact le_of_eq (by field_simp)

theorem taylor_small (D : Finset ℕ) {X : ℕ} (hx : 1 ≤ X) (p : Probe)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop,
      let u := tilt D X p b T
      max (∑ i, Real.exp (u i)) (∑ i, Real.exp (-u i)) <
        (Ncount 0 T : ℝ) + |∑ i, u i| + 1 := by
  obtain ⟨A,hA,h⟩ := response_bound p
  let C := b * ((|rate D X| + 1)*A + |model D p|)
  have hC : 0 < C := by unfold C; positivity
  have h₁ := (polylog_count p.k).const_mul C
  have h₂ := (((polylog_count (p.k*2)).const_mul (C^2)).mul_const (Real.exp 1)).div_const 2
  simp only [mul_zero, zero_mul, zero_div] at h₁ h₂
  filter_upwards [h,uniform_signal D hx zero_lt_one, eventually_count_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    h₁.eventually (gt_mem_nhds zero_lt_one),h₂.eventually (gt_mem_nhds zero_lt_one)]
      with T hF hs hn hl ht hq
  let u := tilt D X p b T
  let H := C * (Real.log T)^p.k
  have hH : H / (Fintype.card (Copies T) : ℝ) ≤ 1 := by
    rw [card_copies]
    unfold H
    rw [mul_div_assoc]
    exact le_of_lt ht
  have hq' : H^2 / (Ncount 0 T : ℝ) * Real.exp 1 / 2 < 1 := by
    unfold H
    rw [mul_pow, ← pow_mul, mul_div_assoc (C^2)]
    exact hq
  have hu (i : Copies T) : |u i| ≤ H / (Fintype.card (Copies T) : ℝ) := by
    unfold u tilt
    rw [card_copies, abs_div, abs_of_pos (by positivity : 0 < (Ncount 0 T : ℝ)),
      abs_mul, abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hs' : |signal D X T (copyOrdinate T i)| ≤ |rate D X| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (signal D X T (copyOrdinate T i)) (rate D X),
        hs (copyOrdinate T i)]
    unfold H C
    rw [mul_assoc b, add_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hb.le
    rw [abs_mul, abs_of_nonneg (response_nonneg p T i), mul_assoc]
    exact add_le_add (mul_le_mul hs' (hF i) (response_nonneg p T i) (by positivity))
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hl))
  have hn' : 0 < (Fintype.card (Copies T) : ℝ) := by rw [card_copies]; positivity
  have hpos := exp_sum_bound u hn' hu hH
  have hneg := exp_sum_bound (fun i => -u i) hn' (fun i => by rw [abs_neg]; exact hu i) hH
  rw [card_copies] at hpos hneg
  rw [sum_neg_distrib] at hneg
  change max (∑ i, Real.exp (u i)) (∑ i, Real.exp (-u i)) < (Ncount 0 T : ℝ) + |∑ i, u i| + 1
  exact max_lt (by linarith only [hpos,hq', le_abs_self (∑ i, u i)])
    (by linarith only [hneg,hq', neg_le_abs (∑ i, u i)])

theorem moment_limit (D : Finset ℕ) {X : ℕ} (hx : 1 ≤ X) {p : Probe}
    (hg : Tendsto (bulk p) atTop (𝓝 (target p))) :
    Tendsto (moment D X p) atTop (𝓝 (rate D X * (1 + target p))) := by
  have h := (hg.const_add 1).const_mul (rate D X)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let A := |target p| + 2
  have ha : 0 < A := by unfold A; positivity
  filter_upwards [eventually_count_pos, uniform_signal D hx
    (by positivity : 0 < ε/2/A), Metric.tendsto_nhds.mp hg 1 zero_lt_one,
    Metric.tendsto_nhds.mp h (ε/2) (by positivity)] with T hn hs h₁ h₂
  rw [Real.dist_eq] at h₁
  refine (dist_triangle _ (rate D X * (1 + bulk p T)) _).trans_lt ?_
  rw [Real.dist_eq]
  have hB : 1 + bulk p T ≤ A := by
    unfold A
    linarith [(abs_lt.mp h₁).2,le_abs_self (target p)]
  have hu := (transfer_error p hn hs).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))
  rw [div_mul_cancel₀ _ ha.ne'] at hu
  linarith

theorem bound_of_conclusions (rh : RiemannHypothesis) {D : Finset ℕ}
    (hs : ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1)
    (hg : GUE) (hl : HardyLittlewood D) : Bound D := by
  intro p b hb
  have h₁ : Tendsto (fun X => rate D X * (1 + target p)) atTop (𝓝 (model D p)) :=
    (show Tendsto (rate D) atTop (𝓝 (tupleSingularSeries D)) from hl).mul_const _
  filter_upwards [eventually_ge_atTop (1:ℕ),
    Metric.tendsto_nhds.mp h₁ (1/b/2) (by positivity)] with X hx hX
  filter_upwards [eventually_count_pos, taylor_small D hx p hb,
    Metric.tendsto_nhds.mp (moment_limit D hx (hg p)) (1/b/2) (by positivity)]
    with T hn ht hT
  have hi : Function.Injective (copyOrdinate T) := by
    apply (copyOrdinate_injective_iff T).mpr
    intro ρ hρ
    exact ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1,hs _ (mem_cutoff.mp hρ).1⟩
  rw [← card_copies, common_band_exact]
  refine ⟨hi,?_⟩
  rw [card_copies]
  have hm : |moment D X p T - model D p| < 1 / b := by
    rw [← Real.dist_eq]
    refine (dist_triangle _ (rate D X * (1 + target p)) _).trans_lt ?_
    linarith
  have hsum : |∑ i, tilt D X p b T i| < 1 := by
    rw [tilt_sum _ _ _ _ hn, abs_mul, abs_of_pos hb, mul_comm b]
    exact (lt_div_iff₀ hb).mp hm
  exact ht.trans (by linarith)

theorem bound_iff_conclusions (rh : RiemannHypothesis) {D : Finset ℕ}
    (hd : 0 < tupleSingularSeries D) :
    Bound D ↔ (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ∧ GUE ∧ HardyLittlewood D :=
  ⟨fun h => ⟨simple_of_bound h,gue_of_bound h hd,hl_of_bound h⟩,
    fun h => bound_of_conclusions rh h.1 h.2.1 h.2.2⟩

theorem twin_bound_iff (rh : RiemannHypothesis) :
    Bound twin ↔ (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ∧ GUE ∧ HardyLittlewood twin :=
  bound_iff_conclusions rh twin_series_pos

end RiemannResearch.Analysis.TiltedPrimeOrdinate
