/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunWeightedHalf
import RiemannResearch.Analysis.RunWindowLayers
import RiemannResearch.Analysis.RunBanachDensity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Two intervals suffice under one loss constraint

For finite mixtures center both cost and reading at their means. If no
single component improves both, use the least ratio of reading excess
to cost slack. A supporting line then either gives a two-point witness
or contradicts the vanishing weighted mean.

For lengths n,m with 1/n > ε ≥ 1/m, the largest feasible mass at n is
(ε - 1/m)/(1/n - 1/m). The objective is affine in this mass, so checking
zero and this endpoint suffices. When both lengths are feasible, use the
better of the two means. When both costs exceed ε the pair is infeasible.
The result is an infimum over pairs. No assertion of attainment across
all lengths is needed.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

namespace JumpWindow

private def integral (L : List Slice) (f : Slice → ℝ) :=
  (L.map fun I => I.weight * f I).sum

private theorem of_integral_zero (L : List Slice) (f : Slice → ℝ)
    (h : ∀ I ∈ L, 0 < I.weight → 0 ≤ f I) (he : integral L f = 0) :
    ∀ I ∈ L, 0 < I.weight → f I = 0 := by
  induction L with
  | nil => simp
  | cons I L ih =>
    have nn (J : Slice) (hj : J ∈ I :: L) : 0 ≤ J.weight * f J := by
      rcases J.weight_nonneg.eq_or_lt with h' | h'
      · rw [← h',zero_mul]
      exact mul_nonneg h'.le (h J hj h')
    have hI := nn I (by simp)
    have hL : 0 ≤ integral L f := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hx
      exact nn J (by simp [hJ])
    change I.weight * f I + integral L f = 0 at he
    intro J hJ hp
    rcases List.mem_cons.mp hJ with rfl | hJ
    · exact (mul_eq_zero.mp (show J.weight * f J = 0 by linarith)).resolve_left hp.ne'
    · exact ih (fun K hK => h K (by simp [hK])) (by linarith) J hJ hp

private theorem centered (L : List Slice) (h : (L.map Slice.weight).sum = 1)
    (f : Slice → ℝ) (a : ℝ) (he : integral L f = a) :
    integral L (fun I => f I - a) = 0 := by
  unfold integral at *
  simp only [sub_eq_add_neg,mul_add,List.sum_map_add,List.sum_map_mul_right,h,he]
  ring

private theorem integral_add_mul (L : List Slice) (f g : Slice → ℝ) (t : ℝ) :
    integral L (fun I => f I + t * g I) = integral L f + t * integral L g := by
  induction L with
  | nil => simp [integral]
  | cons I L ih =>
    simp only [integral,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem choose_two (L : List Slice) (hm : (L.map Slice.weight).sum = 1)
    (x y : Slice → ℝ) (hx : integral L x = 0) (hy : integral L y = 0) :
    ∃ I ∈ L, ∃ J ∈ L, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t*x I + (1-t)*x J ≤ 0 ∧ t*y I + (1-t)*y J ≤ 0 := by
  classical
  by_cases h : ∃ I ∈ L, x I ≤ 0 ∧ y I ≤ 0
  · obtain ⟨I,hi,hx',hy'⟩ := h
    exact ⟨I,hi,I,hi,1,by norm_num,le_rfl,by simpa,by simpa⟩
  have side (I : Slice) (hi : I ∈ L) (hI : x I ≤ 0) : 0 < y I :=
    lt_of_not_ge fun h' => h ⟨I,hi,hI,h'⟩
  have active : ∃ I ∈ L, 0 < I.weight := by
    by_contra! he
    have hh : (L.map Slice.weight).sum = 0 := by
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hw
      exact le_antisymm (he I hi) I.weight_nonneg
    linarith
  have neg : ∃ I ∈ L, 0 < I.weight ∧ x I < 0 := by
    by_contra! he
    have e := of_integral_zero L x he hx
    have e' := of_integral_zero L y (fun I hi hp => (side I hi (e I hi hp).le).le) hy
    obtain ⟨I,hi,hp⟩ := active
    exact (side I hi (e I hi hp).le).ne (e' I hi hp).symm
  have pos : ∃ I ∈ L, 0 < I.weight ∧ 0 < x I := by
    by_contra! he
    have hn : integral L (fun I => -x I) = 0 := by
      have e : ∀ K : List Slice, integral K (fun I => -x I) = -integral K x := by
        intro K
        induction K with
        | nil => simp [integral]
        | cons I K ih =>
          simp only [integral,List.map_cons,List.sum_cons] at ih ⊢
          rw [ih]
          ring
      rw [e,hx,neg_zero]
    obtain ⟨I,hi,hp,hn'⟩ := neg
    have e := of_integral_zero L _ (fun J hj hJ => neg_nonneg.mpr (he J hj hJ)) hn I hi hp
    linarith
  let S := L.toFinset.filter (fun I => x I < 0)
  have hS : S.Nonempty := by
    obtain ⟨I,hi,_,hn⟩ := neg
    exact ⟨I,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hn⟩⟩
  obtain ⟨I,hI,hmin⟩ := S.exists_min_image (fun J => y J / (-x J)) hS
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hI
  have hil := List.mem_toFinset.mp hi
  let c := y I / (-x I)
  have hc : c * (-x I) = y I := div_mul_cancel₀ _ (by linarith)
  have pair : ∃ J ∈ L, 0 < x J ∧ y J + c * x J ≤ 0 := by
    by_contra! he
    have nn : ∀ J ∈ L, 0 < J.weight → 0 ≤ y J + c * x J := by
      intro J hj _
      rcases lt_trichotomy (x J) 0 with hn | hz | hp
      · have hle : c ≤ y J / -x J :=
          hmin J (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj,hn⟩)
        linarith only [(le_div_iff₀ (by linarith : 0 < -x J)).mp hle]
      · simpa [hz] using (side J hj hz.le).le
      · exact (he J hj hp).le
    have eint : integral L (fun J => y J + c * x J) = 0 := by
      rw [integral_add_mul,hx,hy]
      ring
    obtain ⟨J,hj,hw,hp⟩ := pos
    exact (he J hj hp).ne (of_integral_zero L _ nn eint J hj hw).symm
  obtain ⟨J,hj,hp,hy'⟩ := pair
  have hd : 0 < x J - x I := by linarith
  refine ⟨I,hil,J,hj,x J / (x J - x I),div_nonneg hp.le hd.le,
    (div_le_iff₀ hd).mpr (by linarith),?_,?_⟩
  · apply le_of_eq
    field_simp
    ring
  · have h := mul_le_mul_of_nonneg_left hy' (neg_nonneg.mpr hi'.le)
    have eq := congrArg (fun z => z * x J) hc
    field_simp
    linarith only [h,eq]

/-- The pair is drawn from the finite decomposition. It weakly improves
both coordinates, even if other eligible intervals elsewhere are better. -/
theorem two_intervals (W : JumpWindow) (f : ℕ → ℝ) :
    ∃ I J : Slice, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t*I.cost + (1-t)*J.cost ≤ W.loss ∧
      t*I.mean f + (1-t)*J.mean f ≤ W.avg f := by
  obtain ⟨L,hm,hl,ha⟩ := W.interval_decomposition
  obtain ⟨I,_,J,_,t,ht,hu,hx,hy⟩ := choose_two L hm _ _
    (centered L hm Slice.cost W.loss hl)
    (centered L hm (fun I => I.mean f) (W.avg f) (ha f))
  exact ⟨I,J,t,ht,hu,by linarith only [hx],by linarith only [hy]⟩

private def box (I : Slice) (r : ℕ) : ℝ :=
  if I.first ≤ r ∧ r < I.first + I.size then I.cost else 0

private theorem box_nn (I : Slice) (r : ℕ) : 0 ≤ box I r := by
  unfold box Slice.cost
  split <;> positivity

private theorem box_sum (I : Slice) {n : ℕ} (hn : I.first + I.size ≤ n) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, box I i * f i) = I.mean f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Finset.sum_range_add,Finset.sum_range_add]
  have hleft : (∑ i ∈ Finset.range I.first, box I i * f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [box,not_le.mpr (Finset.mem_range.mp hi)]
  have hright : (∑ i ∈ Finset.range m, box I (I.first + I.size + i) *
      f (I.first + I.size + i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [box,if_neg (by omega),zero_mul]
  rw [hleft,hright,zero_add,add_zero,Slice.mean,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [box,if_pos (by omega),Slice.cost,div_mul_eq_mul_div,one_mul]

private theorem box_drop (I : Slice) {n : ℕ} (hn : I.first + I.size ≤ n) :
    (∑ i ∈ Finset.range n, max (box I i - box I (i+1)) 0) = I.cost := by
  have hp := I.pos
  rw [Finset.sum_eq_single_of_mem (I.first+I.size-1) (Finset.mem_range.mpr (by omega))]
  · rw [box,box,if_pos (by omega),if_neg (by omega),sub_zero,
      max_eq_left (by unfold Slice.cost; positivity)]
  intro i _ hi
  apply max_eq_right
  apply sub_nonpos.mpr
  by_cases h : I.first ≤ i ∧ i < I.first + I.size
  · rw [box,box,if_pos h,if_pos (by omega)]
  · rw [box,if_neg h]
    exact box_nn _ _

/-- Overlap can only reduce the positive-drop cost. -/
theorem mix_intervals (I J : Slice) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ W : JumpWindow, W.loss ≤ t*I.cost + (1-t)*J.cost ∧
      ∀ f, W.avg f = t*I.mean f + (1-t)*J.mean f := by
  let n := max (I.first + I.size) (J.first + J.size)
  have hi : I.first + I.size ≤ n := le_max_left _ _
  have hj : J.first + J.size ≤ n := le_max_right _ _
  let w := fun i => t * box I i + (1-t) * box J i
  have hs (f : ℕ → ℝ) : (∑ i ∈ Finset.range n, w i * f i) =
      t*I.mean f + (1-t)*J.mean f := by
    simp only [w,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      box_sum I hi,box_sum J hj]
  have hm (K : Slice) : K.mean (fun _ => 1) = 1 := by
    have hp := K.pos
    simp [Slice.mean,div_self (by positivity : (K.size:ℝ) ≠ 0)]
  have mass : ∑ i ∈ Finset.range n, w i = 1 := by
    simpa [hm] using hs (fun _ => 1)
  have he : w n = 0 := by
    simp [w,box,not_lt.mpr hi,not_lt.mpr hj]
  have ht' := sub_nonneg.mpr hu
  let W : JumpWindow := ⟨0,n,w,fun i => add_nonneg (mul_nonneg ht (box_nn _ _))
    (mul_nonneg ht' (box_nn _ _)),mass,he⟩
  refine ⟨W,?_,fun f => by simpa [avg,W] using hs f⟩
  rw [← box_drop I hi,← box_drop J hj,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply max_le
  · change w i - w (i+1) ≤ _
    unfold w
    rw [add_sub_add_comm,← mul_sub,← mul_sub]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht')
  · exact add_nonneg (mul_nonneg ht (le_max_right _ _)) (mul_nonneg ht' (le_max_right _ _))

private theorem pass_min {g : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    {t c b : ℝ} (ht : 0 ≤ t)
    (h : ∀ a : ℕ, b ≤ t * ((∑ i ∈ Finset.range n, g (a+i)) / n) + c) :
    b ≤ t * minFreq g n + c := by
  rcases ht.eq_or_lt with hz | hp
  · simpa [← hz] using h 0
  have hn' : (0:ℝ) < n := by positivity
  rw [← sub_le_iff_le_add,← div_le_iff₀' hp,minFreq,le_div_iff₀ hn']
  apply le_ciInf
  intro a
  rw [← le_div_iff₀ hn',div_le_iff₀' hp,sub_le_iff_le_add]
  exact h a

/-- Exact finite-budget dual test, valid even without an attaining pair. -/
theorem le_budget_iff_two {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    {ε : ℝ} (he : 0 < ε) (b : ℝ) :
    b ≤ budgetMin g ε ↔ ∀ n m : ℕ, 0 < n → 0 < m → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t * (1 / (n : ℝ)) + (1-t) * (1 / (m : ℝ)) ≤ ε →
      b ≤ t * minFreq g n + (1-t) * minFreq g m := by
  constructor
  · intro h n m hn hm t ht hu hε
    apply pass_min hn ht
    intro a
    rw [add_comm]
    apply pass_min hm (sub_nonneg.mpr hu)
    intro d
    let I : Slice := ⟨a,n,hn,1,zero_le_one⟩
    let J : Slice := ⟨d,m,hm,1,zero_le_one⟩
    obtain ⟨W,hw,ha⟩ := mix_intervals I J ht hu
    rw [add_comm]
    exact (h.trans (budget_le_avg hg (hw.trans hε))).trans_eq (ha g)
  · intro h
    obtain ⟨m,hm,hε⟩ := feasible_length he
    refine le_csInf ⟨_,uniform 0 m hm,(uniform_loss 0 m hm).trans_le hε,rfl⟩ ?_
    rintro _ ⟨W,hw,rfl⟩
    obtain ⟨I,J,t,ht,hu,hl,ha⟩ := two_intervals W g
    have hm' (K : Slice) : minFreq g K.size ≤ K.mean g :=
      div_le_div_of_nonneg_right (blockMin_le hg K.first K.size) (Nat.cast_nonneg _)
    exact (h _ _ I.pos J.pos t ht hu (hl.trans hw)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hm' I) ht)
        (mul_le_mul_of_nonneg_left (hm' J) (sub_nonneg.mpr hu))).trans ha)

end JumpWindow

#print axioms JumpWindow.two_intervals
#print axioms JumpWindow.mix_intervals
#print axioms JumpWindow.le_budget_iff_two

end RiemannResearch.Analysis.PrimeRuns
