/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FourierWeakTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Critical Fourier tails from separate doubling shells

Source: the Compact Orbit critical Sobolev question. The sum of the
shell energies need not converge. All bounds on a shell are stated for
finite subsets, avoiding any preliminary summability hypothesis.
-/

noncomputable section
open Filter RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FMZCriticalSobolev

variable {d : ℕ} {a : (Fin d → ℤ) → ℂ}

/-- Uniform little-o of the critical energy on the shells (R,2R]. -/
def VanishingShellEnergy (a : (Fin d → ℤ) → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
    ∀ s : Finset (Fin d → ℤ), (∀ k ∈ s, R < ‖k‖ ∧ ‖k‖ ≤ 2*R) →
      ∑ k ∈ s, energy a k ≤ ε

theorem shellEnergy_of_summable (ha : Summable (energy a)) : VanishingShellEnergy a := by
  classical
  have hn (k) : 0 ≤ energy a k := by unfold energy; positivity
  let f := fun R : ℝ => fun k => if R < ‖k‖ then energy a k else 0
  have hm (R k) : ‖f R k‖ ≤ energy a k := by
    simp only [f,Real.norm_eq_abs]
    split <;> simp [abs_of_nonneg (hn k),hn]
  have hl : Tendsto (fun R => ∑' k, f R k) atTop (𝓝 0) := by
    have hp (k : Fin d → ℤ) : Tendsto (fun R => f R k) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ‖k‖] with R hR
      simp [f,not_lt.mpr hR]
    simpa using tendsto_tsum_of_dominated_convergence ha hp (Eventually.of_forall hm)
  intro ε hε
  filter_upwards [hl.eventually_le_const hε] with R hR s hs
  have hf := ha.of_norm_bounded (f := f R) (hm R)
  exact (Finset.sum_congr rfl (fun k hk => (if_pos (hs k hk).1 :
    f R k = energy a k).symm)).le.trans ((hf.sum_le_tsum s
      (fun k _ => by unfold f; split <;> simp [hn])).trans hR)

theorem finite_shell_mass {R ε : ℝ} (hR : 2 ≤ R) (s : Finset (Fin d → ℤ))
    (hs : ∀ k ∈ s, R < ‖k‖) (he : ∑ k ∈ s, energy a k ≤ ε) :
    R * (∑ k ∈ s, ‖a k‖) ≤ 2 * Real.sqrt (ε * (2*5^d)) := by
  let n := ⌊R⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx : (n:ℝ) ≤ R := Nat.floor_le (by linarith)
  have hy : R ≤ 2*(n:ℝ) := by
    have h : R < (n:ℝ)+1 := Nat.lt_floor_add_one R
    linarith
  have hi := inverse_weight_sum_le hn s (fun k hk => hx.trans_lt (hs k hk))
  have hp : 0 ≤ ∑ k ∈ s, energy a k := Finset.sum_nonneg
    (fun k _ => by unfold energy; positivity)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun k => ‖a k‖)
    (f := energy a) (g := fun k => ((1+‖k‖)^(d+2))⁻¹)
    (fun k _ => by unfold energy; positivity) (fun _ _ => by positivity) (fun k _ => by
      unfold energy
      rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one])
  have h := hcs.trans (mul_le_mul he hi
    (Finset.sum_nonneg (fun _ _ => by positivity)) (hp.trans he))
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hn')] at h
  have hz : 0 ≤ ∑ k ∈ s, ‖a k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu : (n:ℝ) * (∑ k ∈ s, ‖a k‖) ≤ Real.sqrt (ε * (2*5^d)) := by
    rw [← Real.sqrt_sq (mul_nonneg hn'.le hz)]
    apply Real.sqrt_le_sqrt
    simpa only [mul_pow,mul_comm] using h
  linarith only [hu,mul_le_mul_of_nonneg_right hy hz]

/-- Summing the geometric series via a finite induction. The cutoff is
chosen after the finite test set, so the result also proves summability. -/
theorem shell_tail_bound {R ε : ℝ} (hR : 2 ≤ R)
    (he : ∀ r ≥ R, ∀ s : Finset (Fin d → ℤ),
      (∀ k ∈ s, r < ‖k‖ ∧ ‖k‖ ≤ 2*r) → ∑ k ∈ s, energy a k ≤ ε)
    (s : Finset (Fin d → ℤ)) (hs : ∀ k ∈ s, R < ‖k‖) :
    R * (∑ k ∈ s, ‖a k‖) ≤ 4 * Real.sqrt (ε * (2*5^d)) := by
  classical
  have haux (n : ℕ) (r : ℝ) (hr : R ≤ r) (t : Finset (Fin d → ℤ))
      (ht : ∀ k ∈ t, r < ‖k‖ ∧ ‖k‖ ≤ 2^n * r) :
      r * (∑ k ∈ t, ‖a k‖) ≤ 4 * Real.sqrt (ε * (2*5^d)) := by
    induction n generalizing r t with
    | zero =>
      have ht' : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
        have h := ht k hk
        simp only [pow_zero,one_mul] at h
        exact (not_le_of_gt h.1 h.2).elim
      rw [ht', Finset.sum_empty, mul_zero]
      positivity
    | succ n ih =>
      let P := fun k : Fin d → ℤ => ‖k‖ ≤ 2*r
      have hl (k) (hk : k ∈ t.filter P) : r < ‖k‖ ∧ ‖k‖ ≤ 2*r :=
        ⟨(ht k (Finset.mem_filter.mp hk).1).1,(Finset.mem_filter.mp hk).2⟩
      have h1 := finite_shell_mass (hR.trans hr) _ (fun k hk => (hl k hk).1)
        (he r hr _ hl)
      have h2 := ih (2*r) (by linarith) (t.filter fun k => ¬ P k) (by
        intro k hk
        obtain ⟨hk',hh⟩ := Finset.mem_filter.mp hk
        refine ⟨lt_of_not_ge hh, (ht k hk').2.trans_eq ?_⟩
        rw [pow_succ]; ring)
      rw [← Finset.sum_filter_add_sum_filter_not t P]
      linarith only [h1,h2]
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const
    (by linarith : 0 < R)).eventually_ge_atTop (∑ k ∈ s, ‖k‖)).exists
  exact haux n R le_rfl s fun k hk => ⟨hs k hk,
    (Finset.single_le_sum (f := fun i => ‖i‖) (fun i _ => norm_nonneg i) hk).trans hn⟩

theorem shell_summable (ha : VanishingShellEnergy a) : Summable (fun k => ‖a k‖) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.1 (ha 1 one_pos)
  let R := max A 2
  have hr : 2 ≤ R := le_max_right _ _
  have hr' : 0 < R := by linarith
  refine summable_of_sum_le (fun k => norm_nonneg _) (c :=
    (∑ k ∈ latticeCube d ⌈R⌉₊, ‖a k‖) + 4 * Real.sqrt (1 * (2*5^d)) / R) ?_
  intro s
  let P := fun k : Fin d → ℤ => ‖k‖ ≤ R
  rw [← Finset.sum_filter_add_sum_filter_not s P]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
      mem_latticeCube k (le_trans (Finset.mem_filter.mp hk).2 (Nat.le_ceil R)))
      (fun k _ _ => norm_nonneg _)
  · rw [le_div_iff₀ hr', mul_comm]
    exact shell_tail_bound hr (fun r hh => hA r ((le_max_left _ _).trans hh)) _
      (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)

theorem shell_weak_tail (ha : VanishingShellEnergy a) :
    Tendsto (fun R : ℝ => R * modeTail a (fun k => ‖k‖) R) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B : ℝ := (ε/8)^2 / (2*5^d)
  have hp : 0 < B := by unfold B; positivity
  obtain ⟨A,hA⟩ := eventually_atTop.1 (ha B hp)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (2:ℝ)] with R hr hR
  have he : 4 * Real.sqrt (B * (2*5^d)) < ε := by
    rw [show B * (2*5^d) = (ε/8)^2 from div_mul_cancel₀ _ (by positivity),
      Real.sqrt_sq (by positivity)]
    linarith
  have hr' : 0 ≤ R := by linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hr' (modeTail_nonneg ..))]
  refine lt_of_le_of_lt ?_ he
  unfold modeTail
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le
  · intro k
    simp only [Pi.zero_apply]
    split <;> positivity
  · intro s
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    exact shell_tail_bound hR (fun r hh => hA r (hr.trans hh)) _
      (fun k hk => (Finset.mem_filter.mp hk).2)

/--
info: 'RiemannResearch.Analysis.FMZCriticalSobolev.shell_tail_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shell_tail_bound

/--
info: 'RiemannResearch.Analysis.FMZCriticalSobolev.shell_summable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shell_summable

/--
info: 'RiemannResearch.Analysis.FMZCriticalSobolev.shell_weak_tail'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shell_weak_tail

end RiemannResearch.Analysis.FMZCriticalSobolev
