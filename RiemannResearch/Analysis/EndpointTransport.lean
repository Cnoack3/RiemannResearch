/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite transport to a law on the endpoints

Each of N labelled atoms has mass 1/N. Row i sends p i of its mass to
zero and the rest to one. We use total rather than average cost so that
the empty sample also satisfies the finite comparison. For nonempty
samples the infimum of these costs divided by N is the primal W₁.
-/

noncomputable section
namespace RiemannResearch.Analysis.EndpointTransport

def Rows (p : ℕ → ℝ) (N : ℕ) (c : ℝ) : Prop :=
  (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∑ i ∈ Finset.range N, p i) = c*N

def cost (x p : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (p i*x i + (1-p i)*(1-x i))

def Plan (x : ℕ → ℝ) (N : ℕ) (c B : ℝ) : Prop :=
  ∃ p, Rows p N c ∧ cost x p N ≤ B

def wasserstein (x : ℕ → ℝ) (N : ℕ) (c : ℝ) : ℝ :=
  sInf {b : ℝ | Plan x N c b} / N

theorem Plan.mono {x N c B B'} (h : Plan x N c B) (hb : B ≤ B') : Plan x N c B' := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,h.trans hb⟩

theorem Plan.wasserstein_le {x N c B} (h : Plan x N c B)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : wasserstein x N c ≤ B / N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply csInf_le _ (show B ∈ {b : ℝ | Plan x N c b} from h)
  refine ⟨0,?_⟩
  rintro b ⟨p,hp,hh⟩
  refine le_trans ?_ hh
  apply Finset.sum_nonneg
  intro i _
  exact add_nonneg (mul_nonneg (hp.1 i).1 (hx i).1)
    (mul_nonneg (sub_nonneg.mpr (hp.1 i).2) (sub_nonneg.mpr (hx i).2))

/-- The optimal adjustment of the binary marginal costs exactly the absolute
difference between the desired and observed masses. -/
theorem adjust (y : ℕ → ℝ) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ∃ p, Rows p N c ∧ (∑ i ∈ Finset.range N, |p i - y i|) =
      |(∑ i ∈ Finset.range N, y i) - c*N| := by
  let Y := ∑ i ∈ Finset.range N, y i
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  rcases lt_trichotomy Y (c*N) with h | h | h
  · let t := (c*N-Y)/((N:ℝ)-Y)
    have hpos : 0 < (N:ℝ)-Y := sub_pos.mpr (h.trans_le (mul_le_of_le_one_left hN hc'))
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h.le) hpos.le
    have hu : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub (mul_le_of_le_one_left hN hc') le_rfl)
    let p := fun i => y i + t*(1-y i)
    have hp (i : ℕ) : y i ≤ p i :=
      le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (hy i).2))
    have hs : (∑ i ∈ Finset.range N, p i) = c*N := by
      simp only [p,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      change Y + t*((N:ℝ)-Y) = c*N
      rw [show t*((N:ℝ)-Y) = c*N-Y from div_mul_cancel₀ _ hpos.ne']
      ring
    refine ⟨p,⟨fun i => ⟨(hy i).1.trans (hp i),?_⟩,hs⟩,?_⟩
    · unfold p
      linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (hy i).2) hu]
    · simp_rw [fun i => abs_of_nonneg (sub_nonneg.mpr (hp i))]
      rw [Finset.sum_sub_distrib,hs,abs_of_nonpos (sub_nonpos.mpr h.le)]
      ring
  · refine ⟨y,⟨hy,h⟩,?_⟩
    change _ = |Y-c*N|
    simp [h]
  · let t := c*N/Y
    have hpos := (mul_nonneg hc hN).trans_lt h
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hc hN) hpos.le
    have hu : t ≤ 1 := (div_le_one hpos).mpr h.le
    let p := fun i => t*y i
    have hp (i : ℕ) : p i ≤ y i := mul_le_of_le_one_left (hy i).1 hu
    have hs : (∑ i ∈ Finset.range N, p i) = c*N := by
      unfold p
      rw [← Finset.mul_sum]
      exact div_mul_cancel₀ _ hpos.ne'
    refine ⟨p,⟨fun i => ⟨mul_nonneg ht (hy i).1,(hp i).trans (hy i).2⟩,hs⟩,?_⟩
    simp_rw [fun i => abs_of_nonpos (sub_nonpos.mpr (hp i))]
    rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib,hs,
      abs_of_nonneg (sub_nonneg.mpr h.le)]
    ring

theorem from_binary (x y : ℕ → ℝ) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (hxy : ∀ i, 1-y i ≤ x i) :
    Plan x N c ((∑ i ∈ Finset.range N, (x i - (1-y i))) +
      |(∑ i ∈ Finset.range N, y i) - c*N|) := by
  obtain ⟨p,hp,he⟩ := adjust y N hc hc' (fun i => by
    rcases hy i with h | h <;> simp [h])
  refine ⟨p,hp,?_⟩
  rw [← he,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rcases hy i with h | h
  · have hi := hxy i
    rw [h] at hi
    have e : x i = 1 := le_antisymm (hx i).2 (by simpa using hi)
    simp [e,h,abs_of_nonneg (hp.1 i).1]
  · rw [h,abs_of_nonpos (sub_nonpos.mpr (hp.1 i).2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hp.1 i).2) (hx i).1]

theorem Plan.test {x N c B} (h : Plan x N c B) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (f : ℝ → ℝ) (hf : ∀ u v, |f u - f v| ≤ |u - v|) :
    |(∑ i ∈ Finset.range N, f (x i)) - (c*f 0 + (1-c)*f 1)*N| ≤ B := by
  obtain ⟨p,hp,hb⟩ := h
  have he : (c*f 0 + (1-c)*f 1)*N =
      ∑ i ∈ Finset.range N, (p i*f 0 + (1-p i)*f 1) := by
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,hp.2]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  rw [he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hb)
  intro i _
  rw [show f (x i) - (p i*f 0 + (1-p i)*f 1) =
    p i*(f (x i)-f 0) + (1-p i)*(f (x i)-f 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hp.1 i).1,abs_of_nonneg (sub_nonneg.mpr (hp.1 i).2)]
  have h₀ := hf (x i) 0
  have h₁ := hf (x i) 1
  rw [sub_zero,abs_of_nonneg (hx i).1] at h₀
  rw [abs_of_nonpos (sub_nonpos.mpr (hx i).2),neg_sub] at h₁
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ (hp.1 i).1)
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hp.1 i).2))

theorem Plan.concentration {x N c B} (h : Plan x N c B) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (∑ i ∈ Finset.range N, x i * (1 - x i)) ≤ B := by
  obtain ⟨p,hp,hb⟩ := h
  refine (Finset.sum_le_sum ?_).trans hb
  intro i _
  nlinarith only [mul_nonneg (hp.1 i).1 (sq_nonneg (x i)),
    mul_nonneg (sub_nonneg.mpr (hp.1 i).2) (sq_nonneg (1-x i))]

end RiemannResearch.Analysis.EndpointTransport
