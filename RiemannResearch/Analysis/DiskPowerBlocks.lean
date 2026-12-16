/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DiskPowerDetection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detection on a prescribed block of powers

Source: The Critical Line, signed prime average. This is a Turán-type
estimate for the disk poles. We use the project's one_sided_peak at
stride M and propagate the first n readings forward by removing one
base at a time. The resulting loss permits a short terminal block in
the prime test. Repeated bases and collisions under powering are allowed.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.DiskPowerDetection

variable {ι : Type*}

def traceAt (S : Finset ι) (z c : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ S, c i * z i ^ j

/-- Exact first-order difference eliminates the chosen occurrence. -/
theorem trace_step [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S)
    (z c : ι → ℂ) (j : ℕ) :
    traceAt (insert a S) z c (j+1) - z a * traceAt (insert a S) z c j =
      traceAt S z (fun i => c i * (z i - z a)) j := by
  simp only [traceAt, Finset.sum_insert ha, mul_add, Finset.mul_sum]
  rw [add_sub_add_comm, show c a * z a ^ (j+1) - z a * (c a * z a ^ j) = 0 by
    rw [pow_succ]; ring, zero_add, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Propagate a consecutive block through time T without dividing by
any difference of bases. -/
theorem power_propagation (S : Finset ι) (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (T : ℕ) {B : ℝ} (hb : 0 ≤ B) (h : ∀ j < S.card, ‖traceAt S z c j‖ ≤ B) :
    ∀ k ≤ T, ‖traceAt S z c k‖ ≤ (1 + 2*(T:ℝ)) ^ S.card * B := by
  classical
  induction S using Finset.induction_on generalizing c B with
  | empty => intro k _; simpa [traceAt] using hb
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h ⊢
    let f := traceAt (insert a S) z c
    let g := traceAt S z (fun i => c i * (z i - z a))
    have hd (j : ℕ) : f (j+1) - z a * f j = g j := trace_step ha z c j
    have hm (j : ℕ) : ‖z a * f j‖ ≤ ‖f j‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz a)
    have hg : ∀ j < S.card, ‖g j‖ ≤ 2*B := by
      intro j hj
      rw [← hd]
      have h₀ : ‖f j‖ ≤ B := h j (by omega)
      have h₁ : ‖f (j+1)‖ ≤ B := h (j+1) (by omega)
      exact (norm_sub_le _ _).trans (by linarith only [h₁,hm j,h₀])
    let P := (1+2*(T:ℝ))^S.card
    have hi : ∀ k ≤ T, ‖g k‖ ≤ P*(2*B) :=
      ih (fun i => c i * (z i - z a)) (show 0 ≤ 2*B by positivity) hg
    have hf : ∀ k ≤ T, ‖f k‖ ≤ B + (k:ℝ)*(P*(2*B)) := by
      intro k hk
      induction k with
      | zero => simpa using h 0 (Nat.succ_pos _)
      | succ k ihk =>
        rw [show f (k+1) = g k + z a * f k from sub_eq_iff_eq_add.mp (hd k)]
        refine (norm_add_le _ _).trans ?_
        push_cast
        linarith only [hi k (by omega), hm k, ihk (by omega)]
    intro k hk
    have hp : 1 ≤ P := one_le_pow₀ (by simp)
    refine (hf k hk).trans ?_
    rw [pow_succ]
    change _ ≤ P * (1 + 2*(T:ℝ)) * B
    have hkb := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk)
      (show 0 ≤ P*(2*B) from mul_nonneg (zero_le_one.trans hp) (by positivity))
    linarith only [hkb, le_mul_of_one_le_left hb hp]

/-- A normalized power sum cannot stay small throughout any prescribed
block of n consecutive powers. The block starts at M, not at zero. -/
theorem block_power_peak [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (i : ι) (hi : ‖z i‖ = 1) {M : ℕ} (hM : 0 < M) :
    ∃ j < Fintype.card ι, 1 / 4 <
      (1 + 2*((M*(8*Fintype.card ι) : ℕ):ℝ)) ^ Fintype.card ι *
        ‖∑ a, z a ^ (M+j)‖ := by
  classical
  let n := Fintype.card ι
  let T := M*(8*n)
  let c (a : ι) := z a ^ M
  let p := traceAt Finset.univ z c
  have he (k : ℕ) : p k = ∑ a, z a ^ (M+k) := by simp only [p, traceAt, c, pow_add]
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range n) (fun k => ‖p k‖)
    ⟨0, Finset.mem_range.mpr hn⟩
  have hb : ∀ k < (Finset.univ : Finset ι).card, ‖p k‖ ≤ ‖p j‖ := by
    simpa only [Finset.card_univ, Finset.mem_range, n] using hmax
  obtain ⟨m,hm,hupper,hpeak⟩ := one_sided_peak (fun a => z a ^ M)
    (fun a => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz a))
    i (by rw [norm_pow,hi,one_pow])
  let k := M*m-M
  have hk : k ≤ T := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left M hupper)
  have heq : M+k = M*m := Nat.add_sub_of_le (Nat.le_mul_of_pos_right M hm)
  have hl : 1/4 < (p k).re := by
    rw [he, heq, Complex.re_sum]
    simpa only [pow_mul] using hpeak
  refine ⟨j, Finset.mem_range.mp hj, ?_⟩
  rw [← he j]
  exact (hl.trans_le (Complex.re_le_norm _)).trans_le
    (power_propagation Finset.univ z c hz T (norm_nonneg (p j)) hb k hk)

#print axioms trace_step
#print axioms power_propagation
#print axioms block_power_peak

end RiemannResearch.Analysis.DiskPowerDetection
