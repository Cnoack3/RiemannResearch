import RiemannResearch.Analysis.FZRatioPacking
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Absolute summation at all harmonics of a prescribed step

See RH/FZPhaseSelberg.md §3. The coefficients enter through the
stated envelope. No hypothesis on rational approximation of h is used.
-/

noncomputable section
open Set
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval

/-- Frequencies per shell grow at most linearly in its dyadic index. -/
theorem active_modes {h δ : ℝ} (hh : 0 < h) (hd : δ ≤ 1)
    (j : ℕ) (Q : Finset ℤ) (hq : ∀ q ∈ Q, ∃ x : ℕ × ℕ,
      0 < x.1 ∧ 0 < x.2 ∧ ratioSize x ≤ 4 * ((2 : ℝ) ^ j) ^ 2 ∧
        |logRatio x - h * q| ≤ δ) :
    (Q.card : ℝ) ≤ (1 + 6 / h) * ((j : ℝ) + 1) := by
  let U := 3 * ((j : ℝ) + 1)
  have hu : 0 ≤ U := by unfold U; positivity
  have hr : ∀ q ∈ Q, h * q ∈ Icc (-U) U := by
    intro q hq'
    obtain ⟨x, hx, hy, hs, hw⟩ := hq q hq'
    have ha := Real.log_nonneg (by exact_mod_cast hx : (1 : ℝ) ≤ x.1)
    have hb := Real.log_nonneg (by exact_mod_cast hy : (1 : ℝ) ≤ x.2)
    unfold ratioSize at hs
    have hl := Real.log_le_log (by positivity) hs
    rw [Real.log_mul (by positivity) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    obtain ⟨h₁, h₂'⟩ := abs_le.mp hw
    unfold logRatio at h₁ h₂'
    dsimp [U]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hs : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → h ≤ |h * q - h * r| := by
    intro q _ r _ hne
    rw [← mul_sub, abs_mul, abs_of_pos hh]
    apply le_mul_of_one_le_right hh.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact le_trans (show (1 : ℝ) ≤ -((q : ℝ) - r) by
        exact_mod_cast (by omega : (1 : ℤ) ≤ -(q - r)))
        (neg_le_abs _)
    · exact le_trans (show (1 : ℝ) ≤ (q : ℝ) - r by exact_mod_cast (by omega : (1 : ℤ) ≤ q - r))
        (le_abs_self _)
  refine (separated_card Q (fun q => h * q) hh (by linarith : -U ≤ U) hr hs).trans ?_
  unfold U
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem mode_series {r : ℝ} (hr : 0 < r) (hr' : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * r ^ j ≤ (1 - r)⁻¹ ^ 2 := by
  have h : 0 < 1 - r := by linarith
  let f (j : ℕ) := (1 + j * (1 - r)) * (1 - r)⁻¹ ^ 2 * r ^ j
  have hs (j : ℕ) : ((j : ℝ) + 1) * r ^ j = f j - f (j + 1) := by
    unfold f
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  simp_rw [hs]
  rw [Finset.sum_range_sub']
  have hf : 0 ≤ f N := by unfold f; positivity
  have hf0 : f 0 = (1 - r)⁻¹ ^ 2 := by simp [f]
  rw [hf0]
  exact sub_le_self _ hf

/-- Absolute summation over the actual rational frequencies. The width is
exp(-a log S) and the shell ceiling is exp(u log S). The coefficient left
after extracting 1/sqrt(rs) is allowed to grow as exp(b log D). -/
theorem resonance_sum {h a b u τ S M : ℝ} (hh : 0 < h) (ht : 0 < τ)
    (hb : b + τ ≤ 1) (hb' : 0 ≤ 1 + b + τ) (ha : 0 ≤ a)
    (hgap : (1 + b + τ) * u ≤ a) (hs : 1 ≤ S) (hm : 0 ≤ M)
    (N : ℕ) (Q : ℕ → Finset ℤ) (J : ℕ → ℤ → Finset (ℕ × ℕ))
    (f : ℕ → ℤ → ℕ × ℕ → ℂ)
    (hsize : ∀ j < N, ∀ q ∈ Q j, RatioBlock (J j q) (2 ^ j) ∧ (J j q).Nonempty)
    (hwidth : ∀ j < N, ∀ q ∈ Q j, ∀ x ∈ J j q,
      |logRatio x - h * q| ≤ Real.exp (-a * Real.log S))
    (hmax : ∀ j < N, ∀ q ∈ Q j, Real.log ((2 : ℝ) ^ j) ≤ u * Real.log S)
    (hcoeff : ∀ j < N, ∀ q ∈ Q j, ∀ x ∈ J j q,
      ‖f j q x‖ ≤ M * Real.exp ((b - 1) * Real.log ((2 : ℝ) ^ j))) :
    ∑ j ∈ Finset.range N, ∑ q ∈ Q j, ∑ x ∈ J j q, ‖f j q x‖ ≤
      11 * M * (1 + 6 / h) * (1 - Real.exp (-τ * Real.log 2))⁻¹ ^ 2 := by
  let r := Real.exp (-τ * Real.log 2)
  let δ := Real.exp (-a * Real.log S)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by norm_num)))
  have hδ : δ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg hs))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mode_series hr hr' N)
    (by positivity : 0 ≤ 11 * M * (1 + 6 / h)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hQ := active_modes hh hδ j (Q j) (by
    intro q hq
    obtain ⟨hB, x, hx⟩ := hsize j hj' q hq
    exact ⟨x, (hB.pos x hx).1, (hB.pos x hx).2, hB.size _ hx, hwidth j hj' q hq _ hx⟩)
  refine le_trans (b := ∑ _q ∈ Q j, 11 * M * r ^ j) ?_ ?_
  · refine Finset.sum_le_sum fun q hq => ?_
    let D := (2 : ℝ) ^ j
    have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
    have hL := Real.log_nonneg hD
    have hDj := zero_lt_one.trans_le hD
    have hrj : r ^ j = Real.exp (-τ * Real.log D) := by
      unfold r D
      rw [Real.log_pow, ← Real.exp_nat_mul]
      congr 1
      ring
    let E := Real.exp ((b - 1) * Real.log D)
    have he : 0 ≤ E := Real.exp_nonneg _
    have hd : 0 ≤ δ := Real.exp_nonneg _
    have he' : E ≤ r ^ j := by
      rw [hrj]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL)
    have hbnd : δ * D ^ 2 * E ≤ r ^ j := by
      have hm' : Real.log D ≤ u * Real.log S := hmax j hj' q hq
      have hu := mul_le_mul_of_nonneg_left hm' hb'
      have hv := mul_le_mul_of_nonneg_right hgap (Real.log_nonneg hs)
      have hd2 : D ^ 2 = Real.exp (2 * Real.log D) := by
        rw [two_mul, Real.exp_add, Real.exp_log hDj, sq]
      rw [hrj, hd2]
      unfold δ E
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    have hcount := ratio_block_card (hsize j hj' q hq).1 hd (hwidth j hj' q hq)
    have hc : ((J j q).card : ℝ) * E ≤ 11 * r ^ j := by
      change ((J j q).card : ℝ) ≤ 1 + 2 * δ * (4 * D ^ 2 + 1) at hcount
      have hc' := mul_le_mul_of_nonneg_right hcount he
      linarith only [hc', hbnd, he', mul_le_of_le_one_left he hδ]
    refine le_trans (b := ∑ _x ∈ J j q, M * E) (Finset.sum_le_sum (hcoeff j hj' q hq)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hc hm]
  · rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ 11 * M * r ^ j)]

#print axioms resonance_sum

end RiemannResearch.Analysis.FZInterval
