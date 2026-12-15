import RiemannResearch.Analysis.FZBoxProjection
import Mathlib.Tactic

/-!
# A finite Gram estimate for a common horizontal weight

A dual vector of phases represents the sum of absolute values. Its
energy is controlled by row sums of the unmarked Gram matrix.
The application uses actual zero occurrences with analytic multiplicity.
See RH/FZVerticalAssembly.md for the Fourier convention.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


def aligning (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

theorem align_le (z : ℂ) : ‖aligning z‖ ≤ 1 := by
  rw [aligning, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  by_cases hz : z = 0
  · simp [hz]
  rw [div_self (norm_ne_zero_iff.mpr hz)]

theorem align_eq (z : ℂ) : aligning z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [aligning, div_mul_eq_mul_div, div_eq_iff hn, mul_comm (conj z), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]

theorem gram_energy {ι : Type*} [Fintype ι] (J : Finset ℤ) (f : ℤ → ι → ℂ)
    (b : ℤ → ℂ) :
    (↑(∑ i : ι, ‖∑ k ∈ J, b k * f k i‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ J, ∑ l ∈ J, b k * conj (b l) * ∑ i : ι, f k i * conj (f l i) := by
  let g (i : ι) := ∑ k ∈ J, b k * f k i
  have he (i : ι) : (↑(‖g i‖ ^ 2) : ℂ) = g i * conj (g i) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum]
  change (∑ i, (↑(‖g i‖ ^ 2) : ℂ)) = _
  simp_rw [he]
  unfold g
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := J) (t := J)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

theorem gram_l1 {ι : Type*} [Fintype ι] {J : Finset ℤ} {f : ℤ → ι → ℂ} {R : ℝ}
    (h : ∀ k ∈ J, (∑ l ∈ J, ‖∑ i : ι, f k i * conj (f l i)‖) ≤ R)
    (a : ι → ℝ) :
    (∑ k ∈ J, ‖∑ i : ι, f k i * (a i : ℂ)‖) ^ 2 ≤
      (∑ i : ι, a i ^ 2) * ((J.card : ℝ) * R) := by
  let s := fun k : ℤ => ∑ i : ι, f k i * (a i : ℂ)
  let b := fun k => aligning (s k)
  let g := fun i => ∑ k ∈ J, b k * f k i
  have h₁ : (∑ i : ι, ‖g i‖ ^ 2) ≤ (J.card : ℝ) * R := by
    have he := congrArg norm (gram_energy J f b)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at he
    refine he.le.trans ((_root_.norm_sum_le _ _).trans ?_)
    refine le_trans (b := ∑ _ ∈ J, R) (Finset.sum_le_sum fun k hk => ?_) (by simp)
    refine (_root_.norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans (h k hk))
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (align_le _) (norm_nonneg _) (align_le _)
  have he : (↑(∑ k ∈ J, ‖s k‖ : ℝ) : ℂ) = ∑ i : ι, (a i : ℂ) * g i := by
    rw [Complex.ofReal_sum]
    simp_rw [← align_eq (s _)]
    unfold g b
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hn := congrArg norm he
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
    norm_nonneg _)] at hn
  have hx : (∑ k ∈ J, ‖s k‖) ≤ ∑ i : ι, |a i| * ‖g i‖ :=
    hn.le.trans ((_root_.norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hx 2).trans ?_
  have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖g i‖)
  simp only [sq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left h₁ (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def phaseRow (α T : ℝ) (k : ℤ) (i : Copies T) :=
  ZeroOrdinate.phase (omega α k) (copyOrdinate T i)

theorem phase_gram_exact (α T : ℝ) (k l : ℤ) :
    (∑ i : Copies T, phaseRow α T k i * conj (phaseRow α T l i)) =
      ordinateSum T (omega α (k - l)) := by
  rw [ordinateSum, sum_eq_copies]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [phaseRow, ZeroOrdinate.phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  congr 1
  unfold omega copyOrdinate
  push_cast
  ring

theorem scaled_row_cost {P U L x : ℝ} (hu : 1 ≤ U) (hl : 0 < L)
    (hs : U ^ 3 ≤ L ^ 2) (hx : |x| ≤ 2 * P * U) :
    1 / L + (x / L) ^ 2 ≤ (1 + (2 * P) ^ 2) / U := by
  have hu0 : 0 < U := by linarith
  have huL : U ≤ L := by
    have h : U ^ 2 ≤ U ^ 3 := pow_le_pow_right₀ hu (by decide)
    nlinarith
  rw [add_div, div_pow]
  refine add_le_add (by gcongr) ?_
  rw [div_le_div_iff₀ (by positivity) hu0]
  have hsq : x ^ 2 ≤ (2 * P * U) ^ 2 := by rw [← sq_abs x]; gcongr
  linarith only [mul_le_mul_of_nonneg_right hsq hu0.le,
    mul_le_mul_of_nonneg_left hs (sq_nonneg (2 * P))]

theorem count_log_one :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) ≤ T * Real.log T := by
  simpa only [one_mul] using eventually_count_le_log_of_lt
    (show 1 / (2 * Real.pi) < 1 by rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_gt_three])

theorem gram_uniform {α : ℝ} (ha : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ K : ℕ, ((K : ℝ) + 1) ^ 3 ≤ (Real.log T) ^ 2 →
      2 * Real.pi * α * ((K : ℝ) + 1) ≤ Real.log T / 32 →
      ∀ k ∈ frequencyBlock K,
      (∑ l ∈ frequencyBlock K, ‖∑ i : Copies T, phaseRow α T k i * conj (phaseRow α T l i)‖)
        ≤ A * T * Real.log T := by
  let P := 2 * Real.pi * α
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨C, hC, hs⟩ := harmonic_band hp
  let B := C * (1 + (2 * P) ^ 2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1 + 2 * B, by positivity, ?_⟩
  filter_upwards [hs, eventually_count_pos, count_log_one, eventually_gt_atTop (1 : ℝ)] with
    T ht hn hN ht'
  intro K hK hK' k hk
  let U := (K : ℝ) + 1
  have hu : 1 ≤ U := by unfold U; simp
  have hu0 : 0 < U := by linarith
  have hl := Real.log_pos ht'
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  change P * U ≤ Real.log T / 32 at hK'
  let N := (Ncount 0 T : ℝ)
  have hc (l : ℤ) (hl' : l ∈ frequencyBlock K) :
      ‖ordinateSum T (omega α (k - l))‖ ≤ (if k = l then N else 0) + B / U * N := by
    by_cases he : k = l
    · rw [if_pos he, he, sub_self]
      have h0 : ordinateSum T (omega α 0) = (Ncount 0 T : ℂ) := by
        rw [ordinateSum, sum_eq_copies]
        have he (i : Copies T) : ZeroOrdinate.phase (omega α 0) i.1.1.im = 1 := by
          simp [omega, ZeroOrdinate.phase]
        simp only [he, Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, mul_one]
      rw [h0, Complex.norm_natCast]
      exact le_add_of_nonneg_right (by unfold N; positivity)
    have hu' : |omega α (k - l)| ≤ 2 * P * U := by
      rw [omega_abs ha]
      change P * |((k - l : ℤ) : ℝ)| ≤ _
      rw [Int.cast_sub]
      have hd := (abs_sub (k : ℝ) (l : ℝ)).trans
        (add_le_add (block_index hk).2 (block_index hl').2)
      unfold U
      linarith only [mul_le_mul_of_nonneg_left hd hp.le, hp]
    have hl' : P ≤ |omega α (k - l)| := by
      rw [omega_abs ha]
      exact le_mul_of_one_le_right hp.le (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he))
    have hw := ht _ hl' (by linarith)
    rw [norm_div, Complex.norm_natCast] at hw
    rw [if_neg he, zero_add]
    apply (div_le_iff₀ hn').mp
    refine hw.trans ((mul_le_mul_of_nonneg_left
      (scaled_row_cost hu hl hK hu') hC.le).trans_eq ?_)
    unfold B
    ring
  simp_rw [phase_gram_exact]
  refine (Finset.sum_le_sum hc).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hk, Finset.sum_const, nsmul_eq_mul]
  have hc' : ((frequencyBlock K).card : ℝ) ≤ 2 * U := (block_size K).trans (by unfold U; linarith)
  have hn0 : 0 ≤ N := hn'.le
  have hmul := mul_le_mul_of_nonneg_right hc' (show 0 ≤ B / U * N by positivity)
  rw [show 2 * U * (B / U * N) = 2 * B * N by field_simp] at hmul
  change N ≤ T * Real.log T at hN
  linarith only [hmul, hN, mul_le_mul_of_nonneg_left hN hB.le]

end RiemannResearch.Analysis.FZInterval
