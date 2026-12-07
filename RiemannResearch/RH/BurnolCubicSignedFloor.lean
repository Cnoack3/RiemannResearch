import RiemannResearch.RH.BurnolCubicFloorSieve

/-!
# Signed summation by parts for the physical cubic Möbius error

Source: the user-provided Burnol research agenda (7 December 2026).
The survival differences include the terminal atom. Summation by parts
therefore gives one formula both inside and beyond the square cutoff.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

/-- The omitted reciprocal Möbius charge at a divisor index. -/
def omittedMobiusCharge (N d : ℕ) : ℝ :=
  (1 - cubicRowSurvival N d) * mobiusReciprocalSum d

theorem cubicRowSurvival_step (N d : ℕ) :
    cubicRowSurvival N d = cubicRowSurvival N (d + 1) + cubicRowAtom N d := by
  classical
  have hat : cubicRowAtom N d =
      ∑ y ∈ rowCutoffs N, if y = d then rowMass N y else 0 := by simp [cubicRowAtom]
  rw [hat, cubicRowSurvival, cubicRowSurvival, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rcases lt_trichotomy y d with hy | rfl | hy
  · simp [Nat.not_le_of_gt hy, show ¬ d + 1 ≤ y by omega, hy.ne]
  · simp
  · simp [hy.le, show d + 1 ≤ y by omega, hy.ne']

private theorem mobius_increment (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (mobiusReciprocalSum (k + 1) - mobiusReciprocalSum k) =
      (ArithmeticFunction.moebius (k + 1) : ℝ) := by
  rw [mobiusReciprocalSum_succ]
  push_cast
  field_simp
  <;> ring

/-- The telescoping coefficient formula also holds at N²+1. -/
theorem cubicFloorCoefficient_eq_increment (N k : ℕ) :
    cubicFloorCoefficient N (k + 1) = ((k + 1 : ℕ) : ℝ) *
      (mobiusReciprocalSum (k + 1) * cubicRowSurvival N (k + 1) -
        mobiusReciprocalSum k * cubicRowSurvival N k) := by
  have hat : cubicRowAtom N k = cubicRowSurvival N k - cubicRowSurvival N (k + 1) := by
    linarith only [cubicRowSurvival_step N k]
  rw [cubicFloorCoefficient, Nat.add_sub_cancel, ← mobius_increment, hat]
  ring

private theorem mobius_sub_coefficient (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (ArithmeticFunction.moebius d : ℝ) - cubicFloorCoefficient N d =
      (d : ℝ) * (omittedMobiusCharge N d - omittedMobiusCharge N (d - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [cubicFloorCoefficient_eq_increment, ← mobius_increment, Nat.succ_sub_one]
  unfold omittedMobiusCharge
  ring

private theorem value_eq_floor_sum_to_site {N : ℕ} (hN : 0 < N) (j : ℕ) :
    value N j = ∑ d ∈ Finset.Icc 1 j, cubicFloorCoefficient N d * ((j / d : ℕ) : ℝ) := by
  rw [value_eq_cubicFloorSieve]
  rcases le_total j (N ^ 2 + 1) with h | h
  · symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
    intro d hd hn
    have hl := (Finset.mem_Icc.mp hd).1
    have hu : j < d := lt_of_not_ge fun he => hn (Finset.mem_Icc.mpr ⟨hl, he⟩)
    simp [Nat.div_eq_of_lt hu]
  · apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
    intro d hd hn
    have hl := (Finset.mem_Icc.mp hd).1
    have hu : N ^ 2 + 1 < d := lt_of_not_ge fun he => hn (Finset.mem_Icc.mpr ⟨hl, he⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
    have hcap : N ≤ N ^ 2 := by cases N <;> nlinarith
    have hk : ¬ k ≤ N ^ 2 := by omega
    have hk' : ¬ k + 1 ≤ N ^ 2 := by omega
    simp [cubicFloorCoefficient_eq_increment, cubicRowSurvival_eq hN, hk, hk',
      show ¬ k ≤ N by omega, show ¬ k + 1 ≤ N by omega]

private theorem abel_Icc (g b : ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ Finset.Icc 1 n, (g d - g (d - 1)) * b d) =
      (∑ d ∈ Finset.Icc 1 n, g d * (b d - b (d + 1))) + g n * b (n + 1) - g 0 * b 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
    linear_combination ih

/-- Exact physical error at every positive site, with both signs of the
floor difference and the last sieve coefficient retained. -/
theorem error_eq_signed_floor_differences {N j : ℕ} (hN : 0 < N) (hj : 0 < j) :
    1 - value N j =
      ∑ d ∈ Finset.Icc (N + 1) j, omittedMobiusCharge N d *
        ((d : ℝ) * ((j / d : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) * ((j / (d + 1) : ℕ) : ℝ)) := by
  let b := fun d : ℕ => (d : ℝ) * ((j / d : ℕ) : ℝ)
  have hsum : (1 : ℝ) = ∑ d ∈ Finset.Icc 1 j, (ArithmeticFunction.moebius d : ℝ) * ((j / d : ℕ) : ℝ) := by
    have h := canonicalMobiusHead_floor_expansion j j
    simpa only [canonicalMobiusHead_exact j j hj le_rfl, Nat.div_eq_of_lt (Nat.lt_succ_self j),
      Nat.cast_zero, mul_zero, sub_zero] using h
  have hb : b (j + 1) = 0 := by simp [b, Nat.div_eq_of_lt (Nat.lt_succ_self j)]
  have hg : omittedMobiusCharge N 0 = 0 := by simp [omittedMobiusCharge, mobiusReciprocalSum]
  calc
    1 - value N j =
        ∑ d ∈ Finset.Icc 1 j,
          ((ArithmeticFunction.moebius d : ℝ) - cubicFloorCoefficient N d) * ((j / d : ℕ) : ℝ) := by
      rw [hsum, value_eq_floor_sum_to_site hN]
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ = ∑ d ∈ Finset.Icc 1 j, (omittedMobiusCharge N d - omittedMobiusCharge N (d - 1)) * b d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [mobius_sub_coefficient N (Finset.mem_Icc.mp hd).1]
      dsimp only [b]
      ring
    _ = ∑ d ∈ Finset.Icc 1 j, omittedMobiusCharge N d * (b d - b (d + 1)) := by
      simpa only [hg, hb, mul_zero, zero_mul, add_zero, sub_zero] using abel_Icc (omittedMobiusCharge N) b j
    _ = ∑ d ∈ Finset.Icc (N + 1) j, omittedMobiusCharge N d * (b d - b (d + 1)) := by
      symm
      apply Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl)
      intro d hd hn
      have hh := (Finset.mem_Icc.mp hd).2
      have hlo : d ≤ N := by
        by_contra! he
        exact hn (Finset.mem_Icc.mpr ⟨he, hh⟩)
      simp [omittedMobiusCharge, cubicRowSurvival_eq hN, hlo]

/-- At the first omitted site the entire signed sum is one rational
multiple of the reciprocal Möbius sum. -/
theorem first_error_eq_mobiusReciprocalSum {N : ℕ} (hN : 2 ≤ N) :
    1 - value N (N + 1) = (2 * ((N : ℝ) + 1) / ((N : ℝ) + 2)) * mobiusReciprocalSum (N + 1) := by
  have hn : 0 < N := by omega
  have hcap : N + 1 ≤ N ^ 2 := by nlinarith only [Nat.mul_le_mul_left N hN, hN]
  rw [error_eq_signed_floor_differences hn (Nat.succ_pos N), Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.div_self (Nat.succ_pos N), Nat.div_eq_of_lt (Nat.lt_succ_self _),
    Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero, omittedMobiusCharge,
    cubicRowSurvival_eq hn, if_neg (Nat.not_succ_le_self _), if_pos hcap, survival]
  push_cast
  field_simp <;> ring

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.error_eq_signed_floor_differences' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_eq_signed_floor_differences
#print axioms first_error_eq_mobiusReciprocalSum
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
