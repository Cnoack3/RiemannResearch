import RiemannResearch.RH.MobiusCoefficientStabilization
import RiemannResearch.RH.ParetoHilbertPhysical

/-! # Finite Möbius loads in physical Pareto coordinates

Reorder the signed divisor sums, then sum by parts at the anchored zero
site and the last conductor. Source: user-provided transposition argument.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.CoefficientStabilization

/-- The signed sum over multiples of a physical site. The quotient is the
multiplier and the filter restricts the product to the selected conductors. -/
def mobiusLoadColumn {r : ℕ} (S : Finset (Fin r)) (w : Fin r → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ S.filter (fun i => j ∣ i.val + 2),
    (ArithmeticFunction.moebius ((i.val + 2) / j) : ℝ) * w i

theorem mobiusLoadColumn_zero_above {r R : ℕ} {S : Finset (Fin r)}
    (hS : ∀ i ∈ S, i.val + 2 ≤ R) (w : Fin r → ℝ) {j : ℕ} (hj : R < j) :
    mobiusLoadColumn S w j = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
  have := Nat.le_of_dvd (by omega : 0 < i.val + 2) hd
  have := hS i hi
  omega

private theorem mobiusDifference_padded (d R : ℕ) (hd : 0 < d) (hle : d ≤ R) (x : ℕ → ℝ) :
    mobiusDifference d x = ∑ k ∈ Finset.range R, if k + 1 ∣ d then
      (ArithmeticFunction.moebius (d / (k + 1)) : ℝ) * (x (k + 1) - x k) else 0 := by
  have hs : d.divisors = (Finset.range (R + 1)).filter (fun j => j ∣ d) := by
    ext j
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, _⟩
      exact ⟨by have := Nat.le_of_dvd hd hj; omega, hj⟩
    · exact fun h => ⟨h.2, hd.ne'⟩
  rw [mobiusDifference, hs, Finset.sum_filter, Finset.sum_range_succ']
  simp [hd.ne']

theorem sum_jumps_mul_eq_sum_mul_differences (x B : ℕ → ℝ) (R : ℕ) (hx : x 0 = 0)
    (hB : B (R + 1) = 0) :
    ∑ k ∈ Finset.range R, (x (k + 1) - x k) * B (k + 1) =
      ∑ k ∈ Finset.range R, x (k + 1) * (B (k + 1) - B (k + 2)) := by
  have ht := Finset.sum_range_succ' (fun k => x k * B (k + 1)) R
  rw [Finset.sum_range_succ, hB, hx] at ht
  simp only [mul_zero, zero_mul, add_zero] at ht
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [ht]

/-- Transpose a finite sum of signed Möbius functionals onto physical sites. -/
theorem mobiusColumn_pairing {r R : ℕ} (S : Finset (Fin r))
    (hS : ∀ i ∈ S, i.val + 2 ≤ R) (w : Fin r → ℝ) (z : ThresholdHilbert) :
    ∑ i ∈ S, w i * coefficientCLM (i.val + 2) z =
      -(∑ k ∈ Finset.range R, hilbertSequence z (k + 1) *
        (mobiusLoadColumn S w (k + 1) - mobiusLoadColumn S w (k + 2))) := by
  let x := hilbertSequence z
  have hi (i : Fin r) (hi : i ∈ S) : w i * coefficientCLM (i.val + 2) z =
      -(∑ k ∈ Finset.range R, (x (k+1) - x k) *
        (if k+1 ∣ i.val+2 then
          (ArithmeticFunction.moebius ((i.val+2)/(k+1)) : ℝ) * w i else 0)) := by
    rw [coefficientCLM, neg_apply, mobiusDifferenceCLM_apply,
      mobiusDifference_padded _ R (by omega) (hS i hi),
      mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> dsimp only [x] <;> ring
  rw [Finset.sum_congr rfl hi, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  simp_rw [← Finset.mul_sum, ← Finset.sum_filter]
  exact sum_jumps_mul_eq_sum_mul_differences x (mobiusLoadColumn S w) R
    (hilbertSequence_zero _) (mobiusLoadColumn_zero_above hS w (by omega))


theorem mobiusLoadColumn_abs_le {r K : ℕ} (S : Finset (Fin r)) (hS : ∀ i ∈ S, i.val + 2 ≤ K)
    (w : Fin r → ℝ) (hw : ∀ i ∈ S, |w i| ≤ 1) (j : ℕ) (hj : 0 < j) :
    |mobiusLoadColumn S w j| ≤ (K : ℝ) / j := by
  let T := S.filter (fun i => j ∣ i.val + 2)
  let m := fun i : Fin r => (i.val + 2) / j
  have hm (i : Fin r) (hi : i ∈ T) : m i * j = i.val + 2 :=
    Nat.div_mul_cancel (Finset.mem_filter.mp hi).2
  have hc : T.card ≤ (Finset.Icc 1 (K / j)).card := by
    apply Finset.card_le_card_of_injOn m
    · intro i hi
      have h := hm i hi
      have hp : 0 < m i := by
        by_contra! hz
        rw [show m i = 0 by omega, zero_mul] at h
        omega
      exact Finset.mem_Icc.mpr ⟨hp, (Nat.le_div_iff_mul_le hj).mpr
        (h ▸ hS i (Finset.mem_filter.mp hi).1)⟩
    · intro i hi i' hi' he
      apply Fin.ext
      have e := congrArg (· * j) he
      change m i * j = m i' * j at e
      rw [hm i hi, hm i' hi'] at e
      omega
  have hc' : T.card ≤ K / j := by simpa [Nat.card_Icc] using hc
  have hd : T.card * j ≤ K := (Nat.le_div_iff_mul_le hj).mp hc'
  calc
    _ ≤ ∑ i ∈ T, |(ArithmeticFunction.moebius (m i) : ℝ) * w i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ T, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius (m i) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m i))
      simpa using mul_le_mul hmu (hw i (Finset.mem_filter.mp hi).1)
        (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
    _ = (T.card : ℝ) := by simp
    _ ≤ _ := (le_div_iff₀ (by exact_mod_cast hj : 0 < (j : ℝ))).mpr (by exact_mod_cast hd)


/-- On the top half of the conductor interval only the multiplier one can
occur. Column differences there are differences of the actual loads. -/
theorem mobiusColumn_eq_load_of_no_second_multiple {r R : ℕ} (S : Finset (Fin r))
    (hS : ∀ i ∈ S, i.val + 2 ≤ R) (w : Fin r → ℝ) (i : Fin r) (hi : i ∈ S)
    (hhalf : R < 2 * (i.val + 2)) : mobiusLoadColumn S w (i.val+2) = w i := by
  have hset : S.filter (fun j => i.val+2 ∣ j.val+2) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, m, hm⟩
      have hR := hS j hj
      have hm2 : m < 2 := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left (i.val+2) h
        omega
      have hm1 : m = 1 := by
        by_contra h
        rw [show m = 0 by omega, Nat.mul_zero] at hm
        omega
      rw [hm1, Nat.mul_one] at hm
      exact Fin.ext (by omega)
    · rintro rfl
      exact ⟨hi, dvd_refl _⟩
  simp [mobiusLoadColumn, hset, Nat.div_self (by omega : 0 < i.val + 2)]

/-- Exact finite dual energy of the differences of the signed columns.
The reciprocal Pareto weight at k+1 is (k+1)(k+2). -/
def mobiusColumnEnergy {r : ℕ} (S : Finset (Fin r)) (w : Fin r → ℝ) (R : ℕ) : ℝ :=
  ∑ k ∈ Finset.range R,
    (mobiusLoadColumn S w (k+1) - mobiusLoadColumn S w (k+2)) ^ 2 / paretoWeight k

theorem mobiusColumn_pairing_sq_le {r R : ℕ} (S : Finset (Fin r))
    (hS : ∀ i ∈ S, i.val + 2 ≤ R) (w : Fin r → ℝ) (z : ThresholdHilbert) :
    (∑ i ∈ S, w i * coefficientCLM (i.val + 2) z) ^ 2 ≤
      ‖z‖ ^ 2 * mobiusColumnEnergy S w R := by
  let B := mobiusLoadColumn S w
  let u := fun k => (B (k+1) - B (k+2)) / Real.sqrt (paretoWeight k)
  have he (k : ℕ) : hilbertSequence z (k+1) * (B (k+1) - B (k+2)) = z k * u k := by
    change (z k / Real.sqrt (paretoWeight k)) * _ = z k * (_ / _)
    ring
  rw [mobiusColumn_pairing S hS w, neg_sq]
  change (∑ k ∈ Finset.range R, hilbertSequence z (k+1) * (B (k+1) - B (k+2))) ^ 2 ≤ _
  simp_rw [he]
  have hE : (∑ k ∈ Finset.range R, u k ^ 2) = mobiusColumnEnergy S w R := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [u, B]
    rw [div_pow, Real.sq_sqrt (paretoWeight_pos k).le]
  have hz := (hilbert_coordinate_square_summable z).sum_le_tsum (Finset.range R)
    (fun k _ => sq_nonneg (z k))
  rw [← hilbert_norm_sq] at hz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R) (fun k => z k) u
  rw [← hE]
  exact hcs.trans (mul_le_mul_of_nonneg_right hz (Finset.sum_nonneg fun _ _ => sq_nonneg _))


/--
info: 'RiemannResearch.RH.Pareto.CoefficientStabilization.mobiusColumn_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mobiusColumn_pairing

end RiemannResearch.RH.Pareto.CoefficientStabilization
