import RiemannResearch.RH.BurnolCubicStopLoss
import RiemannResearch.RH.CanonicalMobiusFullEnergy

/-!
# Divisor sieve for the actual cubic Möbius trial

The terminal row carries the entire remaining tail. The floor coefficients
describe the Hilbert trial at every physical coordinate, including its fitted
head. Their divisor sums are its increments. The cubic program in
`FINITE_ARITHMETIC_REPRODUCTION.md` uses the error budget on the entire open interior.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

/-- Probability of a row cutoff at least d. -/
def cubicRowSurvival (N d : ℕ) : ℝ :=
  ∑ y ∈ (rowCutoffs N).filter (d ≤ ·), rowMass N y

/-- The actual atom, extended by zero outside the finite row support. -/
def cubicRowAtom (N y : ℕ) : ℝ :=
  if y ∈ rowCutoffs N then rowMass N y else 0

/-- For N ≤ d ≤ N² the tail is exactly N(N+1)/(d(d+1)). -/
theorem cubicRowSurvival_eq {N : ℕ} (hN : 0 < N) (d : ℕ) :
    cubicRowSurvival N d =
      if d ≤ N then 1 else if d ≤ N^2 then survival N d else 0 := by
  have hcap : N ≤ N^2 := by cases N <;> nlinarith
  by_cases hlo : d ≤ N
  · have hf : (rowCutoffs N).filter (d ≤ ·) = rowCutoffs N := by
      apply Finset.filter_eq_self.mpr
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · exact hlo.trans (hcap.trans_eq h.symm)
      · exact hlo.trans (Finset.mem_Ico.mp h).1
    rw [if_pos hlo,cubicRowSurvival,hf,sum_rowMass hN]
  rw [if_neg hlo]
  by_cases hhi : d ≤ N^2
  · rw [if_pos hhi,cubicRowSurvival]
    have hset : (rowCutoffs N).filter (d ≤ ·) = insert (N^2) (Finset.Ico d (N^2)) := by
      ext y
      simp only [rowCutoffs,Finset.mem_filter,Finset.mem_insert,Finset.mem_Ico]
      omega
    rw [hset,Finset.sum_insert (by simp)]
    have hcapmass : rowMass N (N^2) = survival N (N^2) := if_pos rfl
    have htel : (∑ y ∈ Finset.Ico d (N^2), rowMass N y) = survival N d - survival N (N^2) := by
      calc
        _ = ∑ y ∈ Finset.Ico d (N^2), (survival N y - survival N (y+1)) := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [rowMass,if_neg (Finset.mem_Ico.mp hy).2.ne]
          rfl
        _ = _ := by simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun y => -survival N y) hhi
    rw [hcapmass,htel]
    ring
  · rw [if_neg hhi,cubicRowSurvival]
    have hempty : (rowCutoffs N).filter (d ≤ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hm,hdy⟩ := Finset.mem_filter.mp hy
      have hcap : y ≤ N^2 := by
        rcases Finset.mem_insert.mp hm with h | h
        · exact h.le
        · exact (Finset.mem_Ico.mp h).2.le
      exact hhi (hdy.trans hcap)
    rw [hempty,Finset.sum_empty]

/-- Closed form for the inner atoms and the terminal atom used in the sieve. -/
theorem cubicRowAtom_eq {N : ℕ} (hN : 0 < N) (y : ℕ) :
    cubicRowAtom N y = if y = N^2 then survival N y else
      if N ≤ y ∧ y < N^2 then
        2*((N:ℝ)*((N:ℝ)+1))/((y:ℝ)*((y:ℝ)+1)*((y:ℝ)+2)) else 0 := by
  by_cases hc : y = N^2
  · simp [cubicRowAtom,rowCutoffs,rowMass,hc]
  by_cases hm : N ≤ y ∧ y < N^2
  · have hy : y ∈ rowCutoffs N := Finset.mem_insert_of_mem (Finset.mem_Ico.mpr hm)
    have hp : (0:ℝ)<y := Nat.cast_pos.mpr (hN.trans_le hm.1)
    rw [cubicRowAtom,if_pos hy,rowMass,if_neg hc,if_neg hc,if_pos hm]
    unfold weight survival
    push_cast
    field_simp
    ring
  · have hy : y ∉ rowCutoffs N := by simpa only [rowCutoffs,Finset.mem_insert,Finset.mem_Ico,not_or] using And.intro hc hm
    simp [cubicRowAtom,hy,hc,hm]

def cubicFloorCoefficient (N d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ)*cubicRowSurvival N d -
    (d : ℝ)*mobiusReciprocalSum (d-1)*cubicRowAtom N (d-1)

private def rowFloorCoefficient (y d : ℕ) : ℝ :=
  (if d ≤ y then (ArithmeticFunction.moebius d : ℝ) else 0) -
    (if d = y+1 then ((y+1 : ℕ):ℝ)*mobiusReciprocalSum y else 0)

private theorem row_floor_expanded {N y : ℕ} (hy : y ∈ rowCutoffs N) (j : ℕ) :
    (∑ d ∈ Finset.Icc 1 (N^2+1), rowFloorCoefficient y d * ((j/d : ℕ):ℝ)) =
      canonicalMobiusHead y j := by
  have hu : y ≤ N^2 := by
    rcases Finset.mem_insert.mp hy with h | h
    · exact h.le
    · exact (Finset.mem_Ico.mp h).2.le
  let D := Finset.Icc 1 (N^2+1)
  have hd : y+1 ∈ D := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hset : D.filter (· ≤ y) = Finset.Icc 1 y := by
    ext d
    simp only [D,Finset.mem_filter,Finset.mem_Icc]
    omega
  have hfirst : (∑ d ∈ D, (if d ≤ y then (ArithmeticFunction.moebius d:ℝ) else 0)*
      ((j/d : ℕ):ℝ)) = ∑ d ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius d:ℝ)*((j/d : ℕ):ℝ) := by
    rw [← hset,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  have hlast : (∑ d ∈ D, (if d = y+1 then ((y+1:ℕ):ℝ)*mobiusReciprocalSum y else 0)*
      ((j/d:ℕ):ℝ)) = ((y+1:ℕ):ℝ)*mobiusReciprocalSum y*((j/(y+1):ℕ):ℝ) := by
    rw [Finset.sum_eq_single (y+1)]
    · rw [if_pos rfl]
    · intro d _ hne
      simp [hne]
    · exact fun h => (h hd).elim
  change (∑ d ∈ D, rowFloorCoefficient y d * ((j/d:ℕ):ℝ)) = _
  simp only [rowFloorCoefficient,sub_mul,Finset.sum_sub_distrib]
  rw [hfirst,hlast,canonicalMobiusHead_floor_expansion]

private theorem coefficient_average (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ y ∈ rowCutoffs N, rowMass N y*rowFloorCoefficient y d) = cubicFloorCoefficient N d := by
  have hs : (∑ y ∈ rowCutoffs N, rowMass N y*(if d ≤ y then (ArithmeticFunction.moebius d:ℝ) else 0)) =
      (ArithmeticFunction.moebius d:ℝ)*cubicRowSurvival N d := by
    rw [cubicRowSurvival,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  have hc : (∑ y ∈ rowCutoffs N, rowMass N y*(if d = y+1 then ((y+1:ℕ):ℝ)*mobiusReciprocalSum y else 0)) =
      (d:ℝ)*mobiusReciprocalSum (d-1)*cubicRowAtom N (d-1) := by
    have he : d-1+1=d := Nat.sub_add_cancel hd
    by_cases hm : d-1 ∈ rowCutoffs N
    · rw [cubicRowAtom,if_pos hm,Finset.sum_eq_single (d-1)]
      · rw [he,if_pos rfl]; ring
      · intro y _ hne
        have h : d ≠ y+1 := by omega
        rw [if_neg h,mul_zero]
      · exact fun h => (h hm).elim
    · rw [cubicRowAtom,if_neg hm,mul_zero]
      apply Finset.sum_eq_zero
      intro y hy
      have h : d ≠ y+1 := by
        intro he
        apply hm
        rwa [show d-1 = y by omega]
      rw [if_neg h,mul_zero]
  simp only [rowFloorCoefficient,mul_sub,Finset.sum_sub_distrib,cubicFloorCoefficient]
  rw [hs,hc]

/-- The exact floor expansion of the original cubic trial, at every site. -/
theorem value_eq_cubicFloorSieve (N j : ℕ) :
    value N j = ∑ d ∈ Finset.Icc 1 (N^2+1), cubicFloorCoefficient N d*((j/d:ℕ):ℝ) := by
  have havg (f : ℕ → ℝ) : (∑ y ∈ rowCutoffs N, rowMass N y*f y) = avg N f := by
    rw [rowCutoffs,Finset.sum_insert (by simp)]
    simp only [avg,rowMass,if_pos rfl]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.mem_Ico.mp hy).2.ne]
  rw [value,← havg]
  calc
    _ = ∑ y ∈ rowCutoffs N, ∑ d ∈ Finset.Icc 1 (N^2+1),
        (rowMass N y*rowFloorCoefficient y d)*((j/d:ℕ):ℝ) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← row_floor_expanded hy j,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_mul,coefficient_average N (Finset.mem_Icc.mp hd).1]

/-- The sieve visits exactly the divisors of the new site. -/
theorem value_succ_sub_eq_divisor_sieve (N j : ℕ) :
    value N (j+1) - value N j =
      ∑ d ∈ (Finset.Icc 1 (N^2+1)).filter (· ∣ j+1), cubicFloorCoefficient N d := by
  rw [value_eq_cubicFloorSieve,value_eq_cubicFloorSieve,←Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d ∣ j+1
  · rw [if_pos h,Nat.succ_div_of_dvd h,Nat.cast_add,Nat.cast_one]
    ring
  · rw [if_neg h,Nat.succ_div_of_not_dvd h,sub_self]

/-- Coefficient enclosures propagate to every site in the same open cubic
interior, with the physical floor multiplier at its final possible site. -/
theorem floorSieve_error_budget (N : ℕ) (center radius : ℕ → ℝ)
    (hr : ∀ d ∈ Finset.Icc 1 (N^2+1), |cubicFloorCoefficient N d-center d| ≤ radius d)
    {j : ℕ} (hj : j < N^3) :
    |value N j - ∑ d ∈ Finset.Icc 1 (N^2+1), center d*((j/d:ℕ):ℝ)| ≤
      ∑ d ∈ Finset.Icc 1 (N^2+1), radius d*(((N^3-1)/d:ℕ):ℝ) := by
  rw [value_eq_cubicFloorSieve,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  rw [←sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j/d))]
  have hq : j/d ≤ (N^3-1)/d := Nat.div_le_div_right (by omega)
  exact mul_le_mul (hr d hd) (by exact_mod_cast hq) (Nat.cast_nonneg _) ((abs_nonneg _).trans (hr d hd))

/-- Uniform coefficient enclosures certify zero squared stop-loss at any strike H. -/
theorem interiorStopLoss_zero_of_floorSieve_at_strike (N : ℕ) (H : ℝ) (center radius : ℕ → ℝ)
    (hr : ∀ d ∈ Finset.Icc 1 (N^2+1), |cubicFloorCoefficient N d-center d| ≤ radius d)
    (hsite : ∀ j ∈ Finset.Ioo N (N^3),
      |1 - ∑ d ∈ Finset.Icc 1 (N^2+1), center d*((j/d:ℕ):ℝ)| +
        (∑ d ∈ Finset.Icc 1 (N^2+1), radius d*(((N^3-1)/d:ℕ):ℝ)) ≤ H) :
    interiorStopLoss N H = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  let z := ∑ d ∈ Finset.Icc 1 (N^2+1), center d*((j/d:ℕ):ℝ)
  have herr := floorSieve_error_budget N center radius hr (Finset.mem_Ioo.mp hj).2
  have htriangle : |1-value N j| ≤ |1-z| + |value N j-z| := by
    rw [show 1-value N j = (1-z) + (z-value N j) by ring, abs_sub_comm (value N j) z]
    exact abs_add_le _ _
  have hb : |1-value N j| ≤ H := htriangle.trans ((add_le_add le_rfl herr).trans (hsite j hj))
  rw [max_eq_right (sub_nonpos.mpr hb),zero_pow (by decide : 2 ≠ 0),mul_zero]

/-- The square-root strike specialization for the original cubic trial. -/
theorem interiorStopLoss_zero_of_floorSieve (N : ℕ) (center radius : ℕ → ℝ)
    (hr : ∀ d ∈ Finset.Icc 1 (N^2+1), |cubicFloorCoefficient N d-center d| ≤ radius d)
    (hsite : ∀ j ∈ Finset.Ioo N (N^3),
      |1 - ∑ d ∈ Finset.Icc 1 (N^2+1), center d*((j/d:ℕ):ℝ)| +
        (∑ d ∈ Finset.Icc 1 (N^2+1), radius d*(((N^3-1)/d:ℕ):ℝ)) ≤ Real.sqrt ((N:ℝ)+1)) :
    interiorStopLoss N (Real.sqrt ((N:ℝ)+1)) = 0 :=
  interiorStopLoss_zero_of_floorSieve_at_strike N (Real.sqrt ((N:ℝ)+1)) center radius hr hsite

#print axioms interiorStopLoss_zero_of_floorSieve_at_strike

#print axioms cubicRowSurvival_eq
#print axioms cubicRowAtom_eq
#print axioms value_eq_cubicFloorSieve
#print axioms value_succ_sub_eq_divisor_sieve
#print axioms floorSieve_error_budget
#print axioms interiorStopLoss_zero_of_floorSieve
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
