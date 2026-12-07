import RiemannResearch.RH.BurnolCubicRowCorrelations
import RiemannResearch.RH.CanonicalMobiusPrimeCells

/-!
# First-quotient cancellation of the actual cubic Möbius rows

On a physical site j in the first quotient of a row y, recenter the
reciprocal charge at j. The omitted Möbius increments then carry an extra
factor (d-y-1)/d. Averaging the identity retains the scalar m(j) and a
uniform cubic remainder in the distance from the fitted head.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

def firstQuotientRemainder (y j : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc (y+1) j,
    (ArithmeticFunction.moebius d:ℝ)*(1-((y:ℝ)+1)/(d:ℝ))

private theorem quotient_recenter (y j : ℕ) (hj : y ≤ j) :
    mobiusQuotientProfile 1 j - mobiusQuotientProfile 1 y +
      ((y:ℝ)+1)*mobiusReciprocalSum y =
    ((y:ℝ)+1)*mobiusReciprocalSum j + firstQuotientRemainder y j := by
  induction j, hj using Nat.le_induction with
  | base => simp [firstQuotientRemainder, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _)]
  | succ j hyj ih =>
    rw [mertens_profile_succ,mobiusReciprocalSum_succ,firstQuotientRemainder,
      Finset.sum_Icc_succ_top (by omega : y+1 ≤ j+1)]
    unfold firstQuotientRemainder at ih
    push_cast
    linear_combination ih

/-- Exact first-quotient formula with the reciprocal sum evaluated at the
physical site. The first omitted coefficient vanishes identically. -/
theorem first_quotient_residual_eq {y j : ℕ} (hyj : y < j) (hj : j < 2*(y+1)) :
    1-canonicalMobiusHead y j =
      ((y:ℝ)+1)*mobiusReciprocalSum j + firstQuotientRemainder y j := by
  have hlo : 1 ≤ j/(y+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mpr
    (show 1*(y+1) ≤ j by omega)
  have hup : j/(y+1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos y)).mpr hj
  have hq : j/(y+1) = 1 := le_antisymm (Nat.le_of_lt_succ hup) hlo
  rw [canonicalMobiusResidual_quotient_identity y j (by omega),hq,Nat.cast_one,one_mul,
    mobiusCellOffset, ← mobiusQuotientProfile_one y]
  push_cast
  linarith only [quotient_recenter y j hyj.le]

/-- The first omitted increments have a second-order bound in the width. -/
theorem first_quotient_remainder_abs_le {y j : ℕ} (hyj : y ≤ j) :
    |firstQuotientRemainder y j| ≤ ((j:ℝ)-(y:ℝ))^2/((y:ℝ)+1) := by
  let I := Finset.Icc (y+1) j
  let r := (j:ℝ)-(y:ℝ)
  have hY : 0 < (y:ℝ)+1 := by positivity
  have hr : 0 ≤ r := sub_nonneg.mpr (by exact_mod_cast hyj)
  have hterm (d : ℕ) (hd : d ∈ I) :
      |(ArithmeticFunction.moebius d:ℝ)*(1-((y:ℝ)+1)/(d:ℝ))| ≤ r/((y:ℝ)+1) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hd
    have hdl : (y:ℝ)+1 ≤ d := by exact_mod_cast hl
    have hdu : (d:ℝ) ≤ j := by exact_mod_cast hu
    have hdpos := hY.trans_le hdl
    have hp : 0 ≤ 1-((y:ℝ)+1)/(d:ℝ) := sub_nonneg.mpr ((div_le_one hdpos).mpr hdl)
    have hmu : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    rw [abs_mul,abs_of_nonneg hp]
    calc
      _ ≤ 1*(1-((y:ℝ)+1)/(d:ℝ)) := mul_le_mul_of_nonneg_right hmu hp
      _ = ((d:ℝ)-((y:ℝ)+1))/(d:ℝ) := by field_simp [hdpos.ne'] <;> ring
      _ ≤ r/(d:ℝ) := div_le_div_of_nonneg_right (by dsimp [r]; linarith) hdpos.le
      _ ≤ _ := div_le_div_of_nonneg_left hr hY hdl
  have hcard : (I.card:ℝ) = r := by
    dsimp only [I,r]
    rw [Nat.card_Icc,show j+1-(y+1) = j-y by omega,Nat.cast_sub hyj]
  change |∑ d ∈ I, _| ≤ _
  calc
    _ ≤ ∑ d ∈ I, |(ArithmeticFunction.moebius d:ℝ)*(1-((y:ℝ)+1)/(d:ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ I, r/((y:ℝ)+1) := Finset.sum_le_sum hterm
    _ = r^2/((y:ℝ)+1) := by rw [Finset.sum_const,nsmul_eq_mul,hcard]; ring

private theorem cubicRowAverage_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ rowCutoffs N, rowMass N y*f y = avg N f := by
  rw [rowCutoffs, Finset.sum_insert (by simp)]
  simp only [avg,rowMass,if_pos rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [if_neg (Finset.mem_Ico.mp hy).2.ne]

def activeFirstRows (N j : ℕ) : Finset ℕ :=
  (rowCutoffs N).filter (· < j)

def firstQuotientFactor (N j : ℕ) : ℝ :=
  ∑ y ∈ activeFirstRows N j, rowMass N y*((y:ℝ)+1)

private theorem row_index_lower {N y : ℕ} (hy : y ∈ rowCutoffs N) : N ≤ y := by
  rcases Finset.mem_insert.mp hy with rfl | hy
  · cases N <;> nlinarith
  · exact (Finset.mem_Ico.mp hy).1

/-- The exact scalar contribution for the actual trial on N < j ≤ 2N. -/
theorem first_quotient_cubic_identity {N j : ℕ} (hN : 0 < N)
    (hj : N < j) (hj2 : j ≤ 2*N) :
    1-value N j =
      firstQuotientFactor N j * mobiusReciprocalSum j +
      ∑ y ∈ activeFirstRows N j, rowMass N y * firstQuotientRemainder y j := by
  have hall : 1-value N j =
      ∑ y ∈ rowCutoffs N, rowMass N y*(1-canonicalMobiusHead y j) := by
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,sum_rowMass hN,cubicRowAverage_eq]
    rfl
  rw [hall]
  have hred : (∑ y ∈ rowCutoffs N, rowMass N y*(1-canonicalMobiusHead y j)) =
      ∑ y ∈ activeFirstRows N j, rowMass N y*(1-canonicalMobiusHead y j) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _) (fun y hy hnot => ?_)
    have hnot' : ¬ y < j := fun h => hnot (Finset.mem_filter.mpr ⟨hy,h⟩)
    rw [canonicalMobiusHead_exact y j (hN.trans hj) (le_of_not_gt hnot')]
    simp
  rw [hred,firstQuotientFactor,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨hcut,hlt⟩ := Finset.mem_filter.mp hy
  have hNy := row_index_lower hcut
  rw [first_quotient_residual_eq hlt (by omega)]
  ring

/-- The averaged remainder is controlled by the third power of the distance
from the fitted head. No input about the sign of the Möbius sum is needed. -/
theorem first_quotient_cubic_remainder {N j : ℕ} (hN : 0 < N)
    (hj : N < j) (hj2 : j ≤ 2*N) :
    |1-value N j - firstQuotientFactor N j * mobiusReciprocalSum j| ≤
      2*((j:ℝ)-(N:ℝ))^3/(N:ℝ)^2 := by
  let d := (j:ℝ)-(N:ℝ)
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hj.le)
  have hcard : ((activeFirstRows N j).card:ℝ) ≤ d := by
    have hsub : activeFirstRows N j ⊆ Finset.Ico N j := by
      intro y hy
      obtain ⟨hcut,hyj⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_Ico.mpr ⟨row_index_lower hcut,hyj⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    have hc : (((activeFirstRows N j).card:ℕ):ℝ) ≤ ((j-N:ℕ):ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_sub hj.le,d] using hc
  have hsite (y : ℕ) (hy : y ∈ activeFirstRows N j) :
      |rowMass N y * firstQuotientRemainder y j| ≤ (2/(N:ℝ))*(d^2/(N:ℝ)) := by
    obtain ⟨hcut,hyj⟩ := Finset.mem_filter.mp hy
    have hNy : (N:ℝ) ≤ y := by exact_mod_cast row_index_lower hcut
    have hmass := rowMass_nonneg hN hcut
    have hm : rowMass N y ≤ 2/(N:ℝ) := (le_div_iff₀ hNr).mpr
      ((mul_le_mul_of_nonneg_left hNy hmass).trans (rowMass_mul_index_le hN hcut))
    have hjy : (y:ℝ) ≤ j := by exact_mod_cast hyj.le
    have hsq : ((j:ℝ)-(y:ℝ))^2 ≤ d^2 :=
      (sq_le_sq₀ (sub_nonneg.mpr hjy) hd).mpr (by dsimp only [d]; linarith)
    have he := (first_quotient_remainder_abs_le hyj.le).trans
      ((div_le_div_of_nonneg_right hsq (by positivity)).trans
        (div_le_div_of_nonneg_left (sq_nonneg d) hNr (by linarith : (N:ℝ) ≤ (y:ℝ)+1)))
    rw [abs_mul,abs_of_nonneg hmass]
    exact mul_le_mul hm he (abs_nonneg _) (by positivity)
  rw [first_quotient_cubic_identity hN hj hj2,add_sub_cancel_left]
  calc
    _ ≤ ∑ y ∈ activeFirstRows N j, |rowMass N y * firstQuotientRemainder y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ activeFirstRows N j, (2/(N:ℝ))*(d^2/(N:ℝ)) := Finset.sum_le_sum hsite
    _ ≤ d*((2/(N:ℝ))*(d^2/(N:ℝ))) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp only [d]; ring

#print axioms first_quotient_cubic_identity
#print axioms first_quotient_cubic_remainder
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
