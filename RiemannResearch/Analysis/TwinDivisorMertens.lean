import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.RH.MertensElementary
import RiemannResearch.RH.MertensPrimeDiscrepancy
import RiemannResearch.RH.PrimeSquarePartialSummation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The progression main term differs by a bounded amount from the
Mertens sum. Charge the extra cost from primes to the same sum over
nonprime prime powers, using the square of each prime. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open RiemannResearch.RH PrimorialProjection

def extraWeight (n : ℕ) : ℝ := if n.Prime then 0 else Λ n / n

theorem extraWeight_nonneg (n : ℕ) : 0 ≤ extraWeight n := by
  unfold extraWeight
  split
  · exact le_rfl
  · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

theorem extraWeight_prefix (N : ℕ) :
    (∑ n ∈ Icc 0 N, extraWeight n) =
      mangoldtReciprocalPrefix N - primeReciprocalLogSum N := by
  have hrange : Icc 0 N = range (N + 1) := by
    ext k
    simp only [mem_Icc, mem_range, Nat.zero_le, true_and]
    omega
  rw [mangoldtReciprocalPrefix, primeReciprocalLogSum, Nat.floor_natCast, hrange,
    ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · simp [extraWeight, primeSquareWeight, hp, vonMangoldt_apply_prime hp]
  · simp [extraWeight, primeSquareWeight, hp]

theorem extraWeight_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 0 < N → (∑ n ∈ Icc 0 N, extraWeight n) ≤ B := by
  obtain ⟨C,hC,h⟩ := exists_nonprimeMangoldt_prefix_bound
  refine ⟨3*C,by positivity, fun N hN => ?_⟩
  rw [extraWeight_prefix]
  exact (h N hN.ne').2

private theorem phi_pp_bound {d : ℕ} (h : IsPrimePow d) :
    d ≤ 2 * d.totient := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.totient_prime_pow_succ hp, pow_succ, ← mul_assoc, mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)

private theorem model_at_unit {d : ℕ} (hd : 0 < d)
    (hu : IsUnit (-(2 : ZMod d))) : model 1 d = 1 / (d.totient : ℝ) := by
  rw [model,dif_neg hd.ne']
  let _ : NeZero d := ⟨hd.ne'⟩
  change ((1 : ℕ) : ℝ) / d * profile d (-2) = _
  rw [profile,if_pos hu,Nat.cast_one]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [← mul_div_assoc, div_mul_cancel₀ _ hd'.ne']

private theorem model_coarse (d : ℕ) :
    |Λ d * model 1 d - Λ d / d| ≤ Λ d / d := by
  by_cases hz : Λ d = 0
  · simp [hz]
  have hpp := vonMangoldt_ne_zero_iff.mp hz
  have hd : 0 < d := by
    obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff d).mp hpp
    exact pow_pos hp.pos _
  have hn : 0 ≤ Λ d := vonMangoldt_nonneg
  have hb : 0 ≤ Λ d / d := div_nonneg hn (Nat.cast_nonneg _)
  by_cases hu : IsUnit (-(2 : ZMod d))
  · rw [model_at_unit hd hu, ← mul_div_assoc, mul_one]
    have ht : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hc : (d : ℝ) ≤ 2 * (d.totient : ℝ) := by exact_mod_cast phi_pp_bound hpp
    have he : Λ d / d.totient ≤ 2 * (Λ d / d) := by
      rw [← mul_div_assoc,div_le_div_iff₀ ht hd']
      linarith only [mul_le_mul_of_nonneg_left hc hn]
    exact abs_le.mpr ⟨by linarith only [div_nonneg hn ht.le],by linarith only [he]⟩
  · rw [model,dif_neg hd.ne']
    let _ : NeZero d := ⟨hd.ne'⟩
    change |Λ d * (((1 : ℕ) : ℝ) / d * profile d (-2)) - Λ d / d| ≤ _
    rw [profile,if_neg hu,mul_zero,mul_zero,zero_sub,abs_neg,abs_of_nonneg hb]

private theorem model_prime {p : ℕ} (hp : p.Prime) :
    |Λ p * model 1 p - Λ p / p| ≤ 2 * extraWeight (p^2) := by
  rw [extraWeight,if_neg (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)),
    vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0),Nat.cast_pow]
  by_cases h2 : p = 2
  · subst p
    refine (model_coarse 2).trans ?_
    push_cast
    exact le_of_eq (by ring)
  have hu : IsUnit (-(2 : ZMod p)) := by
    have hc : Nat.Coprime 2 p := by
      apply Nat.Coprime.symm
      exact hp.coprime_iff_not_dvd.mpr
        (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hi := (ZMod.isUnit_iff_coprime 2 p).mpr hc
    simpa using (-hi.unit).isUnit
  rw [model_at_unit hp.pos hu,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,
    Nat.cast_one, ← mul_div_assoc,mul_one]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hv : 0 ≤ Λ p := vonMangoldt_nonneg
  have he : Λ p / ((p : ℝ) - 1) - Λ p / p = Λ p / ((p : ℝ) * (p - 1)) := by
    field_simp
    ring
  rw [he,abs_of_nonneg (div_nonneg hv (by positivity)), ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (p : ℝ)^2 ≤ 2 * ((p : ℝ) * (p - 1)) := by
    nlinarith only [mul_nonneg hp0.le (sub_nonneg.mpr hp2)]
  linarith only [mul_le_mul_of_nonneg_left hc hv]

theorem model_mertens : ∃ B : ℝ, 0 ≤ B ∧ ∀ D : ℕ, 0 < D →
    |mainTerm 1 D - Real.log D| ≤ B := by
  obtain ⟨B,hB,h⟩ := extraWeight_bounded
  refine ⟨B + 2*B + (Real.log 4 + 5), by positivity, ?_⟩
  intro D hd
  have hs : (∑ n ∈ Icc 0 D, extraWeight (n^2)) ≤ B := by
    have hh : (Icc 0 D).image (fun n => n^2) ⊆ Icc 0 (D^2) := by
      intro y hy
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
      exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.pow_le_pow_left (mem_Icc.mp hn).2 _⟩
    refine le_trans ?_ (h (D^2) (pow_pos hd _))
    have hw := sum_le_sum_of_subset_of_nonneg hh
      (fun n _ _ => extraWeight_nonneg n)
    rw [sum_image (fun n _ m _ he => Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) he)] at hw
    exact hw
  have he : mainTerm 1 D = ∑ d ∈ Icc 0 D, Λ d * model 1 d := by
    have hz : Icc 0 D = insert 0 (Icc 1 D) := by
      ext n
      simp only [mem_Icc,mem_insert]
      omega
    rw [hz,sum_insert (by simp)]
    simp [mainTerm,model]
  have hrange : Icc 0 D = range (D + 1) := by
    ext k
    simp only [mem_Icc, mem_range]
    omega
  refine (abs_sub_le _ (mangoldtReciprocalPrefix D) _).trans
    (add_le_add ?_ (mangoldtReciprocalPrefix_discrepancy_bound hd.ne'))
  rw [he,mangoldtReciprocalPrefix,← hrange,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 0 D, (extraWeight d + 2 * extraWeight (d^2)) := by
      refine sum_le_sum fun d _ => ?_
      by_cases hd' : d.Prime
      · exact (model_prime hd').trans (le_add_of_nonneg_left (extraWeight_nonneg d))
      · refine (model_coarse d).trans ?_
        rw [show extraWeight d = Λ d / d by simp [extraWeight,hd']]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (extraWeight_nonneg _))
    _ ≤ B + 2*B := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (h D hd) (mul_le_mul_of_nonneg_left hs (by norm_num))

end RiemannResearch.Analysis.TwinDivisorProgressions
