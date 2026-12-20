import RiemannResearch.Analysis.FZEdgeProfile
import RiemannResearch.Analysis.SmoothEulerTransfer
import RiemannResearch.Analysis.LogPrimeEdgeLayers
import RiemannResearch.Analysis.FMZMovingEdgeMass
import Mathlib.Tactic

/-!
# Mean-square majorant for the averaged Euler side

Inside a unit log window use Cauchy with the profile overlap. Outside
the window the extra decay of the kernel pays for the total Euler mass.
No estimate for primes in short intervals enters this argument.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap

open scoped ArithmeticFunction

def edgeLocal (T l r u : ℝ) :=
  ∑ n ∈ closePowers T l r u, (Λ n:ℝ) / n * cauchyPeak (T*(u-Real.log n))

theorem edgeLocal_nonneg (T l r u : ℝ) : 0 ≤ edgeLocal T l r u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (peak_pos _).le

theorem edgeLocal_sq {T K u : ℝ} (ht : 0 < T) (hk : 1 ≤ K) (hu : Real.exp u ≤ K * T)
    (l r : ℝ) :
    Real.exp u * edgeLocal T l r u ^ 2 ≤
      3 * edgeProfile T l r u * ((3 * K) ^ 2 * (4 * Real.pi)) := by
  let s := closePowers T l r u
  let p := fun n : ℕ => cauchyPeak (T*(u-Real.log n))
  let q := fun n : ℕ => (Λ n:ℝ)/n
  have hp (n : ℕ) : 0 ≤ p n := (peak_pos _).le
  have h₁ : edgeLocal T l r u ^ 2 ≤ (∑ n ∈ s, q n ^ 2 * p n) * (∑ n ∈ s, p n) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun n => q n * Real.sqrt (p n))
      (fun n => Real.sqrt (p n))
    simp only [mul_pow, mul_assoc, ← sq, Real.sq_sqrt (hp _)] at h
    exact h
  have h₂ : Real.exp u * (∑ n ∈ s, q n ^ 2 * p n) ≤ 3 * edgeProfile T l r u := by
    unfold edgeProfile
    rw [Finset.mul_sum,Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (show s ⊆ resonantSet T l r from Finset.filter_subset _ _)
      (fun n _ _ => mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hp n))))
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hn
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hs).1
    have hu₁ : Real.exp u ≤ 3*n := by
      have h := Real.exp_le_exp.mpr (show u ≤ 1+Real.log n by linarith [(abs_le.mp hx).2])
      rw [Real.exp_add,Real.exp_log hn₀] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hn₀.le)
    refine (mul_le_mul_of_nonneg_right hu₁ (mul_nonneg (sq_nonneg _) (hp n))).trans_eq ?_
    change 3*(n:ℝ)*(((Λ n:ℝ)/n)^2*p n) = 3*((Λ n:ℝ)^2/n*p n)
    field_simp
  apply (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul h₂ (close_overlap ht hk hu l r) (Finset.sum_nonneg fun n _ => hp n)
    (mul_nonneg (by norm_num) (profile_nonneg _ _ _ _))

theorem near_mem {T l r u : ℝ} (ht : 1 < T)
    (hl : Real.log T * l + 1 < u) (hr : u + 1 ≤ Real.log T * r) {n : ℕ}
    (hn : 0 < (n : ℝ)) (hx : |u - Real.log n| ≤ 1) : n ∈ closePowers T l r u := by
  have ht' := zero_lt_one.trans ht
  rw [closePowers,Finset.mem_filter,resonantSet,Finset.mem_Ioc,Nat.floor_lt (by positivity),
    Nat.le_floor_iff (by positivity),Real.rpow_def_of_pos ht',Real.rpow_def_of_pos ht']
  exact ⟨⟨(Real.lt_log_iff_exp_lt hn).mp (by linarith [(abs_le.mp hx).2]),
    (Real.log_le_iff_le_exp hn).mp (by linarith [(abs_le.mp hx).1])⟩,hx⟩

theorem edgeEuler_sum {T l r A u : ℝ} (ht : 1 < T) (hu : 1 ≤ u) (ha : 0 < A)
    (hl : Real.log T * l + 1 < u) (hr : u + 1 ≤ Real.log T * r)
    (hm : 2 * u * (1 + 2 * u) ≤ T) (W : ℝ → ℂ)
    (hw : ∀ v : ℝ, ‖W v‖ ≤ A * T / (1 + T * |v|) ^ 2) :
    ‖∑' n : ℕ, (edgeCoeff (1 + 1 / u) n : ℂ) * W (u - Real.log n)‖ ≤
      A * T * edgeLocal T l r u + A := by
  have ht' := zero_lt_one.trans ht
  have hu' := zero_lt_one.trans_le hu
  let c := 1+1/u
  let f := fun n : ℕ => (edgeCoeff c n:ℂ)*W (u-Real.log n)
  let w := fun n : ℕ => (Λ n:ℝ)/n * cauchyPeak (T*(u-Real.log n))
  let s := closePowers T l r u
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hsum := summable_edgeCoeff hc
  have hf (n : ℕ) : ‖f n‖ = edgeCoeff c n * ‖W (u-Real.log n)‖ := by
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (edgeCoeff_nonneg _ _)]
  have hs : Summable f := by
    apply (hsum.mul_right (A*T)).of_norm_bounded
    intro n
    rw [hf]
    exact mul_le_mul_of_nonneg_left ((hw _).trans
      (div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))))
      (edgeCoeff_nonneg _ _)
  have hpos (n) : 0 ≤ w n := mul_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (peak_pos _).le
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  apply hs.norm.tsum_le_of_sum_le
  intro S
  have hloc : ∑ n ∈ S.filter (· ∈ s), ‖f n‖ ≤ A*T*edgeLocal T l r u := by
    have hsub : S.filter (· ∈ s) ⊆ s := fun n hn => (Finset.mem_filter.mp hn).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hpos n)) (by positivity))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    rw [hf]
    apply (mul_le_mul (edgeCoeff_le_logWeight hc.le n) (hw _) (norm_nonneg _)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans
    have hpeak (v : ℝ) : A*T/(1+T*|v|)^2 ≤ A*T*cauchyPeak (T*v) := by
      rw [cauchyPeak,← mul_div_assoc,mul_one]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [mul_pow,show (1+T*|v|)^2 = 1+2*(T*|v|)+(T*|v|)^2 by ring,mul_pow,sq_abs]
      linarith [mul_nonneg ht'.le (abs_nonneg v)]
    exact (mul_le_mul_of_nonneg_left (hpeak _)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans_eq
        (by ring)
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ s)]
  apply add_le_add hloc
  have hfar : (∑ n ∈ S.filter (· ∉ s), edgeCoeff c n) ≤ T :=
    (hsum.sum_le_tsum _ (fun n _ => edgeCoeff_nonneg _ _)).trans
      ((moving_edge_mass_le hu).trans hm)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hfar
    (show 0 ≤ A/T by positivity)).trans_eq (by field_simp))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  rw [hf]
  by_cases hn₀ : n = 0
  · simp [hn₀,edgeCoeff]
  have hn₁ : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀
  have hx : 1 < |u-Real.log n| := lt_of_not_ge fun h =>
    (Finset.mem_filter.mp hn).2 (near_mem ht hl hr hn₁ h)
  apply mul_le_mul_of_nonneg_left _ (edgeCoeff_nonneg _ _)
  apply (hw _).trans
  refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht')
    (pow_le_pow_left₀ ht'.le (by nlinarith : T ≤ 1+T*|u-Real.log n|) 2)).trans_eq ?_
  field_simp

theorem edgeEuler_bound {A K : ℝ} (ha : 0 < A) (hk : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T l r u : ℝ}, 1 < T → 1 ≤ u → Real.exp u ≤ K * T →
      Real.log T * l + 1 < u → u + 1 ≤ Real.log T * r → 2 * u * (1 + 2 * u) ≤ T →
      ∀ W : ℝ → ℂ, (∀ v : ℝ, ‖W v‖ ≤ A * T / (1 + T * |v|) ^ 2) →
      ‖smoothEulerSide u W‖ ^ 2 ≤ C * (T ^ 2 * edgeProfile T l r u + T) := by
  let B := (3*K)^2 * (4*Real.pi)
  have hk' := zero_lt_one.trans_le hk
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨2 * Real.exp 1 ^ 2 * A^2 * (3*B+K),by positivity,?_⟩
  intro T l r u ht hu hu' hl hr hm W hw
  have hp := zero_lt_one.trans ht
  have hu₀ := zero_lt_one.trans_le hu
  have hh := edgeEuler_sum ht hu ha hl hr hm W hw
  let x := edgeLocal T l r u
  have hx : 0 ≤ x := edgeLocal_nonneg _ _ _ _
  have hel : ‖smoothEulerSide u W‖ ≤ Real.exp (1+u/2)*(A*T*x+A) := by
    rw [smoothEulerSide,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity),show u*(1+1/u-1/2) = 1+u/2 by field_simp;ring]
    exact mul_le_mul (div_le_self (Real.exp_pos _).le
      (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*Real.pi)) hh (norm_nonneg _) (Real.exp_pos _).le
  apply (pow_le_pow_left₀ (norm_nonneg _) hel 2).trans
  rw [mul_pow,Real.exp_add,mul_pow,show Real.exp (u/2)^2 = Real.exp u by
    rw [sq,← Real.exp_add,add_halves]]
  have hs : (A*T*x+A)^2 ≤ 2*A^2*((T*x)^2+1) := by linarith only [sq_nonneg (A*T*x-A)]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.exp 1^2*Real.exp u)).trans
  have hlocal : Real.exp u * x^2 ≤ 3*edgeProfile T l r u*B := edgeLocal_sq hp hk hu' l r
  have he : Real.exp u * ((T*x)^2+1) ≤ (3*B+K)*(T^2*edgeProfile T l r u+T) := by
    linarith only [hu',mul_le_mul_of_nonneg_left hlocal (sq_nonneg T),
      mul_nonneg hb hp.le,mul_nonneg (mul_nonneg hk'.le (sq_nonneg T)) (profile_nonneg T l r u)]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*Real.exp 1^2*A^2)]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edgeEuler_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeEuler_bound

end RiemannResearch.Analysis.AnnularPairs
