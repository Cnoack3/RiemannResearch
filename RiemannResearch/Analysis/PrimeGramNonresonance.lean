import RiemannResearch.Analysis.PrimeGramSharp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Strict positive pair determinant at every nonzero gap once 2, 3, 5 occur -/
noncomputable section
open Finset
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

private theorem prime_log_ratio_independent (m n : ℕ) (hn : 0 < n) :
    (n:ℝ)*(Real.log 3-Real.log 2) ≠ (m:ℝ)*(Real.log 5-Real.log 2) := by
  intro he
  have hlog : Real.log (((3:ℝ)^n)*2^m) = Real.log (((5:ℝ)^m)*2^n) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    linarith
  have hr := congrArg Real.exp hlog
  rw [Real.exp_log (by positivity),Real.exp_log (by positivity)] at hr
  have hnate : 3^n*2^m=5^m*2^n := by exact_mod_cast hr
  have hd : 3 ∣ (3^n*2^m:ℕ) := dvd_mul_of_dvd_left (dvd_pow_self 3 hn.ne') _
  rw [hnate] at hd
  rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd with h|h
  · exact (by decide : ¬ (3:ℕ) ∣ 5) (Nat.Prime.dvd_of_dvd_pow (by decide) h)
  · exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide) h)

theorem rawDet_pos_all_gaps {T g : ℝ} (hT : 5 ≤ T) (hg : g ≠ 0) : 0 < rawDet T g := by
  have ht : 1 < T := by linarith
  have hl := Real.log_pos ht
  have hf : 5 ≤ ⌊T⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hT)
  have htwo : 2 ∈ rows T := Finset.mem_range.mpr (by omega)
  have hw {p : ℕ} (hp : p.Prime) : 0 < weight T p := by
    have hpos : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    simp only [weight,RiemannResearch.RH.primeSquareWeight,if_pos hp]
    exact div_pos (div_pos (Real.log_pos hpos) (by positivity)) hl
  let a := fun i j ↦ weight T i*weight T j*(1-Real.cos (2*Real.pi*g*(freq T i-freq T j)))
  have ha (i j : ℕ) : 0 ≤ a i j := mul_nonneg
    (mul_nonneg (row_weight_nonneg ht i) (row_weight_nonneg ht j)) (sub_nonneg.mpr (Real.cos_le_one _))
  by_contra! hfails
  rw [rawDet_eq_cosPair] at hfails
  have hperiod (p : ℕ) (hp : p.Prime) (hlo : 2 < p) (hhi : p ≤ 5) :
      ∃ n : ℕ, 0 < n ∧ (n:ℝ) = |g| * ((Real.log p-Real.log 2)/Real.log T) := by
    have hin : p ∈ rows T := Finset.mem_range.mpr (by omega)
    have hi := Finset.single_le_sum (f:=a p) (fun j _ ↦ ha p j) htwo
    have ho := Finset.single_le_sum (f:=fun i ↦ ∑ j ∈ rows T,a i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ha i j) hin
    have hz := le_antisymm ((hi.trans ho).trans hfails) (ha p 2)
    have hz₁ := (mul_eq_zero.mp hz).resolve_left (mul_pos (hw hp) (hw (by decide : Nat.Prime 2))).ne'
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (sub_eq_zero.mp hz₁).symm
    have he : (k:ℝ) = g*(freq T p-freq T 2) := by
      apply (mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity))
      linear_combination hk
    have hlog : Real.log 2 < Real.log p := Real.log_lt_log (by norm_num) (by exact_mod_cast hlo)
    have hx : freq T p-freq T 2 = (Real.log p-Real.log 2)/Real.log T := by
      simp [freq,sub_div]
    have he' := congrArg abs he
    simp only [abs_mul,hx,abs_of_pos (div_pos (sub_pos.mpr hlog) hl)] at he'
    have he'' : (k.natAbs:ℝ) = |g| * ((Real.log p-Real.log 2)/Real.log T) := by simpa using he'
    refine ⟨k.natAbs,?_,he''⟩
    exact_mod_cast (he''.trans_gt (mul_pos (abs_pos.mpr hg) (div_pos (sub_pos.mpr hlog) hl)))
  obtain ⟨m,hm,he⟩ := hperiod 3 (by decide) (by decide) (by decide)
  obtain ⟨n,hn,hf⟩ := hperiod 5 (by decide) (by decide) (by decide)
  apply prime_log_ratio_independent m n hn
  rw [he,hf]
  norm_num
  <;> ring

end RiemannResearch.Analysis.PrimeGramCurvature
