import RiemannResearch.Analysis.FZSectionCoefficients
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Uniform energy of the initial product coefficients

The positive divisor identity for Λ gives a bound independent of the
logarithmic length X. This concerns n ≤ X only, before mixing phase indices.
-/

noncomputable section
open scoped Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

open ArithmeticFunction

theorem initial_mangoldt_bound {X : ℕ} (hx : 1 < X) :
    (∑ n ∈ Finset.Icc 1 X, vonMangoldt n / n) ≤ 2 * Real.log X := by
  have hX : 0 < (X:ℝ) := by exact_mod_cast zero_lt_one.trans hx
  have hI : Finset.Icc 1 X = Finset.Ioc 0 X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have e := sum_Ioc_mul_zeta_eq_sum vonMangoldt X
  rw [vonMangoldt_mul_zeta] at e
  apply le_of_mul_le_mul_right _ hX
  rw [hI, Finset.sum_mul]
  calc
    _ ≤ 2 * ∑ n ∈ Finset.Ioc 0 X, vonMangoldt n * (↑(X/n : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn,hn'⟩ := Finset.mem_Ioc.mp hn
      have he : X ≤ 2 * (X/n) * n := by
        have h := Nat.mod_lt X hn
        have h1 := Nat.div_add_mod X n
        have h2 := Nat.div_pos hn' hn
        nlinarith
      have he' : (X:ℝ) ≤ 2 * (↑(X/n : ℕ) : ℝ) * n := by exact_mod_cast he
      have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
      rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
      exact (mul_le_mul_of_nonneg_left he' vonMangoldt_nonneg).trans_eq (by ring)
    _ = 2 * ∑ n ∈ Finset.Ioc 0 X, Real.log n := by rw [← e]; rfl
    _ ≤ 2 * ∑ _n ∈ Finset.Ioc 0 X, Real.log X := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn,hn'⟩ := Finset.mem_Ioc.mp hn
      exact Real.log_le_log (by positivity) (by exact_mod_cast hn')
    _ = _ := by simp; ring

theorem initialTaper_energy {X : ℕ} (hx : 1 < X) :
    (∑ n ∈ Finset.Icc 1 X, initialTaper X n ^ 2 / n) ≤ 3 := by
  have hl := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast hx)
  have h1 : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl,hx.le⟩
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X, ((if n = 1 then (1:ℝ) else 0) +
        vonMangoldt n / n / Real.log X) := by
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases h : n = 1
      · simp [h, initialTaper]
      obtain ⟨hn,hn'⟩ := Finset.mem_Icc.mp hn
      have ht := (vonMangoldt_le_log (n := n)).trans
        (Real.log_le_log (by positivity) (by exact_mod_cast hn' : (n:ℝ) ≤ X))
      have hb : vonMangoldt n / Real.log X ≤ 1 := (div_le_one hl).mpr ht
      rw [initialTaper, if_neg h, if_neg h, zero_add, div_right_comm (vonMangoldt n) (n:ℝ)]
      exact div_le_div_of_nonneg_right (by
        rw [sq]
        exact mul_le_of_le_one_right (div_nonneg vonMangoldt_nonneg hl.le) hb)
        (Nat.cast_nonneg _)
    _ ≤ 3 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos h1, ← Finset.sum_div]
      linarith [(div_le_iff₀ hl).mpr (initial_mangoldt_bound hx)]

theorem sectionCoeff_initial_energy {X N : ℕ} (hx : 1 < X) (hN : X ≤ 4 * N) :
    (∑ n ∈ Finset.Icc 1 X, ‖sectionCoeff X N n‖ ^ 2 / n) ≤ 30 := by
  let f (n : ℕ) := initialTaper X n ^ 2 / n
  have hf : (∑ n ∈ Finset.Icc 1 X, f n) ≤ 3 := initialTaper_energy hx
  have h4 : (∑ n ∈ Finset.Icc 1 X with 4 ∣ n, f (n/4)) ≤ 3 := by
    let D := (Finset.Icc 1 X).filter (fun n => 4 ∣ n)
    have hi : Set.InjOn (fun n : ℕ => n / 4) D := by
      intro i hi j hj he
      have h1 := Nat.div_mul_cancel (Finset.mem_filter.mp hi).2
      have h2 := Nat.div_mul_cancel (Finset.mem_filter.mp hj).2
      change i / 4 = j / 4 at he
      rw [he] at h1
      exact h1.symm.trans h2
    rw [← Finset.sum_image hi]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hf
    · intro m hm
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hn,hd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn,hn'⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) (by decide),
        (Nat.div_le_self n 4).trans hn'⟩
    · intro n _ _
      unfold f
      positivity
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X, (2*f n + if 4 ∣ n then 8*f (n/4) else 0) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn,hn'⟩ := Finset.mem_Icc.mp hn
      rw [sectionCoeff_initial hx hn hn' (hn'.trans hN)]
      by_cases hd : 4 ∣ n
      · rw [if_pos hd, if_pos hd,
          show (4:ℂ) * ↑(initialTaper X (n / 4)) = ↑(4 * initialTaper X (n / 4) : ℝ) by
            push_cast; rfl,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have h : (n:ℝ) = (↑(n/4 : ℕ) : ℝ)*4 := by exact_mod_cast (Nat.div_mul_cancel hd).symm
        unfold f
        have he : 8 * (initialTaper X (n/4) ^ 2 / (↑(n/4 : ℕ) : ℝ)) =
            32 * initialTaper X (n/4) ^ 2 / n := by
          nth_rw 1 [h]
          ring
        rw [he, ← mul_div_assoc, ← add_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        nlinarith only [sq_nonneg (initialTaper X n + 4 * initialTaper X (n/4))]
      · rw [if_neg hd, if_neg hd, sub_zero, add_zero, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        change f n ≤ 2 * f n
        have hf' : 0 ≤ f n := by unfold f; positivity
        linarith
    _ ≤ 30 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [hf,h4]

#print axioms sectionCoeff_initial_energy

end RiemannResearch.Analysis.FZInterval
