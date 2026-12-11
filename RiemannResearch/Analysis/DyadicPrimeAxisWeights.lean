import RiemannResearch.RH.WeilExplicitFormula.Chebyshev

/-!
# Arithmetic weights of the dyadic prime and prime-power axes

We use the Mertens and Chebyshev estimates in `Zeta23.Cheb` (Montgomery and
Vaughan, *Multiplicative Number Theory I*, §2.2). Keeping the logarithmic
weight on the error square saves one logarithm in the aggregate cutoff.
-/

noncomputable section
open Filter Finset
open ArithmeticFunction hiding log
open scoped Topology
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder

def primeAxes (X : ℝ) : Finset ℕ := (Ioc 0 ⌊X⌋₊).filter Nat.Prime

def primePowerAxes (X : ℝ) : Finset ℕ := (Ioc 0 ⌊X⌋₊).filter IsPrimePow

def axisMain (n : ℕ) : ℝ := vonMangoldt n / Real.sqrt n

def axisReferenceMass (s : Finset ℕ) : ℝ := ∑ n ∈ s, axisMain n ^ 2

theorem axisMain_nonneg (n : ℕ) : 0 ≤ axisMain n :=
  div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)

theorem axisMain_sq (n : ℕ) : axisMain n ^ 2 = vonMangoldt n ^ 2 / n := by
  rw [axisMain, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem primeAxes_subset (X : ℝ) : primeAxes X ⊆ primePowerAxes X := by
  intro n hn
  obtain ⟨h,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h,hp.isPrimePow⟩

theorem primeAxis_reference_eq (X : ℝ) :
    axisReferenceMass (primeAxes X) = ∑ p ∈ primeAxes X, (Real.log p)^2 / p := by
  apply sum_congr rfl
  intro p hp
  rw [axisMain_sq,vonMangoldt_apply_prime (mem_filter.mp hp).2]

private theorem primePower_reference_eq (X : ℝ) :
    axisReferenceMass (primePowerAxes X) =
      ∑ n ∈ Ioc 0 ⌊X⌋₊, vonMangoldt n ^ 2 / n := by
  simp only [axisReferenceMass,primePowerAxes,axisMain_sq,Finset.sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : IsPrimePow n
  · simp [h]
  · simp [h,vonMangoldt_eq_zero_iff.mpr h]

private def mangoldtDefect (n : ℕ) : ℝ := vonMangoldt n * (Real.log n-vonMangoldt n)/n

private theorem defect_nonneg (n : ℕ) : 0 ≤ mangoldtDefect n :=
  div_nonneg (mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr vonMangoldt_le_log)) (Nat.cast_nonneg n)

private theorem proper_power_le_defect {n : ℕ} (hp : ¬ n.Prime) :
    vonMangoldt n ^ 2 / n ≤ mangoldtDefect n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      have h1 : k = 1 := by omega
      exact hp (by simpa [h1] using hp')
    have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk2
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    unfold mangoldtDefect
    rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp',Nat.cast_pow,Real.log_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log p))]
  · simp [mangoldtDefect,vonMangoldt_eq_zero_iff.mpr h]

/-- Higher powers add at most a constant to the unscaled reference mass. -/
theorem higher_axis_reference_bound (X : ℝ) :
    0 ≤ axisReferenceMass (primePowerAxes X) - axisReferenceMass (primeAxes X) ∧
    axisReferenceMass (primePowerAxes X) - axisReferenceMass (primeAxes X) ≤ 1537 := by
  constructor
  · exact sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (primeAxes_subset X)
      (fun n _ _ => sq_nonneg (axisMain n)))
  · rw [primePower_reference_eq,axisReferenceMass,primeAxes,Finset.sum_filter,← sum_sub_distrib]
    apply le_trans _ (Zeta23.Cheb.defect_bounded_explicit X)
    apply sum_le_sum
    intro n _
    by_cases h : n.Prime
    · simpa [h,axisMain_sq,mangoldtDefect] using defect_nonneg n
    · simpa [h,mangoldtDefect] using proper_power_le_defect h

theorem axis_reference_estimate :
    ∃ C > (0:ℝ), ∀ X : ℝ, 2 ≤ X → ∀ s : Finset ℕ,
      primeAxes X ⊆ s → s ⊆ primePowerAxes X →
      |axisReferenceMass s - (Real.log X)^2/2| ≤ C * Real.log X := by
  obtain ⟨B,hB,h⟩ := Zeta23.Cheb.sum_vonMangoldt_sq_div_eq
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B+1537/Real.log 2,by positivity,?_⟩
  intro X hX s hp hq
  have h₁ : axisReferenceMass (primeAxes X) ≤ axisReferenceMass s :=
    sum_le_sum_of_subset_of_nonneg hp (fun n _ _ => sq_nonneg (axisMain n))
  have h₂ : axisReferenceMass s ≤ axisReferenceMass (primePowerAxes X) :=
    sum_le_sum_of_subset_of_nonneg hq (fun n _ _ => sq_nonneg (axisMain n))
  have h₃ := (higher_axis_reference_bound X).2
  have hab := h X hX
  rw [← primePower_reference_eq] at hab
  have hxlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hX
  have h₄ := mul_le_mul_of_nonneg_left hxlog (by positivity : 0 ≤ 1537/Real.log 2)
  rw [div_mul_cancel₀ _ ha.ne'] at h₄
  rw [abs_le] at hab ⊢
  constructor <;> nlinarith [hab.1,hab.2]

private theorem log_two_le_mangoldt {n : ℕ} (hn : IsPrimePow n) :
    Real.log 2 ≤ vonMangoldt n := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
  rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)

/-- A Chebyshev bound for the sum of log q over distinct prime powers q.
The defect estimate pays for the extra factor k in log(p^k). -/
theorem primePowerAxes_log_sum {X : ℝ} (hX : 1 ≤ X) {s : Finset ℕ}
    (hs : s ⊆ primePowerAxes X) :
    ∑ n ∈ s, Real.log n ≤ (Real.log 4 + 4 + 1537/Real.log 2) * X := by
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX0 : 0 ≤ X := by linarith
  have hsub : s ⊆ Ioc 0 ⌊X⌋₊ := fun n hn => (mem_filter.mp (hs hn)).1
  have hv : ∑ n ∈ s, vonMangoldt n ≤ (Real.log 4 + 4) * X :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans
      (Zeta23.Cheb.sum_vonMangoldt_le hX0)
  have hd : ∑ n ∈ s, mangoldtDefect n ≤ 1537 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => defect_nonneg n)).trans
      (Zeta23.Cheb.defect_bounded_explicit X)
  have hpoint (n : ℕ) (hn : n ∈ s) :
      Real.log n ≤ vonMangoldt n + (X / Real.log 2) * mangoldtDefect n := by
    have hh := mem_filter.mp (hs hn)
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hh.2.pos
    have hnX : (n:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Ioc.mp hh.1).2).trans (Nat.floor_le hX0)
    have hcross : Real.log 2 * (n:ℝ) ≤ X * vonMangoldt n := by
      rw [mul_comm X]
      exact mul_le_mul (log_two_le_mangoldt hh.2) hnX hn0.le vonMangoldt_nonneg
    have he : 1 ≤ (X / Real.log 2) * (vonMangoldt n / n) := by
      rw [div_mul_div_comm,le_div_iff₀ (mul_pos ha hn0),one_mul]
      exact hcross
    have hdiff : 0 ≤ Real.log n - vonMangoldt n := sub_nonneg.mpr vonMangoldt_le_log
    have hm := mul_le_mul_of_nonneg_right he hdiff
    have hm' : Real.log n - vonMangoldt n ≤ X / Real.log 2 * mangoldtDefect n := calc
      _ = 1 * (Real.log n - vonMangoldt n) := (one_mul _).symm
      _ ≤ _ := hm
      _ = _ := by unfold mangoldtDefect; ring
    linarith only [hm']
  calc
    _ ≤ ∑ n ∈ s, (vonMangoldt n + (X/Real.log 2)*mangoldtDefect n) := sum_le_sum hpoint
    _ = (∑ n ∈ s, vonMangoldt n) + (X/Real.log 2) * ∑ n ∈ s, mangoldtDefect n := by
      rw [sum_add_distrib,mul_sum]
    _ ≤ (Real.log 4+4)*X + (X/Real.log 2)*1537 :=
      add_le_add hv (mul_le_mul_of_nonneg_left hd (div_nonneg hX0 ha.le))
    _ = _ := by ring

end RiemannResearch.Analysis.DyadicSignedPairRemainder
