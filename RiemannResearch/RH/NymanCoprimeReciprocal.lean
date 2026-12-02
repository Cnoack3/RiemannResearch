import RiemannResearch.RH.NymanWitnessCutoff

/-!
# The conductors two and six in reciprocal Nyman trials

A finite reciprocal trial missing either conductor has a positive error
visible on the first six reciprocal cells. The certificate also applies
to pairwise coprime denominators.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.RH.Burnol.ContinuousNyman

private def cellValue (S : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ S, c d * ((n : ℂ) / d - ((n / d : ℕ) : ℂ))

private theorem reciprocal_cell {n d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (hn : ⌊1/t⌋ = (n : ℤ)) :
    generatorFunction (1 / (d : ℝ)) t = (n : ℂ)/d - ((n / d : ℕ) : ℂ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq := Int.floor_eq_iff.mp hn
  push_cast at hq
  have hlo : ((n/d : ℕ) : ℝ)*(d : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have hhi : (n : ℝ)+1 ≤ ((n/d : ℕ)+1 : ℝ)*d := by
    rw [mul_comm]
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ n hd)
  have hf : ⌊(1/(d : ℝ))/t⌋ = ((n/d : ℕ) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [show (1/(d : ℝ))/t = (1/t)/d by ring]
    push_cast
    exact ⟨(le_div_iff₀ hd').mpr (hlo.trans hq.1), (div_lt_iff₀ hd').mpr (hq.2.trans_le hhi)⟩
  generalize n/d = k at hf ⊢
  unfold generatorFunction realGenerator
  rw [Int.fract, Int.fract, hf, hn]
  push_cast
  ring

private def row (S : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) : ℝ := (1-cellValue S c n).re

private theorem sixCell_energy (S : Finset ℕ) (c : ℕ → ℂ) (hd : ∀ d ∈ S, 0 < d) :
    (∑ j ∈ Finset.range 6, (1/(j+1 : ℝ)-1/(j+2 : ℝ))*(row S c (j+1))^2) ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖1-∑ d ∈ S, c d * generatorFunction (1/(d : ℝ)) t‖^2 := by
  let e := fun t : ℝ => ‖1 - ∑ d ∈ S, c d * generatorFunction (1/(d : ℝ)) t‖^2
  have hm := (memLp_const (1 : ℂ) (μ := intervalMeasure) (p := 2)).sub
    (memLp_finsetSum S (fun d _ => (generatorFunction_memLp (1/(d:ℝ))).const_mul (c d)))
  have hi : IntegrableOn e (Ioc 0 1) volume := (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  let u := fun j : ℕ => 1 / (j+1 : ℝ)
  have hu : Antitone u := fun i j h => by
    dsimp [u]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have hpos (j) : 0 ≤ u j := by dsimp [u]; positivity
  have hzero : u 0 = 1 := by norm_num [u]
  have hid (k : ℕ) :
      (∑ j ∈ Finset.range k, (u j-u (j+1))*(row S c (j+1))^2) ≤ ∫ t in Ioc (u k) 1, e t := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      have hle := hu (Nat.le_succ k)
      have h1 : u k ≤ 1 := hzero ▸ hu (Nat.zero_le k)
      have sub : Ioc (u (k+1)) (u k) ⊆ Ioc 0 1 := Ioc_subset_Ioc (hpos _) h1
      have he (t : ℝ) (ht : t ∈ Ioc (u (k+1)) (u k)) :
          e t = ‖1-cellValue S c (k+1)‖^2 := by
        apply congrArg (fun x : ℂ => ‖1-x‖^2)
        apply Finset.sum_congr rfl
        intro d h
        rw [reciprocal_cell (n := k+1) (hd d h) (lt_of_le_of_lt (hpos _) ht.1)]
        · have ht0 := lt_of_le_of_lt (hpos _) ht.1
          have hlo := (le_div_iff₀ (by positivity : (0:ℝ) < k+1)).mp ht.2
          have hhi := (div_lt_iff₀ (by positivity : (0:ℝ) < (k+1:ℕ)+1)).mp ht.1
          apply Int.floor_eq_iff.mpr
          push_cast at hhi ⊢
          exact ⟨(le_div_iff₀ ht0).mpr (by linarith only [hlo]),
            (div_lt_iff₀ ht0).mpr (by linarith only [hhi])⟩
      rw [← Ioc_union_Ioc_eq_Ioc hle h1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (hi.mono_set sub) (hi.mono_set (Ioc_subset_Ioc_left (hpos _))),
        setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const,
        Real.volume_real_Ioc_of_le hle, smul_eq_mul, Finset.sum_range_succ, add_comm]
      apply add_le_add _ ih
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hle)
      rw [Complex.sq_norm, Complex.normSq_apply, row]
      nlinarith [sq_nonneg (1-cellValue S c (k+1)).im]
  have hs : (∫ t in Ioc (u 6) 1, e t) ≤ ∫ t in Ioc (0 : ℝ) 1, e t :=
    setIntegral_mono_set hi (ae_of_all _ fun t => sq_nonneg _)
      (ae_of_all _ fun _ h => Ioc_subset_Ioc_left (hpos 6) h)
  have h := (hid 6).trans hs
  norm_num [u, Nat.cast_add, add_assoc, e] at h ⊢
  exact h


private theorem missing_row_identity (S : Finset ℕ) (c : ℕ → ℂ) {d : ℕ}
    (hd : d = 2 ∨ d = 6) (hm : d ∉ S) :
    (if d = 2 then 2*row S c 1-row S c 2
      else 2*row S c 1-row S c 3-row S c 5+row S c 6) = 1 := by
  have hcalc (j : ℕ) (hj : j ∈ S) :
      (if d = 2 then 2*(((1:ℂ)/j)-((1/j:ℕ):ℂ))-(2/(j:ℂ)-((2/j:ℕ):ℂ))
       else 2*((1/(j:ℂ))-((1/j:ℕ):ℂ))-(3/(j:ℂ)-((3/j:ℕ):ℂ))-
         (5/(j:ℂ)-((5/j:ℕ):ℂ))+(6/(j:ℂ)-((6/j:ℕ):ℂ))) = 0 := by
    have hjd : j ≠ d := fun e => hm (e ▸ hj)
    by_cases h : j ≤ 6
    · rcases hd with rfl | rfl <;> interval_cases j <;> norm_num at *
    · have hh (k : ℕ) (hk : k ≤ 6) : k/j = 0 := Nat.div_eq_of_lt (by omega)
      split <;> simp only [hh _ (by norm_num : 1 ≤ 6), hh _ (by norm_num : 2 ≤ 6),
        hh _ (by norm_num : 3 ≤ 6), hh _ (by norm_num : 5 ≤ 6), hh _ (by norm_num : 6 ≤ 6),
        Nat.cast_zero, sub_zero] <;> ring
  rcases hd with rfl | rfl
  · have h : 2*cellValue S c 1 - cellValue S c 2 = 0 := by
      simp only [cellValue, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro j hj
      have h := hcalc j hj
      simp only [ite_true, eq_self] at h
      push_cast
      linear_combination c j * h
    have hr := congrArg Complex.re h
    simp [row, Complex.sub_re] at hr ⊢
    linarith
  · have h : 2*cellValue S c 1 - cellValue S c 3 - cellValue S c 5 + cellValue S c 6 = 0 := by
      simp only [cellValue, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j hj
      have h := hcalc j hj
      norm_num only [show (6:ℕ) ≠ 2 by decide, if_false] at h
      push_cast
      linear_combination c j * h
    have hr := congrArg Complex.re h
    norm_num [row, Complex.sub_re, Complex.add_re] at hr ⊢
    linarith

/-- The first six Pareto cells obstruct trials which omit conductor 2 or 6. -/
theorem reciprocal_missing_two_or_six_error (S : Finset ℕ) (c : ℕ → ℂ)
    (hd : ∀ d ∈ S, 0 < d) (hm : 2 ∉ S ∨ 6 ∉ S) :
    (1/92 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) 1,
      ‖1-∑ d ∈ S, c d * generatorFunction (1/(d : ℝ)) t‖^2 := by
  apply le_trans _ (sixCell_energy S c hd)
  norm_num [Finset.sum_range_succ]
  rcases hm with hm | hm
  · have h := missing_row_identity S c (Or.inl rfl) hm
    norm_num at h
    nlinarith [sq_nonneg (row S c 1-4/14), sq_nonneg (row S c 2+6/14),
      sq_nonneg (row S c 3), sq_nonneg (row S c 4), sq_nonneg (row S c 5),
      sq_nonneg (row S c 6)]
  · have h := missing_row_identity S c (Or.inr rfl) hm
    norm_num at h
    nlinarith [sq_nonneg (row S c 1-4/92), sq_nonneg (row S c 2),
      sq_nonneg (row S c 3+12/92), sq_nonneg (row S c 4),
      sq_nonneg (row S c 5+30/92), sq_nonneg (row S c 6-42/92)]

theorem pairwise_coprime_reciprocal_error (S : Finset ℕ) (c : ℕ → ℂ)
    (hd : ∀ d ∈ S, 0 < d) (hc : (S : Set ℕ).Pairwise Nat.Coprime) :
    (1/92 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) 1,
      ‖1-∑ d ∈ S, c d * generatorFunction (1/(d : ℝ)) t‖^2 := by
  apply reciprocal_missing_two_or_six_error S c hd
  by_cases h : 2 ∈ S
  · exact Or.inr (fun h6 => (by decide : ¬ Nat.Coprime 2 6) (hc h h6 (by decide)))
  · exact Or.inl h

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.reciprocal_missing_two_or_six_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_missing_two_or_six_error

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.pairwise_coprime_reciprocal_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairwise_coprime_reciprocal_error

end RiemannResearch.RH.Burnol.ContinuousNyman
