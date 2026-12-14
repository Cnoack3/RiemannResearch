import RiemannResearch.Analysis.MangoldtIntervalBound

/-! # An inverse-distance estimate with the actual Mangoldt weights

At radius 2^n the translated upper sieve saves a factor n+1. Summing
annuli gives log log p in place of log p. All higher powers are included.
-/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.IntervalSieve

theorem half_le_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  norm_num at h
  linarith

theorem mangoldt_ball {p : ℕ} (hp : 0 < p) {u : ℝ} (hu : 1 ≤ u)
    (he : Real.log p = u) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 0 < k ∧ k ≤ 2 * p ∧ |(p:ℝ)-k| ≤ 2^n) :
    (∑ k ∈ s, (Λ k : ℝ)) ≤ 170 * (2:ℝ)^n * u / (n+1) := by
  let a := p - (2^n+1)
  let b := min (2 * p) (p+2^n)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hab : a ≤ b := (Nat.sub_le p (2^n+1)).trans
    (le_min (by omega) (Nat.le_add_right _ _))
  have hsub : s ⊆ Ioc a b := by
    intro k hk
    obtain ⟨h₀,h₁,h₂⟩ := hs k hk
    obtain ⟨hl,hr⟩ := abs_le.mp h₂
    have ha : p ≤ k+2^n := by exact_mod_cast (show (p:ℝ) ≤ k+2^n by linarith)
    have hc : k ≤ p+2^n := by exact_mod_cast (show (k:ℝ) ≤ p+2^n by linarith)
    apply mem_Ioc.mpr
    dsimp [a,b]
    omega
  have hspan : (b:ℝ)-a ≤ 3*2^n := by
    have hi : 0 < (2:ℕ)^n := by positivity
    have ht : b ≤ 3*2^n+a := by dsimp [a,b]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast ht)
  have hb' : (b:ℝ) ≤ 2 * p := by exact_mod_cast (min_le_left (2 * p) (p+2^n))
  have hlog : Real.log b ≤ 2*u := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < b) hb'
    rw [Real.log_mul (by norm_num) (by positivity),he] at h
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hh : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  obtain ⟨z,hz,hl,hr⟩ := level_choice hh
  obtain ⟨hm,hz'⟩ := mass_bounds hz
  have hm0 : 0 < mass z := by linarith
  have hu0 : 0 < u := by linarith
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hden : (n:ℝ)+1 ≤ 17*mass z := by
    have h := Real.log_le_log (by positivity) hr
    rw [Real.log_pow,Real.log_pow] at h
    push_cast at h
    linarith [log_le_two_mass z,mul_le_mul_of_nonneg_left half_le_log_two
      (Nat.cast_nonneg (α:=ℝ) n)]
  have hhead : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have hsmall : (z:ℝ)*mass z ≤ (2:ℝ)^n := by
    apply (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg z)).trans
    rw [← sq]
    exact (pow_le_pow_right₀ hz1 (by decide : 2 ≤ (4:ℕ))).trans hl
  have hsieve : ((b:ℝ)-a)*mass z + (z:ℝ)^4 ≤ 4*2^n*mass z := by
    linarith only [mul_le_mul_of_nonneg_right hspan hm0.le, hl,
      le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^n) hm]
  apply (interval_weighted_bound hab hb hz hsub).trans
  calc
    _ ≤ ((2:ℝ)^n/mass z) * (2*u) + (2*u/(mass z)^2)*(4*2^n*mass z) :=
      add_le_add (mul_le_mul ((le_div_iff₀ hm0).mpr hsmall) hlog
        (Real.log_nonneg (by exact_mod_cast hb : (1:ℝ) ≤ b)) (by positivity))
        (mul_le_mul (div_le_div_of_nonneg_right hlog (sq_nonneg _)) hsieve
          (by positivity) (by positivity))
    _ = 10*(2:ℝ)^n*u/mass z := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ hm0 (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hden (by positivity : (0:ℝ) ≤ 10*2^n*u)]

theorem mangoldt_annuli {p : ℕ} (hp : 0 < p) {u : ℝ} (hu : 1 ≤ u)
    (he : Real.log p = u) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 0 < k ∧ k ≤ 2 * p ∧ k ≠ p ∧ |(p:ℝ)-k| ≤ 2^n) :
    (∑ k ∈ s, (Λ k : ℝ) / |(p:ℝ)-k|) ≤ 340*u*(1+Real.log (n+1)) := by
  have hu0 : 0 < u := by linarith
  induction n generalizing s with
  | zero =>
    have h := mangoldt_ball hp hu he 0 s (fun k hk =>
      ⟨(hs k hk).1,(hs k hk).2.1,(hs k hk).2.2.2⟩)
    apply le_trans (b := ∑ k ∈ s, (Λ k : ℝ))
    · apply sum_le_sum
      intro k hk
      have hn := (hs k hk).2.2.1
      have hd : 1 ≤ |(p:ℝ)-k| := by
        rcases lt_or_gt_of_ne hn with hl | hr
        · have ht : (k:ℝ)+1 ≤ p := by exact_mod_cast hl
          exact (show 1 ≤ (p:ℝ)-k by linarith).trans (le_abs_self _)
        · have ht : (p:ℝ)+1 ≤ k := by exact_mod_cast hr
          rw [abs_sub_comm]
          exact (show 1 ≤ (k:ℝ)-p by linarith).trans (le_abs_self _)
      exact div_le_self vonMangoldt_nonneg hd
    · norm_num at h ⊢
      linarith
  | succ n ih =>
    let t := s.filter (fun k : ℕ => ¬ |(p:ℝ)-k| ≤ 2^n)
    have ht := mangoldt_ball hp hu he (n+1) t (by
      intro k hk
      obtain ⟨h₁,h₂,_,h₃⟩ := hs k (mem_filter.mp hk).1
      exact ⟨h₁,h₂,h₃⟩)
    have ho : (∑ k ∈ t, (Λ k : ℝ) / |(p:ℝ)-k|) ≤ 340*u/((n:ℝ)+1+1) := by
      calc
        _ ≤ ∑ k ∈ t, (Λ k : ℝ) / 2^n := sum_le_sum (fun k hk =>
          div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
            (le_of_not_ge (mem_filter.mp hk).2))
        _ ≤ _ := by
          rw [← sum_div]
          apply (div_le_div_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^n)).trans_eq
          rw [pow_succ,Nat.cast_add,Nat.cast_one]
          field_simp
          <;> ring
    rw [← sum_filter_add_sum_filter_not s (fun k : ℕ => |(p:ℝ)-k| ≤ 2^n)]
    apply (add_le_add (ih _ (by
      intro k hk
      obtain ⟨hk',hl⟩ := mem_filter.mp hk
      exact ⟨(hs k hk').1,(hs k hk').2.1,(hs k hk').2.2.1,hl⟩)) ho).trans
    have hd : 1/((n:ℝ)+1+1) ≤ Real.log ((n:ℝ)+1+1) - Real.log ((n:ℝ)+1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      <;> linarith
    push_cast
    have hstep := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 340*u)
    rw [← mul_div_assoc,mul_one] at hstep
    linarith only [hstep]

theorem mangoldt_inverse_distance {p : ℕ} (hp : 0 < p) {u : ℝ} (hu : 1 ≤ u)
    (he : Real.log p = u) (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k ∧ k ≤ 2 * p ∧ k ≠ p) :
    (∑ k ∈ s, (Λ k : ℝ) / |(p:ℝ)-k|) ≤ 1360*u*(1+Real.log u) := by
  let n := ⌈2*u⌉₊
  have hu0 : 0 < u := by linarith
  have hn : 2*u ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < 2*u+1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : (p:ℝ) ≤ 2^n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [he,Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) n)]
  have h := mangoldt_annuli hp hu he n s (by
    intro k hk
    obtain ⟨h₁,h₂,h₃⟩ := hs k hk
    have hk' : (k:ℝ) ≤ 2 * p := by exact_mod_cast h₂
    exact ⟨h₁,h₂,h₃,abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) k]⟩⟩)
  have hl := Real.log_le_log (by positivity : (0:ℝ) < n+1) (show (n:ℝ)+1 ≤ 4*u by linarith)
  rw [Real.log_mul (by norm_num) hu0.ne'] at hl
  have hd : 1+Real.log ((n:ℝ)+1) ≤ 4*(1+Real.log u) := by
    linarith [Real.log_nonneg hu, Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 340*u)])

end RiemannResearch.Analysis.IntervalSieve
