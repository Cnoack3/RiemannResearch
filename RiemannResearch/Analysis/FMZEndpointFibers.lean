import RiemannResearch.Analysis.FMZCriticalSobolev

/-!
# Critical inverse weights on the fibers of an integer kernel

Section 5 of *Critical Sobolev tests for the signed FMZ ordinate law*
sums the weight over the kernel coordinates. We prove both constants
for every real base radius, including the origin and the rank-zero cases.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.FMZEndpointFibers

private def cube (q R : ℕ) : Finset (Fin q → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) (R : ℤ)

private theorem cube_card (q R : ℕ) : (cube q R).card = (2*R+1)^q := by
  simp [cube, Fintype.card_piFinset, Int.card_Icc, two_mul]
  congr 1
  omega

private theorem mem_cube_iff {q R : ℕ} (h : Fin q → ℤ) :
    h ∈ cube q R ↔ ‖h‖ ≤ (R : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (show 0 ≤ (R : ℝ) by positivity), cube, Fintype.mem_piFinset]
  constructor <;> intro hh i
  · have hi := Finset.mem_Icc.mp (hh i)
    rw [Int.norm_eq_abs, abs_le]
    exact_mod_cast hi
  · have hi := hh i
    rw [Int.norm_eq_abs, abs_le] at hi
    exact Finset.mem_Icc.mpr (by exact_mod_cast hi)

def fiberTerm (m q : ℕ) (r : ℝ) (h : Fin q → ℤ) : ℝ :=
  ((1+max r ‖h‖)^(q+2+m))⁻¹

private theorem fiberTerm_pos (m q : ℕ) (r : ℝ) (h : Fin q → ℤ) :
    0 < fiberTerm m q r h := by
  have h₀ := (norm_nonneg h).trans (le_max_right r ‖h‖)
  unfold fiberTerm
  positivity

private theorem factor_bound (m q : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : Fin q → ℤ) :
    fiberTerm m q r h ≤ ((1+r)^m)⁻¹ * ((1+‖h‖)^(q+2))⁻¹ := by
  unfold fiberTerm
  rw [← mul_inv_rev]
  apply inv_anti₀ (by positivity : 0 < (1+‖h‖)^(q+2) * (1+r)^m)
  rw [pow_add (1 + max r ‖h‖) (q+2) m]
  have hnorm : (1+‖h‖)^(q+2) ≤ (1+max r ‖h‖)^(q+2) :=
    pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖h‖)
      (by linarith only [le_max_right r ‖h‖] : 1 + ‖h‖ ≤ 1 + max r ‖h‖) (q+2)
  have hradius : (1+r)^m ≤ (1+max r ‖h‖)^m :=
    pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r)
      (by linarith only [le_max_left r ‖h‖] : 1 + r ≤ 1 + max r ‖h‖) m
  exact mul_le_mul hnorm hradius (pow_nonneg (by linarith : 0 ≤ 1+r) m)
    ((pow_nonneg (by positivity : 0 ≤ 1+‖h‖) (q+2)).trans hnorm)

theorem summable_fiber (m q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fiberTerm m q r) := by
  have hi := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
    (ι := Fin q) (-((q+2 : ℕ) : ℝ)) (by simp)
  have hi' : Summable (fun h : Fin q → ℤ => ((1+‖h‖)^(q+2))⁻¹) := by
    refine hi.congr fun k => ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  apply (hi'.mul_left (((1+r)^m)⁻¹)).of_norm_bounded
  intro h
  rw [Real.norm_eq_abs, abs_of_pos (fiberTerm_pos ..)]
  exact factor_bound m q hr h

private theorem floor_bounds {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ ⌊1+r⌋₊ ∧ (⌊1+r⌋₊ : ℝ) ≤ 1+r ∧ 1+r ≤ 2*(⌊1+r⌋₊ : ℝ) := by
  have h₁ : 1 ≤ ⌊1+r⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h₂ : (1 : ℝ) ≤ ⌊1+r⌋₊ := by exact_mod_cast h₁
  exact ⟨h₁, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one (1+r)]⟩

/-- Lower inverse-weight bound for all points in the fiber cube. -/
theorem fiber_lower (m q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((2:ℝ)^(q+2+m))⁻¹ * ((1+r)^(m+2))⁻¹ ≤ ∑' h, fiberTerm m q r h := by
  let R := ⌊1+r⌋₊
  obtain ⟨_, hR, h₂R⟩ := floor_bounds hr
  change (R : ℝ) ≤ 1+r at hR
  change 1+r ≤ 2*(R:ℝ) at h₂R
  have hden : 0 < 1+r := by linarith
  have hc : ((cube q R).card : ℝ) = (2*(R:ℝ)+1)^q := by
    rw [cube_card]
    push_cast <;> rfl
  calc
    _ = (1+r)^q * ((2*(1+r))^(q+2+m))⁻¹ := by
      simp only [mul_pow, pow_add]
      field_simp [ne_of_gt hden] <;> ring
    _ ≤ ((cube q R).card : ℝ) * ((2*(1+r))^(q+2+m))⁻¹ := by
      rw [hc]
      have hbase : 1+r ≤ 2*(R:ℝ)+1 := by linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hden.le hbase q)
        (inv_nonneg.mpr (pow_nonneg (mul_nonneg (by norm_num) hden.le) _))
    _ = ∑ _h ∈ cube q R, ((2*(1+r))^(q+2+m))⁻¹ := by simp
    _ ≤ ∑ h ∈ cube q R, fiberTerm m q r h := by
      apply Finset.sum_le_sum
      intro h hh
      have hnorm := (mem_cube_iff h).mp hh
      have hmax : max r ‖h‖ ≤ 1+r := max_le (by linarith) (hnorm.trans hR)
      apply inv_anti₀ (pow_pos (by linarith [(norm_nonneg h).trans (le_max_right r ‖h‖)]) _)
      apply pow_le_pow_left₀ (by linarith [(norm_nonneg h).trans (le_max_right r ‖h‖)])
      linarith
    _ ≤ _ := (summable_fiber m q hr).sum_le_tsum _ (fun h _ => (fiberTerm_pos ..).le)

/-- The upper bound uses the critical radial inverse-weight estimate in
the kernel dimension q beyond one cube. -/
theorem fiber_upper (m q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑' h, fiberTerm m q r h) ≤
      ((3:ℝ)^q + 8*(5:ℝ)^q) * ((1+r)^(m+2))⁻¹ := by
  classical
  let R := ⌊1+r⌋₊
  obtain ⟨h₁, hR, h₂R⟩ := floor_bounds hr
  change 1 ≤ R at h₁
  change (R : ℝ) ≤ 1+r at hR
  change 1+r ≤ 2*(R:ℝ) at h₂R
  have hpos : 0 < (R : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le h₁
  have hden : 0 < 1+r := by linarith
  apply Real.tsum_le_of_sum_le (fun h => (fiberTerm_pos ..).le)
  intro s
  let p := fun h : Fin q → ℤ => ‖h‖ ≤ (R:ℝ)
  let H := s.filter p
  let T := s.filter (fun h => ¬ p h)
  have hc : H.card ≤ (cube q R).card :=
    Finset.card_le_card fun k hk => (mem_cube_iff _).mpr (Finset.mem_filter.mp hk).2
  have hc' : (H.card : ℝ) ≤ (3*(1+r))^q := by
    rw [cube_card] at hc
    have hc'' : (H.card : ℝ) ≤ (2*(R:ℝ)+1)^q := by exact_mod_cast hc
    exact hc''.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hhead : (∑ h ∈ H, fiberTerm m q r h) ≤ (3:ℝ)^q * ((1+r)^(m+2))⁻¹ := by
    calc
      _ ≤ ∑ _h ∈ H, ((1+r)^(q+2+m))⁻¹ := by
        apply Finset.sum_le_sum
        intro h hh
        apply inv_anti₀ (pow_pos hden _)
        exact pow_le_pow_left₀ hden.le (by linarith [le_max_left r ‖h‖]) _
      _ = (H.card : ℝ) * ((1+r)^(q+2+m))⁻¹ := by simp
      _ ≤ (3*(1+r))^q * ((1+r)^(q+2+m))⁻¹ :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by
        simp only [mul_pow, pow_add]
        field_simp [ne_of_gt hden] <;> ring
  have ht := FMZCriticalSobolev.inverse_weight_sum_le h₁ T (fun k hk =>
    lt_of_not_ge (Finset.mem_filter.mp hk).2)
  have htail : (∑ h ∈ T, fiberTerm m q r h) ≤ 8*(5:ℝ)^q * ((1+r)^(m+2))⁻¹ := by
    have hfrac : 2*(5:ℝ)^q / (R:ℝ)^2 ≤ 8*(5:ℝ)^q / (1+r)^2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos hden)]
      have hh := pow_le_pow_left₀ hden.le h₂R 2
      have h' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(5:ℝ)^q by positivity)
      nlinarith only [h']
    calc
      _ ≤ ∑ h ∈ T, ((1+r)^m)⁻¹ * ((1+‖h‖)^(q+2))⁻¹ :=
        Finset.sum_le_sum fun h _ => factor_bound m q hr h
      _ ≤ ((1+r)^m)⁻¹ * (8*(5:ℝ)^q / (1+r)^2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ht.trans hfrac) (by positivity)
      _ = _ := by rw [pow_add]; field_simp [ne_of_gt hden] <;> ring
  rw [← Finset.sum_filter_add_sum_filter_not s p, add_mul]
  exact add_le_add hhead htail

/-- In rank m the reduced critical exponent is m+2. -/
theorem quotient_fiber_bounds (m q : ℕ) (l : Fin m → ℤ) :
    ((2:ℝ)^(q+2+m))⁻¹ * ((1+‖l‖)^(m+2))⁻¹ ≤ ∑' h, fiberTerm m q ‖l‖ h ∧
    (∑' h, fiberTerm m q ‖l‖ h) ≤
      ((3:ℝ)^q + 8*(5:ℝ)^q) * ((1+‖l‖)^(m+2))⁻¹ :=
  ⟨fiber_lower m q (norm_nonneg l), fiber_upper m q (norm_nonneg l)⟩

end RiemannResearch.Analysis.FMZEndpointFibers
