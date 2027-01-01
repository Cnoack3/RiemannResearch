import RiemannResearch.Analysis.CompositeMellinTransfer
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A logarithmic mean-square bound for the Mellin frequencies
-/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.CompositeMellinTransfer

private theorem gap_inv {m n X : ℕ} (hX : 0 < X) (hm : 0 < m)
    (h : m < n) (hn : n ≤ 2 * X) :
    1 / |log (m / (X : ℝ)) - log (n / (X : ℝ))| ≤
      2 * X * ((↑(n - m) : ℝ)⁻¹) := by
  have a : (0 : ℝ) < m := by exact_mod_cast hm
  have b : (m : ℝ) < n := by exact_mod_cast h
  have c : (n : ℝ) ≤ 2 * X := by exact_mod_cast hn
  have d : (0 : ℝ) < n := a.trans b
  have p : (0 : ℝ) < X := by exact_mod_cast hX
  have l := log_le_sub_one_of_pos (div_pos a d)
  rw [log_div a.ne' d.ne'] at l
  rw [log_div a.ne' p.ne', log_div d.ne' p.ne', sub_sub_sub_cancel_right,
    abs_of_neg (sub_neg.mpr (log_lt_log a b)), Nat.cast_sub h.le, ← div_eq_mul_inv]
  have e := (le_div_iff₀ d).mp (show log m - log n + 1 ≤ m / (n : ℝ) by linarith)
  have k := sub_pos.mpr (log_lt_log a b)
  rw [neg_sub, div_le_div_iff₀ k (sub_pos.mpr b)]
  nlinarith [mul_le_mul_of_nonneg_right c k.le]

private theorem sum_distances {s : Finset ℕ} {f : ℕ → ℕ} {X : ℕ}
    (hf : Set.InjOn f ↑s) (hs : ∀ n ∈ s, 1 ≤ f n ∧ f n ≤ X) :
    (∑ n ∈ s, ((f n : ℝ)⁻¹)) ≤ 1 + log X := by
  have h : s.image f ⊆ Icc 1 X := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr (hs n hn)
  have hh := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  rw [← sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hf]
  exact (sum_le_sum_of_subset_of_nonneg h fun i _ _ => by positivity).trans hh

/-- Summing absolute inverse gaps costs a harmonic factor on either side. -/
theorem mellin_row {X m : ℕ} (hx : 0 < X) (hm : m ∈ Ioc X (2 * X)) :
    (∑ n ∈ Ioc X (2 * X), 1 / |log (m / (X : ℝ)) - log (n / (X : ℝ))|) ≤
      4 * X * (1 + log X) := by
  obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
  have hp : 0 < m := by omega
  let s := Ioc X (2 * X)
  let R := fun n : ℕ => ((↑(n-m) : ℝ)⁻¹)
  let L := fun n : ℕ => ((↑(m-n) : ℝ)⁻¹)
  have hr : (∑ n ∈ s, R n) ≤ 1 + log X := by
    rw [← sum_subset (filter_subset (fun n => m < n) s) (f := R) (by
      intro n hn h
      have he : n ≤ m := le_of_not_gt fun a => h (mem_filter.mpr ⟨hn, a⟩)
      simp [R, Nat.sub_eq_zero_of_le he])]
    apply sum_distances (f := fun n => n - m)
    · intro i hi j hj e
      simp [s] at hi hj
      dsimp at e
      omega
    · intro n hn
      simp [s] at hn
      omega
  have hl : (∑ n ∈ s, L n) ≤ 1 + log X := by
    rw [← sum_subset (filter_subset (fun n => n < m) s) (f := L) (by
      intro n hn h
      have he : m ≤ n := le_of_not_gt fun a => h (mem_filter.mpr ⟨hn, a⟩)
      simp [L, Nat.sub_eq_zero_of_le he])]
    apply sum_distances (f := fun n => m - n)
    · intro i hi j hj e
      simp [s] at hi hj
      dsimp at e
      omega
    · intro n hn
      simp [s] at hn
      omega
  calc
    _ ≤ ∑ n ∈ s, 2 * (X : ℝ) * (R n + L n) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
      rcases lt_trichotomy m n with h | h | h
      · simpa [R, L, Nat.sub_eq_zero_of_le h.le] using gap_inv hx hp h hn2
      · subst n
        simp [R, L]
      · rw [abs_sub_comm]
        simpa [R, L, Nat.sub_eq_zero_of_le h.le] using gap_inv hx (hx.trans hn1) h hm2
    _ ≤ 2 * X * ((1 + log X) + (1 + log X)) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hr hl) (by positivity)
    _ = _ := by ring

theorem phase_integral {T v : ℝ} (ht : 0 ≤ T) (hv : v ≠ 0) :
    ‖∫ t in Set.Icc (-T) T, phase v t‖ ≤ 2 / |v| := by
  have ne : (v : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hv) Complex.I_ne_zero
  have e : phase v = fun t : ℝ => Complex.exp ((v * Complex.I) * t) := by
    ext t : 1
    unfold phase
    congr 1
    ring
  rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self ht),
      integral_exp_mul_complex ne, norm_div, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply (norm_sub_le _ _).trans
  simp [Complex.norm_exp]
  norm_num



/-- The row estimate transfers to quadratic forms by symmetry. -/
theorem gram_schur (s : Finset ℕ) (w : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (B : ℝ)
    (hw : ∀ m n, 0 ≤ w m n) (hs : ∀ m n, w m n = w n m)
    (hp : ∀ m ∈ s, (∑ n ∈ s, w m n) ≤ B) :
    (∑ m ∈ s, ∑ n ∈ s, w m n * (c m * c n)) ≤ B * ∑ m ∈ s, c m ^ 2 := by
  have h : (∑ m ∈ s, ∑ n ∈ s, w m n * c m ^ 2) ≤ B * ∑ m ∈ s, c m ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hp m hm) (sq_nonneg _)
  have h' : (∑ m ∈ s, ∑ n ∈ s, w m n * c n ^ 2) ≤ B * ∑ m ∈ s, c m ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hs b a]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [two_mul (B * _)]
  refine le_trans ?_ (add_le_add h h')
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  nlinarith [mul_nonneg (hw i j) (sq_nonneg (c i - c j))]



/-- A row bound for the actual oscillatory Gram integrals, including the diagonal. -/
theorem phase_row {X m : ℕ} (hx : 0 < X) (hm : m ∈ Ioc X (2 * X))
    {T : ℝ} (ht : 0 ≤ T) :
    (∑ n ∈ Ioc X (2 * X), ‖∫ t in Set.Icc (-T) T,
       phase (log (m / (X : ℝ)) - log (n / (X : ℝ))) t‖) ≤
       2 * T + 8 * X * (1 + log X) := by
  let w := fun n : ℕ => log (n / (X : ℝ))
  calc
    _ ≤ ∑ n ∈ Ioc X (2 * X), ((if m = n then 2 * T else 0) +
        2 * (1 / |w m - w n|)) := by
      apply sum_le_sum
      intro n hn
      by_cases h : m = n
      · subst n
        have h0 : phase 0 = fun _ => 1 := funext fun t => by simp [phase]
        simp only [sub_self, h0, if_true, abs_zero, div_zero, mul_zero, add_zero]
        rw [setIntegral_const, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_nonneg measureReal_nonneg, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_le_self ht))]
        linarith
      have a : 0 < (m : ℝ) := by exact_mod_cast hx.trans (mem_Ioc.mp hm).1
      have b : 0 < (n : ℝ) := by exact_mod_cast hx.trans (mem_Ioc.mp hn).1
      have p : 0 < (X : ℝ) := by exact_mod_cast hx
      have ne : w m - w n ≠ 0 := by
        intro e
        apply h
        have hh := sub_eq_zero.mp e
        unfold w at hh
        rw [log_div a.ne' p.ne', log_div b.ne' p.ne'] at hh
        have he : log m = log n := by linarith
        have ee := congrArg Real.exp he
        rw [exp_log a, exp_log b] at ee
        exact_mod_cast ee
      rw [if_neg h, zero_add, mul_one_div]
      exact phase_integral ht ne
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_ite_eq, if_pos hm]
      have e := mellin_row hx hm
      unfold w
      linarith



private theorem cross (u v t : ℝ) :
    phase u t * conj (phase v t) = phase (u - v) t := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- Finite complex Dirichlet polynomials on the exact normalized moving band. -/
theorem mellin_mean_square {X : ℕ} (hx : 0 < X) {T : ℝ} (ht : 0 ≤ T) (c : ℕ → ℂ) :
    (∫ t, ‖∑ n ∈ Ioc X (2*X), c n * phase (log (n / (X : ℝ))) t‖ ^ 2 ∂band T) ≤
      1 / (2 * π) * ((2 * T + 8 * X * (1 + log X)) * ∑ n ∈ Ioc X (2*X), ‖c n‖ ^ 2) := by
  let s := Ioc X (2*X)
  let w := fun n : ℕ => log (n / (X : ℝ))
  let f := fun t : ℝ => ∑ n ∈ s, c n * phase (w n) t
  let a := Set.Icc (-T) T
  let W := fun m n : ℕ => ‖∫ t in a, phase (w m - w n) t‖
  let g := fun (m n : ℕ) (t : ℝ) => (c m * conj (c n)) * phase (w m - w n) t
  have hw : ∀ m n, W m n = W n m := by
    intro m n
    have e : phase (w m - w n) = fun t => conj (phase (w n - w m) t) := by
      funext t
      have e' := cross 0 (w n - w m) t
      rw [zero_sub, neg_sub, show phase 0 t = 1 by simp [phase], one_mul] at e'
      exact e'.symm
    unfold W
    rw [e, integral_conj, Complex.norm_conj]
  have h : ∀ t, (↑(‖f t‖ ^ 2) : ℂ) = ∑ m ∈ s, ∑ n ∈ s, g m n t := by
    intro t
    rw [Complex.sq_norm, ← Complex.mul_conj]
    unfold f
    rw [map_sum, sum_mul]
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    unfold g
    rw [map_mul, ← cross]
    ring
  have hc : ∀ m n, Continuous (g m n) := by
    intro m n
    unfold g phase
    fun_prop
  have he : (↑(∫ t in a, ‖f t‖ ^ 2) : ℂ) = ∑ m ∈ s, ∑ n ∈ s, ∫ t in a, g m n t := by
    rw [← integral_complex_ofReal]
    simp_rw [h]
    rw [integral_finsetSum s (f := fun m t => ∑ n ∈ s, g m n t)
      (fun m _ => (continuous_finsetSum _ (fun n _ => hc m n)).continuousOn.integrableOn_compact
        isCompact_Icc)]
    apply sum_congr rfl
    intro m _
    exact integral_finsetSum s (fun n _ => (hc m n).continuousOn.integrableOn_compact isCompact_Icc)
  rw [band, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (gram_schur s W (fun n => ‖c n‖) _ (fun _ _ => norm_nonneg _) hw
    (fun _ hm => phase_row hx hm ht))
  calc
    _ ≤ ‖(↑(∫ t in a, ‖f t‖ ^ 2) : ℂ)‖ := by
      rw [Complex.norm_real, norm_eq_abs]
      exact le_abs_self _
    _ ≤ _ := by
      rw [he]
      refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
      intro m _
      refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
      intro n _
      unfold g W
      rw [integral_const_mul, norm_mul, norm_mul, Complex.norm_conj, mul_comm]

end RiemannResearch.Analysis.CompositeMellinTransfer
