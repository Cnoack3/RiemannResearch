import RiemannResearch.Analysis.FMZMovingRightLine
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Uniform Dirichlet mass and two-sided harmonic distance on the moving edge -/
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.ZeroOrdinate

private theorem sum_rpow_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (n:ℝ)^(-(1+t))) ≤ 1 + 1/t := by
  let f := fun x : ℝ => x^(-(1+t))
  have hs : Summable (fun n : ℕ => f n) := Real.summable_nat_rpow.mpr (by linarith)
  have ha : AntitoneOn f (Ici ((1:ℕ):ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by have h := Set.mem_Ici.mp hx; norm_num at h; linarith) hxy (by linarith)
  have hb := ha.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1+t) < -1) (by norm_num : 0 < ((1:ℕ):ℝ)))
    (fun x hx => Real.rpow_nonneg (by have h := Set.mem_Ioi.mp hx; norm_num at h; linarith) _)
  dsimp only [f] at hb
  rw [integral_Ioi_rpow_of_lt (by linarith : -(1+t) < -1) (by norm_num : 0 < ((1:ℕ):ℝ))] at hb
  have heq := hs.sum_add_tsum_nat_add 2
  have hh : (∑ n ∈ Finset.range 2, f n) = 1 := by
    norm_num [Finset.sum_range_succ, f] <;> exact Real.zero_rpow (by linarith)
  rw [hh] at heq
  rw [← heq]
  dsimp only [f]
  apply add_le_add (le_refl _)
  simpa only [Nat.cast_one,Real.one_rpow,show -(1+t)+1 = -t by ring,neg_div_neg_eq] using hb

/-- Absolute Mangoldt mass at 1+1/u is bounded by a quadratic polynomial in u. -/
theorem moving_edge_mass_le {u : ℝ} (hu : 1 ≤ u) :
    (∑' k : ℕ, edgeCoeff (1+1/u) k) ≤ 2*u*(1+2*u) := by
  have hu0 : 0 < u := by linarith
  let t := 1/(2*u)
  have ht : 0 < t := by dsimp [t]; positivity
  have hu' : 1/t = 2*u := by dsimp [t]; field_simp
  have hstep : t + -(1+1/u) = -(1+t) := by dsimp [t]; field_simp; ring
  have hs : Summable (fun k : ℕ => (k:ℝ)^(-(1+t))) := Real.summable_nat_rpow.mpr (by linarith)
  have he (k : ℕ) : edgeCoeff (1+1/u) k ≤ (1/t)*(k:ℝ)^(-(1+t)) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [edgeCoeff] <;> positivity
    have hk0 : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hlog : Real.log (k:ℝ) ≤ (1/t)*(k:ℝ)^t := by
      rw [Real.rpow_def_of_pos hk0]
      have h := Real.add_one_le_exp (Real.log (k:ℝ)*t)
      rw [show (1/t)*Real.exp (Real.log (k:ℝ)*t) = Real.exp (Real.log (k:ℝ)*t)/t by ring]
      exact (le_div_iff₀ ht).mpr (by linarith only [h])
    have hΛ := ArithmeticFunction.vonMangoldt_le_log (n:=k)
    calc
      _ ≤ ((1/t)*(k:ℝ)^t)*(k:ℝ)^(-(1+1/u)) :=
        mul_le_mul_of_nonneg_right (hΛ.trans hlog) (Real.rpow_nonneg hk0.le _)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hk0,hstep]
  have hsum := (summable_edgeCoeff (show 1 < 1+1/u by linarith [one_div_pos.mpr hu0])).tsum_le_tsum he (hs.mul_left (1/t))
  rw [tsum_mul_left] at hsum
  have hmain := mul_le_mul_of_nonneg_left (sum_rpow_le ht) (one_div_nonneg.mpr ht.le)
  rw [hu'] at hsum hmain
  exact hsum.trans hmain

private theorem inv_distance_injection (s : Finset ℕ) (f : ℕ → ℕ) (M : ℕ)
    (hin : ∀ k ∈ s, f k ∈ Finset.Icc 1 M) (hi : Set.InjOn f (s:Set ℕ)) :
    (∑ k ∈ s, ((f k:ℕ):ℝ)⁻¹) ≤ (harmonic M : ℝ) := by
  classical
  calc
    _ = ∑ j ∈ s.image f, (j:ℝ)⁻¹ := (Finset.sum_image (fun _ hx _ hy h => hi hx hy h)).symm
    _ ≤ ∑ j ∈ Finset.Icc 1 M, (j:ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
        exact hin k hk
      · intros
        positivity
    _ = _ := by simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

/-- The integer distance to one conductor has multiplicity at most two. -/
theorem sum_inv_conductor_distance_le (s : Finset ℕ) {q M : ℕ} (hq : q ≤ M)
    (h : ∀ k ∈ s, k ≠ q ∧ k ≤ M) :
    (∑ k ∈ s, |(q:ℝ)-k|⁻¹) ≤ 2*(harmonic M : ℝ) := by
  classical
  let left := s.filter (fun k => k < q)
  let right := s.filter (fun k => ¬ k < q)
  have hl (k) (hk : k ∈ left) : k < q := (Finset.mem_filter.mp hk).2
  have hr (k) (hk : k ∈ right) : q < k := by
    obtain ⟨hs,hnot⟩ := Finset.mem_filter.mp hk
    have hn := (h k hs).1
    omega
  have h₁ := inv_distance_injection left (fun k => q-k) M
    (fun k hk => Finset.mem_Icc.mpr ⟨by have hh := hl k hk; omega,by omega⟩)
    (by intro k hk j hj he; have hk' := hl k hk; have hj' := hl j hj; dsimp at he; omega)
  have h₂ := inv_distance_injection right (fun k => k-q) M
    (fun k hk => Finset.mem_Icc.mpr ⟨by have hh := hr k hk; omega,
      by have hh := (h k (Finset.mem_filter.mp hk).1).2; omega⟩)
    (by intro k hk j hj he; have hk' := hr k hk; have hj' := hr j hj; dsimp at he; omega)
  have he₁ : (∑ k ∈ left, |(q:ℝ)-k|⁻¹) = ∑ k ∈ left, (((q-k:ℕ):ℝ))⁻¹ := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (hl k hk).le
    rw [Nat.cast_sub hk',abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk'))]
  have he₂ : (∑ k ∈ right, |(q:ℝ)-k|⁻¹) = ∑ k ∈ right, (((k-q:ℕ):ℝ))⁻¹ := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (hr k hk).le
    rw [Nat.cast_sub hk',abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk'))]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => k<q)]
  change (∑ k ∈ left, _) + (∑ k ∈ right, _) ≤ _
  rw [he₁,he₂]
  linarith

end RiemannResearch.Analysis.ZeroOrdinate
