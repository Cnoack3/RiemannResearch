import RiemannResearch.RH.ParetoModuloDyadicBound
import RiemannResearch.RH.ParetoInversePolynomial
import Mathlib.Tactic

/-! # A uniform finite conductor range for the fourth power test

Source: the user's passing question. Reverse the divisor summation
before taking the physical difference energy. This avoids a harmonic
loss in bounding the signed symbol of an arbitrary section.
-/
noncomputable section
namespace RiemannResearch.RH.Pareto.ModuloGram
open Finset CoefficientStabilization ArithmeticCumulative

private theorem root_sum (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, 1 / Real.sqrt j ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext; simp; omega,
      sum_insert (by simp)]
    have hp : 0 < Real.sqrt ↑(n + 1 : ℕ) := by positivity
    have hstep : 1 / Real.sqrt ↑(n + 1 : ℕ) ≤
        2 * Real.sqrt ↑(n + 1 : ℕ) - 2 * Real.sqrt ↑n := by
      apply (div_le_iff₀ hp).mpr
      have a := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have b := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 1))
      push_cast at b ⊢
      nlinarith only [a,b,sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    linarith

private theorem column (H k : ℕ) (hk : 0 < k) :
    ∑ d ∈ (Finset.Icc 1 H).filter (fun d => k ∣ d), 1 / Real.sqrt d ≤
      2 * Real.sqrt H / k := by
  have hsub : (Finset.Icc 1 H).filter (fun d => k ∣ d) ⊆
      (Finset.Icc 1 (H / k)).image (fun j => k * j) := by
    intro d hd
    obtain ⟨hd, j, rfl⟩ := mem_filter.mp hd
    have hl := (Finset.mem_Icc.mp hd).1
    have hj : 1 ≤ j := by
      by_contra! hj
      have he : j = 0 := by omega
      simp [he] at hl
    exact mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,
      (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact (Finset.mem_Icc.mp hd).2)⟩,rfl⟩
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ ∑ d ∈ (Finset.Icc 1 (H / k)).image (fun j => k * j), 1 / Real.sqrt d :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (∑ j ∈ Finset.Icc 1 (H / k), 1 / Real.sqrt j) / Real.sqrt k := by
      rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h), sum_div]
      apply sum_congr rfl
      intro i _
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
      ring
    _ ≤ 2 * Real.sqrt ↑(H / k : ℕ) / Real.sqrt k :=
      div_le_div_of_nonneg_right (root_sum _) (by positivity)
    _ ≤ _ := by
      have ht : (↑(H / k : ℕ) : ℝ) * k ≤ H := by exact_mod_cast Nat.div_mul_le_self H k
      have hh := Real.sqrt_le_sqrt ht
      rw [Real.sqrt_mul (by positivity)] at hh
      apply (div_le_div_iff₀ (by positivity) hp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg k),
        congrArg (fun x : ℝ => Real.sqrt ↑(H / k : ℕ) * x) (Real.sq_sqrt hp.le)]

private theorem weighted_dual (H : ℕ) (f : ThresholdHilbert) :
    ∑ d ∈ Finset.Icc 1 H, |mobiusDifferenceCLM d f| * (1 / Real.sqrt d) ≤
      4 * H * ‖f‖ := by
  let b (k : ℕ) := |hilbertSequence f k - hilbertSequence f (k - 1)|
  have hb (k : ℕ) : 0 ≤ b k := abs_nonneg _
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.Icc 1 H)
    (r := fun k => |normalizedDifference f k|) (f := fun _ => (1 : ℝ))
    (g := fun k => normalizedDifference f k ^ 2)
    (by intro k hk; norm_num) (by intro k hk; positivity) (by intro k hk; simp)
  rw [show (∑ _k ∈ Finset.Icc 1 H, (1 : ℝ)) = (H : ℝ) by simp] at hcs
  have hsum : (∑ k ∈ Finset.Icc 1 H, |normalizedDifference f k|) ≤
      2 * Real.sqrt (H : ℝ) * ‖f‖ := by
    apply (sq_le_sq₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [hcs, mul_le_mul_of_nonneg_left (normalizedDifference_energy_le H f)
      (Nat.cast_nonneg (α := ℝ) H)]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H,
        if k ∣ d then b k * (1 / Real.sqrt d) else 0 := by
      apply sum_le_sum
      intro d hd
      rw [mobiusDifferenceCLM_apply, mobiusDifference, ← sum_filter]
      apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity))
      rw [sum_mul]
      have hsub : d.divisors ⊆ (Finset.Icc 1 H).filter (fun k => k ∣ d) := by
        intro k hk
        exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk,
          (Nat.le_of_dvd (Finset.mem_Icc.mp hd).1 (Nat.dvd_of_mem_divisors hk)).trans
            (Finset.mem_Icc.mp hd).2⟩, Nat.dvd_of_mem_divisors hk⟩
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => mul_nonneg (hb i) (by positivity)))
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rcases ArithmeticFunction.moebius_eq_or (d / k) with he | he | he <;>
        simp [he,b,abs_sub_comm]
    _ = ∑ k ∈ Finset.Icc 1 H, b k *
        ∑ d ∈ (Finset.Icc 1 H).filter (fun d => k ∣ d), 1 / Real.sqrt d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [mul_sum, sum_filter]
    _ ≤ ∑ k ∈ Finset.Icc 1 H, 2 * Real.sqrt H * |normalizedDifference f k| := by
      apply sum_le_sum
      intro k hk
      refine (mul_le_mul_of_nonneg_left (column H k (Finset.mem_Icc.mp hk).1) (hb k)).trans_eq ?_
      rw [normalizedDifference, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      unfold b
      ring
    _ ≤ 2 * Real.sqrt H * (2 * Real.sqrt H * ‖f‖) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [show 2 * Real.sqrt H * (2 * Real.sqrt H * ‖f‖) =
        4 * (Real.sqrt H) ^ 2 * ‖f‖ by ring, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem atom_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (d : ℕ) (hd : 0 < d) :
    ‖1 / (d : ℂ) - (d : ℂ) ^ (-s)‖ ≤ 2 * (1 / Real.sqrt d) := by
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : Real.sqrt d ≤ d :=
    (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩)
  apply (norm_sub_le _ _).trans
  rw [norm_div, norm_one, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hd,
    Complex.neg_re, two_mul]
  apply add_le_add (one_div_le_one_div_of_le (by positivity) hl)
  have he := Real.rpow_le_rpow_of_exponent_le hd' (neg_le_neg hs)
  rwa [Real.rpow_neg hp.le (1 / 2), ← Real.sqrt_eq_rpow, ← one_div] at he

/-- Every height and every rank, without RH. -/
theorem finite_rank {s : ℂ} (hs : 1 / 2 ≤ s.re) {n : ℕ} (a : Fin n → ℝ) :
    ‖symbol a s‖ ≤ 8 * ((n : ℝ) + 1) * ‖synthesis a‖ := by
  let w := fun d : ℕ => |mobiusDifferenceCLM d (synthesis a)| * (1 / Real.sqrt d)
  let e := fun i : Fin n => i.val + 2
  have he : Set.InjOn e (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  have hsub : Finset.univ.image e ⊆ Finset.Icc 1 (n + 1) := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact Finset.mem_Icc.mpr ⟨by unfold e; omega, by unfold e; omega⟩
  have hu : (∑ i : Fin n, w (e i)) ≤ 4 * ↑(n + 1 : ℕ) * ‖synthesis a‖ := by
    rw [← sum_image he]
    exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold w; positivity)).trans
      (weighted_dual (n + 1) _)
  unfold symbol
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin n, 2 * w (e i) := by
      apply sum_le_sum
      intro i _
      have hi : -(mobiusDifferenceCLM (i.val + 2) (synthesis a)) = a i :=
        coefficient_finite_sum n a i
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_left (atom_le hs _ (by omega)) (abs_nonneg (a i))).trans_eq
      unfold e w
      rw [← hi, abs_neg]
      ring
    _ = 2 * ∑ i : Fin n, w (e i) := (mul_sum _ _ _).symm
    _ ≤ _ := by push_cast at hu; linarith

theorem fourth_small_rank {s : ℂ} (hs : 1 / 2 ≤ s.re) {d : ℝ} (hd : 0 < d)
    {n : ℕ} (hn : 8 * ((n : ℝ) + 1) * d ^ 2 ≤ 1) (a : Fin n → ℝ) :
    ‖symbol a s‖ ^ 2 ≤ 1 / d ^ 4 * ‖synthesis a‖ ^ 2 := by
  have h := (mul_le_mul_of_nonneg_right (finite_rank hs a) (sq_nonneg d)).trans
    (show 8 * ((n : ℝ) + 1) * ‖synthesis a‖ * d ^ 2 ≤ ‖synthesis a‖ by
      linarith only [mul_le_mul_of_nonneg_right hn (norm_nonneg (synthesis a))])
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, ← pow_mul] at hh
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  exact hh

end RiemannResearch.RH.Pareto.ModuloGram
