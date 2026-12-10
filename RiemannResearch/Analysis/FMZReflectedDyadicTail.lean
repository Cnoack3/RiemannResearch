import RiemannResearch.Analysis.FMZWeightedDyadicHead
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic summation at one additional derivative

The three cumulative cube powers give summable shell terms. The term
that grows with the radius is stopped at the logarithmic height.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open FMZCriticalSobolev

def derivativeWeight {d : ℕ} (k : Mode d) : ℝ := (1 + ‖k‖) ^ (d + 4)

theorem derivativeWeight_pos {d : ℕ} (k : Mode d) : 0 < derivativeWeight k := by
  dsimp [derivativeWeight]; positivity

theorem derivativeWeight_eq {d : ℕ} (k : Mode d) :
    derivativeWeight k = weight k * (1 + ‖k‖) ^ 2 := by
  dsimp [derivativeWeight, weight]
  rw [← pow_add]

private theorem shell_powers {d : ℕ} (hd : 1 ≤ d) {X L : ℝ} (hX : 1 ≤ X) (hL : 0 < L) :
    ((2 * X) ^ d + (2 * X) ^ 4 + (2 * X) ^ (d + 6) / L ^ 2) / X ^ (d + 4) ≤
      (2 : ℝ) ^ (d + 6) * (2 / X + X ^ 2 / L ^ 2) := by
  let D := (2 : ℝ) ^ (d + 6)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hx : 0 < X := zero_lt_one.trans_le hX
  have h1 : (2 : ℝ) ^ d ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ 4 ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnum : (2 * X) ^ d + (2 * X) ^ 4 + (2 * X) ^ (d + 6) / L ^ 2 ≤
      D * (X ^ d + X ^ 4 + X ^ (d + 6) / L ^ 2) := by
    simp only [mul_pow]
    calc
      _ ≤ D * X ^ d + D * X ^ 4 + (D * X ^ (d + 6)) / L ^ 2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (pow_nonneg hx.le d))
          (mul_le_mul_of_nonneg_right h2 (pow_nonneg hx.le 4))) (le_refl _)
      _ = _ := by ring
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
  have he : D * (X ^ d + X ^ 4 + X ^ (d + 6) / L ^ 2) / X ^ (d + 4) =
      D * (1 / X ^ 4 + 1 / X ^ d + X ^ 2 / L ^ 2) := by
    simp only [pow_add]
    field_simp <;> ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hD
  have hh1 : X ≤ X ^ 4 := by simpa using pow_le_pow_right₀ hX (by decide : 1 ≤ 4)
  have hh2 : X ≤ X ^ d := by simpa using pow_le_pow_right₀ hX hd
  rw [show 2 / X = 1 / X + 1 / X by ring]
  exact add_le_add (add_le_add (one_div_le_one_div_of_le hx hh1)
    (one_div_le_one_div_of_le hx hh2)) (le_refl _)

private theorem dyadic_step {d : ℕ} (hd : 1 ≤ d) (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (n : ℕ)
    (hcube : (∑ k ∈ latticeCube d (2 ^ (n + 1)), f k) ≤
      K * (((2 : ℝ) ^ (n + 1)) ^ d + ((2 : ℝ) ^ (n + 1)) ^ 4 + ((2 : ℝ) ^ (n + 1)) ^ (d + 6) / L ^ 2))
    (s : Finset (Mode d)) (hlo : ∀ k ∈ s, (2 : ℝ) ^ n < ‖k‖)
    (hhi : ∀ k ∈ s, ‖k‖ ≤ (2 : ℝ) ^ (n + 1)) :
    (∑ k ∈ s, f k / derivativeWeight k) ≤
      K * 2 ^ (d + 6) * (2 * ((1 : ℝ) / 2) ^ n + (4 : ℝ) ^ n / L ^ 2) := by
  let X := (2 : ℝ) ^ n
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hx := zero_lt_one.trans_le hX
  have hsub : s ⊆ latticeCube d (2 ^ (n + 1)) := fun k hk =>
    mem_latticeCube k (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hhi k hk)
  have htop := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf k)).trans hcube
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * X := by rw [pow_succ]; ring
  rw [hpow] at htop
  have hs : (∑ k ∈ s, f k / derivativeWeight k) ≤ (∑ k ∈ s, f k) / X ^ (d + 4) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun k hk => div_le_div_of_nonneg_left (hf k) (by positivity)
      (pow_le_pow_left₀ hx.le (by linarith only [hlo k hk] : X ≤ 1 + ‖k‖) _))
  refine hs.trans ((div_le_div_of_nonneg_right htop (by positivity)).trans ?_)
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (shell_powers hd hX hL) hK).trans_eq ?_
  have hxinv : ((1 : ℝ) / 2) ^ n = 1 / X := by dsimp [X]; rw [div_pow, one_pow]
  have hx2 : (4 : ℝ) ^ n = X ^ 2 := by
    dsimp only [X]; rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
  rw [hxinv, hx2]
  ring

/-- Incremental cube estimate, summed through the specified dyadic cutoff. -/
theorem reflected_dyadic_head {d : ℕ} (hd : 1 ≤ d) (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L) (m : ℕ) (hmL : (2 : ℝ) ^ m ≤ L)
    (hcube : ∀ n ≤ m, (∑ k ∈ latticeCube d (2 ^ n), f k) ≤
      K * (((2 : ℝ) ^ n) ^ d + ((2 : ℝ) ^ n) ^ 4 + ((2 : ℝ) ^ n) ^ (d + 6) / L ^ 2))
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, ‖k‖ ≤ (2 : ℝ) ^ m) :
    (∑ k ∈ s, f k / derivativeWeight k) ≤ K * (3 + 5 * (2 : ℝ) ^ (d + 6)) := by
  classical
  let D := (2 : ℝ) ^ (d + 6)
  let g := fun n : ℕ => 2 * ((1 : ℝ) / 2) ^ n + (4 : ℝ) ^ n / L ^ 2
  have hL0 := zero_lt_one.trans_le hL
  have ih (n : ℕ) (hn : n ≤ m) (t : Finset (Mode d)) (ht : ∀ k ∈ t, ‖k‖ ≤ (2 : ℝ) ^ n) :
      (∑ k ∈ t, f k / derivativeWeight k) ≤ 3 * K + K * D * ∑ j ∈ Finset.range n, g j := by
    induction n generalizing t with
    | zero =>
      have hsub : t ⊆ latticeCube d (2 ^ 0) := fun k hk => mem_latticeCube k
        (by simpa using ht k hk)
      have hh := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf k)).trans (hcube 0 (Nat.zero_le _))
      have ht' : (∑ k ∈ t, f k / derivativeWeight k) ≤ ∑ k ∈ t, f k :=
        Finset.sum_le_sum fun k _ => div_le_self (hf k)
          (one_le_pow₀ (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖))
      simp only [pow_zero, one_pow, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at hh ⊢
      have h1 : 1 / L ^ 2 ≤ 1 := (div_le_one (pow_pos hL0 _)).2 (one_le_pow₀ hL)
      nlinarith only [ht', hh, mul_le_mul_of_nonneg_left h1 hK]
    | succ n ind =>
      let P := fun k : Mode d => ‖k‖ ≤ (2 : ℝ) ^ n
      have hl := ind (by omega) (t.filter P) (fun k hk => (Finset.mem_filter.mp hk).2)
      have hh := dyadic_step hd f hf hK hL0 n (hcube _ hn) (t.filter (fun k => ¬P k))
        (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
        (fun k hk => ht k (Finset.mem_filter.mp hk).1)
      rw [← Finset.sum_filter_add_sum_filter_not t P, Finset.sum_range_succ]
      exact (add_le_add hl hh).trans_eq (by dsimp only [g, D]; ring)
  have hg1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)).sum_le_tsum (Finset.range m)
      (fun n _ => pow_nonneg (by norm_num) n)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hg1
  have hgeom (n : ℕ) : (∑ j ∈ Finset.range n, (4 : ℝ) ^ j) ≤ (4 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n]
  have hm2 : (4 : ℝ) ^ m ≤ L ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ m) hmL 2
    rwa [← pow_mul, Nat.mul_comm m 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
  have hg : ∑ j ∈ Finset.range m, g j ≤ 5 := by
    simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hh := (div_le_one (pow_pos hL0 2)).2 ((hgeom m).trans hm2)
    linarith
  refine (ih m le_rfl s hs).trans ?_
  dsimp only [D]
  nlinarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ K * (2 : ℝ) ^ (d + 6))]

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
