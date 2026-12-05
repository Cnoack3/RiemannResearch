import RiemannResearch.Analysis.IntegratedThetaPrimePassage

/-!
# From real windows to an aligned interval of ordered prime ranks

The ordinary prime count counts both endpoints of the closed interval. The
pointwise estimates and the short-interval count are explicit inputs. These
lemmas do not assert a short-interval prime number theorem.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.IntegratedThetaPrimePassage
open PrimePhasePassage ActualInfinitePrimeTorus

/-- Last prime in a nonempty array of n rows, each of width 3m. -/
def topPrime (n m : ℕ) : ℝ := primeValue (n * (3 * m) - 1)

/-- The primes in the closed real interval [u,v] occupy consecutive ranks,
provided v is at most the last prime in the array. The count uses primes
strictly below the ceiling at the left and primes at most the floor at the
right. -/
theorem run_from_prime_count {D L : ℕ} (hD : 0 < D) {u v : ℝ}
    (hv : 0 ≤ v) (hcap : v ≤ primeValue (D - 1))
    (hcount : Nat.primeCounting' ⌈u⌉₊ + L ≤ Nat.primeCounting ⌊v⌋₊) :
    ∃ k : ℕ, k + L ≤ D ∧ ∀ l, k ≤ l → l < k + L → u ≤ primeValue l ∧ primeValue l ≤ v := by
  let k := Nat.primeCounting' ⌈u⌉₊
  have hmax : Nat.primeCounting ((orderedPrime (D - 1) : ℕ)) = D := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (D - 1) + 1) = D
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hfloor : ⌊v⌋₊ ≤ (orderedPrime (D-1) : ℕ) := Nat.floor_le_of_le hcap
  have hupper := Nat.monotone_primeCounting hfloor
  rw [hmax] at hupper
  refine ⟨k, hcount.trans hupper, ?_⟩
  intro l hkl hlt
  have hleft : ⌈u⌉₊ ≤ (orderedPrime l : ℕ) :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hkl
  have hright : (orderedPrime l : ℕ) < ⌊v⌋₊ + 1 :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp (hlt.trans_le hcount)
  have hright' : (orderedPrime l : ℕ) ≤ ⌊v⌋₊ := by omega
  unfold primeValue
  exact ⟨(Nat.le_ceil u).trans (Nat.cast_le.mpr hleft),
    (Nat.cast_le.mpr hright').trans (Nat.floor_le hv)⟩

/-- A height-free short-interval lower bound in terms of the actual Chebyshev
reward transfers to the continuous directed passage optimum. -/
theorem value_ge_of_prime_window {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {u v B : ℝ}
    (hv : 0 ≤ v) (hcap : v ≤ topPrime n m)
    (hcount : Nat.primeCounting' ⌈u⌉₊ + 2 * (3 * m) ≤ Nat.primeCounting ⌊v⌋₊)
    (hslope : ∀ y : ℝ, u ≤ y → y ≤ v → B ≤ reward y) :
    B ≤ value (fun k => reward (primeValue k)) n m := by
  obtain ⟨k, hD, hrun⟩ := run_from_prime_count (Nat.mul_pos hn (by omega : 0 < 3*m))
    hv hcap hcount
  apply value_ge_of_run hm hD
  intro l hl hlt
  exact hslope _ (hrun l hl hlt).1 (hrun l hl hlt).2

/-- Uniform trace error and an oscillation estimate on a real interval suffice
to transfer a positive value of the trace at its upper endpoint. -/
theorem reward_ge_on_window {F : ℝ → ℝ} {u v B E K : ℝ}
    (hpeak : 2 * B ≤ F (Real.log v)) (hbudget : E + K ≤ B)
    (happrox : ∀ y : ℝ, u ≤ y → y ≤ v → |reward y - F (Real.log y)| ≤ E)
    (hchange : ∀ y : ℝ, u ≤ y → y ≤ v → |F (Real.log y) - F (Real.log v)| ≤ K) :
    ∀ y : ℝ, u ≤ y → y ≤ v → B ≤ reward y := by
  intro y hy hyv
  have h1 := (abs_le.mp (happrox y hy hyv)).1
  have h2 := (abs_le.mp (hchange y hy hyv)).1
  linarith

private theorem clipped_sum (N : ℕ) (t : ℝ) :
    ∑ r ∈ Finset.range N, max 0 (min 1 (t - (r : ℝ))) =
      max 0 t - max 0 (t - (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_succ]
    grind

theorem cell_sum {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ r ∈ Finset.range m, cell m r t) = (m : ℝ) * t := by
  unfold cell
  rw [clipped_sum, max_eq_right (mul_nonneg (Nat.cast_nonneg _) ht0)]
  have ht : (m : ℝ) * t ≤ (m : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
  rw [max_eq_left (sub_nonpos.mpr ht), sub_zero]

/-- A uniform upper bound on slopes extends to every increment with its
actual clock duration, even when the slope bound is negative. -/
theorem row_increment_le {a : ℕ → ℝ} {m : ℕ} (hm : 0 < m) (j : ℕ)
    {C u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (ha : ∀ r < m, a (j * (3 * m) + m + r) ≤ C) :
    row a m j v - row a m j u ≤ C * (v-u) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold row
  rw [← sub_div, div_le_iff₀ hm', ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    (∑ r ∈ Finset.range m, a (j * (3*m) + m + r) * (cell m r v - cell m r u)) ≤
        ∑ r ∈ Finset.range m, C * (cell m r v - cell m r u) := by
      apply Finset.sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_right (ha r (Finset.mem_range.mp hr))
      apply sub_nonneg.mpr
      unfold cell
      gcongr
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, cell_sum (hu.trans huv) hv,
        cell_sum hu (huv.trans hv)]
      ring

/-- The path has total clock duration one. This proves the deterministic upper
estimate for any real bound on the slopes in the central thirds. -/
theorem value_le_of_slope_upper {a : ℕ → ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {C : ℝ}
    (ha : ∀ j < n, ∀ r < m, a (j * (3 * m) + m + r) ≤ C) : value a n m ≤ C := by
  obtain ⟨s, hs, heq, _⟩ := exists_max_score hn (fun i : Fin n => row a m i.rev.val)
    (fun i => continuous_row a m i.rev.val) 0 1
  have htel : (∑ i : Fin n, ((s i.succ : ℝ) - (s i.castSucc : ℝ))) = 1 := by
    have hh := (Fin.sum_univ_succ (fun i : Fin (n+1) => (s i : ℝ))).symm.trans
       (Fin.sum_univ_castSucc (fun i : Fin (n+1) => (s i : ℝ)))
    have h0 : (s 0 : ℝ) = 0 := congrArg Subtype.val hs.1
    have h1 : (s (Fin.last n) : ℝ) = 1 := congrArg Subtype.val hs.2.1
    rw [h0, h1, zero_add] at hh
    rw [Finset.sum_sub_distrib]
    linarith
  unfold value
  rw [heq]
  unfold score
  simp only [cutTime, sub_zero, one_mul, zero_add]
  calc
    (∑ i : Fin n, (row a m i.rev.val (s i.succ) - row a m i.rev.val (s i.castSucc))) ≤
        ∑ i : Fin n, C * ((s i.succ : ℝ) - (s i.castSucc : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := hs.2.2 (show i.castSucc ≤ i.succ by change i.val ≤ i.val + 1; omega)
      exact row_increment_le hm i.rev.val (s i.castSucc).property.1 hh
        (s i.succ).property.2 (ha _ i.rev.isLt)
    _ = C := by rw [← Finset.mul_sum, htel, mul_one]

end RiemannResearch.Analysis.IntegratedThetaPrimePassage
