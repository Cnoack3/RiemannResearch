import RiemannResearch.Analysis.ActualInverseLogFractPairs
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform rectangle counts for pairs of actual zero occurrences

The fractional scale is inverse-logarithmic. Lagged chronological samples and
uniform sampling of distinct labels give two different rectangle laws. The
one-point input is the verified inverse-logarithmic equidistribution theorem.
The integer crossings telescope by the finite boundary identity in `OrdinateLagPhase`.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Chronological occurrence labels below the fractional threshold. -/
def inverseLogBelow (T x : ℝ) : Finset ℕ :=
  (Finset.range (Ncount 0 T)).filter fun j => inverseLogFract T j < x

/-- Both labels of each lagged pair lie in the same height cutoff. -/
def inverseLogLagCount (T : ℝ) (k : ℕ) (x y : ℝ) : ℕ :=
  ((Finset.range (Ncount 0 T - k)).filter fun j =>
    inverseLogFract T j < x ∧ inverseLogFract T (j + k) < y).card

/-- Ordered pairs sampled without replacement from the actual occurrence labels. -/
def inverseLogDistinctCount (T x y : ℝ) : ℕ :=
  (((inverseLogBelow T x) ×ˢ (inverseLogBelow T y)).filter
    fun ij => ij.1 ≠ ij.2).card

private def below (z u : ℝ) : ℝ := if z < u then 1 else 0

private theorem below_card (T x : ℝ) :
    ((inverseLogBelow T x).card : ℝ) =
      ∑ j ∈ Finset.range (Ncount 0 T), below (inverseLogFract T j) x := by
  simp [inverseLogBelow, below, Finset.sum_boole]

private theorem below_eq_copies (T x : ℝ) :
    (inverseLogBelow T x).card =
      (Finset.univ.filter fun c : Copies T =>
        Int.fract ((1 / (2 * Real.pi * Real.log T)) * c.1.1.im) < x).card := by
  classical
  let f (z : ℝ) : ℕ := if Int.fract ((1 / (2 * Real.pi * Real.log T)) * z) < x then 1 else 0
  simpa [f, inverseLogBelow, inverseLogFract, copyOrdinate, Finset.sum_boole] using
    cutoffOrdinate_sum T f

private theorem below_as_floors (t u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    below (Int.fract t) u = (⌊t⌋ : ℝ) - (⌊t - u⌋ : ℝ) := by
  have ht := Int.floor_le t
  have ht' := Int.lt_floor_add_one t
  by_cases h : Int.fract t < u
  · rw [below, if_pos h]
    change t - (⌊t⌋ : ℝ) < u at h
    have hf : ⌊t - u⌋ = ⌊t⌋ - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [hu.2]
    rw [hf]
    push_cast
    ring
  · rw [below, if_neg h]
    change ¬ t - (⌊t⌋ : ℝ) < u at h
    have hf : ⌊t - u⌋ = ⌊t⌋ := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith [hu.1]
    rw [hf, sub_self]

/-- Increasing lifts permit a uniform bound on all crossings of a fractional
threshold. The two floor functions track ordinary crossings and integer wraps. -/
private theorem threshold_changes_le (h : ℕ → ℝ) (hh : Monotone h) (h0 : 0 ≤ h 0)
    (m k : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∑ j ∈ Finset.range m,
      |below (Int.fract (h (j + k))) u - below (Int.fract (h j)) u|) ≤
      (k : ℝ) * (2 * h (m + k) + 1) := by
  let f (j : ℕ) : ℝ := ⌊h j⌋
  let g (j : ℕ) : ℝ := ⌊h j - u⌋
  have hf : Monotone f := fun i j hij => by
    change (⌊h i⌋ : ℝ) ≤ (⌊h j⌋ : ℝ)
    exact_mod_cast Int.floor_mono (hh hij)
  have hg : Monotone g := fun i j hij => by
    change (⌊h i - u⌋ : ℝ) ≤ (⌊h j - u⌋ : ℝ)
    exact_mod_cast Int.floor_mono (sub_le_sub_right (hh hij) u)
  have hf0 : 0 ≤ f 0 := by
    change (0 : ℝ) ≤ (⌊h 0⌋ : ℝ)
    exact_mod_cast Int.floor_nonneg.mpr h0
  have hg0 : -1 ≤ g 0 := by
    have hv : (-1 : ℤ) ≤ ⌊h 0 - u⌋ := Int.le_floor.mpr (by push_cast; linarith [hu.2])
    change (-1 : ℝ) ≤ (⌊h 0 - u⌋ : ℝ)
    exact_mod_cast hv
  calc
    _ ≤ ∑ j ∈ Finset.range m, ((f (j + k) - f j) + (g (j + k) - g j)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [below_as_floors _ _ hu, below_as_floors _ _ hu]
      change |(f (j + k) - g (j + k)) - (f j - g j)| ≤ _
      have a := hf (Nat.le_add_right j k)
      have b := hg (Nat.le_add_right j k)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ (k : ℝ) * (f (m + k) - f 0) + (k : ℝ) * (g (m + k) - g 0) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (OrdinateLagPhase.lag_gap_sum_le _ hf _ _)
        (OrdinateLagPhase.lag_gap_sum_le _ hg _ _)
    _ ≤ _ := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
      have a : f (m + k) ≤ h (m + k) := Int.floor_le _
      have b : g (m + k) ≤ h (m + k) - u := Int.floor_le _
      linarith [hu.1]

private theorem indicator_pair_diff (a b x y : ℝ) :
    |(if a < x ∧ b < y then 1 else 0 : ℝ) - below a (min x y)| ≤ |below b y - below a y| := by
  by_cases h : a < x <;> simp [below, h]

/-- Exact deletion of the repeated index when two labels are drawn from the full cutoff. -/
theorem inverseLogDistinctCount_add_diagonal (T x y : ℝ) :
    inverseLogDistinctCount T x y + (inverseLogBelow T (min x y)).card =
      (inverseLogBelow T x).card * (inverseLogBelow T y).card := by
  classical
  let A := inverseLogBelow T x
  let B := inverseLogBelow T y
  have he : ((A ×ˢ B).filter fun ij => ij.1 = ij.2) =
      (inverseLogBelow T (min x y)).diag := by
    ext ⟨i, j⟩
    by_cases h : i = j
    · subst j
      simp [A, B, inverseLogBelow, Finset.mem_diag, and_assoc, and_left_comm]
    · simp [Finset.mem_diag, h]
  have hp := Finset.card_filter_add_card_filter_not (s := A ×ˢ B)
    (fun ij => ij.1 = ij.2)
  rw [he, Finset.diag_card, Finset.card_product] at hp
  change _ + _ = A.card * B.card
  rw [← hp]
  exact Nat.add_comm _ _


/-- The lower-left rectangle mass for a uniform genuine lagged pair. -/
def inverseLogLagCDF (T : ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  (inverseLogLagCount T k x y : ℝ) / ((Ncount 0 T - k : ℕ) : ℝ)

/-- The lower-left rectangle mass for a uniform ordered pair of distinct labels. -/
def inverseLogDistinctCDF (T x y : ℝ) : ℝ :=
  (inverseLogDistinctCount T x y : ℝ) / ((Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1))

/-- The empirical fractional CDF of the sorted occurrence sample. -/
def inverseLogPrefixCDF (T x : ℝ) : ℝ :=
  ((inverseLogBelow T x).card : ℝ) / (Ncount 0 T : ℝ)

private theorem uniform_prefix {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |inverseLogPrefixCDF T x - x| < ε := by
  filter_upwards [eventually_uniform_inverseLog_fractional_zero_count hε] with T ht x hx
  simpa only [inverseLogPrefixCDF, below_eq_copies] using ht x hx

private theorem lag_card_difference {T : ℝ} (hT : 1 < T) (hn : 0 < Ncount 0 T)
    (k : ℕ) (x : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(inverseLogLagCount T k x y : ℝ) - ((inverseLogBelow T (min x y)).card : ℝ)| ≤
      (k : ℝ) * (2 * (1 / (2 * Real.pi * Real.log T)) * T + 2) := by
  let n := Ncount 0 T
  let m := n - k
  let a := 1 / (2 * Real.pi * Real.log T)
  let h (j : ℕ) := a * cutoffOrdinate T j
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity [Real.log_pos hT]
  have hh : Monotone h := fun i j hij =>
    mul_le_mul_of_nonneg_left (cutoffOrdinate_monotone T hij) ha
  have h0 : 0 ≤ h 0 := mul_nonneg ha (cutoffOrdinate_bounds hn).1.le
  let I (j : ℕ) := below (inverseLogFract T j) (min x y)
  let P (j : ℕ) : ℝ :=
    if inverseLogFract T j < x ∧ inverseLogFract T (j + k) < y then 1 else 0
  have hQ : (inverseLogLagCount T k x y : ℝ) = ∑ j ∈ Finset.range m, P j := by
    simp [P, m, n, inverseLogLagCount, Finset.sum_boole]
  have hP : ((inverseLogBelow T (min x y)).card : ℝ) =
      (∑ j ∈ Finset.range m, I j) + ∑ j ∈ Finset.range (n - m), I (m + j) := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le (show m ≤ n from Nat.sub_le _ _)]
    exact below_card _ _
  have hd : |(∑ j ∈ Finset.range m, P j) - (∑ j ∈ Finset.range m, I j)| ≤
      (k : ℝ) * (2 * a * T + 1) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range m, |P j - I j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, |below (Int.fract (h (j + k))) y - below (Int.fract (h j)) y| :=
        Finset.sum_le_sum fun j _ => indicator_pair_diff _ _ _ _
      _ ≤ (k : ℝ) * (2 * h (m + k) + 1) := threshold_changes_le h hh h0 m k hy
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have he : h (m + k) ≤ a * T := mul_le_mul_of_nonneg_left (cutoffOrdinate_le _ _) ha
        linarith
  have hI (j : ℕ) : 0 ≤ I j ∧ I j ≤ 1 := by
    dsimp only [I, below]
    split <;> norm_num
  have htail0 : 0 ≤ ∑ j ∈ Finset.range (n - m), I (m + j) :=
    Finset.sum_nonneg fun j _ => (hI _).1
  have htail : (∑ j ∈ Finset.range (n - m), I (m + j)) ≤ (k : ℝ) := calc
    _ ≤ ∑ _j ∈ Finset.range (n - m), (1 : ℝ) := Finset.sum_le_sum fun j _ => (hI _).2
    _ = ((n - m : ℕ) : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (show n - m ≤ k by dsimp [m]; omega)
  rw [hQ, hP]
  change |_ - _| ≤ (k : ℝ) * (2 * a * T + 2)
  exact abs_le.mpr ⟨by nlinarith only [(abs_le.mp hd).1, htail],
    by nlinarith only [(abs_le.mp hd).2, htail0, Nat.cast_nonneg (α := ℝ) k]⟩

private theorem prefix_normalization_le {q m n : ℕ} (hq : q ≤ m) (hm : m ≤ n)
    (hn : 0 < n) :
    |(q : ℝ) / m - (q : ℝ) / n| ≤ ((n - m : ℕ) : ℝ) / n := by
  by_cases h : m = 0
  · have hz : q = 0 := by omega
    simpa [h, hz] using div_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg n)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (q : ℝ) / m - (q : ℝ) / n = ((q : ℝ) / m) * (((n - m : ℕ) : ℝ) / n) := by
    rw [Nat.cast_sub hm]
    field_simp
  rw [he, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hm').mpr (by exact_mod_cast hq))

/-- Finite error uniform in both endpoints for a lag of any size, relative to the
one-point CDF at the smaller endpoint. Only starts with a successor inside the cutoff count. -/
theorem inverseLogLagCDF_diff_prefix_le {T : ℝ} (hT : 1 < T) (hn : 0 < Ncount 0 T)
    (k : ℕ) (x : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |inverseLogLagCDF T k x y - inverseLogPrefixCDF T (min x y)| ≤
      (k : ℝ) * (2 * (1 / (2 * Real.pi * Real.log T)) * T + 3) / (Ncount 0 T : ℝ) := by
  let n := Ncount 0 T
  let m := n - k
  let q := inverseLogLagCount T k x y
  let c := (inverseLogBelow T (min x y)).card
  let a := 1 / (2 * Real.pi * Real.log T)
  have hq : q ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)
  have hm : m ≤ n := Nat.sub_le _ _
  have ht : ((n - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show n - m ≤ k by dsimp [m]; omega)
  change |(q : ℝ) / m - (c : ℝ) / n| ≤ (k : ℝ) * (2 * a * T + 3) / n
  calc
    _ ≤ |(q : ℝ) / m - (q : ℝ) / n| + |(q : ℝ) / n - (c : ℝ) / n| := abs_sub_le _ _ _
    _ ≤ ((n - m : ℕ) : ℝ) / n + (k : ℝ) * (2 * a * T + 2) / n := by
      apply add_le_add (prefix_normalization_le hq hm hn)
      rw [← sub_div, abs_div,
        show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_right (lag_card_difference hT hn k x hy) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      nlinarith only [ht]

private theorem eventually_lag_bound (k : ℝ → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, ∀ y ∈ Icc (0 : ℝ) 1,
      |inverseLogLagCDF T (k T) x y - inverseLogPrefixCDF T (min x y)| ≤
        C * ((k T : ℝ) / (Real.log T) ^ 2) := by
  obtain ⟨c, hc, hcount⟩ := exists_count_normalization
  refine ⟨(1 / Real.pi + 3) / c, by positivity, ?_⟩
  filter_upwards [hcount, eventually_count_pos, eventually_gt_atTop (1 : ℝ)]
    with T hN hn hT x y hy
  have h0 : 0 < T := by linarith
  have hL := Real.log_pos hT
  have hLT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos h0]
  have h1 : 1 ≤ T / Real.log T := (one_le_div hL).mpr hLT
  have hrewrite : 2 * (1 / (2 * Real.pi * Real.log T)) * T =
      (1 / Real.pi) * (T / Real.log T) := by field_simp <;> ring
  have hnum : 2 * (1 / (2 * Real.pi * Real.log T)) * T + 3 ≤
      (1 / Real.pi + 3) * (T / Real.log T) := by
    rw [hrewrite, add_mul]
    linarith
  calc
    _ ≤ (k T : ℝ) * (2 * (1 / (2 * Real.pi * Real.log T)) * T + 3) / (Ncount 0 T : ℝ) :=
      inverseLogLagCDF_diff_prefix_le hT hn _ _ hy
    _ ≤ (k T : ℝ) * ((1 / Real.pi + 3) * (T / Real.log T)) / (c * T * Real.log T) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hN)
    _ = _ := by field_simp

/-- A lag satisfying `k(T) / (log T)² → 0` leaves genuine pairs at large cutoffs. -/
theorem eventually_inverseLog_lag_lt_count {k : ℝ → ℕ}
    (hk : Tendsto (fun T => (k T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop, k T < Ncount 0 T := by
  obtain ⟨c, hc, hcount⟩ := exists_count_normalization
  filter_upwards [hk.eventually (Iio_mem_nhds hc), hcount, eventually_gt_atTop (1 : ℝ)]
    with T h hN hT
  have h0 : 0 < T := by linarith
  have hL := Real.log_pos hT
  have hLT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos h0]
  have hbelow : (k T : ℝ) < c * (Real.log T) ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hL)).mp h
  have hp : c * (Real.log T) ^ 2 ≤ c * T * Real.log T := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLT hc.le) hL.le
  exact_mod_cast hbelow.trans_le (hp.trans hN)

/-- Uniform diagonal law in both endpoints for every lag satisfying `k(T) / (log T)² → 0`.
Each height samples every genuine pair at that lag. -/
theorem eventually_uniform_inverseLog_lag_pairs {k : ℝ → ℕ}
    (hk : Tendsto (fun T => (k T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |inverseLogLagCDF T (k T) x y - min x y| < ε := by
  obtain ⟨C, _, hC⟩ := eventually_lag_bound k
  have hsmall : Tendsto (fun T => C * ((k T : ℝ) / (Real.log T) ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hk.const_mul C
  have he : 0 < ε / 2 := by positivity
  filter_upwards [hC, hsmall.eventually (Iio_mem_nhds he), uniform_prefix he]
    with T hB hlag hpre x hx y hy
  have hm : min x y ∈ Icc (0 : ℝ) 1 := ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩
  change C * ((k T : ℝ) / (Real.log T) ^ 2) < ε / 2 at hlag
  calc
    _ ≤ |inverseLogLagCDF T (k T) x y - inverseLogPrefixCDF T (min x y)| +
        |inverseLogPrefixCDF T (min x y) - min x y| := abs_sub_le _ _ _
    _ < ε := by linarith [hB x y hy, hpre _ hm]

private theorem fixed_lag_small (k : ℕ) :
    Tendsto (fun T : ℝ => (k : ℝ) / (Real.log T) ^ 2) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  simpa only [pow_two] using Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop

/-- In particular the same cutoff works for all rectangle endpoints at every fixed lag. -/
theorem eventually_uniform_inverseLog_fixed_lag_pairs (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |inverseLogLagCDF T k x y - min x y| < ε :=
  eventually_uniform_inverseLog_lag_pairs (k := fun _ => k) (fixed_lag_small k) hε

private theorem prefixCDF_bounds (T x : ℝ) :
    0 ≤ inverseLogPrefixCDF T x ∧ inverseLogPrefixCDF T x ≤ 1 := by
  unfold inverseLogPrefixCDF
  refine ⟨by positivity, ?_⟩
  by_cases hn : 0 < Ncount 0 T
  · apply (div_le_one (by exact_mod_cast hn : 0 < (Ncount 0 T : ℝ))).mpr
    exact_mod_cast (show (inverseLogBelow T x).card ≤ Ncount 0 T from
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  · rw [show Ncount 0 T = 0 by omega]
    simp

/-- Exact signed correction from deleting the repeated label in a product sample. -/
theorem inverseLogDistinctCDF_sub_product {T : ℝ} (hn : 1 < Ncount 0 T) (x y : ℝ) :
    inverseLogDistinctCDF T x y - inverseLogPrefixCDF T x * inverseLogPrefixCDF T y =
      (inverseLogPrefixCDF T x * inverseLogPrefixCDF T y - inverseLogPrefixCDF T (min x y)) /
        ((Ncount 0 T : ℝ) - 1) := by
  have h : (inverseLogDistinctCount T x y : ℝ) + ((inverseLogBelow T (min x y)).card : ℝ) =
      ((inverseLogBelow T x).card : ℝ) * ((inverseLogBelow T y).card : ℝ) := by
    exact_mod_cast inverseLogDistinctCount_add_diagonal T x y
  have hN : (1 : ℝ) < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  have h0 : (Ncount 0 T : ℝ) ≠ 0 := by linarith
  have h1 : (Ncount 0 T : ℝ) - 1 ≠ 0 := by linarith
  unfold inverseLogDistinctCDF inverseLogPrefixCDF
  rw [eq_sub_of_add_eq h]
  field_simp
  ring

private theorem distinctCDF_diff_le {T : ℝ} (hn : 1 < Ncount 0 T) (x y : ℝ) :
    |inverseLogDistinctCDF T x y - inverseLogPrefixCDF T x * inverseLogPrefixCDF T y| ≤
      1 / ((Ncount 0 T : ℝ) - 1) := by
  have hN : (1 : ℝ) < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  rw [inverseLogDistinctCDF_sub_product hn, abs_div, abs_of_pos (sub_pos.mpr hN)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have ha := prefixCDF_bounds T x
  have hb := prefixCDF_bounds T y
  have hc := prefixCDF_bounds T (min x y)
  have hl := mul_nonneg ha.1 hb.1
  have hu := mul_le_one₀ ha.2 hb.1 hb.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform product law on the full unit square for all ordered distinct labels. -/
theorem eventually_uniform_inverseLog_distinct_pairs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |inverseLogDistinctCDF T x y - x * y| < ε := by
  have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).2 prefixCount_atTop
  have hInv : Tendsto (fun T : ℝ => 1 / ((Ncount 0 T : ℝ) - 1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop.2
    intro b
    filter_upwards [hN.eventually_ge_atTop (b + 1)] with T hT
    linarith
  have he : 0 < ε / 3 := by positivity
  filter_upwards [prefixCount_atTop.eventually_gt_atTop 1,
    hInv.eventually (Iio_mem_nhds he), uniform_prefix he] with T hn hi h x hx y hy
  have hf := prefixCDF_bounds T x
  have hprod : |inverseLogPrefixCDF T x * inverseLogPrefixCDF T y - x * y| ≤
      |inverseLogPrefixCDF T y - y| + |inverseLogPrefixCDF T x - x| := by
    let a := inverseLogPrefixCDF T x
    let b := inverseLogPrefixCDF T y
    change |a * b - x * y| ≤ |b - y| + |a - x|
    rw [show a * b - x * y = a * (b - y) + (a - x) * y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hf.1, abs_of_nonneg hy.1]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hf.2)
      (mul_le_of_le_one_right (abs_nonneg _) hy.2)
  change 1 / ((Ncount 0 T : ℝ) - 1) < ε / 3 at hi
  calc
    _ ≤ |inverseLogDistinctCDF T x y - inverseLogPrefixCDF T x * inverseLogPrefixCDF T y| +
        |inverseLogPrefixCDF T x * inverseLogPrefixCDF T y - x * y| := abs_sub_le _ _ _
    _ < ε := by linarith [distinctCDF_diff_le hn x y, h x hx, h y hy]

/-- Supremum of the anchored rectangle errors over both fractional endpoints. -/
def fractionRectangleDiscrepancy (F G : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, |F p.1 p.2 - G p.1 p.2|

/-- The one-point star discrepancy at the inverse-logarithmic fractional scale. -/
def inverseLogPrefixDiscrepancy (T : ℝ) : ℝ :=
  ⨆ x : Icc (0 : ℝ) 1, |inverseLogPrefixCDF T x - (x : ℝ)|

private theorem prefix_error_le_discrepancy (T : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |inverseLogPrefixCDF T x - x| ≤ inverseLogPrefixDiscrepancy T := by
  let f (z : Icc (0 : ℝ) 1) := |inverseLogPrefixCDF T z - (z : ℝ)|
  have hb : BddAbove (Set.range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨hlo, hhi⟩ := prefixCDF_bounds T z
    exact abs_le.mpr ⟨by linarith [z.property.2], by linarith [z.property.1]⟩
  exact le_ciSup hb (⟨x, hx⟩ : Icc (0 : ℝ) 1)

/-- Supremum form of the one-point equidistribution theorem. -/
theorem tendsto_inverseLogPrefixDiscrepancy :
    Tendsto inverseLogPrefixDiscrepancy atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_prefix (show 0 < ε / 2 by positivity)] with T hT
  let z : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let : Nonempty (Icc (0 : ℝ) 1) := ⟨z⟩
  have hlo : 0 ≤ inverseLogPrefixDiscrepancy T :=
    (abs_nonneg _).trans (prefix_error_le_discrepancy T z.property)
  have hhi : inverseLogPrefixDiscrepancy T ≤ ε / 2 :=
    ciSup_le fun x : Icc (0 : ℝ) 1 => (hT x x.property).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
  linarith

/-- The two discrepancies differ by at most the finite lag error. Taking equal
endpoints in the pair CDF gives the reverse bound. -/
theorem abs_inverseLogLag_pair_discrepancy_sub_prefix_le {T : ℝ}
    (hT : 1 < T) (hn : 0 < Ncount 0 T) (k : ℕ) :
    |fractionRectangleDiscrepancy (inverseLogLagCDF T k) min - inverseLogPrefixDiscrepancy T| ≤
      (k : ℝ) * (T / (Real.pi * Real.log T) + 3) / (Ncount 0 T : ℝ) := by
  let D := inverseLogPrefixDiscrepancy T
  let E := (k : ℝ) * (T / (Real.pi * Real.log T) + 3) / (Ncount 0 T : ℝ)
  let f (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
    |inverseLogLagCDF T k p.1 p.2 - min (p.1 : ℝ) p.2|
  let : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  have hscale : 2 * (1 / (2 * Real.pi * Real.log T)) * T = T / (Real.pi * Real.log T) := by
    have hL := Real.log_pos hT
    field_simp <;> ring
  have hrect (x : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
      |inverseLogLagCDF T k x y - inverseLogPrefixCDF T (min x y)| ≤ E := by
    simpa only [E, hscale] using inverseLogLagCDF_diff_prefix_le hT hn k x hy
  have upper (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : f p ≤ D + E := by
    have hm : min (p.1 : ℝ) p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min p.1.property.1 p.2.property.1, (min_le_left _ _).trans p.1.property.2⟩
    calc
      _ ≤ |inverseLogLagCDF T k p.1 p.2 - inverseLogPrefixCDF T (min (p.1 : ℝ) p.2)| +
          |inverseLogPrefixCDF T (min (p.1 : ℝ) p.2) - min (p.1 : ℝ) p.2| := abs_sub_le _ _ _
      _ ≤ E + D := add_le_add (hrect _ p.2.property) (prefix_error_le_discrepancy T hm)
      _ = _ := add_comm _ _
  have hb : BddAbove (Set.range f) := ⟨D + E, by rintro _ ⟨p, rfl⟩; exact upper p⟩
  have hpair : (⨆ p, f p) ≤ D + E := ciSup_le upper
  have hprefix : D ≤ (⨆ p, f p) + E := by
    apply ciSup_le
    intro z
    have hd : |inverseLogPrefixCDF T z - inverseLogLagCDF T k z z| ≤ E := by
      rw [abs_sub_comm]
      simpa only [min_self] using hrect z z.property
    have hz : |inverseLogLagCDF T k z z - (z : ℝ)| ≤ ⨆ p, f p := by
      simpa only [f, min_self] using le_ciSup hb (z, z)
    calc
      _ ≤ |inverseLogPrefixCDF T z - inverseLogLagCDF T k z z| +
          |inverseLogLagCDF T k z z - (z : ℝ)| := abs_sub_le _ _ _
      _ ≤ E + (⨆ p, f p) := add_le_add hd hz
      _ = _ := add_comm _ _
  change |(⨆ p, f p) - D| ≤ E
  exact abs_le.mpr ⟨by linarith only [hprefix], by linarith only [hpair]⟩

/-- Finite upper bound on the lagged pair supremum by one-point star discrepancy. -/
theorem inverseLogLag_pair_discrepancy_le {T : ℝ} (hT : 1 < T) (hn : 0 < Ncount 0 T)
    (k : ℕ) :
    fractionRectangleDiscrepancy (inverseLogLagCDF T k) min ≤ inverseLogPrefixDiscrepancy T +
      (k : ℝ) * (T / (Real.pi * Real.log T) + 3) / (Ncount 0 T : ℝ) := by
  linarith only [(abs_le.mp (abs_inverseLogLag_pair_discrepancy_sub_prefix_le hT hn k)).2]

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.abs_inverseLogLag_pair_discrepancy_sub_prefix_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_inverseLogLag_pair_discrepancy_sub_prefix_le

private theorem discrepancy_of_uniform {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |F T x y - G x y| < ε) :
    Tendsto (fun T => fractionRectangleDiscrepancy (F T) G) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with T hT
  let z : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let f (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := |F T p.1 p.2 - G p.1 p.2|
  let : Nonempty (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := ⟨(z, z)⟩
  have hf (p) : f p ≤ ε / 2 := (hT p.1 p.1.property p.2 p.2.property).le
  have hb : BddAbove (Set.range f) := ⟨ε / 2, by rintro _ ⟨p, rfl⟩; exact hf p⟩
  have h0 : 0 ≤ ⨆ p, f p := (show 0 ≤ f (z, z) from abs_nonneg _).trans (le_ciSup hb (z, z))
  have hu : (⨆ p, f p) ≤ ε / 2 := ciSup_le hf
  change dist (⨆ p, f p) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- Supremum form of the moving-lag diagonal law. -/
theorem tendsto_inverseLogLag_pair_discrepancy {k : ℝ → ℕ}
    (hk : Tendsto (fun T => (k T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun T => fractionRectangleDiscrepancy (inverseLogLagCDF T (k T)) min)
      atTop (𝓝 0) :=
  discrepancy_of_uniform (fun _ hε => eventually_uniform_inverseLog_lag_pairs hk hε)

/-- Supremum form for consecutive occurrences and, more generally, each fixed lag. -/
theorem tendsto_inverseLogFixedLag_pair_discrepancy (k : ℕ) :
    Tendsto (fun T => fractionRectangleDiscrepancy (inverseLogLagCDF T k) min)
      atTop (𝓝 0) :=
  tendsto_inverseLogLag_pair_discrepancy (k := fun _ => k) (fixed_lag_small k)

/-- Supremum form of the uniform product law for ordered distinct occurrences. -/
theorem tendsto_inverseLogDistinct_pair_discrepancy :
    Tendsto (fun T => fractionRectangleDiscrepancy (inverseLogDistinctCDF T) (· * ·))
      atTop (𝓝 0) :=
  discrepancy_of_uniform (fun _ hε => eventually_uniform_inverseLog_distinct_pairs hε)

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_inverseLogLag_pair_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_inverseLogLag_pair_discrepancy

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_inverseLogDistinct_pair_discrepancy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_inverseLogDistinct_pair_discrepancy

end RiemannResearch.Analysis.ActualZeroOrdinate
