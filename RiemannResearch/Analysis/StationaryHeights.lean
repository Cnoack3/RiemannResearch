import RiemannResearch.Analysis.StationaryArms
import RiemannResearch.Analysis.StationaryCorner
import RiemannResearch.Analysis.BiasEstimate
import RiemannResearch.Analysis.SharpStationary
import RiemannResearch.Analysis.GrowingStationary
import RiemannResearch.Analysis.StationaryTwinAnchors
import RiemannResearch.Analysis.SelectedRecovery
import RiemannResearch.Analysis.StationarySupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega

/-!
# Recovery at prime-density cutoffs

The support estimates are independent of the zero hypothesis. The passage
from the signed contour to the actual measurements uses RH.
-/
noncomputable section
open Filter Finset Zeta23 ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.SharpStationary
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer StationaryTwinAnchors GrowingStationary
open SelectedRecovery

private theorem extend_support (V W : ℕ → Finset ℕ) :
    ∀ N : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ X : ℕ, 3 ≤ X → X ≤ N → SupportBounds B X (V X) (W X) := by
  let cost (X : ℕ) := max ((V X).card * ((W X).card : ℝ))
    (max (∑ n ∈ V X, ∑ m ∈ W X, 1 / |(n:ℝ) - m|)
      (∑ n ∈ V X, ∑ m ∈ W X, 1 / corner n m))
  intro N
  let S := (Finset.range (N + 1)).image cost
  have hS : S.Nonempty := ⟨cost 0, mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩⟩
  let B := max 1 (S.max' hS)
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨B, hb, ?_⟩
  intro X hx hX
  have h : cost X ≤ B :=
    (Finset.le_max' S (cost X) (mem_image.mpr ⟨X, mem_range.mpr (by omega), rfl⟩)).trans
      (le_max_right _ _)
  have hs : 1 ≤ size X := scale_one hx
  have he := le_mul_of_one_le_right (show 0 ≤ B by linarith) hs
  have he' := le_mul_of_one_le_right (show 0 ≤ B by linarith) (show 1 ≤ size X ^ 2 by nlinarith)
  exact ⟨(le_max_left _ _).trans (h.trans he'),
    (le_max_left _ _).trans ((le_max_right _ _).trans (h.trans he)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (h.trans he))⟩

private theorem enlarge {X : ℕ} (hx : 3 ≤ X) {A B : ℝ} {V W : Finset ℕ}
    (hs : SupportBounds A X V W) (h : A ≤ B) : SupportBounds B X V W :=
  ⟨hs.card.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)),
   hs.gap.trans (mul_le_mul_of_nonneg_right h (scale_pos hx).le),
   hs.edge.trans (mul_le_mul_of_nonneg_right h (scale_pos hx).le)⟩

theorem all_support : ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℕ, 3 ≤ X →
    SupportBounds A X (row X) (starts X) ∧ SupportBounds A X (powers X) (powers X) := by
  obtain ⟨A, ha, he⟩ := both_support
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨B, _, hB⟩ := extend_support row starts N
  obtain ⟨D, _, hD⟩ := extend_support powers powers N
  refine ⟨max A (max B D), ha.trans (le_max_left _ _), ?_⟩
  intro X hx
  rcases le_total N X with h | h
  · exact ⟨enlarge hx (hN X h).1 (le_max_left _ _), enlarge hx (hN X h).2 (le_max_left _ _)⟩
  exact ⟨enlarge hx (hB X hx h) ((le_max_left _ _).trans (le_max_right _ _)),
    enlarge hx (hD X hx h) ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem sum_bias {X : ℕ} {V W : Finset ℕ} {A K T : ℝ}
    (hx : 3 ≤ X) (ht : 0 < T) (hk : 0 < K) (ha : 1 ≤ A) (hs : SupportBounds A X V W)
    (hp : ∀ n ∈ V, ∀ m ∈ W,
      ‖err T n m - bias T n m‖ ≤ K / T * (1 + scale X * (1 / corner n m)) ∧
      ‖bias T n m‖ ≤ K / T * ((X:ℝ) * (1 / |(n:ℝ) - m|))) :
    mass V W (err T) ≤ 3 * K * A * X * scale X / T ∧
    mass V W (fun n m => err T n m - bias T n m) ≤ 3 * K * A * (scale X)^2 / T := by
  have h := scale_pos hx
  have hA : 0 < A := by linarith
  have hc : mass V W (fun n m => err T n m - bias T n m) ≤
      2 * K * A * (scale X)^2 / T := by
    unfold mass
    refine (sum_le_sum fun n hn => sum_le_sum fun m hm => (hp n hn m hm).1).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    calc
      _ ≤ K / T * (A * (scale X)^2 + scale X * (A * scale X)) :=
        mul_le_mul_of_nonneg_left (add_le_add hs.card
          (mul_le_mul_of_nonneg_left hs.edge h.le)) (by positivity)
      _ = _ := by ring
  have hb : mass V W (bias T) ≤ K * A * X * scale X / T := by
    unfold mass
    refine (sum_le_sum fun n hn => sum_le_sum fun m hm => (hp n hn m hm).2).trans ?_
    simp only [← Finset.mul_sum]
    calc
      _ ≤ K / T * (X * (A * scale X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.gap
          (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by ring
  refine ⟨?_, hc.trans (by gcongr; norm_num)⟩
  have hsx : scale X ≤ (X:ℝ) := (le_mul_of_one_le_right h.le (log_one hx)).trans_eq (scale_mul hx)
  calc
    _ ≤ mass V W (fun n m => err T n m - bias T n m) + mass V W (bias T) := by
      unfold mass
      rw [← Finset.sum_add_distrib]
      refine sum_le_sum fun n _ => ?_
      rw [← Finset.sum_add_distrib]
      exact sum_le_sum fun m _ => norm_le_norm_sub_add _ _
    _ ≤ 2 * K * A * (scale X)^2 / T + K * A * X * scale X / T := add_le_add hc hb
    _ ≤ 2 * K * A * ((X:ℝ) * scale X) / T + K * A * X * scale X / T := by
      rw [sq]
      gcongr
    _ = _ := by ring

/-- Uniform in the lag and all blocks at or below the cutoff. The second
bound removes the signed vertical-line term before taking absolute values. -/
theorem uniform_sharp (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℕ, 3 ≤ X → (X:ℝ) ≤ T →
      Close X T (K * X * scale X / T) ∧
      CorrectedClose X T (bias T) (K * (scale X)^2 / T) := by
  obtain ⟨A, ha, hs⟩ := all_support
  obtain ⟨K, hk, he⟩ := bias_estimate rh
  have hA : 0 < A := by linarith
  refine ⟨6 * K * A, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with T he ht
  intro X hx hxt
  have hu := he X hx hxt
  have hv := sum_bias hx ht hk ha (hs X hx).1
    (fun n hn m hm => hu n (mem_filter.mp hn).1 m (mem_filter.mp hm).1)
  have hw := sum_bias hx ht hk ha (hs X hx).2
    (fun n hn m hm => hu n (mem_filter.mp hn).1 m (mem_filter.mp hm).1)
  exact ⟨(both_close hx hv.1 hw.1).mono (le_of_eq (by ring)),
    (both_corrected hx (bias T) hv.2 hw.2).mono (le_of_eq (by ring))⟩

/-- Pairwise total variation with arbitrary off-diagonal weights. The
diagonal can be unrestricted because its empirical error is exactly zero. -/
theorem weighted_mass_le {X : ℕ} {T W : ℝ} {w : ℕ → ℕ → ℂ}
    (hx : 3 ≤ X) (hnz : 0 < Ncount 0 T) (hw : ∀ n ∈ block X,
      ∀ m ∈ block X, n ≠ m → ‖w (n ^ 3) (m ^ 2)‖ ≤ W) (h : ℝ) :
    (∑ n ∈ block X, ∑ m ∈ block X, ‖SquareCubeMass.coeff w h n m * err T n m‖) ≤
      W * (2 * L X) * mass (powers X) (powers X) (err T) := by
  simp only [mass, powers, Finset.sum_filter, Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases h₁ : Λ n = 0
  · simp [h₁, SquareCubeMass.coeff, SquareCubeMass.amp]
  rw [if_pos h₁, Finset.mul_sum]
  refine sum_le_sum fun m hm => ?_
  by_cases h₂ : Λ m = 0
  · simp [h₂, SquareCubeMass.coeff, SquareCubeMass.amp]
  rw [if_pos h₂]
  by_cases he : n = m
  · subst m
    simp [err_diag hnz]
  have hl := log_one hx
  have hl' : 0 < L X := by linarith
  have hx' : (3:ℝ) ≤ X := by exact_mod_cast hx
  have cap (j : ℕ) (hj : j ∈ block X) : Λ j ≤ 2 * L X := by
    have hu : (j:ℝ) ≤ 2 * X := by exact_mod_cast (mem_Ioc.mp hj).2
    have hj' : (X:ℝ) < j := by exact_mod_cast (mem_Ioc.mp hj).1
    refine vonMangoldt_le_log.trans ?_
    simpa only [Real.log_pow, Nat.cast_ofNat, L] using
      Real.log_le_log (by linarith : (0:ℝ) < j) (by nlinarith : (j:ℝ) ≤ (X:ℝ)^2)
  have ha : Real.sqrt (Λ n) * Real.sqrt (Λ m) ≤ 2 * L X := by
    nlinarith [sq_nonneg (Real.sqrt (Λ n) - Real.sqrt (Λ m)),
      Real.sq_sqrt (show 0 ≤ Λ n from vonMangoldt_nonneg),
      Real.sq_sqrt (show 0 ≤ Λ m from vonMangoldt_nonneg), cap n hn, cap m hm]
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp only [SquareCubeMass.coeff, norm_mul, phase_norm, mul_one, SquareCubeMass.amp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_assoc]
  exact mul_le_mul (hw n hn m hm he) ha (by positivity) ((norm_nonneg _).trans (hw n hn m hm he))

theorem uniform_sharp_mixed (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℕ, 3 ≤ X → (X:ℝ) ≤ T →
      ∀ (w : ℕ → ℕ → ℂ) (W : ℝ), 0 ≤ W →
      (∀ n ∈ block X, ∀ m ∈ block X, n ≠ m → ‖w (n ^ 3) (m ^ 2)‖ ≤ W) →
      ∀ h : ℝ, (∑ n ∈ block X, ∑ m ∈ block X, ‖SquareCubeMass.coeff w h n m * err T n m‖)
        ≤ W * K * (X:ℝ)^2 / T := by
  obtain ⟨A, ha, hs⟩ := all_support
  obtain ⟨K, hk, he⟩ := bias_estimate rh
  have hA : 0 < A := by linarith
  refine ⟨6 * K * A, by positivity, ?_⟩
  filter_upwards [he, eventually_count_pos, eventually_gt_atTop 0] with T he hnz ht
  intro X hx hxt w W hW hw h
  have hu := he X hx hxt
  have hp := sum_bias hx ht hk ha (hs X hx).2
    (fun n hn m hm => hu n (mem_filter.mp hn).1 m (mem_filter.mp hm).1)
  have hl : 0 < L X := zero_lt_one.trans_le (log_one hx)
  refine (weighted_mass_le hx hnz hw h).trans
    ((mul_le_mul_of_nonneg_left hp.1 (by positivity : 0 ≤ W * (2 * L X))).trans_eq ?_)
  calc
    _ = W * (6 * K * A) * X * (scale X * L X) / T := by ring
    _ = _ := by rw [scale_mul hx]; ring

/-- info: 'RiemannResearch.Analysis.SharpStationary.uniform_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_sharp

/-- info: 'RiemannResearch.Analysis.SharpStationary.uniform_sharp_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_sharp_mixed

end RiemannResearch.Analysis.SharpStationary
