/-
Adapted for RiemannResearch and Lean 4.33.0-rc2 from the Open Conjecture Platform.
Original proof by dingpengcheng323-droid, goldbach-proofs PR #43 (Apache-2.0).
Source of the statements and proofs, with namespace and module changes:
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7a1ec2d5122a113a8764e1e0af304ed66fea6649/lean/Conjectures/Goldbach/GrhProgressionError.lean
-/
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import RiemannResearch.NumberTheory.GRHProgressions.Smoothing
import RiemannResearch.NumberTheory.GRHProgressions.Growth
import RiemannResearch.NumberTheory.GRHProgressions.ZeroSum
import RiemannResearch.NumberTheory.GRHProgressions.Residues
import RiemannResearch.NumberTheory.GRHProgressions.ContourBounds
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Uniform Archimedean twists in reduced residue classes

Notes 458 and 493 in the research notebook ask for a simultaneous Dirichlet
and Mellin twist. Adapt the contour, smoothing and orthogonality arguments
of `GRHProgressions` cited above. Only the Mellin kernel is translated on
the original contour. Buckets count all zeros with their analytic orders.
The effective height factor q (2 + |u|) absorbs both vertical translations.
-/

noncomputable section
open scoped BigOperators Topology Interval
open ArithmeticFunction Asymptotics Complex Filter Finset MeasureTheory Set Metric
open RiemannResearch.NumberTheory.GRHProgressions
open Goldbach GoldbachSmoothing

namespace RiemannResearch.Analysis.MellinProgressions

def conductor (q : ℕ) (u : ℝ) := (q : ℝ) * (2 + |u|)

theorem one_le_conductor (q : ℕ) [NeZero q] (u : ℝ) : 1 ≤ conductor q u := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  exact one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg u])

theorem shiftedHeight (q : ℕ) [NeZero q] (u t : ℝ) :
    logHeight q (t-u) ≤ Real.log (2 * conductor q u * (2 + |t|)) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  apply Real.log_le_log (by positivity)
  unfold conductor
  rw [show 2 * ((q : ℝ) * (2 + |u|)) * (2 + |t|) =
    2 * (q : ℝ) * ((2 + |u|) * (2 + |t|)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [abs_sub t u, abs_nonneg t, abs_nonneg u]

set_option maxHeartbeats 1500000 in
theorem shiftedResidues (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (x u : ℝ) (S : Finset ℂ), 2 ≤ x →
      (∀ ρ ∈ S, 0 < ρ.re ∧ regularizedL χ ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt (regularizedL χ) ρ : ℂ) *
          GoldbachSmoothing.kernel x (Real.sqrt x) (ρ + (u : ℂ) * I)‖ ≤
        D * Real.sqrt x * Real.log (2 * conductor q u * x) ^ 2 := by
  classical
  obtain ⟨K, hK, hCount⟩ := uniform_dirichlet_zero_slice hGRH
  refine ⟨256 * (4 * K), by positivity, ?_⟩
  intro q _ χ x u S hx hS
  let F := regularizedL χ
  let m (z : ℂ) : ℝ := analyticOrderNatAt F z
  have hm (z : ℂ) : 0 ≤ m z := by dsimp [m]; positivity
  have hq := one_le_conductor q u
  have hLine : ∀ ρ ∈ S, ρ.re = 1 / 2 := fun ρ hρ =>
    regularizedL_zero_line χ hGRH (hS ρ hρ).1 (hS ρ hρ).2
  have hCount' (t : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F t), m ρ) ≤
        K * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
    obtain ⟨hfin, hbound⟩ := hCount q χ t
    let zeros := hfin.toFinset
    have hSub : S.filter (fun ρ => ρ ∈ criticalZeroSlice F t) ⊆ zeros := by
      intro ρ hρ
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hρ).2
    have hSupp : Function.support ((criticalZeroSlice F t).indicator m) ⊆ (zeros : Set ℂ) := by
      intro ρ hρ
      apply hfin.mem_toFinset.mpr
      by_contra hn
      exact hρ (indicator_of_notMem hn _)
    have hEq : (∑ᶠ ρ : ℂ, (criticalZeroSlice F t).indicator m ρ) = ∑ ρ ∈ zeros, m ρ := by
      rw [finsum_eq_sum_of_support_subset _ hSupp]
      exact Finset.sum_congr rfl fun ρ hρ => indicator_of_mem (hfin.mem_toFinset.mp hρ) _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun ρ _ _ => hm ρ)).trans
      (hEq.symm.le.trans hbound)
  have hBucket (k : ℕ) : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im + u| = k), m ρ) ≤
      (4 * K) * Real.log (2 * conductor q u * ((k : ℝ) + 2)) := by
    let t : ℝ := (k : ℝ) + 1 / 2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hincl (ρ : ℂ) (hρ : ρ ∈ S) (hk : Nat.floor |ρ.im + u| = k) :
        ρ ∈ criticalZeroSlice F (t - u) ∨ ρ ∈ criticalZeroSlice F (-t - u) := by
      have hlo := Nat.floor_le (abs_nonneg (ρ.im + u))
      have hhi := Nat.lt_floor_add_one |ρ.im + u|
      rw [hk] at hlo hhi
      have hre := hLine ρ hρ
      have hpos := (hS ρ hρ).1
      have hlt : ρ.re < 1 := by linarith
      have hz := (hS ρ hρ).2
      by_cases hsign : 0 ≤ ρ.im + u
      · left
        rw [abs_of_nonneg hsign] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
      · right
        rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
    have hsplit : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im + u| = k), m ρ) ≤
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F (t - u)), m ρ) +
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F (-t - u)), m ρ) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hnneg (p : Prop) [Decidable p] : 0 ≤ (if p then m ρ else 0) := by
        split
        · exact hm ρ
        · exact le_rfl
      by_cases hk : Nat.floor |ρ.im + u| = k
      · rcases hincl ρ hρ hk with hp | hn
        · simp only [hk, ite_true, hp]
          exact le_add_of_nonneg_right (hnneg _)
        · simp only [hk, ite_true, hn]
          exact le_add_of_nonneg_left (hnneg _)
      · simp only [hk, ite_false]
        exact add_nonneg (hnneg _) (hnneg _)
    let U : ℝ := 2 * conductor q u * ((k : ℝ) + 2)
    have hU : 2 ≤ U := by
      have k0 : (0 : ℝ) ≤ k := by positivity
      calc
        _ ≤ 2 * (1 : ℝ) * ((k : ℝ) + 2) := by linarith
        _ ≤ _ := by dsimp [U]; gcongr
    have hArg : 2 * conductor q u * (2 + |t|) ≤ U ^ 2 := by
      rw [abs_of_nonneg ht]
      have h0 : 2 + t ≤ 2 * ((k : ℝ) + 2) := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        _ ≤ 2 * conductor q u * (2 * ((k : ℝ) + 2)) := by gcongr
        _ = 2 * U := by dsimp [U]; ring
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ U by linarith) (show 0 ≤ U - 2 by linarith)]
    have hlog := Real.log_le_log (show 0 < 2 * conductor q u * (2 + |t|) by positivity) hArg
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hs := hsplit.trans (add_le_add (hCount' (t-u)) (hCount' (-t-u)))
    have hn := shiftedHeight q u (-t)
    rw [abs_neg] at hn
    have hp := shiftedHeight q u t
    change _ ≤ (4 * K) * Real.log U
    exact hs.trans ((add_le_add (mul_le_mul_of_nonneg_left (hp.trans hlog) hK.le)
      (mul_le_mul_of_nonneg_left (hn.trans hlog) hK.le)).trans_eq (by ring))
  let v := (u : ℂ) * I
  let A := S.image (fun ρ => ρ + v)
  let w (ρ : ℂ) := m (ρ - v)
  have hi : Set.InjOn (fun ρ => ρ + v) (↑S : Set ℂ) :=
    fun _ _ _ _ he => add_right_cancel he
  have hreal : ∀ ρ ∈ A, ρ.re = 1 / 2 := by
    intro ρ hρ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hρ
    simp [v, hLine z hz]
  have hb (k : ℕ) : (∑ ρ ∈ A.filter (fun ρ => Nat.floor |ρ.im| = k), w ρ) ≤
      (4 * K) * Real.log (2 * conductor q u * ((k : ℝ) + 2)) := by
    rw [Finset.sum_filter, Finset.sum_image hi]
    simpa only [Finset.sum_filter, w, add_sub_cancel_right, v, Complex.add_im,
      Complex.mul_I_im, Complex.ofReal_re] using hBucket k
  have h := smoothed_zero_sum_le hq hx (by positivity : 0 ≤ 4*K) A w
    (fun ρ _ => hm _) hreal hb
  rw [Finset.sum_image hi] at h
  refine (norm_sum_le _ _).trans ?_
  simpa only [w, add_sub_cancel_right, m, F, v, norm_mul, Complex.norm_natCast] using h


def shiftedCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) (n : ℕ) : ℂ :=
  twistedCoefficient χ n * (n : ℂ) ^ ((u : ℂ) * I)

theorem norm_shiftedCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) (n : ℕ) :
    ‖shiftedCoefficient χ u n‖ = ‖twistedCoefficient χ n‖ := by
  by_cases hn : n = 0
  · simp [hn, shiftedCoefficient, twistedCoefficient_zero]
  rw [shiftedCoefficient, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

theorem vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    let right := fun t : ℝ =>
      (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I)) *
        kernel x h (2 + (t : ℂ) * I + (u : ℂ) * I)
    Integrable right ∧ (∑' n, shiftedCoefficient χ u n * cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, right t) := by
  intro right
  have hAbs : Summable fun n => ‖LSeries.term (shiftedCoefficient χ u) (2 : ℂ) n‖ := by
    have h0 : Summable fun n => ‖LSeries.term (twistedCoefficient χ) (2 : ℂ) n‖ :=
      summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
    exact h0.congr fun n => by
      by_cases hn : n = 0
      · simp [hn]
      simp only [LSeries.term_of_ne_zero hn, norm_div, norm_shiftedCoefficient]
  let f (t : ℝ) := LSeries (shiftedCoefficient χ u) (2 + (t : ℂ) * I) *
    kernel x h (2 + (t : ℂ) * I)
  have heq : (fun t : ℝ => f (t + u)) = right := by
    funext t
    have hpow : 2 + ((t + u : ℝ) : ℂ) * I = 2 + (t : ℂ) * I + (u : ℂ) * I := by
      push_cast; ring
    have hser : LSeries (shiftedCoefficient χ u) (2 + (t : ℂ) * I + (u : ℂ) * I) =
        LSeries (twistedCoefficient χ) (2 + (t : ℂ) * I) := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, shiftedCoefficient,
        Complex.cpow_add _ _ hn']
      exact mul_div_mul_right _ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn'))
    dsimp [f, right]
    rw [hpow, hser, LSeries_twistedCoefficient_eq χ (by norm_num)]
  have hf : Integrable f := by
    simpa only [Complex.ofReal_ofNat] using
      integrable_LSeries_mul_kernel (shiftedCoefficient χ u) hx hh (σ := 2) (by norm_num) hAbs
  rw [← heq]
  refine ⟨hf.comp_add_right u, ?_⟩
  rw [integral_add_right_eq_self f u]
  simpa only [Complex.ofReal_ofNat] using
    cutoff_tsum_eq_vertical (shiftedCoefficient χ u)
      (by simp [shiftedCoefficient, twistedCoefficient_zero])
      hx hh (σ := 2) (by norm_num) hAbs

set_option maxHeartbeats 3000000 in
-- The rectangular residue formula and four edge estimates share local definitions.
/-- The smoothed twisted prime sum, with its principal pole term separated. -/
theorem uniformSmoothed (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) (u : ℝ), 2 ≤ X →
      ‖(∑' n, shiftedCoefficient χ u n *
          GoldbachSmoothing.cutoff (X : ℝ) (Real.sqrt X) n) -
        principalFlag χ * GoldbachSmoothing.kernel (X : ℝ) (Real.sqrt X) (1 + (u : ℂ) * I)‖ ≤
        D * Real.sqrt (X : ℝ) * Real.log (2 * conductor q u * (X : ℝ)) ^ 2 := by
  classical
  obtain ⟨A, B, hA, hB, hBounds⟩ := dirichlet_contour_bounds hGRH uniform_dirichlet_log_control
  obtain ⟨L, hL, hVertical⟩ := GoldbachSmoothing.norm_left_vertical_integral_le
  obtain ⟨Z, hZ, hResidues⟩ := shiftedResidues hGRH
  let c : ℝ := 1 / (2 * Real.pi)
  refine ⟨c * (L * A) + Z, by dsimp [c]; positivity, ?_⟩
  intro q _ χ X u hX
  let x : ℝ := X
  let h : ℝ := Real.sqrt x
  let K (z : ℂ) := GoldbachSmoothing.kernel x h (z + (u : ℂ) * I)
  let F := regularizedL χ
  let δ := principalFlag χ
  let G (z : ℂ) : ℂ := contourLog χ z * K z
  let left (t : ℝ) : ℂ := contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  let right (t : ℝ) : ℂ :=
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I)) * K (2 + (t : ℂ) * I)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := Real.sqrt_pos.2 hx0
  have hq := one_le_conductor q u
  obtain ⟨hbLeft, hbGood⟩ := hBounds q χ
  let good (u : ℝ) : Prop :=
    (∀ ρ : ℂ, 0 < ρ.re → F ρ = 0 → ρ.im ≠ u) ∧
      ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
        ‖contourLog χ ((σ : ℂ) + (u : ℂ) * I)‖ ≤ B * logHeight q u ^ 2
  obtain ⟨lo, up, _, hSign, hGood, hLoLimit, hUpLimit, hLoAbs, hUpAbs⟩ :=
    exists_height_sequences good hbGood
  choose S hZeros hInside hReal using
    fun n : ℕ => exists_regularizedL_contourZeros χ hGRH (lo n) (up n)
      (hGood n).1.1 (hGood n).2.1
  let zeros (n : ℕ) : ℂ := ∑ ρ ∈ S n, (analyticOrderNatAt F ρ : ℂ) * K ρ
  let leftInt (n : ℕ) :=
    ∫ t : ℝ in lo n..up n, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  let horizontal (u : ℝ) := ∫ σ : ℝ in (9 / 20 : ℝ)..2, G ((σ : ℂ) + (u : ℂ) * I)
  let err (n : ℕ) := I * (horizontal (lo n) - horizontal (up n))
  have hRight (t : ℝ) : G (2 + (t : ℂ) * I) = right t := by
    let s : ℂ := 2 + (t : ℂ) * I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs
      have e := congrArg Complex.re hs
      rw [hsr, one_re] at e
      norm_num at e
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [logDeriv_regularizedL_eq χ hne hLne]
    ring
  obtain ⟨hRint, hVert⟩ := vertical χ u hx0 hh
  have hLeftBound (n : ℕ) : ‖leftInt n‖ ≤
      L * A * Real.sqrt x * Real.log (2 * conductor q u * x) ^ 2 :=
    by
      have hleft : Continuous left := contourLog_continuous_left χ hGRH
      have ht := hVertical (fun t => left (t-u)) x (conductor q u) A (lo n+u) (up n+u)
        hx hq hA.le (hleft.comp (continuous_id.sub continuous_const))
        (fun t => (hbLeft (t-u)).trans (mul_le_mul_of_nonneg_left (shiftedHeight q u t) hA.le))
      rw [← intervalIntegral.integral_comp_add_right] at ht
      simpa only [leftInt, G, K, left, h, add_sub_cancel_right, Complex.ofReal_add,
        add_mul, add_assoc] using ht
  have hZeroBound (n : ℕ) : ‖zeros n‖ ≤
      Z * Real.sqrt x * Real.log (2 * conductor q u * x) ^ 2 := hResidues q χ x u (S n) hx (hReal n)
  have hHoriz (v : ℕ → ℝ) (hv : Tendsto (fun n => |v n|) atTop atTop)
      (hgood : ∀ n, good (v n)) : Tendsto (fun n => horizontal (v n)) atTop (𝓝 0) := by
    let f (z : ℂ) := contourLog χ (z - (u : ℂ) * I)
    have hlim : Tendsto (fun n => |v n + u|) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [(tendsto_atTop.1 hv (b + |u|))] with n hn
      have htri := abs_sub (v n + u) u
      rw [add_sub_cancel_right] at htri
      linarith
    have hs (x y : ℝ) : (x : ℂ) + ((y + u : ℝ) : ℂ) * I =
        (x : ℂ) + (y : ℂ) * I + (u : ℂ) * I := by push_cast; ring
    have htemp := tendsto_horizontal_kernel_integral_zero hx hh
      (by norm_num : (9 / 20 : ℝ) ≤ 2) hq hB.le f (fun n => v n + u) hlim
      (Eventually.of_forall fun n σ hσ => by
        dsimp only [f]
        rw [hs, add_sub_cancel_right]
        have ht := shiftedHeight q u (v n + u)
        rw [add_sub_cancel_right] at ht
        exact ((hgood n).2 σ hσ).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans (logHeight_ge_one q _)) ht 2) hB.le))
    simpa only [hs, f, add_sub_cancel_right, horizontal, G, K] using htemp
  have hHorizLo := hHoriz lo hLoAbs (fun n => (hGood n).1)
  have hHorizUp := hHoriz up hUpAbs (fun n => (hGood n).2)
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => I) atTop (𝓝 I)).mul (hHorizLo.sub hHorizUp)
  have hRect (n : ℕ) : (∫ t : ℝ in lo n..up n, right t) =
      leftInt n + (2 * Real.pi) • (δ * K 1 - zeros n) + err n := by
    have hFanalytic : AnalyticOnNhd ℂ F (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) :=
      (analytic_regularizedL χ).mono (subset_univ _)
    have hKanalytic : AnalyticOnNhd ℂ K (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) := by
      intro z hz
      have hz' : 0 < (z + (u : ℂ) * I).re := by
        simpa using (by norm_num : (0 : ℝ) < 9 / 20).trans_le hz.1.1
      exact (GoldbachSmoothing.kernel_analytic hx0 hh _ hz').comp
        (f := fun z : ℂ => z + (u : ℂ) * I) (analyticAt_id.add analyticAt_const)
    have hr := rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K (S n) δ
      (by norm_num) (by norm_num) (hSign n).1 (hSign n).2 hFanalytic hKanalytic
      (fun z hz => ⟨fun h => (hZeros n z).2 ⟨hz, h⟩, fun h => ((hZeros n z).1 h).2⟩)
      (fun z hz => ⟨(hInside n z hz).1.1, (hInside n z hz).1.2,
        (hInside n z hz).2.1, (hInside n z hz).2.2⟩)
      (fun z _ => regularizedL_analyticOrder_ne_top χ z) (regularizedL_ne_zero_at_one χ)
    have hr' := right_vertical_integral_of_rect hr
    change (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * I)) = _ at hr'
    have hIntegral : (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ in lo n..up n, right t := by
      simp only [ofReal_ofNat, hRight]
    rw [hIntegral] at hr'
    simpa only [Complex.real_smul, ofReal_mul, ofReal_ofNat, leftInt, horizontal, err, zeros,
      G, contourLog] using hr'
  have hf := vertical_contour_error_le hRint hLoLimit hUpLimit hErr
    (Eventually.of_forall hRect) (Eventually.of_forall hLeftBound) (Eventually.of_forall hZeroBound)
  rw [hVert]
  change ‖c • (∫ t : ℝ, right t) - δ * K 1‖ ≤ _
  exact hf.trans_eq (by dsimp [c, x]; ring)


theorem norm_shifted_smoothing_error {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (u : ℝ)
    (hX : 2 ≤ X) :
    ‖(∑' n, shiftedCoefficient χ u n * cutoff (X : ℝ) (Real.sqrt X) n) -
        ∑ n ∈ Finset.range (X + 1), shiftedCoefficient χ u n‖ ≤
      Real.sqrt (X : ℝ) * Real.log (2 * (X : ℝ)) := by
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hsqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    calc
      _ ≤ Real.sqrt ((X : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq (by positivity)
  apply norm_cutoff_sub_sharp _ _ (by positivity) (Real.log_nonneg (by linarith))
  intro n hn
  rw [norm_shiftedCoefficient]
  by_cases hn0 : n = 0
  · subst n
    rw [twistedCoefficient_zero, norm_zero]
    exact Real.log_nonneg (by linarith)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
      mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.log (n : ℝ) := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
    _ ≤ _ := Real.log_le_log hnR (by linarith)


set_option maxHeartbeats 1000000 in
-- Two interval integral estimates use the same complex exponent.
theorem kernelError {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (s : ℂ) (hs : s.re = 1) :
    ‖kernel x h s - (x : ℂ) ^ s / s‖ ≤ h := by
  have hs0 : 0 < s.re := by rw [hs]; norm_num
  have hsne : s ≠ 0 := fun hz => by simp [hz] at hs
  let f := fun y : ℝ => (y : ℂ) ^ s
  have hxy : x ≤ x + h := by linarith
  have hdiff (y : ℝ) (hy : y ∈ Set.uIoc x (x+h)) :
      ‖f y - f x‖ ≤ h * ‖s‖ := by
    rw [Set.uIoc_of_le hxy] at hy
    have hi : ‖∫ t in x..y, (t : ℂ) ^ (s - 1)‖ ≤ 1 * |y - x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le hy.1.le] at ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans ht.1)]
      simp [hs]
    rw [integral_cpow (Or.inl (by simp [hs])), sub_add_cancel, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr hsne), abs_of_nonneg (sub_nonneg.mpr hy.1.le)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [hy.2]) (norm_nonneg _))
  have hb : ‖∫ t in x..x+h, f t - f x‖ ≤ h * ‖s‖ * |x + h - x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hdiff
  have hf : IntervalIntegrable f volume x (x+h) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inl hs0.le)
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const, intervalIntegral.integral_const,
    add_sub_cancel_left, abs_of_pos hh, Complex.real_smul] at hb
  rw [kernel_eq_interval hs0, show (x : ℂ) ^ s / s =
      (h : ℂ) * f x / ((h : ℂ) * s) by
        exact (mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hh.ne')).symm,
    ← sub_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    div_le_iff₀ (mul_pos hh (norm_pos_iff.mpr hsne))]
  exact hb.trans_eq (by ring)

def shiftedSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), shiftedCoefficient χ u n

def pole (X : ℕ) (u : ℝ) : ℂ :=
  (X : ℂ) ^ (1 + (u : ℂ) * I) / (1 + (u : ℂ) * I)

def shiftedMain {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (u : ℝ) : ℂ :=
  principalFlag χ * pole X u

set_option maxHeartbeats 1000000 in
-- Desmoothing compares the sharp sum, its smoothing, the kernel and the pole.
theorem uniformCharacter (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X : ℕ) (u : ℝ), 2 ≤ X → ‖shiftedSum χ X u - shiftedMain χ X u‖ ≤
        C * Real.sqrt (X : ℝ) * Real.log (2 * conductor q u * (X : ℝ)) ^ 2 := by
  classical
  obtain ⟨D, hD, hEstimate⟩ := uniformSmoothed hGRH
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X u hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * conductor q u * (X : ℝ))
  let A : ℂ := ∑' n, shiftedCoefficient χ u n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h (1 + (u : ℂ) * I)
  let S : ℂ := shiftedSum χ X u
  let P : ℂ := shiftedMain χ X u
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR := one_le_conductor q u
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * conductor q u * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_shifted_smoothing_error χ X u hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X u hX
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    dsimp only [M, P, shiftedMain, pole]
    rw [← mul_sub, norm_mul]
    have hk := kernelError (by linarith : 0 < (X : ℝ)) hh (1 + (u : ℂ) * I) (by simp)
    rw [Complex.ofReal_natCast] at hk
    exact (mul_le_mul hFlag hk (norm_nonneg _) zero_le_one).trans
      ((one_mul h).le.trans ((mul_one h).symm.le.trans
        (mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le)))
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring


set_option maxHeartbeats 1600000 in
-- The character sum expansion and the discrepancy comparison share a single modulus.
/-- Simultaneous arithmetic-progression and Mellin twist, uniform in the modulus
and frequency without imposing a band restriction. -/
theorem progression (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a X : ℕ) (u : ℝ), 0 < q → Nat.Coprime a q → 2 ≤ X →
      ‖(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          (vonMangoldt k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I)) - pole X u / (q.totient : ℂ)‖ ≤
        C * Real.sqrt (X : ℝ) * Real.log (2 * conductor q u * (X : ℝ)) ^ 2 := by
  classical
  obtain ⟨C, hC, hEstimate⟩ := uniformCharacter hGRH
  refine ⟨C, hC, ?_⟩
  intro q a X u hq ha hX
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have haUnit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have haInv : IsUnit ((a : ZMod q)⁻¹) :=
    isUnit_of_dvd_one ⟨(a : ZMod q), (ZMod.inv_mul_of_unit _ haUnit).symm⟩
  have hTotient : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hCount : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  let weight (χ : DirichletCharacter ℂ q) : ℂ := χ ((a : ZMod q)⁻¹)
  let apSum : ℂ := ∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
    (vonMangoldt k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I)
  let bound : ℝ := C * Real.sqrt (X : ℝ) * (Real.log (2 * conductor q u * (X : ℝ))) ^ 2
  have hProjection : apSum = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, weight χ * shiftedSum χ X u := by
    calc
      apSum = ∑ k ∈ Finset.range (X + 1),
          (vonMangoldt.residueClass (a : ZMod q) k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I) := by
        simp only [apSum, Finset.sum_filter, vonMangoldt.residueClass, Set.indicator_apply,
          Set.mem_ofPred_eq, ZMod.natCast_eq_natCast_iff', apply_ite Complex.ofReal,
          Complex.ofReal_zero, ite_mul, zero_mul]
      _ = ∑ k ∈ Finset.range (X + 1), (q.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q, weight χ * shiftedCoefficient χ u k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [vonMangoldt.residueClass_apply haUnit k]
        simp only [shiftedCoefficient, twistedCoefficient, Pi.mul_apply, weight, mul_assoc,
          Finset.sum_mul]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [shiftedSum, Finset.mul_sum]
  have hMain : (∑ χ : DirichletCharacter ℂ q, weight χ * shiftedMain χ X u) = pole X u := by
    rw [Finset.sum_eq_single_of_mem (1 : DirichletCharacter ℂ q) (Finset.mem_univ _)]
    · simp [weight, shiftedMain, principalFlag, MulChar.one_apply haInv]
    · intro χ _ hχ
      simp [shiftedMain, principalFlag, hχ]
  have hDiscrepancy : apSum - pole X u / (q.totient : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        weight χ * (shiftedSum χ X u - shiftedMain χ X u) := by
    simp only [hProjection, mul_sub, Finset.sum_sub_distrib, hMain,
      div_eq_inv_mul]
  have hBound : ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      weight χ * (shiftedSum χ X u - shiftedMain χ X u)‖ ≤ bound := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ hTotient]
    calc
      ‖∑ χ : DirichletCharacter ℂ q, weight χ *
          (shiftedSum χ X u - shiftedMain χ X u)‖ ≤
          ∑ χ : DirichletCharacter ℂ q,
            ‖weight χ * (shiftedSum χ X u - shiftedMain χ X u)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : DirichletCharacter ℂ q, bound := by
        apply Finset.sum_le_sum
        intro χ _
        rw [norm_mul]
        calc
          ‖weight χ‖ * ‖shiftedSum χ X u - shiftedMain χ X u‖ ≤
              1 * ‖shiftedSum χ X u - shiftedMain χ X u‖ :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
          _ ≤ bound := by simpa only [one_mul, bound] using hEstimate q χ X u hX
      _ = bound * (q.totient : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, hCount, nsmul_eq_mul, mul_comm]
  change ‖apSum - pole X u / (q.totient : ℂ)‖ ≤ bound
  rw [hDiscrepancy]
  exact hBound

set_option maxHeartbeats 800000 in
-- The dyadic comparison includes the endpoint displaced by two.
/-- One absolute constant suffices across the enlarged dyadic block, including
the endpoint displaced by two. No loss of a power of the logarithm is needed. -/
theorem block (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q a X x : ℕ) (u : ℝ),
      0 < q → Nat.Coprime a q → 2 ≤ X → X ≤ x → x ≤ 2 * X + 2 → q ≤ X → |u| ≤ X →
      ‖(∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % q = a % q),
          (vonMangoldt k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I)) - pole x u / (q.totient : ℂ)‖ ≤
        D * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by
  obtain ⟨C, hC, h⟩ := progression hGRH
  refine ⟨98 * C, by positivity, ?_⟩
  intro q a X x u hq ha hX hXx hx hqX hu
  have hX' : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx' : 2 ≤ (x : ℝ) := by exact_mod_cast hX.trans hXx
  have hx4 : (x : ℝ) ≤ 4 * X := by
    have h' : (x : ℝ) ≤ 2 * (X : ℝ) + 2 := by exact_mod_cast hx
    linarith
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqX' : (q : ℝ) ≤ X := by exact_mod_cast hqX
  have hsqrt : Real.sqrt x ≤ 2 * Real.sqrt X := by
    refine (Real.sqrt_le_sqrt hx4).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : 1 ≤ 2 * conductor q u * (x : ℝ) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le hq' (by linarith [abs_nonneg u])))
      (by linarith)
  have hl : Real.log (2 * conductor q u * (x : ℝ)) ≤ 7 * Real.log X := by
    have hpow : 16 ≤ (X : ℝ) ^ 4 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num]
      exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hX' 4
    have ha' : 2 * conductor q u * (x : ℝ) ≤ (X : ℝ) ^ 7 := by
      calc
        _ ≤ 2 * ((X : ℝ) * (2 * X)) * (4 * X) := by
          unfold conductor
          gcongr
          linarith
        _ = 16 * (X : ℝ) ^ 3 := by ring
        _ ≤ (X : ℝ) ^ 4 * (X : ℝ) ^ 3 := by gcongr
        _ = _ := by ring
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (zero_lt_one.trans_le hb) ha'
  refine (h q a x u hq ha (hX.trans hXx)).trans ?_
  calc
    _ ≤ C * (2 * Real.sqrt X) * (7 * Real.log X) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
        (pow_le_pow_left₀ (Real.log_nonneg hb) hl 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Discard all proper prime powers by paying only the untwisted positive
difference ψ(x) − θ(x), once per modulus. -/
theorem primePowerCost (q a x : ℕ) (u : ℝ) (hx : 1 ≤ x) :
    let S := (Finset.range (x + 1)).filter (fun k => k % q = a % q)
    ‖(∑ k ∈ S.filter Nat.Prime, (Real.log k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I)) -
      ∑ k ∈ S, (vonMangoldt k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I)‖ ≤
        2 * Real.sqrt x * Real.log x := by
  intro S
  let err (k : ℕ) := vonMangoldt k - (if k.Prime then Real.log k else 0)
  have herr (k : ℕ) : 0 ≤ err k := by
    by_cases hp : k.Prime
    · simp only [err, hp, if_true, vonMangoldt_apply_prime hp, sub_self, le_refl]
    · simp only [err, hp, if_false, sub_zero]
      exact vonMangoldt_nonneg
  have hcount : ∑ k ∈ Finset.range (x + 1), err k ≤ 2 * Real.sqrt x * Real.log x := by
    have hh := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hx : 1 ≤ (x : ℝ))
    have hr : Finset.Icc 0 x = Finset.range (x + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, hr,
      Finset.sum_filter, ← Finset.sum_sub_distrib] at hh
    exact (le_abs_self _).trans hh
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ Finset.range (x + 1) from
      Finset.filter_subset _ _) (fun k _ _ => herr k)).trans hcount))
  intro k _
  by_cases hp : k.Prime
  · simp [hp, err, vonMangoldt_apply_prime hp]
  by_cases hk : k = 0
  · simp [hk, err]
  simp only [hp, if_false, zero_sub, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk),
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.rpow_zero, mul_one,
    err, sub_zero, le_refl]

/-- The same estimate for the logarithmically weighted genuine primes. -/
theorem primeBlock (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q a X x : ℕ) (u : ℝ),
      0 < q → Nat.Coprime a q → 2 ≤ X → X ≤ x → x ≤ 2 * X + 2 → q ≤ X → |u| ≤ X →
      ‖(∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % q = a % q)).filter Nat.Prime,
          (Real.log k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I)) - pole x u / (q.totient : ℂ)‖ ≤
        D * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by
  obtain ⟨D, hD, hbound⟩ := block hGRH
  refine ⟨24 + D, by positivity, ?_⟩
  intro q a X x u hq ha hX hXx hx hqX hu
  have hX' : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx' : 2 ≤ (x : ℝ) := by exact_mod_cast hX.trans hXx
  have hx4 : (x : ℝ) ≤ 4 * X := by
    have h' : (x : ℝ) ≤ 2 * (X : ℝ) + 2 := by exact_mod_cast hx
    linarith
  have hsqrt : Real.sqrt x ≤ 2 * Real.sqrt X := by
    refine (Real.sqrt_le_sqrt hx4).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog : Real.log x ≤ 3 * Real.log X := by
    have hxb : (x : ℝ) ≤ (X : ℝ)^3 := hx4.trans (by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith) hxb
  have hhalf : 1 / 2 ≤ Real.log X := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    exact (by linarith : 1 / 2 ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hX')
  have hcost : 2 * Real.sqrt x * Real.log x ≤ 24 * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by
    calc
      _ ≤ 2 * (2 * Real.sqrt X) * (3 * Real.log X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hlog
          (Real.log_nonneg (by linarith)) (by positivity)
      _ = 12 * Real.sqrt X * Real.log X := by ring
      _ ≤ 12 * Real.sqrt X * (2 * Real.log X ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
    ((primePowerCost q a x u (by omega)).trans hcost)
      (hbound q a X x u hq ha hX hXx hx hqX hu)).trans_eq (by ring))

#print axioms progression
#print axioms block
#print axioms primeBlock

end RiemannResearch.Analysis.MellinProgressions
