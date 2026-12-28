import RiemannResearch.Analysis.PrimePowerLandauContour
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.StationaryTwinAnchors
import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.FiniteHarmonicBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Growing dyadic blocks of stationary zeta anchors

Source: user-provided separated-frequency argument for the two translated
arms and the square–cube measure. The contour input is the exact single
kernel decomposition of PrimePowerLandauContour. Only the passage from
centered zeros to ordinates uses RH. No cofinal positivity is asserted.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.GrowingStationary
open ActualZeroOrdinate ZeroOrdinate TwinPowerTransfer CalibratedTwins

/-- Only the k = 2 kernel can approach resonance anywhere on 1 < x < 2. -/
theorem other_gap {u : ℝ} (hu : u ≤ Real.log 2) (k : ℕ)
    (hk : k ≠ 2) (hΛ : mangoldtSquareCoeff k ≠ 0) :
    Real.log 3 - Real.log 2 ≤ |u - Real.log k| := by
  have h3 : 3 ≤ k := by
    have h0 : k ≠ 0 := fun h => hΛ (by simp [h])
    have h1 : k ≠ 1 := fun h => hΛ (by simp [h])
    omega
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
    (show (3 : ℝ) ≤ k by exact_mod_cast h3)
  linarith [neg_le_abs (u - Real.log (k : ℝ))]

/-- Endpoint-independent bound for the one retained kernel. -/
theorem two_kernel (A B : ℝ) {x : ℝ} (hx : 1 < x) (hx' : x < 2) :
    ‖finitePhaseKernel A B (Real.log x - Real.log 2)‖ ≤ 4 / (2 - x) := by
  have hp : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  have hneg : Real.log x - Real.log 2 < 0 := by linarith
  refine (norm_finitePhaseKernel_le hneg.ne A B).trans ?_
  rw [abs_of_neg hneg, div_le_div_iff₀ (neg_pos.mpr hneg) (sub_pos.mpr hx')]
  linarith

/-- Uniform centered bound down to the zero frequency and up to log 2.
The three terms come from the horizontal sides and endpoints, the left
side, and the isolated right-side kernel, respectively. -/
theorem separated_landau :
    ∃ C : ℝ, 0 < C ∧ ∀ T x : ℝ, 9 ≤ T → 1 < x → x < 2 →
      ‖landauSum T (Real.log x)‖ ≤ C * ((Real.log (T + 3)) ^ 2 +
        (1 + 1 / Real.log x) * Real.log (T + 3) + 1 / (2 - x)) := by
  have hg : 0 < Real.log 3 - Real.log 2 :=
    sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  obtain ⟨C, hC, hc⟩ := exists_isolated_landau_bound_left_cost (b := Real.log 2) hg
  let J := 9 + 2 * ∑' k, mangoldtSquareCoeff k
  let E := Real.exp (3 * Real.log 2 / 2) / (2 * Real.pi)
  let D := E * mangoldtSquareCoeff 2 * 4
  have hJ : 0 ≤ J := by
    have hs : 0 ≤ ∑' k, mangoldtSquareCoeff k := tsum_nonneg mangoldtSquareCoeff_nonneg
    dsimp [J]
    positivity
  have hD : 0 ≤ D := by
    have h := mangoldtSquareCoeff_nonneg 2
    dsimp [D, E]
    positivity
  refine ⟨C + J + D, by positivity, ?_⟩
  intro T x hT hx hx'
  have hx0 : 0 < x := by linarith
  have hu := Real.log_pos hx
  have hb := Real.log_le_log hx0 hx'.le
  have hL := Real.log_nonneg (show 1 ≤ T + 3 by linarith)
  have hd := sub_pos.mpr hx'
  have hk : ‖primePowerLandauKernel 2 0 T (Real.log x)‖ ≤ D * (1 / (2 - x)) := by
    rw [primePowerLandauKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mangoldtSquareCoeff_nonneg _), Nat.cast_ofNat]
    have he : Real.exp (3 * Real.log x / 2) / (2 * Real.pi) ≤ E :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have he0 : 0 ≤ E := by unfold E; positivity
    calc
      _ ≤ E * (mangoldtSquareCoeff 2 * (4 / (2 - x))) :=
        mul_le_mul he (mul_le_mul_of_nonneg_left (two_kernel 0 T hx hx')
          (mangoldtSquareCoeff_nonneg 2))
          (mul_nonneg (mangoldtSquareCoeff_nonneg _) (norm_nonneg _)) he0
      _ = _ := by unfold D; ring
  have hm := hc T (Real.log x) 2 hT hu hb (other_gap hb)
  calc
    _ ≤ ‖landauSum T (Real.log x) + primePowerLandauKernel 2 0 T (Real.log x)‖ +
        ‖primePowerLandauKernel 2 0 T (Real.log x)‖ := by
          simpa only [add_sub_cancel_right] using norm_sub_le
            (landauSum T (Real.log x) + primePowerLandauKernel 2 0 T (Real.log x))
            (primePowerLandauKernel 2 0 T (Real.log x))
    _ ≤ _ := add_le_add hm hk
    _ = C * (Real.log (T + 3)) ^ 2 + J * ((1 + 1 / Real.log x) * Real.log (T + 3)) +
        D * (1 / (2 - x)) := by unfold J; ring
    _ ≤ _ := by
      rw [mul_add (C + J + D), mul_add (C + J + D)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Nondiagonal part of the normalized empirical Gram matrix when N(T)>0. -/
def err (T : ℝ) (n m : ℕ) : ℂ :=
  ordinateSum T (Real.log n - Real.log m) / (Ncount 0 T : ℂ) - (if n = m then 1 else 0)

theorem err_diag {T : ℝ} (hN : 0 < Ncount 0 T) (n : ℕ) : err T n n = 0 := by
  have h : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [err, h]

theorem err_symm (T : ℝ) (n m : ℕ) : ‖err T n m‖ = ‖err T m n‖ := by
  by_cases he : n = m
  · rw [he]
  simp only [err, if_neg he, if_neg (Ne.symm he), sub_zero, norm_div]
  rw [← neg_sub (Real.log m) (Real.log n), ordinateSum_neg, norm_star]

private theorem ordered_budget {n m X L : ℝ}
    (hm : 0 < m) (hmn : m < n) (hn : n ≤ 2 * X) (h2 : n < 2 * m) (hL : 1 ≤ L) :
    L ^ 2 + (1 + 1 / Real.log (n / m)) * L + 1 / (2 - n / m) ≤
      2 * (L + X * (1 / (n - m) + 1 / (2 * m - n))) * L := by
  have hn0 := hm.trans hmn
  have ha := sub_pos.mpr hmn
  have hb := sub_pos.mpr h2
  have hx : 0 < X := by linarith
  have hl : 0 ≤ L := by linarith
  have hlog : (n - m) / n ≤ Real.log (n / m) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm hn0)
    rw [Real.log_div hm.ne' hn0.ne'] at h
    rw [Real.log_div hn0.ne' hm.ne', sub_div, div_self hn0.ne']
    linarith
  have hgap : 1 / Real.log (n / m) ≤ 2 * X * (1 / (n - m)) := by
    calc
      _ ≤ 1 / ((n - m) / n) := one_div_le_one_div_of_le (by positivity) hlog
      _ = n * (1 / (n - m)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
  have hcorner : 1 / (2 - n / m) ≤ 2 * X * (1 / (2 * m - n)) * L := by
    calc
      _ = m * (1 / (2 * m - n)) := by
        rw [show 2 - n / m = (2 * m - n) / m by field_simp]
        field_simp
      _ ≤ 2 * X * (1 / (2 * m - n)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
  have hsq : L ≤ L ^ 2 := by nlinarith
  linarith only [hsq, hcorner, mul_le_mul_of_nonneg_right hgap hl]

private theorem reciprocal_row {X : ℕ} {s : Finset ℕ} (g : ℕ → ℕ)
    (hg : ∀ m ∈ s, 1 ≤ g m ∧ g m ≤ X)
    (hi : ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b) :
    (∑ m ∈ s, 1 / (g m : ℝ)) ≤ 1 + Real.log X := by
  let f : ℕ → ℕ := fun m => g m - 1
  have hi' : Set.InjOn f (↑s : Set ℕ) := by
    intro a ha b hb he
    apply hi a ha b hb
    have h₁ := hg a ha
    have h₂ := hg b hb
    dsimp [f] at he
    omega
  have hs : s.image f ⊆ Finset.range X := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    have h := hg m hm
    rw [Finset.mem_range]
    dsimp [f]
    omega
  calc
    _ = ∑ j ∈ s.image f, 1 / ((j : ℝ) + 1) := by
      rw [Finset.sum_image hi']
      refine Finset.sum_congr rfl fun m hm => ?_
      have he : ((f m : ℝ) + 1) = (g m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (hg m hm).1
      rw [he]
    _ ≤ ∑ j ∈ Finset.range X, 1 / ((j : ℝ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)
    _ = (harmonic X : ℝ) := (harmonic_cast_range X).symm
    _ ≤ _ := harmonic_le_one_add_log X

private theorem one_sided_row {X n : ℕ} {T K L : ℝ}
    (hK : 0 ≤ K) (hL : 1 ≤ L) {s : Finset ℕ} (hs : s ⊆ block X)
    (g : ℕ → ℕ) (hg : ∀ m ∈ s, 1 ≤ g m ∧ g m ≤ X)
    (hi : ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b)
    (hb : ∀ m ∈ s, ‖err T n m‖ ≤ K * (L + (X : ℝ) *
      (1 / (g m : ℝ) + 1 / ((X + 1 - g m : ℕ) : ℝ)))) :
    ∑ m ∈ s, ‖err T n m‖ ≤ K * ((X : ℝ) * L +
      X * ((1 + Real.log X) + (1 + Real.log X))) := by
  have hg' : ∀ m ∈ s, 1 ≤ X + 1 - g m ∧ X + 1 - g m ≤ X := by
    intro m hm
    have h := hg m hm
    omega
  have hi' : ∀ a ∈ s, ∀ b ∈ s, X + 1 - g a = X + 1 - g b → a = b := by
    intro a ha b hb he
    apply hi a ha b hb
    have h₁ := hg a ha
    have h₂ := hg b hb
    omega
  have hcard : (s.card : ℝ) ≤ X := by
    have h := Finset.card_le_card hs
    rw [block, Nat.card_Ioc] at h
    exact_mod_cast (show s.card ≤ X by omega)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hcard (by linarith : 0 ≤ L))
    (mul_le_mul_of_nonneg_left (add_le_add (reciprocal_row g hg hi)
      (reciprocal_row (fun m => X + 1 - g m) hg' hi')) (Nat.cast_nonneg X))) hK

theorem row_bound {X : ℕ} {T K L : ℝ} (hX : 3 ≤ X) (hN : 0 < Ncount 0 T)
    (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hp : ∀ n ∈ block X, ∀ m ∈ block X, m < n →
      ‖err T n m‖ ≤ K * (L + (X : ℝ) * (1 / ((n : ℝ) - m) + 1 / (2 * (m : ℝ) - n))))
    (n : ℕ) (hn : n ∈ block X) :
    ∑ m ∈ block X, ‖err T n m‖ ≤ 8 * K * X * (L + Real.log X) := by
  have hordered (a b : ℕ) (ha : a ∈ block X) (hb : b ∈ block X) (hba : b < a) :
      ‖err T a b‖ ≤ K * (L + (X : ℝ) *
        (1 / ((a - b : ℕ) : ℝ) + 1 / ((X + 1 - (a - b) : ℕ) : ℝ))) := by
    have hb' := Finset.mem_Ioc.mp hb
    have ha' := Finset.mem_Ioc.mp ha
    have hden : ((X + 1 - (a - b) : ℕ) : ℝ) ≤ 2 * (b : ℝ) - a := by
      rw [Nat.cast_sub (show a - b ≤ X + 1 by omega), Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hba.le]
      have hbr : (X : ℝ) + 1 ≤ b := by exact_mod_cast (show X + 1 ≤ b by omega)
      linarith
    refine (hp a ha b hb hba).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
        (Nat.cast_nonneg X))) hK)
    · rw [Nat.cast_sub hba.le]
    · exact one_div_le_one_div_of_le
        (by exact_mod_cast (show 0 < X + 1 - (a - b) by omega)) hden
  let A := (block X).filter fun m => m < n
  let B := (block X).filter fun m => n < m
  have hA : A ⊆ block X := Finset.filter_subset _ _
  have hB : B ⊆ block X := Finset.filter_subset _ _
  have hdis : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun m ha hb => ?_
    exact lt_asymm (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have he : (∑ m ∈ A ∪ B, ‖err T n m‖) = ∑ m ∈ block X, ‖err T n m‖ := by
    refine Finset.sum_subset (Finset.union_subset hA hB) fun m hm hc => ?_
    have heq : m = n := by
      by_contra h
      apply hc
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hm, hlt⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hm, hgt⟩))
    rw [heq, err_diag hN, norm_zero]
  have hn' := Finset.mem_Ioc.mp hn
  have ha : ∑ m ∈ A, ‖err T n m‖ ≤ K * ((X : ℝ) * L +
      X * ((1 + Real.log X) + (1 + Real.log X))) := by
    apply one_sided_row hK hL hA (fun m => n - m)
    · intro m hm
      have h₁ := Finset.mem_Ioc.mp (hA hm)
      have h₂ := (Finset.mem_filter.mp hm).2
      omega
    · intro a ha b hb heq
      have h₁ := (Finset.mem_filter.mp ha).2
      have h₂ := (Finset.mem_filter.mp hb).2
      omega
    · intro m hm
      exact hordered n m hn (hA hm) (Finset.mem_filter.mp hm).2
  have hb : ∑ m ∈ B, ‖err T n m‖ ≤ K * ((X : ℝ) * L +
      X * ((1 + Real.log X) + (1 + Real.log X))) := by
    apply one_sided_row hK hL hB (fun m => m - n)
    · intro m hm
      have h₁ := Finset.mem_Ioc.mp (hB hm)
      have h₂ := (Finset.mem_filter.mp hm).2
      omega
    · intro a ha b hb heq
      have h₁ := (Finset.mem_filter.mp ha).2
      have h₂ := (Finset.mem_filter.mp hb).2
      omega
    · intro m hm
      rw [err_symm]
      exact hordered m n (hB hm) hn (Finset.mem_filter.mp hm).2
  rw [← he, Finset.sum_union hdis]
  refine (add_le_add ha hb).trans ?_
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
  have h := mul_le_mul_of_nonneg_left
    (show 2 * L + 4 + 4 * Real.log X ≤ 8 * (L + Real.log X) by linarith)
    (mul_nonneg hK (Nat.cast_nonneg (α := ℝ) X))
  linarith only [h]

theorem ordinate_eq (rh : RiemannHypothesis) (T u : ℝ) :
    ordinateSum T u = landauSum T u := by
  rw [landauSum_eq_cosh]
  unfold ordinateSum ActualZeroOrdinate.sum
  refine sum_congr rfl fun ρ hρ => ?_
  obtain ⟨hz, hpos, _⟩ := mem_cutoff.mp hρ
  have he : ρ.re = 1 / 2 := by
    apply rh ρ hz.1
    · rintro ⟨j, hj⟩
      rw [hj] at hpos
      simp at hpos
    · intro he
      rw [he] at hpos
      simp at hpos
  simp [he]

/-- The constant and first admissible height are independent of the block. -/
theorem uniform_rows (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, 0 < Ncount 0 T ∧
      ∀ X : ℕ, 3 ≤ X → ∀ n ∈ block X,
        ∑ m ∈ block X, ‖err T n m‖ ≤ K * X * (Real.log (T + 3) + Real.log X) / T := by
  obtain ⟨C, hC, hc⟩ := separated_landau
  obtain ⟨c, hc0, hcount⟩ := exists_count_normalization
  refine ⟨8 * (4 * C / c), by positivity, ?_⟩
  filter_upwards [hcount, eventually_count_pos, eventually_ge_atTop (9 : ℝ)] with T ht hN hT
  have ht0 : 0 < T := by linarith
  let L := Real.log (T + 3)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hL0 : 0 < L := by linarith
  have hcount' : (c / 2) * T * L ≤ (Ncount 0 T : ℝ) := by
    have he := Real.log_le_log (by positivity : 0 < T + 3)
      (show T + 3 ≤ T * T by nlinarith)
    rw [Real.log_mul ht0.ne' ht0.ne'] at he
    refine le_trans ?_ ht
    have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ c * T)
    dsimp [L]
    linarith only [h]
  refine ⟨hN, ?_⟩
  intro X hX n hn
  have hp (a : ℕ) (ha : a ∈ block X) (b : ℕ) (hb : b ∈ block X) (hba : b < a) :
      ‖err T a b‖ ≤
        (4 * C / c / T) * (L + (X : ℝ) * (1 / ((a : ℝ) - b) + 1 / (2 * (b : ℝ) - a))) := by
    have ha' := mem_Ioc.mp ha
    have hb' := mem_Ioc.mp hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hab : (b : ℝ) < a := by exact_mod_cast hba
    have ha2 : (a : ℝ) < 2 * b := by exact_mod_cast (show a < 2 * b by omega)
    have hax : (a : ℝ) ≤ 2 * X := by exact_mod_cast ha'.2
    have h1 : (1 : ℝ) < a / (b : ℝ) := (lt_div_iff₀ hb0).mpr (by simpa using hab)
    have h2 := (div_lt_iff₀ hb0).mpr ha2
    rw [err, if_neg hba.ne', sub_zero, norm_div, Complex.norm_natCast,
      ← Real.log_div ha0.ne' hb0.ne', ordinate_eq rh]
    refine (div_le_div_of_nonneg_right ((hc T _ hT h1 h2).trans
      (mul_le_mul_of_nonneg_left (ordered_budget hb0 hab hax ha2 hL) hC.le))
        (Nat.cast_nonneg _)).trans ?_
    have hA := sub_pos.mpr hab
    have hB := sub_pos.mpr ha2
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hcount').trans ?_
    exact le_of_eq (by field_simp; ring)
  refine (row_bound hX hN (by positivity) hL hp n hn).trans ?_
  dsimp [L]
  exact le_of_eq (by ring)

section Stationary
open StationaryTwinAnchors

theorem stationary_error_expansion {X : ℕ} (hx : 3 ≤ X) (h T : ℝ) :
    measured X h T - modes X h =
      ∑ n ∈ row X, ∑ m ∈ starts X, phase (Real.log n) h * err T n m := by
  have he : modes X h = ∑ n ∈ row X, ∑ m ∈ starts X,
      phase (Real.log n) h * (if n = m then (1 : ℂ) else 0) := by
    unfold modes
    rw [show row X ∩ starts X = (row X).filter (fun n => n ∈ starts X) by
          ext; simp, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp
  rw [StationaryTwinAnchors.expansion hx, he]
  simp only [err, mul_sub, sum_sub_distrib]

theorem stationary_le {X : ℕ} (hx : 3 ≤ X) (h : ℝ) {T R : ℝ}
    (hr : ∀ n ∈ block X, ∑ m ∈ block X, ‖err T n m‖ ≤ R) :
    ‖measured X h T - modes X h‖ ≤ (row X).card * R := by
  rw [stationary_error_expansion hx]
  refine (_root_.norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ row X, R := by
      refine sum_le_sum fun n hn => (_root_.norm_sum_le _ _).trans ?_
      simp only [norm_mul, phase_norm, one_mul]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans
        (hr n (mem_filter.mp hn).1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem modes_zero (X : ℕ) : modes X 0 = (TwinDelta.delta X : ℂ) := by
  have hs : row X ∩ starts X = (block X).filter (fun n => n.Prime ∧ (n + 2).Prime) := by
    ext n
    simp [row, starts]
    tauto
  simp [modes, hs, TwinDelta.delta, count, phase]
end Stationary

section Mixed
open SquareCubeMass ArithmeticFunction
open scoped ArithmeticFunction

/-- The error is the Fourier transform of a finite complex measure on the block. -/
theorem mixed_error_expansion (X : ℕ) (w : ℕ → ℕ → ℂ) (h T : ℝ) :
    sample X w h T - SquareCubeMass.spectrum X w h =
      ∑ n ∈ block X, ∑ m ∈ block X, coeff w h n m * err T n m := by
  have hd : SquareCubeMass.spectrum X w h = ∑ n ∈ block X, ∑ m ∈ block X,
      coeff w h n m * (if n = m then (1 : ℂ) else 0) := by
    unfold SquareCubeMass.spectrum
    refine sum_congr rfl fun n hn => ?_
    rw [sum_eq_single_of_mem n hn]
    · have ha : amp n * amp n = (Λ n : ℂ) := by
        unfold amp
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt vonMangoldt_nonneg]
      simp only [coeff, if_true, mul_one]
      rw [mul_assoc (w _ _) (amp n), ha]
    · intro m _ hmn
      rw [if_neg (Ne.symm hmn), mul_zero]
  rw [SquareCubeMass.expansion, hd]
  simp only [err, mul_sub, sum_sub_distrib]

/-- A bound on the sum of the absolute errors at individual frequencies.
The off-diagonal envelope may depend on the block, with no condition on the diagonal. -/
theorem mixed_tv_le {X : ℕ} {w : ℕ → ℕ → ℂ} (h : ℝ) {T W R : ℝ}
    (hW : 0 ≤ W) (hw : ∀ n ∈ block X, ∀ m ∈ block X, n ≠ m → ‖w (n ^ 3) (m ^ 2)‖ ≤ W)
    (hr : ∀ n ∈ block X, ∑ m ∈ block X, ‖err T n m‖ ≤ R)
    (hN : 0 < Ncount 0 T) :
    (∑ n ∈ block X, ‖∑ m ∈ block X, coeff w h n m * err T n m‖) ≤
      W * (∑ n ∈ block X, Λ n) * R := by
  let f (n m : ℕ) := W * Λ n * ‖err T n m‖
  have hf : (∑ n ∈ block X, ∑ m ∈ block X, f n m) ≤ W * (∑ n ∈ block X, Λ n) * R := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun n hn => ?_
    unfold f
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hr n hn) (mul_nonneg hW vonMangoldt_nonneg)
  have hs : (∑ n ∈ block X, ∑ m ∈ block X, f m n) =
      ∑ n ∈ block X, ∑ m ∈ block X, f n m := Finset.sum_comm
  calc
    _ ≤ ∑ n ∈ block X, ∑ m ∈ block X, (f n m + f m n) / 2 := by
      refine sum_le_sum fun n hn => (_root_.norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      by_cases he : n = m
      · subst m
        have hnz : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        simp [f, err, ordinateSum_zero, hnz]
      have ham : Real.sqrt (Λ n) * Real.sqrt (Λ m) ≤ (Λ n + Λ m) / 2 := by
        nlinarith [sq_nonneg (Real.sqrt (Λ n) - Real.sqrt (Λ m)),
          Real.sq_sqrt (show 0 ≤ Λ n from vonMangoldt_nonneg),
          Real.sq_sqrt (show 0 ≤ Λ m from vonMangoldt_nonneg)]
      simp only [coeff, norm_mul, phase_norm, mul_one, amp, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ = ‖w (n ^ 3) (m ^ 2)‖ * (Real.sqrt (Λ n) * Real.sqrt (Λ m)) * ‖err T n m‖ := by ring
        _ ≤ W * ((Λ n + Λ m) / 2) * ‖err T n m‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hw n hn m hm he) ham (by positivity) hW) (norm_nonneg _)
        _ = _ := by
          unfold f
          rw [err_symm T m n]
          ring
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, hs]
      linarith

theorem mixed_error_le {X : ℕ} {w : ℕ → ℕ → ℂ} (h : ℝ) {T W R : ℝ}
    (hW : 0 ≤ W) (hw : ∀ n ∈ block X, ∀ m ∈ block X, n ≠ m → ‖w (n ^ 3) (m ^ 2)‖ ≤ W)
    (hr : ∀ n ∈ block X, ∑ m ∈ block X, ‖err T n m‖ ≤ R)
    (hN : 0 < Ncount 0 T) :
    ‖sample X w h T - SquareCubeMass.spectrum X w h‖ ≤ W * (∑ n ∈ block X, Λ n) * R := by
  rw [mixed_error_expansion]
  exact (_root_.norm_sum_le _ _).trans (mixed_tv_le h hW hw hr hN)

theorem block_mangoldt_le (X : ℕ) :
    (∑ n ∈ block X, Λ n) ≤ (Real.log 4 + 4) * (2 * (X : ℝ)) := by
  calc
    _ ≤ Chebyshev.psi (2 * X : ℕ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      exact mem_Ioc.mpr ⟨(Nat.zero_le X).trans_lt (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2⟩
    _ ≤ _ := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) (2 * X))

end Mixed

/-- Uniform error scale for the two measurements. -/
def cost (K : ℝ) (X : ℕ) (T : ℝ) : ℝ :=
  K * (X : ℝ) ^ 2 * (Real.log (T + 3) + Real.log X) / T

open StationaryTwinAnchors

theorem uniform_stationary (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℕ, 3 ≤ X → ∀ h : ℝ,
      ‖measured X h T - modes X h‖ ≤ cost K X T := by
  obtain ⟨K, hK, hr⟩ := uniform_rows rh
  refine ⟨K, hK, ?_⟩
  filter_upwards [hr, eventually_ge_atTop (9 : ℝ)] with T ht hT
  intro X hx h
  have hcard : ((row X).card : ℝ) ≤ X := by
    have hc := card_le_card (show row X ⊆ block X from filter_subset _ _)
    rw [block, Nat.card_Ioc] at hc
    exact_mod_cast (show (row X).card ≤ X by omega)
  have ht0 : 0 < T := by linarith
  have h1 := Real.log_nonneg (show 1 ≤ T + 3 by linarith)
  have h2 := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
  calc
    _ ≤ _ := stationary_le hx h (ht.2 X hx)
    _ ≤ X * (K * X * (Real.log (T + 3) + Real.log X) / T) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by unfold cost; ring

/-- Uniform total variation bound, allowing block-dependent gates. -/
theorem uniform_mixed (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℕ, 3 ≤ X →
      ∀ (w : ℕ → ℕ → ℂ) (W : ℝ), 0 ≤ W →
        (∀ n ∈ block X, ∀ m ∈ block X, n ≠ m → ‖w (n ^ 3) (m ^ 2)‖ ≤ W) →
        ∀ h : ℝ, (∑ n ∈ block X, ‖∑ m ∈ block X, SquareCubeMass.coeff w h n m * err T n m‖)
          ≤ W * cost K X T := by
  obtain ⟨K, hK, hr⟩ := uniform_rows rh
  have h4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  refine ⟨(Real.log 4 + 4) * 2 * K, by positivity, ?_⟩
  filter_upwards [hr, eventually_ge_atTop (9 : ℝ)] with T ht hT
  intro X hx w W hW hw h
  have ht0 : 0 < T := by linarith
  have h1 := Real.log_nonneg (show 1 ≤ T + 3 by linarith)
  have h2 := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
  calc
    _ ≤ _ := mixed_tv_le h hW hw (ht.2 X hx) ht.1
    _ ≤ W * ((Real.log 4 + 4) * (2 * (X : ℝ))) *
        (K * X * (Real.log (T + 3) + Real.log X) / T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (block_mangoldt_le X) hW)
        (by positivity)
    _ = _ := by unfold cost; ring

/-- One height recovers every block ending at or before 2Y. -/
def height (Y : ℕ) : ℝ := (Y : ℝ) ^ 2 * (Real.log Y) ^ 2

theorem height_tendsto : Tendsto height atTop atTop := by
  have hn : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  change Tendsto (fun Y : ℕ => (Y : ℝ) ^ 2 * (Real.log Y) ^ 2) atTop atTop
  simpa only [pow_two, Function.comp_def] using
    (hn.atTop_mul_atTop₀ hn).atTop_mul_atTop₀ (hl.atTop_mul_atTop₀ hl)

theorem cost_at_height {K : ℝ} (hK : 0 < K) {X Y : ℕ} (hx : 3 ≤ X) (hxy : X ≤ Y) :
    cost K X (height Y) ≤ 6 * K / Real.log Y := by
  have hx3 : (3 : ℝ) ≤ X := by exact_mod_cast hx
  have hxy' : (X : ℝ) ≤ Y := by exact_mod_cast hxy
  have hx0 : (0 : ℝ) < X := by linarith
  have hy3 : (3 : ℝ) ≤ Y := hx3.trans hxy'
  have hy0 : (0 : ℝ) < Y := by linarith
  have hL := Real.log_pos (show (1 : ℝ) < Y by linarith)
  have hT : 0 < height Y := by unfold height; positivity
  have hh : height Y + 3 ≤ (Y : ℝ) ^ 5 := by
    have hb : height Y ≤ (Y : ℝ) ^ 4 := by
      unfold height
      rw [show (Y : ℝ) ^ 4 = (Y : ℝ) ^ 2 * Y ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (Real.log_le_self hy0.le) 2)
        (sq_nonneg _)
    have h4 : (3 : ℝ) ≤ (Y : ℝ) ^ 4 := by
      exact hy3.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Y by linarith)
      (by positivity : 0 ≤ (Y : ℝ) ^ 4)
    linarith only [hb, h4, h]
  have ht := Real.log_le_log (by positivity : 0 < height Y + 3) hh
  rw [Real.log_pow] at ht
  norm_num at ht
  have hc : Real.log (height Y + 3) + Real.log X ≤ 6 * Real.log Y := by
    linarith [Real.log_le_log hx0 hxy']
  unfold cost
  calc
    _ ≤ K * (Y : ℝ) ^ 2 * (6 * Real.log Y) / height Y := by
      apply div_le_div_of_nonneg_right _ hT.le
      exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ K * (X : ℝ) ^ 2)).trans
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
    _ = _ := by unfold height; field_simp

theorem simultaneous (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 3 ≤ X → X ≤ Y → ∀ h : ℝ,
      ‖measured X h (height Y) - modes X h‖ ≤ K / Real.log Y := by
  obtain ⟨K, hK, hs⟩ := uniform_stationary rh
  refine ⟨6 * K, by positivity, ?_⟩
  filter_upwards [height_tendsto.eventually hs] with Y hY
  exact fun X hx hxy h => (hY X hx h).trans (cost_at_height hK hx hxy)

section CountGate
open SquareCubeMass ArithmeticFunction
open scoped ArithmeticFunction

/-- Remove the logarithmic mass of the full square–cube gate.
On the block the denominator is exactly the logarithm of the cube root. -/
def countGate (X a b : ℕ) : ℂ :=
  gate (full X) a b / ((max 1 (Real.log a / 3) : ℝ) : ℂ)

theorem countGate_norm_le_one (X a b : ℕ) : ‖countGate X a b‖ ≤ 1 := by
  have hd : 1 ≤ max 1 (Real.log a / 3) := le_max_left _ _
  have hp : 0 < max 1 (Real.log a / 3) := zero_lt_one.trans_le hd
  have hg : ‖gate (full X) a b‖ ≤ 1 := by
    unfold gate
    split <;> simp
  rw [countGate, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    div_le_iff₀ hp, one_mul]
  exact hg.trans hd

theorem countGate_diagonal {X n : ℕ} (hx : 3 ≤ X) (hn : n ∈ block X) :
    countGate X (n ^ 3) (n ^ 2) * (Λ n : ℂ) =
      if n.Prime ∧ (n + 2).Prime then (1 : ℂ) else 0 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hx.trans (mem_Ioc.mp hn).1.le
  have hl : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < n)).mpr
      (by linarith [Real.exp_one_lt_d9])
  have hnz : (Real.log n : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.log n ≠ 0 by linarith)
  have hlog : Real.log ((n ^ 3 : ℕ) : ℝ) / 3 = Real.log n := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [countGate, hlog, max_eq_right hl, gate]
  by_cases h : n.Prime ∧ (n + 2).Prime
  · rw [if_pos ((full_gate hx hn).mpr h), if_pos h, vonMangoldt_apply_prime h.1,
      div_mul_cancel₀ _ hnz]
  · rw [if_neg (mt (full_gate hx hn).mp h), if_neg h, zero_div, zero_mul]

theorem countGate_spectrum {X : ℕ} (hx : 3 ≤ X) (h : ℝ) :
    SquareCubeMass.spectrum X (countGate X) h = ∑ n ∈ twinsIn X, phase (Real.log n) h := by
  rw [SquareCubeMass.spectrum, twinsIn, Finset.sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rw [countGate_diagonal hx hn]
  split <;> simp

theorem countGate_at_zero {X : ℕ} (hx : 3 ≤ X) :
    SquareCubeMass.spectrum X (countGate X) 0 = (TwinDelta.delta X : ℂ) := by
  rw [countGate_spectrum hx]
  simp [twinsIn, TwinDelta.delta, count, phase]

end CountGate

theorem round_of_close {z : ℂ} {d : ℕ} (he : ‖z - (d : ℂ)‖ < 1 / 2) :
    round z.re = (d : ℤ) := by
  have ha := (Complex.abs_re_le_norm _).trans_lt he
  rw [Complex.sub_re, Complex.natCast_re] at ha
  rw [round_eq_iff, Set.mem_Ico]
  push_cast
  constructor <;> linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2]

theorem small_ratio (K : ℝ) :
    ∀ᶠ Y : ℕ in atTop, K / Real.log Y < 1 / 2 := by
  have ht : Tendsto (fun Y : ℕ => Real.log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (2 * K), ht.eventually_gt_atTop 0] with Y hY hy
  exact (div_lt_iff₀ hy).mpr (by linarith)

theorem simultaneous_round (rh : RiemannHypothesis) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 3 ≤ X → X ≤ Y →
      round (measured X 0 (height Y)).re = (TwinDelta.delta X : ℤ) := by
  obtain ⟨K, _, hs⟩ := simultaneous rh
  filter_upwards [hs, small_ratio K] with Y hY hy
  intro X hx hxy
  have h := (hY X hx hxy 0).trans_lt hy
  rw [modes_zero] at h
  exact round_of_close h

theorem mixed_round (rh : RiemannHypothesis) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 3 ≤ X → X ≤ Y →
      round (SquareCubeMass.sample X (countGate X) 0 (height Y)).re = (TwinDelta.delta X : ℤ) := by
  obtain ⟨K, hK, hs⟩ := uniform_mixed rh
  filter_upwards [height_tendsto.eventually hs, small_ratio (6 * K)] with Y hY hy
  intro X hx hxy
  have h := hY X hx (countGate X) 1 zero_le_one
    (fun n _ m _ _ => countGate_norm_le_one X (n ^ 3) (m ^ 2)) 0
  rw [one_mul] at h
  apply round_of_close
  rw [← countGate_at_zero hx, mixed_error_expansion]
  exact (_root_.norm_sum_le _ _).trans_lt (h.trans_lt ((cost_at_height hK hx hxy).trans_lt hy))

theorem all_blocks (rh : RiemannHypothesis) :
    ∃ Y₀ : ℕ, ∀ X : ℕ, 3 ≤ X →
      round (measured X 0 (height (max X Y₀))).re = (TwinDelta.delta X : ℤ) ∧
      round (SquareCubeMass.sample X (countGate X) 0 (height (max X Y₀))).re =
        (TwinDelta.delta X : ℤ) := by
  obtain ⟨Y₀, hy⟩ := eventually_atTop.mp ((simultaneous_round rh).and (mixed_round rh))
  refine ⟨Y₀, fun X hx => ?_⟩
  obtain ⟨ha, hb⟩ := hy _ (le_max_right X Y₀)
  exact ⟨ha X hx (le_max_left X Y₀), hb X hx (le_max_left X Y₀)⟩

/-- info: 'RiemannResearch.Analysis.GrowingStationary.separated_landau' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separated_landau

/-- info: 'RiemannResearch.Analysis.GrowingStationary.uniform_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_rows

/-- info: 'RiemannResearch.Analysis.GrowingStationary.uniform_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_stationary

/-- info: 'RiemannResearch.Analysis.GrowingStationary.uniform_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_mixed

/-- info: 'RiemannResearch.Analysis.GrowingStationary.simultaneous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simultaneous

/-- info: 'RiemannResearch.Analysis.GrowingStationary.simultaneous_round' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simultaneous_round

/-- info: 'RiemannResearch.Analysis.GrowingStationary.mixed_round' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_round

/-- info: 'RiemannResearch.Analysis.GrowingStationary.all_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_blocks
end RiemannResearch.Analysis.GrowingStationary
