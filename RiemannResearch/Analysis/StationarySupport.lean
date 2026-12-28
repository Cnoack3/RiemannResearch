import RiemannResearch.Analysis.SharpStationary
import RiemannResearch.Analysis.StationaryPrimeGap
import RiemannResearch.Analysis.StationaryTwinAnchors
import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.GrowingStationary
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Prime powers in stationary square–cube recovery

Source: the growing stationary recovery argument. Chebyshev's bound on
the proper-power contribution controls both its cardinality and all
harmonically weighted pairs involving at least one proper power.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.SharpStationary
open ZeroOrdinate TwinPowerTransfer StationaryTwinAnchors GrowingStationary

def support (X : ℕ) := (block X).filter (fun n => Λ n ≠ 0)

private def extra (X : ℕ) :=
  (block X).filter (fun n => Λ n ≠ 0 ∧ ¬ n.Prime)

theorem support_sub (X : ℕ) : support X ⊆ block X := filter_subset _ _

private theorem extra_sub (X : ℕ) : extra X ⊆ block X := filter_subset _ _

private theorem split_support (X : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ support X, f n = (∑ n ∈ starts X, f n) + ∑ n ∈ extra X, f n := by
  have hd : Disjoint (starts X) (extra X) := by
    refine disjoint_left.mpr fun n hp hq => ?_
    exact (mem_filter.mp hq).2.2 (mem_filter.mp hp).2
  have he : support X = starts X ∪ extra X := by
    ext n
    by_cases hp : n.Prime
    · have hn : Λ n ≠ 0 := by
        rw [vonMangoldt_apply_prime hp]
        exact (Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < n)).ne'
      simp [support, starts, extra, hp, hn]
    · simp [support, starts, extra, hp]
  rw [he, sum_union hd]

private theorem extra_weight (X : ℕ) :
    ((extra X).card : ℝ) * Real.log 2 ≤
      Chebyshev.psi (2 * X : ℕ) - Chebyshev.theta (2 * X : ℕ) := by
  rw [Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter, ← sum_sub_distrib]
  let f (n : ℕ) : ℝ := Λ n - if n.Prime then Real.log n else 0
  calc
    _ = ∑ _n ∈ extra X, Real.log 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ extra X, f n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hz, hp⟩ := (mem_filter.mp hn).2
      dsimp only [f]
      rw [if_neg hp, sub_zero]
      obtain ⟨p, r, hp', hr, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hz)
      rw [vonMangoldt_apply_pow hr.ne', vonMangoldt_apply_prime hp']
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hp'.two_le)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn
        have hb := mem_Ioc.mp (extra_sub X hn)
        exact mem_Ioc.mpr ⟨(Nat.zero_le X).trans_lt hb.1, hb.2⟩
      · intro n _ _
        by_cases hp : n.Prime
        · simp [f, hp, vonMangoldt_apply_prime hp]
        · simp [f, hp, vonMangoldt_nonneg]

private theorem sqrt_log_sq {X : ℕ} (hx : 3 ≤ X) :
    Real.sqrt (X : ℝ) * (L X)^2 ≤ 16 * X := by
  have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl := log_one hx
  let t := Real.sqrt (Real.sqrt (X : ℝ))
  have ht : t^2 = Real.sqrt (X : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have he : t^4 = (X : ℝ) := by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, ht, Real.sq_sqrt hx0.le]
  have hu : L X ≤ 4 * t := by
    have hlog := congrArg Real.log he
    rw [Real.log_pow] at hlog
    norm_num at hlog
    unfold L
    linarith [Real.log_le_self (show 0 ≤ t from Real.sqrt_nonneg _)]
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ L X) hu 2
  calc
    _ ≤ Real.sqrt (X : ℝ) * (4 * t)^2 :=
      mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    _ = 16 * (Real.sqrt (X:ℝ))^2 := by rw [mul_pow, ht]; ring
    _ = _ := by rw [Real.sq_sqrt hx0.le]

private theorem extra_budget :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X : ℕ, 3 ≤ X →
      ((extra X).card:ℝ) * L X ≤ D * scale X := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  let D := 2 * |C| / Real.log 2
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D * 16, by positivity,?_⟩
  intro X hx
  have hl := log_one hx
  have hs : Real.sqrt (↑(2 * X:ℕ) : ℝ) ≤ 2 * Real.sqrt (X:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    push_cast
    have hnn : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hnn]⟩
  have hcard : ((extra X).card:ℝ) ≤ D * Real.sqrt X := by
    rw [show D * Real.sqrt X = |C| * (2 * Real.sqrt X) / Real.log 2 by unfold D; ring,
      le_div_iff₀ hlog]
    exact (extra_weight X).trans ((hC _).trans
      (mul_le_mul (le_abs_self _) hs (Real.sqrt_nonneg _) (abs_nonneg _)))
  apply le_of_mul_le_mul_right _ (show 0 < L X by linarith)
  calc
    _ = ((extra X).card:ℝ) * (L X)^2 := by ring
    _ ≤ D * Real.sqrt X * (L X)^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = D * (Real.sqrt X * (L X)^2) := mul_assoc _ _ _
    _ ≤ D * (16 * X) := mul_le_mul_of_nonneg_left (sqrt_log_sq hx) hd
    _ = _ := by rw [mul_assoc (D * 16), scale_mul hx]; ring

private theorem inj_reciprocal {X : ℕ} {s : Finset ℕ} (f : ℕ → ℕ)
    (hf : ∀ m ∈ s, f m ≤ X) (hi : Set.InjOn f (↑s : Set ℕ)) :
    (∑ m ∈ s, 1 / (f m : ℝ)) ≤ 1 + Real.log X := by
  have hs : s.image f ⊆ Icc 0 X := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨Nat.zero_le _, hf m hm⟩
  have he : Icc 0 X = insert 0 (Icc 1 X) := by ext i; simp only [mem_Icc, mem_insert]; omega
  calc
    _ = ∑ j ∈ s.image f, 1 / (j:ℝ) := by rw [sum_image hi]
    _ ≤ ∑ j ∈ Icc 0 X, 1 / (j:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = (harmonic X:ℝ) := by
      rw [he, sum_insert (by simp)]
      simp [harmonic_eq_sum_Icc, one_div]
    _ ≤ _ := harmonic_le_one_add_log X

private def reciprocal (n m : ℕ) : ℝ := 1 / |(n:ℝ) - m|

private theorem row_reciprocal {X : ℕ} (hx : 3 ≤ X) {s : Finset ℕ}
    (hs : s ⊆ block X) {n : ℕ} (hn : n ∈ block X) :
    (∑ m ∈ s, reciprocal n m) ≤ 4 * L X := by
  have hn' := mem_Ioc.mp hn
  let A := s.filter (fun m => m < n)
  let B := s.filter (fun m => ¬m < n)
  have hA : (∑ m ∈ A, reciprocal n m) ≤ 1 + Real.log X := by
    calc
      _ = ∑ m ∈ A, 1 / ((n - m:ℕ):ℝ) := by
        refine sum_congr rfl fun m hm => ?_
        have hmn := (mem_filter.mp hm).2
        rw [reciprocal, Nat.cast_sub hmn.le, abs_of_nonneg
          (sub_nonneg.mpr (by exact_mod_cast hmn.le : (m:ℝ) ≤ n))]
      _ ≤ _ := by
        refine inj_reciprocal (fun m => n - m) ?_ ?_
        · intro m hm
          have ht := mem_Ioc.mp (hs (mem_filter.mp hm).1)
          omega
        · intro a ha b hb he
          have h₁ := (mem_filter.mp ha).2
          have h₂ := (mem_filter.mp hb).2
          dsimp only at he
          omega
  have hB : (∑ m ∈ B, reciprocal n m) ≤ 1 + Real.log X := by
    calc
      _ = ∑ m ∈ B, 1 / ((m - n:ℕ):ℝ) := by
        refine sum_congr rfl fun m hm => ?_
        have hnm := le_of_not_gt (mem_filter.mp hm).2
        rw [reciprocal, abs_sub_comm, Nat.cast_sub hnm, abs_of_nonneg
          (sub_nonneg.mpr (by exact_mod_cast hnm : (n:ℝ) ≤ m))]
      _ ≤ _ := by
        refine inj_reciprocal (fun m => m - n) ?_ ?_
        · intro m hm
          have ht := mem_Ioc.mp (hs (mem_filter.mp hm).1)
          omega
        · intro a ha b hb he
          have h₁ := (mem_filter.mp ha).2
          have h₂ := (mem_filter.mp hb).2
          dsimp only at he
          omega
  have he : (∑ m ∈ A, reciprocal n m) + (∑ m ∈ B, reciprocal n m) =
      ∑ m ∈ s, reciprocal n m :=
    sum_filter_add_sum_filter_not s (fun m => m < n) (reciprocal n)
  rw [← he]
  refine (add_le_add hA hB).trans ?_
  change 1 + L X + (1 + L X) ≤ 4 * L X
  linarith [log_one hx]

private theorem extra_pairs {X : ℕ} (hx : 3 ≤ X) {s : Finset ℕ}
    (hs : s ⊆ block X) :
    (∑ n ∈ extra X, ∑ m ∈ s, reciprocal n m) ≤ 4 * (((extra X).card:ℝ) * L X) := by
  calc
    _ ≤ ∑ _n ∈ extra X, 4 * L X := sum_le_sum fun _ hn =>
      row_reciprocal hx hs (extra_sub X hn)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Uniform cardinality and reciprocal-gap estimates for the entire
Mangoldt support, including pairs containing a proper prime power. -/
theorem support_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ((support X).card:ℝ) ≤ K * scale X ∧
      (∑ n ∈ support X, ∑ m ∈ support X, 1 / |(n:ℝ) - m|) ≤ K * scale X := by
  obtain ⟨C, hC, hg⟩ := StationaryPrimeGap.prime_gap
  obtain ⟨D, hD, he⟩ := extra_budget
  have hp := P_pos
  refine ⟨P + C + 8 * D, by positivity,?_⟩
  filter_upwards [hg, eventually_ge_atTop (3:ℕ)] with X hX hx
  have hd := he X hx
  have hs := scale_pos hx
  have hD' := mul_nonneg hD hs.le
  have hC' := mul_nonneg hC.le hs.le
  have hP' := mul_nonneg hp.le hs.le
  constructor
  · have hc := split_support X (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hc
    have ha := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (extra X).card) (log_one hx)
    linarith only [hc, ha, hd, hC', hD', starts_card hx]
  · have hg' : (∑ n ∈ starts X, ∑ m ∈ starts X, reciprocal n m) ≤ C * scale X := by
      unfold scale L
      rw [← mul_div_assoc]
      exact hX
    have hs' : (∑ n ∈ starts X, ∑ m ∈ extra X, reciprocal n m) =
        ∑ n ∈ extra X, ∑ m ∈ starts X, reciprocal n m := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
      rw [reciprocal, reciprocal, abs_sub_comm]
    change (∑ n ∈ support X, ∑ m ∈ support X, reciprocal n m) ≤ _
    rw [split_support X (fun n => ∑ m ∈ support X, reciprocal n m)]
    have hsplit : (∑ n ∈ starts X, ∑ m ∈ support X, reciprocal n m) =
        (∑ n ∈ starts X, ∑ m ∈ starts X, reciprocal n m) +
        ∑ n ∈ extra X, ∑ m ∈ starts X, reciprocal n m := by
      rw [← hs', ← sum_add_distrib]
      exact sum_congr rfl fun n _ => split_support X (reciprocal n)
    rw [hsplit]
    linarith only [hg', extra_pairs hx (support_sub X),
      extra_pairs hx (show starts X ⊆ block X from filter_subset _ _), hd, hP']

/-- The full gate normalized by the first logarithm absorbs both amplitudes. -/
theorem countGate_coeff_le {X n m : ℕ} (hx : 3 ≤ X)
    (hn : n ∈ block X) (hm : m ∈ block X) (h : ℝ) :
    ‖SquareCubeMass.coeff (countGate X) h n m‖ ≤ 2 := by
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
  simp only [SquareCubeMass.coeff, norm_mul, phase_norm, mul_one, SquareCubeMass.amp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_assoc]
  refine (mul_le_mul (gate_size hx hn m) ha (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end RiemannResearch.Analysis.SharpStationary
