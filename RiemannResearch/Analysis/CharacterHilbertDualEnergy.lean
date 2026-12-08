import RiemannResearch.Analysis.CharacterFiniteDualEnergy
import RiemannResearch.Analysis.CharacterHilbertIndependence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dual energy in the actual character Hilbert space

The actual normalized character rows have step representatives.  The logarithmic
cell `(-log(n+2), -log(n+1)]` contributes exactly
`|f(n+1)|² / ((n+1)(n+2))` to the profile's squared L² norm.  Disjointness therefore
bounds every finite physical head by the norm of the actual Hilbert vector.

Combining this identity with the finite signed-jump estimate proves that the
normalized actual dual jumps are square summable, with energy at most fifteen
(and hence sixteen) times the physical Hilbert norm squared.  Character values
are retained exactly; no division by a character value occurs.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace RiemannResearch.ImprimitiveEuler.CharacterMobius
open WeightedMellin

/-- The logarithmic image of one physical integer cell.  The chosen endpoint
convention makes the natural floor exactly `n+1` throughout this set. -/
def physicalLogCell (n : ℕ) : Set ℝ :=
  Ioc (-Real.log ((n + 2 : ℕ) : ℝ)) (-Real.log ((n + 1 : ℕ) : ℝ))

private theorem physicalLogCell_endpoints (n : ℕ) :
    -Real.log ((n + 2 : ℕ) : ℝ) ≤ -Real.log ((n + 1 : ℕ) : ℝ) := by
  have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 1 < n + 2 by omega)
  exact (neg_lt_neg (Real.log_lt_log hp hlt)).le

theorem floor_exp_on_physicalLogCell (n : ℕ) {u : ℝ}
    (hu : u ∈ physicalLogCell n) : ⌊Real.exp (-u)⌋₊ = n + 1 := by
  have hp1 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hp2 : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
  change -Real.log ((n + 2 : ℕ) : ℝ) < u ∧
    u ≤ -Real.log ((n + 1 : ℕ) : ℝ) at hu
  have hlo : ((n + 1 : ℕ) : ℝ) ≤ Real.exp (-u) := by
    have h := Real.exp_le_exp.mpr
      (show Real.log ((n + 1 : ℕ) : ℝ) ≤ -u by linarith [hu.2])
    simpa only [Real.exp_log hp1] using h
  have hhi : Real.exp (-u) < ((n + 2 : ℕ) : ℝ) := by
    have h := Real.exp_lt_exp.mpr
      (show -u < Real.log ((n + 2 : ℕ) : ℝ) by linarith [hu.1])
    simpa only [Real.exp_log hp2] using h
  apply (Nat.floor_eq_iff (Real.exp_pos (-u)).le).mpr
  refine ⟨hlo, ?_⟩
  calc
    Real.exp (-u) < ((n + 2 : ℕ) : ℝ) := hhi
    _ = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

theorem physicalLogCell_pairwise_disjoint :
    Pairwise (fun i j => Disjoint (physicalLogCell i) (physicalLogCell j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hui huj
  have h : i + 1 = j + 1 :=
    (floor_exp_on_physicalLogCell i hui).symm.trans
      (floor_exp_on_physicalLogCell j huj)
  exact hij (Nat.add_right_cancel h)

/-- Exact physical mass of one cell, for any sequence of complex samples. -/
theorem physicalLogCell_integral (f : ℕ → ℂ) (n : ℕ) :
    (∫ u in physicalLogCell n, ‖profile (fun x => f ⌊x⌋₊) u‖ ^ 2) =
      ‖f (n + 1)‖ ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have he (u : ℝ) : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = ∫ u in physicalLogCell n, Real.exp u * ‖f (n + 1)‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      change ‖Real.exp (u / 2) • f ⌊Real.exp (-u)⌋₊‖ ^ 2 =
        Real.exp u * ‖f (n + 1)‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow, he, floor_exp_on_physicalLogCell n hu]
    _ = (∫ u in physicalLogCell n, Real.exp u) * ‖f (n + 1)‖ ^ 2 := by
      rw [integral_mul_const]
    _ = _ := by
      rw [physicalLogCell,
        ← intervalIntegral.integral_of_le (physicalLogCell_endpoints n),
        integral_exp]
      have hp1 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      have hp2 : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log hp1, Real.exp_log hp2]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn1, hn2]
      <;> ring

private theorem hilbert_norm_sq_integral (v : H) :
    ‖v‖ ^ 2 = ∫ u : ℝ, ‖v u‖ ^ 2 := by
  calc
    ‖v‖ ^ 2 = RCLike.re (inner ℂ v v) := norm_sq_eq_re_inner (𝕜 := ℂ) v
    _ = RCLike.re (∫ u : ℝ, inner ℂ (v u) (v u)) :=
      congrArg RCLike.re (L2.inner_def v v)
    _ = ∫ u : ℝ, RCLike.re (inner ℂ (v u) (v u)) :=
      (integral_re (L2.integrable_inner v v)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun u =>
      (norm_sq_eq_re_inner (𝕜 := ℂ) (v u)).symm)

/-- This hypothesis is an exact step-profile representation of an L² vector,
not a point-evaluation or norm inequality hypothesis.  Actual rows supply it
through `finiteHilbert_profile_ae`. -/
theorem physicalHead_le_hilbert_norm_sq (f : ℕ → ℂ) (v : H)
    (hv : (v : ℝ → ℂ) =ᵐ[volume] profile (fun x => f ⌊x⌋₊)) (N : ℕ) :
    physicalHead N f ≤ ‖v‖ ^ 2 := by
  have hp : MemLp (profile (fun x => f ⌊x⌋₊)) 2 volume :=
    (Lp.memLp v).ae_eq hv
  have hi : Integrable (fun u => ‖profile (fun x => f ⌊x⌋₊) u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hn : (∫ u : ℝ, ‖profile (fun x => f ⌊x⌋₊) u‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [hilbert_norm_sq_integral]
    exact integral_congr_ae (hv.symm.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  calc
    physicalHead N f =
        ∑ n ∈ Finset.range N, ∫ u in physicalLogCell n,
          ‖profile (fun x => f ⌊x⌋₊) u‖ ^ 2 := by
      unfold physicalHead
      apply Finset.sum_congr rfl
      intro n _
      exact (physicalLogCell_integral f n).symm
    _ = ∫ u in ⋃ n ∈ Finset.range N, physicalLogCell n,
        ‖profile (fun x => f ⌊x⌋₊) u‖ ^ 2 := by
      symm
      apply integral_biUnion_finset (Finset.range N)
      · intro n _
        exact measurableSet_Ioc
      · intro i _ j _ hij
        exact physicalLogCell_pairwise_disjoint hij
      · intro n _
        exact hi.integrableOn
    _ ≤ ∫ u : ℝ, ‖profile (fun x => f ⌊x⌋₊) u‖ ^ 2 :=
      setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
    _ = _ := hn

/-- The physical Pareto head is bounded by the norm of the actual finite
character Hilbert combination, with no independence or Gram hypothesis. -/
theorem finiteValue_physicalHead_le_norm_sq {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ) (N : ℕ) :
    physicalHead N (finiteValue χ D a) ≤ ‖finiteHilbert χ D a‖ ^ 2 :=
  physicalHead_le_hilbert_norm_sq _ _ (finiteHilbert_profile_ae χ D a) N

/-- The sharper finite constant already proved for signed character jumps
holds in the actual physical Hilbert norm. -/
theorem finiteValue_dualEnergy_le_fifteen_norm_sq {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ) (N : ℕ) :
    dualEnergy χ N (finiteValue χ D a) ≤ 15 * ‖finiteHilbert χ D a‖ ^ 2 := by
  calc
    _ ≤ 15 * physicalHead N (finiteValue χ D a) :=
      dualEnergy_le_fifteen χ N _ (by simp [finiteValue])
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finiteValue_physicalHead_le_norm_sq χ D a N) (by norm_num)

/-- The square of the paper's convenient norm constant four, now in the true
physical Hilbert norm of the actual normalized character rows. -/
theorem finiteValue_dualEnergy_le_sixteen_norm_sq {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ) (N : ℕ) :
    dualEnergy χ N (finiteValue χ D a) ≤ 16 * ‖finiteHilbert χ D a‖ ^ 2 := by
  have h := finiteValue_dualEnergy_le_fifteen_norm_sq χ D a N
  have hn := sq_nonneg ‖finiteHilbert χ D a‖
  linarith

/-- Every finite initial segment is bounded by the same actual Hilbert norm. -/
theorem finiteValue_normalized_dual_sum_le {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ‖dualJump χ (finiteValue χ D a) n / ((n + 1 : ℕ) : ℂ)‖ ^ 2) ≤
      16 * ‖finiteHilbert χ D a‖ ^ 2 := by
  rw [← dualEnergy_eq_sum_norm_div χ N (finiteValue χ D a)]
  exact finiteValue_dualEnergy_le_sixteen_norm_sq χ D a N

/-- Square summability of the actual signed dual jump divided by its positive
integer index.  No nonvanishing premise on any character value is used. -/
theorem finiteValue_normalized_dual_summable {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ) :
    Summable (fun n : ℕ =>
      ‖dualJump χ (finiteValue χ D a) n / ((n + 1 : ℕ) : ℂ)‖ ^ 2) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _)
    (finiteValue_normalized_dual_sum_le χ D a)

/-- The sharper constant fifteen also survives the infinite sum. -/
theorem finiteValue_normalized_dual_tsum_le_fifteen {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ) :
    (∑' n : ℕ, ‖dualJump χ (finiteValue χ D a) n /
      ((n + 1 : ℕ) : ℂ)‖ ^ 2) ≤ 15 * ‖finiteHilbert χ D a‖ ^ 2 := by
  apply Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _)
  intro N
  rw [← dualEnergy_eq_sum_norm_div χ N (finiteValue χ D a)]
  exact finiteValue_dualEnergy_le_fifteen_norm_sq χ D a N

/-- Complete dual energy in the actual Hilbert norm, including the signed
character coefficients at every positive integer. -/
theorem finiteValue_normalized_dual_tsum_le {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ) :
    (∑' n : ℕ, ‖dualJump χ (finiteValue χ D a) n /
      ((n + 1 : ℕ) : ℂ)‖ ^ 2) ≤ 16 * ‖finiteHilbert χ D a‖ ^ 2 :=
  Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _)
    (finiteValue_normalized_dual_sum_le χ D a)

end RiemannResearch.ImprimitiveEuler.CharacterMobius
