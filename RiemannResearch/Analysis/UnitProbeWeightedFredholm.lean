import RiemannResearch.Analysis.UnitProbeWindowIntegral
import RiemannResearch.Analysis.UnitProbeVoidMesh
import RiemannResearch.Analysis.UnitProbeMarkedCells
import RiemannResearch.Analysis.UnitProbeCollisionMajorant
import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.UnitProbeVoidAverage
import RiemannResearch.Analysis.UnitProbeMellinEnergy
import RiemannResearch.Analysis.SineWindowClustering
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The weighted sine Fredholm series on the full line

A repeated visit to a mesh cell costs only one selection probability.
A triangular integral bound allows both the mesh and window size to
change before the limit, without assuming factorial moment formulas.

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.VoidAverage
open RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint

private theorem prob_pos (s : Finset Center) (n : ℕ) (i : ℤ) :
    0 ≤ selectProb s n i :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (level_nonneg s n i)))

private theorem marked_insert {k : ℕ} (n : ℕ) (z : Fin (k + 1) → ℝ) :
    marked n z = insert (mark n (z 0)) (marked n (fun i : Fin k => z i.succ)) := by
  ext i
  simp only [marked,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j,rfl⟩
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨j.succ,rfl⟩

private theorem bump_of_equal {x y : ℝ} {n : ℕ}
    (hn : 4 ≤ n) (he : mark n x = mark n y) : bump x y = 1 := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) := by positivity
  have hx₁ := Int.floor_le ((n : ℝ)*x)
  have hx₂ := Int.lt_floor_add_one ((n : ℝ)*x)
  have hy₁ := Int.floor_le ((n : ℝ)*y)
  have hy₂ := Int.lt_floor_add_one ((n : ℝ)*y)
  unfold mark at he
  rw [he] at hx₁ hx₂
  have hxy : x ∈ Icc (y-1/4) (y+1/4) := by
    constructor
    · apply le_of_lt
      apply lt_of_mul_lt_mul_left _ h0
      linarith
    · apply le_of_lt
      apply lt_of_mul_lt_mul_left _ h0
      linarith
  exact indicator_of_mem hxy _

private theorem prod_guard (s : Finset Center) {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) (z : Fin k → ℝ) (hz : ∀ i, z i ∈ Icc (-(n : ℝ)) (n : ℝ)) :
    (∏ i ∈ marked n z, selectProb s n i) ≤ guardRow s k z := by
  induction k with
  | zero => simp [marked,guardRow]
  | succ k ih =>
    let y (j : Fin k) := z j.succ
    have htail := ih y (fun j => hz j.succ)
    have hb (j : Fin k) : 0 ≤ bump (z 0) (y j) := by
      unfold bump
      simp only [indicator_apply]
      split <;> norm_num
    have hp := (profile_bounds s (z 0)).1
    have hs : 0 ≤ ∑ j, bump (z 0) (y j) := Finset.sum_nonneg fun j _ => hb j
    rw [marked_insert,guardRow]
    change (∏ i ∈ insert (mark n (z 0)) (marked n y), selectProb s n i) ≤
      guardRow s k y * (profile s (z 0) + ∑ j, bump (z 0) (y j))
    by_cases h : mark n (z 0) ∈ marked n y
    · rw [Finset.insert_eq_of_mem h]
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      have hsum := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => bump (z 0) (y j)) (fun j _ => hb j) (Finset.mem_univ j)
      rw [bump_of_equal hn hj.symm] at hsum
      exact htail.trans (le_mul_of_one_le_right (guardRow_nonneg s k y) (by linarith))
    · rw [Finset.prod_insert h, mul_comm]
      have hu : selectProb s n (mark n (z 0)) ≤ profile s (z 0) := by
        have hl : level s n (mark n (z 0)) ≤ profile s (z 0) :=
          level_le s ⟨hz 0, rfl⟩
        unfold selectProb
        linarith [Real.add_one_le_exp (-level s n (mark n (z 0)))]
      exact mul_le_mul htail (hu.trans (le_add_of_nonneg_right hs))
        (prob_pos s n _) (guardRow_nonneg s k y)

theorem mask_bound (s : Finset Center) {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (z : Fin k → ℝ) :
    ‖avgMask s n k z‖ ≤ guardRow s k z := by
  by_cases hz : ∀ i, z i ∈ Icc (-(n : ℝ)) (n : ℝ)
  · have hp : 0 ≤ ∏ i ∈ marked n z, selectProb s n i :=
      Finset.prod_nonneg fun i _ => prob_pos s n i
    rw [avgMask_inside s n z hz,norm_mul,Real.norm_of_nonneg hp]
    exact (mul_le_of_le_one_left hp (norm_sineGram_det_le_one z)).trans (prod_guard s hn k z hz)
  · rw [avgMask_outside s n z hz,norm_zero]
    exact guardRow_nonneg s k z

private theorem avg_integrable (s : Finset Center) (n k : ℕ) :
    Integrable (avgMask s n k) := by
  unfold avgMask
  exact integrable_finsetSum _ (fun t _ =>
    (windowMask_integrable (cells (cell n) t) k).const_mul _)

def stageTerm (s : Finset Center) (n k : ℕ) :=
  ((-1 : ℝ)^k / k.factorial) * ∫ z, avgMask s n k z

def fredholmTerm (s : Finset Center) (k : ℕ) :=
  ((-1 : ℝ)^k / k.factorial) * ∫ z, weightedGram s k z

theorem gridTest_hasSum (s : Finset Center) (n : ℕ) :
    HasSum (stageTerm s n) (gridTest s n) := by
  let p (t : Finset ℤ) := weight (selectProb s n) (grid n) t
  let W (t : Finset ℤ) := cells (cell n) t
  have he : stageTerm s n = fun k =>
      ∑ t ∈ (grid n).powerset, p t * windowTerm (W t) k := by
    funext k
    unfold stageTerm avgMask
    rw [integral_finsetSum _ (fun t _ => (windowMask_integrable (cells (cell n) t) k).const_mul
      (weight (selectProb s n) (grid n) t)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_const_mul,windowTerm_indicator]
    unfold p W
    ring
  rw [he]
  exact hasSum_sum (s := (grid n).powerset)
    (f := fun t k => p t * windowTerm (W t) k)
    (a := fun t => p t * windowSeries (W t).uniform (W t).length)
    (fun t _ => (windowTerm_hasSum (W t)).mul_left _)

theorem coefficient_limit (s : Finset Center) (k : ℕ) :
    Tendsto (fun n => stageTerm s n k) atTop (𝓝 (fredholmTerm s k)) := by
  unfold stageTerm fredholmTerm
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_filter_of_dominated_convergence (guardRow s k)
    (Eventually.of_forall fun n => (avg_integrable s n k).aestronglyMeasurable)
    ?_ (guardRow_integrable s k) (ae_of_all _ (fun z => avgMask_limit s z))
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  exact ae_of_all _ (mask_bound s hn k)

def massTerm (s : Finset Center) (k : ℕ) : ℝ :=
  (∫ z, guardRow s k z) / k.factorial

theorem massTerm_nonneg (s : Finset Center) (k : ℕ) : 0 ≤ massTerm s k :=
  div_nonneg (integral_nonneg (guardRow_nonneg s k)) (by positivity)

theorem stage_norm (s : Finset Center) {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    ‖stageTerm s n k‖ ≤ massTerm s k := by
  have he : ‖(-1:ℝ)^k / k.factorial‖ = 1 / (k.factorial:ℝ) := by
    simp
  rw [stageTerm,norm_mul,he,massTerm]
  have h := norm_integral_le_of_norm_le (guardRow_integrable s k)
    (ae_of_all _ (mask_bound s hn k))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (k.factorial:ℝ))).trans_eq
    (by ring)

theorem mass_summable (s : Finset Center) : Summable (massTerm s) := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (3/4:ℝ) < 1)
  filter_upwards [eventually_ge_atTop (4*s.card)] with k hk
  have hc : (4:ℝ) * s.card ≤ k := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (massTerm_nonneg s _),Real.norm_of_nonneg (massTerm_nonneg s _)]
  have h0 : 0 ≤ ∫ z, guardRow s k z := integral_nonneg (guardRow_nonneg s k)
  unfold massTerm
  rw [guardRow_mass, Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hf : (0:ℝ) < k.factorial := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc h0]

theorem fredholm_bound (s : Finset Center) (k : ℕ) :
    ‖fredholmTerm s k‖ ≤ massTerm s k := by
  apply le_of_tendsto (coefficient_limit s k).norm
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  exact stage_norm s hn k

theorem fredholm_summable (s : Finset Center) :
    Summable (fun k => ‖fredholmTerm s k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fredholm_bound s) (mass_summable s)

/-- The full weighted Fredholm series, derived from the ordinary sine law. -/
theorem weighted_fredholm (sine : SineProcessExists) (s : Finset Center) :
    HasSum (fredholmTerm s) (sineTest sine s) := by
  have h : Tendsto (fun n => ∑' k, stageTerm s n k) atTop
      (𝓝 (∑' k, fredholmTerm s k)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := massTerm s)
    · exact mass_summable s
    · exact coefficient_limit s
    · filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
      exact stage_norm s hn
  have he : Tendsto (gridTest s) atTop (𝓝 (∑' k, fredholmTerm s k)) :=
    h.congr (fun n => (gridTest_hasSum s n).tsum_eq)
  rw [← tendsto_nhds_unique he (gridTest_limit sine s)]
  exact (fredholm_summable s).of_norm.hasSum

end RiemannResearch.Analysis.UnitProbe.VoidAverage

end

/-!
# Factorial truncation bounds for the sine Fredholm expansion

These error estimates require only the bounded-window law for the
ordinary process. No diagonalization of a compression is used.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.VoidAverage
open RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint

theorem gram_majorant (s : Finset Center) (k : ℕ) (z : Fin k → ℝ) :
    ‖weightedGram s k z‖ ≤ ∏ i, profile s (z i) := by
  have hp : 0 ≤ ∏ i, symbol s (z i) :=
    Finset.prod_nonneg fun _ _ => symbol_nonneg s _
  rw [weightedGram, norm_mul, Real.norm_of_nonneg hp]
  refine (mul_le_of_le_one_left hp (norm_sineGram_det_le_one z)).trans ?_
  refine Finset.prod_le_prod (fun _ _ => symbol_nonneg s _) (fun i _ => ?_)
  unfold symbol
  linarith [Real.add_one_le_exp (-profile s (z i))]

theorem factorial_bound (s : Finset Center) (k : ℕ) :
    ‖fredholmTerm s k‖ ≤ (s.card : ℝ)^k / k.factorial := by
  have hi : Integrable (fun z : Fin k → ℝ => ∏ i, profile s (z i)) :=
    Integrable.fintype_prod (f := fun _ : Fin k => profile s)
      (μ := fun _ => volume) (fun _ => profile_int s)
  have h := norm_integral_le_of_norm_le hi (ae_of_all _ (gram_majorant s k))
  rw [integral_fintype_prod_volume_eq_pow, profile_mass, Fintype.card_fin] at h
  have he : ‖(-1 : ℝ)^k / k.factorial‖ = 1 / (k.factorial : ℝ) := by simp
  rw [fredholmTerm, norm_mul, he]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (k.factorial : ℝ))).trans_eq ?_
  ring

def fredholmPartial (s : Finset Center) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, fredholmTerm s k

def factorialError (m : ℝ) (N : ℕ) : ℝ :=
  Real.exp m - ∑ k ∈ Finset.range N, m ^ k / k.factorial

private theorem exp_series (m : ℝ) :
    HasSum (fun k : ℕ => m ^ k / k.factorial) (Real.exp m) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp m

theorem factorialError_limit (m : ℝ) :
    Tendsto (factorialError m) atTop (𝓝 0) := by
  unfold factorialError
  simpa only [sub_self] using
    (tendsto_const_nhds (x := Real.exp m)).sub (exp_series m).tendsto_sum_nat

theorem certified_fredholm (sine : SineProcessExists) (s : Finset Center) (N : ℕ) :
    |sineTest sine s - fredholmPartial s N| ≤ factorialError s.card N := by
  have hf := weighted_fredholm sine s
  have hg := exp_series s.card
  have he : sineTest sine s - fredholmPartial s N = ∑' k, fredholmTerm s (k + N) := by
    rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add N]
    unfold fredholmPartial
    ring
  have herr : factorialError s.card N =
      ∑' k : ℕ, (s.card : ℝ) ^ (k + N) / (k + N).factorial := by
    rw [factorialError, ← hg.tsum_eq, ← hg.summable.sum_add_tsum_nat_add N]
    ring
  rw [he, herr, ← Real.norm_eq_abs]
  have ht := (summable_nat_add_iff N).mpr (fredholm_summable s)
  exact (norm_tsum_le_tsum_norm ht).trans (Summable.tsum_le_tsum
    (fun k => factorial_bound s (k + N)) ht ((summable_nat_add_iff N).mpr hg.summable))

theorem certified_energy (sine : SineProcessExists) (s : Finset Center) (N : ℕ) :
    |(sineTest sine s - baseline s ^ 2) -
      (fredholmPartial s N - Real.exp (-(s.card : ℝ)))| ≤ factorialError s.card N := by
  have hb : baseline s ^ 2 = Real.exp (-(s.card : ℝ)) := by
    rw [baseline, sq, ← Real.exp_add]
    congr 1
    ring
  rw [hb, sub_sub_sub_cancel_right]
  exact certified_fredholm sine s N

theorem certified_singleton (sine : SineProcessExists) (q : Center) (N : ℕ) :
    |(sineTest sine {q} - baseline {q} ^ 2) -
      (fredholmPartial {q} N - Real.exp (-1))| ≤
      Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (k.factorial : ℝ) := by
  simpa only [factorialError, Finset.card_singleton, Nat.cast_one, one_pow]
    using certified_energy sine {q} N

end RiemannResearch.Analysis.UnitProbe.VoidAverage

end
