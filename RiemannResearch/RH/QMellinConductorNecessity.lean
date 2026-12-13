import RiemannResearch.RH.QMellinOptimalCost
import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QRealMellinInterpolation
import RiemannResearch.RH.SquarefreeMobiusProjection
import RiemannResearch.RH.ZetaTwoHilbertSpace
import RiemannResearch.RH.QCovarianceInverse
import RiemannResearch.Analysis.BoundedInterpolation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Necessary conductors for bounded exact Mellin interpolation

A bounded sequence matching growing Mellin heads must converge weakly to qOne.
The continuous Möbius coordinates therefore force every squarefree conductor
greater than one eventually, even for dictionaries changing with the head.
The closed dyadic dictionary misses conductor three.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.QRealMellinInterpolation
open ZetaTwoHilbert QCovarianceInverse SquarefreeMobiusProjection

/-- Uniform weak control on the entire bounded part of a sample fiber.
A bad direction, rescaled to cancel a fixed functional, would interpolate
a vector outside its closed kernel by uniformly bounded vectors inside it. -/
theorem bounded_head_functional (L : QHilbert →L[ℝ] ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ f : QHilbert, Matches M f → ‖f‖ ^ 2 ≤ C → |L f - L qOne| < ε := by
  by_cases hz : ∀ z, L z = 0
  · exact ⟨0, fun f _ _ => by simpa only [hz, sub_self, abs_zero] using hε⟩
  push Not at hz
  obtain ⟨z,hz⟩ := hz
  by_contra! h
  apply hz
  change z ∈ L.ker
  apply Analysis.BoundedInterpolation.mem_of_bounded_exact_interpolation
    L.ker L.isClosed_ker sample sample_separates z
    ((‖z‖ + |L z| / ε * (|C| + 2)) ^ 2)
  intro N
  obtain ⟨f,hm,hb,he⟩ := h (N + 1)
  let a := L z / (L f - L qOne)
  have hn : L f - L qOne ≠ 0 := abs_pos.mp (hε.trans_le he)
  refine ⟨z - a • (f - qOne), ?_, ?_, ?_⟩
  · change L (z - a • (f - qOne)) = 0
    unfold a
    rw [map_sub, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  · intro k hk
    have hs := (matches_iff _ _).mp hm k (by omega)
    rw [map_sub, map_smul, map_sub, hs, sub_self, smul_zero, sub_zero]
  · have ha : |a| ≤ |L z| / ε := by
      unfold a
      rw [abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hε he
    have hf : ‖f - qOne‖ ≤ |C| + 2 := by
      have ht := norm_sub_le f qOne
      rw [qOne_norm] at ht
      nlinarith [le_abs_self C, sq_nonneg (‖f‖ - 1)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha hf (norm_nonneg _) (div_nonneg (abs_nonneg _) hε.le)

theorem bounded_heads_weak_limit (f : ℕ → QHilbert)
    (hm : ∀ m, Matches m (f m)) (C : ℝ) (hb : ∀ m, ‖f m‖ ^ 2 ≤ C)
    (L : QHilbert →L[ℝ] ℝ) : Tendsto (fun m => L (f m)) atTop (𝓝 (L qOne)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := bounded_head_functional L C hε
  refine eventually_atTop.2 ⟨M, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact hM _ (fun i => hm n ⟨i.val, lt_of_lt_of_le i.isLt hn⟩) (hb n)

theorem bounded_heads_coefficient_limit (f : ℕ → QHilbert)
    (hm : ∀ m, Matches m (f m)) (C : ℝ) (hb : ∀ m, ‖f m‖ ^ 2 ≤ C)
    (d : ℕ) (hd : 0 < d) :
    Tendsto (fun m => qCoefficientCLM d (f m)) atTop
      (𝓝 (-(ArithmeticFunction.moebius d : ℝ))) := by
  rw [← q_target_coordinate d hd]
  exact bounded_heads_weak_limit f hm C hb _

theorem squarefree_coordinate_nonzero (d : ℕ) (hd : 1 < d) (hs : Squarefree d) :
    qCoefficientCLM d qOne ≠ 0 := by
  rw [q_target_coordinate d (by omega), neg_ne_zero]
  exact_mod_cast ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hs

theorem coordinate_omitted {d e : ℕ} (hd : 1 < d) (he : 1 < e) (hne : d ≠ e) :
    qCoefficientCLM d (qResidue e) = 0 := by
  have h := q_coordinate_biorthogonal (d - 2) (e - 2)
  rwa [if_neg (by omega : d - 2 ≠ e - 2), Nat.sub_add_cancel hd,
    Nat.sub_add_cancel he] at h

/-- Every exact vector annihilated by one fixed nonzero target functional
eventually exceeds any prescribed squared-norm budget. -/
theorem omitted_coordinate_escape (d : ℕ) (hd : 1 < d) (hs : Squarefree d) (C : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ f : QHilbert, Matches m f →
      qCoefficientCLM d f = 0 → C < ‖f‖ ^ 2 := by
  obtain ⟨M,hM⟩ := bounded_head_functional (qCoefficientCLM d) C
    (abs_pos.mpr (squarefree_coordinate_nonzero d hd hs))
  refine ⟨M, fun m hm f hf hz => ?_⟩
  by_contra! hb
  have ht := hM f (fun i => hf ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) hb
  rw [hz, zero_sub, abs_neg] at ht
  exact lt_irrefl _ ht

theorem squarefree_conductor_forced (d : ℕ) (hd : 1 < d) (hs : Squarefree d) (C : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ {n : ℕ} (D : Fin n → ℕ) (a : Fin n → ℝ),
      (∀ i, 1 < D i) → Matches m (qSynthesis D a) → ‖qSynthesis D a‖ ^ 2 ≤ C →
        ∃ i, D i = d ∧ a i ≠ 0 := by
  obtain ⟨M,hM⟩ := omitted_coordinate_escape d hd hs C
  refine ⟨M, ?_⟩
  intro m hm n D a hD hf hb
  by_contra! hg
  apply (not_lt_of_ge hb)
  apply hM m hm _ hf
  rw [qSynthesis, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, smul_eq_mul]
  by_cases hi : D i = d
  · rw [hg i hi, zero_mul]
  · rw [coordinate_omitted hd (hD i) (Ne.symm hi), mul_zero]

def dyadicSpan : Submodule ℝ QHilbert :=
  Submodule.span ℝ (Set.range (fun j : ℕ => qResidue (2 ^ (j + 1))))

theorem dyadicSpan_hasDyadics (m : ℕ) : HasDyadics dyadicSpan m :=
  fun i => Submodule.subset_span ⟨i.val, rfl⟩

theorem dyadic_closed_omits_three :
    dyadicSpan.topologicalClosure ≤ (qCoefficientCLM 3).ker := by
  apply dyadicSpan.topologicalClosure_minimal _ (qCoefficientCLM 3).isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply coordinate_omitted (by decide : 1 < (3 : ℕ))
  · exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)
  · rw [pow_succ]
    omega

theorem qOne_not_dyadic : qOne ∉ dyadicSpan.topologicalClosure :=
  fun h => squarefree_coordinate_nonzero 3 (by decide) Nat.prime_three.prime.squarefree
    (dyadic_closed_omits_three h)

theorem dyadic_cost_tendsto_top : Tendsto (cost dyadicSpan) atTop atTop :=
  (cost_tendsto_top_iff dyadicSpan_hasDyadics).mpr qOne_not_dyadic

theorem dyadicTrial_tendsto_top :
    Tendsto (fun m => ‖dyadicTrial m‖ ^ 2) atTop atTop :=
  tendsto_atTop_mono (fun m => cost_le
    (show dyadicTrial m ∈ dyadicSpan by
      unfold dyadicTrial qSynthesis
      apply dyadicSpan.sum_mem
      exact fun i _ => dyadicSpan.smul_mem _ (dyadicSpan_hasDyadics m i))
    (sample_dyadicCoeffs (target m))) dyadic_cost_tendsto_top

end RiemannResearch.RH.QRealMellinInterpolation
