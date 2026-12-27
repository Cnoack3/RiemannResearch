import RiemannResearch.Analysis.PrimePowerGammaGram
import RiemannResearch.Analysis.WeilConvolutionTensor
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import RiemannResearch.RH.ParetoFiniteSimplicity

/-!
# Integral multiplicities and two-site tensor rank

Source for the two-site interpretation: T. Eto, arXiv:2612.39031,
Theorem 3.13 and Proposition 5.5. The actual matrix below is the integral diagonal
of reciprocal eigenvalues of CC*. Its local rank loss is computed directly.
The Pareto Gram matrix acts on occurrences, the diagonal on distinct roots.
-/

noncomputable section
open Zeta23
open scoped Matrix ENat
namespace RiemannResearch.Analysis.WeilTensor
open ActualZeroOrdinate ActualZeroCollisionCertificate ParetoMultiplicity SelbergSharp
open RiemannResearch.RH.Pareto.GramTransport

def orderAt {T : ℝ} (i : Roots T) := zeroMult i.val

theorem orderAt_pos {T : ℝ} (i : Roots T) : 0 < orderAt i :=
  multiplicity_pos i.property

def integralDiagonal (T : ℝ) (𝕜 : Type) [Field 𝕜] : Matrix (Roots T) (Roots T) 𝕜 :=
  Matrix.diagonal fun i => (orderAt i : 𝕜)

theorem rational_rank (T : ℝ) :
    (integralDiagonal T ℚ).rank = Fintype.card (Roots T) := by
  classical
  have h (i : Roots T) : (orderAt i : ℚ) ≠ 0 := by exact_mod_cast (orderAt_pos i).ne'
  rw [integralDiagonal, Matrix.rank_diagonal]
  simp [h]

theorem local_rank (T : ℝ) (p : ℕ) [Fact p.Prime] :
    (integralDiagonal T (ZMod p)).rank =
      Fintype.card {i : Roots T // ¬ p ∣ orderAt i} := by
  classical
  rw [integralDiagonal, Matrix.rank_diagonal]
  simp only [ne_eq, CharP.cast_eq_zero_iff (ZMod p) p]

theorem rank_loss_iff (T : ℝ) (p : ℕ) [Fact p.Prime] :
    (integralDiagonal T (ZMod p)).rank < (integralDiagonal T ℚ).rank ↔
      ∃ i : Roots T, p ∣ orderAt i := by
  classical
  rw [local_rank, rational_rank]
  constructor
  · contrapose!
    intro h
    simp [h]
  · rintro ⟨i, hi⟩
    exact Fintype.card_subtype_lt (p := fun i : Roots T => ¬ p ∣ orderAt i) (not_not.mpr hi)

theorem local_rank_iff_lost (rh : RiemannHypothesis) (T : ℝ) :
    lost T = 0 ↔ ∀ (p : ℕ) (_ : Fact p.Prime),
      (integralDiagonal T ℚ).rank ≤ (integralDiagonal T (ZMod p)).rank := by
  rw [lost_zero_iff rh]
  constructor
  · intro h p hp
    apply le_of_not_gt
    rw [rank_loss_iff]
    rintro ⟨i, hi⟩
    change p ∣ zeroMult i.val at hi
    rw [h _ i.property] at hi
    exact hp.out.not_dvd_one hi
  · intro h z hz
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    let _ : Fact p.Prime := ⟨hp⟩
    exact (h p inferInstance).not_gt ((rank_loss_iff T p).mpr ⟨⟨z,hz⟩,hd⟩)

theorem gap_iff_local_rank (rh : RiemannHypothesis) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔
      ∀ (T : ℝ) (p : ℕ) (_ : Fact p.Prime),
        (integralDiagonal T ℚ).rank ≤ (integralDiagonal T (ZMod p)).rank := by
  rw [gap_iff_pareto rh]
  exact forall_congr' (local_rank_iff_lost rh)

/-- Inverting the diagonal of the contraction on a finite cutoff.
The identity is stated coordinatewise to avoid an unbounded global inverse. -/
theorem order_times_B {T : ℝ} (x : H (Roots T)) (i : Roots T) :
    (orderAt i : ℂ) * B orderAt (orderAt_pos (T := T)) x i = x i := by
  have h : (orderAt i : ℂ) ≠ 0 := by exact_mod_cast (orderAt_pos i).ne'
  rw [convolutionTensor_reciprocal, mul_inv_cancel_left₀ h]

theorem commutator_excess_eq_tensor_trace (rh : RiemannHypothesis) (T : ℝ) :
    (actualCollision T : ℝ) - (Ncount 0 T : ℝ) =
      ((integralDiagonal T ℝ) ^ 2 - integralDiagonal T ℝ).trace := by
  have hc := (collision_eq_analyticPairCount_iff T).mpr fun _ hz =>
    RH_implies_on_line rh (mem_cutoff.mp hz).1
  rw [hc, analyticPairCount_eq_sum_sq, count_eq_sum, Matrix.trace_sub, integralDiagonal,
    sq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal]
  simp [Roots, orderAt, sq, ← Finset.sum_attach (cutoff T) (fun ρ =>
    (zeroMult ρ : ℝ) * (zeroMult ρ : ℝ)), ← Finset.sum_attach (cutoff T)
      (fun ρ => (zeroMult ρ : ℝ))]

open Classical in
/-- The multiplicity lift on each cutoff is indexed by the actual occurrence
type. Each root projection has exactly the rank of the analytic order. -/
def liftProjection {T : ℝ} (r : Roots T) : Matrix (Copies T) (Copies T) ℂ :=
  Matrix.diagonal fun i => if i.1 = r then 1 else 0

theorem multiplicityLift_rank {T : ℝ} (r : Roots T) :
    (liftProjection r).rank = orderAt r := by
  classical
  rw [liftProjection, Matrix.rank_diagonal]
  have he : {i : Copies T // i.1 = r} ≃ Fin (orderAt r) := by
    refine ⟨fun i => ⟨i.val.2.val, ?_⟩, fun k => ⟨⟨r,k⟩,rfl⟩, ?_, ?_⟩
    · exact lt_of_lt_of_eq i.val.2.isLt (congrArg orderAt i.property)
    · rintro ⟨⟨s,k⟩,h⟩
      change s = r at h
      subst s
      rfl
    · intro k
      rfl
  simpa using (Fintype.card_congr he).trans (Fintype.card_fin (orderAt r))

/-- The defect vanishes through the first positive zero, independently of RH. -/
theorem initial_gap (T : ℝ) (ht : T ≤ 15) :
    ‖ContinuousLinearMap.id ℂ (H (Roots T)) -
      B orderAt (orderAt_pos (T := T))‖ < 1 / 2 := by
  rw [← simple_iff_convolution_gap]
  obtain ⟨ρ,he,_,_,_,hm⟩ := XiFirstOrdinateCertificate.unique_first_ordinate
  intro i
  obtain ⟨hz,hp,hu⟩ := mem_cutoff.mp i.property
  have hi : i.val ∈ cutoff 15 := mem_cutoff.mpr ⟨hz,hp,hu.trans ht⟩
  rw [he,Finset.mem_singleton] at hi
  rw [orderAt, hi, hm]

/-- The unscaled commutator on matrix units, flattened in the occurrence basis. -/
def difference (T : ℝ) :
    Matrix (Copies T × Copies T) (Copies T × Copies T) ℂ :=
  Matrix.diagonal fun a => ((copyOrdinate T a.1 - copyOrdinate T a.2 : ℝ) : ℂ)

theorem difference_nullity (T : ℝ) :
    Module.finrank ℂ (LinearMap.ker (difference T).mulVecLin) = actualCollision T := by
  classical
  let f := fun a : Copies T × Copies T =>
    ((copyOrdinate T a.1 - copyOrdinate T a.2 : ℝ) : ℂ)
  have h := (difference T).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, ← Matrix.rank] at h
  have hr : (difference T).rank = Fintype.card {a // f a ≠ 0} :=
    Matrix.rank_diagonal f
  rw [hr] at h
  have hh := Fintype.card_subtype_compl (fun a => f a ≠ 0)
  have hc : Fintype.card {a // ¬ f a ≠ 0} = actualCollision T := by
    have hb : (∑ a, if ¬ f a ≠ 0 then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun a => ¬ f a ≠ 0)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Fintype.card_subtype, ← hb, Fintype.sum_prod_type]
    simp [actualCollision, OrdinateCollisionCertificate.occurrenceCollision, f, sub_eq_zero]
  omega

/-- The integral kernel is determined by the finite Pareto phase words.
This identifies the integral relations before any reduction modulo p. -/
theorem integral_word_test (rh : RiemannHypothesis) {T : ℝ} (v : Copies T → ℤ) :
    (∀ a b : ℕ, a + b < Fintype.card (Roots T) →
      synth (fun i => (v i : ℂ)) (word a b) = 0) ↔
      ∀ r : Roots T, ∑ k, v ⟨r,k⟩ = 0 := by
  rw [word_test rh]
  apply forall_congr'
  intro r
  change (∑ k, (v ⟨r,k⟩ : ℂ)) = 0 ↔ _
  rw [← Int.cast_sum, Int.cast_eq_zero]

/-- The map from integral block constants to block totals has this
diagonal over every field. Its real rank alone misses repeated roots. -/
theorem totals_of_constants (T : ℝ) (𝕜 : Type) [Field 𝕜] (v : Roots T → 𝕜) :
    (integralDiagonal T 𝕜) *ᵥ v =
      fun r => ∑ _k : Fin (zeroMult r.val), v r := by
  funext r
  simp [integralDiagonal, Matrix.mulVec_diagonal, orderAt]

/-- The actual d-fold Kronecker power in the product basis. -/
def tensorPower (T : ℝ) (𝕜 : Type) [Field 𝕜] (d : ℕ) :
    Matrix (Fin d → Roots T) (Fin d → Roots T) 𝕜 :=
  Matrix.diagonal fun a => ∏ k, (orderAt (a k) : 𝕜)

theorem tensorPower_rank (T : ℝ) (𝕜 : Type) [Field 𝕜] (d : ℕ) :
    (tensorPower T 𝕜 d).rank = (integralDiagonal T 𝕜).rank ^ d := by
  classical
  let f := fun i : Roots T => (orderAt i : 𝕜)
  have e : {a : Fin d → Roots T // (∏ k, f (a k)) ≠ 0} ≃
      (Fin d → {i : Roots T // f i ≠ 0}) := by
    refine ⟨fun a k => ⟨a.val k, ?_⟩, fun g => ⟨fun k => (g k).val, ?_⟩, ?_, ?_⟩
    · exact (Finset.prod_ne_zero_iff.mp a.property) k (Finset.mem_univ k)
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => (g k).property
    · intro a
      rfl
    · intro g
      rfl
  rw [tensorPower, integralDiagonal, Matrix.rank_diagonal, Matrix.rank_diagonal]
  have hc := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_fin] at hc
  exact hc

/-- The two leading binomial terms suffice even when the dimension is one. -/
private theorem binomial_floor (r k : ℕ) :
    r^(k+1) + (k+1) * r^k ≤ (r+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ r^(k+1+1) + (k+1+1) * r^(k+1) + (k+1) * r^k := Nat.le_add_right _ _
      _ = (r^(k+1) + (k+1) * r^k) * (r+1) := by ring
      _ ≤ (r+1)^(k+1) * (r+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [← pow_succ]

theorem rank_amplification (r d : ℕ) :
    d ^ d < 2 * r ^ d ↔ d ≤ r := by
  constructor
  · intro h
    by_contra! hlt
    cases d with
    | zero => omega
    | succ k =>
      have hl : 2 * r^(k+1) ≤ (k+1)^(k+1) := by
        calc
          _ = r^(k+1) + r * r^k := by ring
          _ ≤ r^(k+1) + (k+1) * r^k :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt.le) _
          _ ≤ (r+1)^(k+1) := binomial_floor r k
          _ ≤ _ := Nat.pow_le_pow_left hlt _
      omega
  · intro h
    have hpos : 0 < d ^ d := by
      by_cases hd : d = 0
      · simp [hd]
      · exact pow_pos (Nat.pos_of_ne_zero hd) _
    have := Nat.pow_le_pow_left h d
    omega

/-- Each fixed prime may use its own unbounded subsequence of heights. -/
theorem gap_iff_amplified (rh : RiemannHypothesis) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔
      ∀ (p : ℕ) [Fact p.Prime] (L : ℝ), ∃ T : ℝ, L ≤ T ∧
        let d := (integralDiagonal T ℚ).rank
        d ^ d < 2 * (integralDiagonal T (ZMod p)).rank ^ d := by
  rw [gap_iff_local_rank rh]
  constructor
  · intro h p hp L
    exact ⟨L, le_rfl, (rank_amplification _ _).mpr (h L p hp)⟩
  · intro h L p hp
    obtain ⟨T,hT,ht⟩ := h p L
    have hh := (rank_amplification _ _).mp ht
    apply le_of_not_gt
    intro hd
    obtain ⟨i,hi⟩ := (rank_loss_iff L p).mp hd
    obtain ⟨hz,hz',hu⟩ := mem_cutoff.mp i.property
    exact hh.not_gt ((rank_loss_iff T p).mpr
      ⟨⟨i.val,mem_cutoff.mpr ⟨hz,hz',hu.trans hT⟩⟩,hi⟩)

/-- For each fixed prime it is enough to retain more than half of the
rational rank on a cofinal sequence of these growing tensor powers. -/
theorem gap_iff_tensor_rank (rh : RiemannHypothesis) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔
      ∀ (p : ℕ) [Fact p.Prime] (L : ℝ), ∃ T : ℝ, L ≤ T ∧
        let d := (integralDiagonal T ℚ).rank
        (tensorPower T ℚ d).rank < 2 * (tensorPower T (ZMod p) d).rank := by
  simp only [tensorPower_rank]
  exact gap_iff_amplified rh

open RiemannResearch.RH.Pareto.ModuloSimplicity

/-- The arithmetic test uses no spectral list and allows one passing
resolution for each bounded interval. -/
theorem gap_iff_pareto_mellin (rh : RiemannHypothesis) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔
      ∀ R : ℕ, ∃ n : ℕ, 32 ≤ n ∧ Pass ((R : ℝ)+1) n := by
  rw [zeta_gap_iff rh, ← finite_criterion rh]
  constructor
  · intro hs z hz ht ho
    let i : ZeroPoint := ⟨z,hz,ht,ho⟩
    exact (analytic i).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (hs z i.property)
  · intro ha z hz
    let i : ZeroPoint := ⟨z,hz⟩
    apply (mult_one_iff rh i).mp
    have hn : (mult i : ℕ∞) = analyticOrderAt riemannZeta z :=
      Nat.cast_analyticOrderNatAt (finite_order rh i)
    rw [ha z hz.1 hz.2.1 hz.2.2] at hn
    exact_mod_cast hn

end RiemannResearch.Analysis.WeilTensor

namespace RiemannResearch.Analysis.PrimePowerZetaGram
open Zeta23 SelbergSharp ActualZeroOrdinate ActualZeroCollisionCertificate ParetoMultiplicity
open RiemannResearch.RH.Pareto.GramTransport RiemannResearch.RH.Pareto.ReflectedTransport
open WeilTensor ZetaFockScaling RiemannResearch.Probability.DPP.ZeroOrdinateInfinite

/-- The direct Gram criteria can be applied in the operator model. -/
theorem gap_iff_gram (rh : RiemannHypothesis) {r : ℝ} (hr : 1 / 2 < r) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔
      ∀ T : ℝ, Module.finrank ℂ (LinearMap.ker (occurrenceGram T r).mulVecLin) = 0 :=
  (zeta_gap_iff rh).trans (simple_iff_gram rh hr)

theorem gap_iff_crossing (rh : RiemannHypothesis) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔
      ∀ T : ℝ, ∃ t : ℝ, 0 < t ∧ energy (copyOrdinate T) t < 2 :=
  (zeta_gap_iff rh).trans (simple_iff_crossing rh)

theorem gap_iff_vacancy (rh : RiemannHypothesis) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔
      ∀ T : ℝ, cutoffVacancy logSites T < 1 :=
  (zeta_gap_iff rh).trans (simple_iff_vacancy rh)

end RiemannResearch.Analysis.PrimePowerZetaGram
