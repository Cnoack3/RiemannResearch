/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FourPrimeWeakAiry
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Specializing KMT Theorem 1 to the prime cosine distribution

This isolates the infinite sequence coupling as the remaining KMT theorem.
Its moment hypotheses are checked for the increment distribution. Restrictions
of the very same pair of sequences give all the finite meshes needed for passage.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open Cells ActualZeroOrdinate

def KMTMomentConditions (F : Measure ℝ) : Prop :=
  (∫ x : ℝ, x ∂F) = 0 ∧ (∫ x : ℝ, x^2 ∂F) = 1 ∧
    ∃ t₀ : ℝ, 0<t₀ ∧ ∀ t ∈ Icc (-t₀) t₀, Integrable (fun x : ℝ => Real.exp (t*x)) F

theorem kmtMomentConditions_rewardLaw : KMTMomentConditions rewardLaw := by
  letI : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  have hm := haarReward.continuous.measurable.aemeasurable (μ:=AddCircle.haarAddCircle (T:=1))
  refine ⟨?_,?_,1,zero_lt_one,?_⟩
  · change (∫ x : ℝ, x ∂((AddCircle.haarAddCircle (T:=1)).map haarReward)) = 0
    rw [integral_map hm (show Continuous (fun x : ℝ => x) from continuous_id).aestronglyMeasurable]
    exact haarReward_mean
  · change (∫ x : ℝ, x^2 ∂((AddCircle.haarAddCircle (T:=1)).map haarReward)) = 1
    rw [integral_map hm (show Continuous (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable]
    exact haarReward_secondMoment
  · intro t _
    have hmeas : Continuous (fun x : ℝ => Real.exp (t*x)) := by fun_prop
    apply (integrable_map_measure hmeas.aestronglyMeasurable hm).mpr
    apply (haarReward_exp_integrable |t|).mono' (hmeas.comp haarReward.continuous).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change |Real.exp (t * haarReward z)| ≤ Real.exp (|t| * |haarReward z|)
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self (t*haarReward z)).trans_eq (abs_mul _ _))

def kmtSequenceEvent {Ω : Type*} (X G : ℕ → Ω → ℝ) (q : ℕ) (u : ℝ) : Set Ω :=
  {ω | ∃ k : ℕ, k≤q ∧ u < |(∑ j ∈ Finset.range k, X j ω) - ∑ j ∈ Finset.range k, G j ω|}

/-- The infinite pair of i.i.d. sequences in KMT (1976), Theorem 1. Its
two sequences have separately independent coordinates and may be dependent
on each other. k=0 is immaterial for the positive thresholds used below. -/
structure InfiniteKMTCoupling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Measure ℝ) (C D rate : ℝ) where
  X : ℕ → Ω → ℝ
  G : ℕ → Ω → ℝ
  XMeas : ∀ j, AEMeasurable (X j) μ
  GMeas : ∀ j, AEMeasurable (G j) μ
  XIndep : iIndepFun X μ
  GIndep : iIndepFun G μ
  Xlaw : ∀ j, μ.map (X j) = F
  Glaw : ∀ j, μ.map (G j) = gaussianReal 0 1
  tail : ∀ q : ℕ, 0<q → ∀ t : ℝ, 0<t →
    μ.real (kmtSequenceEvent X G q (C*Real.log (q:ℝ)+t)) ≤ D*Real.exp (-rate*t)

def KMTTheoremOneAt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Measure ℝ) : Prop :=
  KMTMomentConditions F → ∃ C D rate : ℝ, 0≤C ∧ 0≤D ∧ 0<rate ∧ Nonempty (InfiniteKMTCoupling μ F C D rate)

private theorem prefix_restrict {Ω : Type*} (V : ℕ → Ω → ℝ) (ω : Ω) {q k : ℕ} (hk : k≤q) :
    «prefix» (fun j : Fin q => V j ω) k = ∑ j ∈ Finset.range k, V j ω := by
  unfold «prefix»
  apply Finset.sum_congr rfl
  intro j hj
  have h : j<q := (Finset.mem_range.mp hj).trans_le hk
  simp only [extendRow,dif_pos h]

def InfiniteKMTCoupling.toScalarRow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {C D rate : ℝ} (s : InfiniteKMTCoupling μ rewardLaw C D rate) {m : ℕ} (hm : 0<m) :
    ScalarKMTRow μ m C D rate where
  reward j := s.X j
  normal j := s.G j
  rewardMeas j := s.XMeas j
  normalMeas j := s.GMeas j
  rewardIndep := iIndepFun.precomp Fin.val_injective s.XIndep
  normalIndep := iIndepFun.precomp Fin.val_injective s.GIndep
  rewardMarginal j := s.Xlaw j
  normalMarginal j := s.Glaw j
  tail := by
    intro t ht
    letI : IsProbabilityMeasure (μ.map (s.X 0)) := by rw [s.Xlaw 0]; infer_instance
    letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map (s.X 0)
    have hq : 0<3*m := by omega
    have htail := s.tail (3*m) hq t ht
    push_cast at htail
    apply (measureReal_mono ?_).trans htail
    intro ω hcross
    by_contra hn
    change C*Real.log (3*(m:ℝ))+t < maxPartial _ _ ω at hcross
    apply hcross.not_ge
    apply ciSup_le
    intro k
    apply le_of_not_gt
    intro h
    have hk : (k:ℕ) ≤ 3*m := Nat.le_of_lt_succ k.isLt
    rw [prefix_restrict s.X ω hk,prefix_restrict s.G ω hk] at h
    exact hn ⟨k,hk,h⟩

/-- Main theorem using KMT as a single infinite one-dimensional source.
No height-dependent choices of KMT constants or probability spaces occur. -/
theorem four_prime_joint_weak_limit_of_kmt_and_tight
    (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)]
    [SecondCountableTopology C(K,ℝ)] (ht : ScaledHorizontalTight)
    (brownian : ℕ → ProbabilityMeasure C(K,ℝ)) (sheet : ProbabilityMeasure C(K,ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)] (ν : (n : ℕ) → Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (ν n)]
    (hRows : ∀ᶠ n : ℕ in atTop, Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    (hDOV : CompactDOVMoment K brownian sheet) :
    Tendsto (fun T => sampleLaw T (fun ρ => (modifiedObservation K .orbit .decreasing T ρ,
      modifiedObservation K .pareto .decreasing T ρ,modifiedObservation K .ingham .decreasing T ρ)))
      atTop (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  obtain ⟨C,D,rate,hC,hD,hr,⟨s⟩⟩ := hKMT kmtMomentConditions_rewardLaw
  apply four_prime_joint_weak_limit_of_tight_paper_inputs K ht brownian sheet
    (Ω:=fun _ => Ω) (fun _ => μ) ν hC hD hr _ hRows hDOV
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact ⟨s.toScalarRow (pow_pos hn 3)⟩

/-- Classical quarter-slope density form of the one-dimensional KMT specialization. -/
theorem four_prime_joint_weak_limit_of_kmt_theorem_one
    (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)]
    [SecondCountableTopology C(K,ℝ)] (hFZ : FordZaharescuLemmaTwo)
    (brownian : ℕ → ProbabilityMeasure C(K,ℝ)) (sheet : ProbabilityMeasure C(K,ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)] (ν : (n : ℕ) → Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (ν n)]
    (hRows : ∀ᶠ n : ℕ in atTop, Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    (hDOV : CompactDOVMoment K brownian sheet) :
    Tendsto (fun T => sampleLaw T (fun ρ => (modifiedObservation K .orbit .decreasing T ρ,
      modifiedObservation K .pareto .decreasing T ρ,modifiedObservation K .ingham .decreasing T ρ)))
      atTop (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) :=
  four_prime_joint_weak_limit_of_kmt_and_tight K hFZ.tight brownian sheet μ hKMT ν hRows hDOV

section CanonicalBorel
variable (K : Set (ℝ × ℝ)) [CompactSpace K]
local instance : MeasurableSpace C(K,ℝ) := borel C(K,ℝ)
local instance : BorelSpace C(K,ℝ) := ⟨rfl⟩

/-- On every compact Euclidean endpoint set use the ordinary Borel law.
Mathlib supplies second countability of the continuous functions with the
compact-open topology. No measurable structure or countability instance
has to be added to the assumptions about the experiment. -/
theorem four_prime_airy_on_compact (hFZ : FordZaharescuLemmaTwo)
    (brownian : ℕ → ProbabilityMeasure C(K,ℝ)) (sheet : ProbabilityMeasure C(K,ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)] (ν : (n : ℕ) → Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (ν n)]
    (hRows : ∀ᶠ n : ℕ in atTop, Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
    (hDOV : CompactDOVMoment K brownian sheet) :
    Tendsto (fun T => sampleLaw T (fun ρ => (modifiedObservation K .orbit .decreasing T ρ,
      modifiedObservation K .pareto .decreasing T ρ,modifiedObservation K .ingham .decreasing T ρ)))
      atTop (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) :=
  four_prime_joint_weak_limit_of_kmt_theorem_one K hFZ brownian sheet μ hKMT ν hRows hDOV

end CanonicalBorel

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
