import RiemannResearch.RH.ParetoGramDensity
import RiemannResearch.RH.ParetoGramHistogram
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Mult
import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Nullity, width, and independent estimates

The unconditional input is the vendored Lean proof of Alpöge and Furman,
*More than two thirds of the zeta zeros are simple and on the critical line*,
arXiv:2608.13637, Theorem D (distinct-count form).
The last two transfers also allow second-moment estimates such as
Chirre, Gonçalves and de Laat, arXiv:1810.08843, Theorem 1. The numerical
hypotheses in that paper are **not** imported as Lean theorems.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology Matrix
namespace RiemannResearch.RH.Pareto.GramTransport
open RiemannResearch.Analysis ActualZeroOrdinate ActualZeroCollisionCertificate
open Spectrum

/-- One independent linear equation per distinct root. -/
private def totals (T : ℝ) : (Copies T → ℂ) →ₗ[ℂ] (Roots T → ℂ) where
  toFun := total
  map_add' := by
    intro x y
    funext r
    simp [total,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext r
    simp [total,Finset.mul_sum]

private theorem totals_onto (T : ℝ) : Function.Surjective (totals T) := by
  intro y
  refine ⟨fun i => y i.1 / (zeroMult i.1.val : ℂ), ?_⟩
  funext r
  change (∑ _ : Fin (zeroMult r.val), y r / (zeroMult r.val : ℂ)) = y r
  have hn : (zeroMult r.val : ℂ) ≠ 0 := by exact_mod_cast (multiplicity_pos r.property).ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_div_cancel₀ _ hn]

theorem gram_nullity_eq_trace (rh : RiemannHypothesis) (T : ℝ) :
    (Module.finrank ℂ (LinearMap.ker (gram T).mulVecLin) : ℝ) =
      ∑ i : Copies T, diag i := by
  have hk : LinearMap.ker (gram T).mulVecLin = LinearMap.ker (totals T) := by
    ext v
    change gram T *ᵥ v = 0 ↔ total v = 0
    rw [gram_null_iff rh]
    exact ⟨fun h => funext h,fun h r => congrFun h r⟩
  have hr := (totals T).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (totals_onto T),finrank_top,
    Module.finrank_pi,Module.finrank_pi,card_copies] at hr
  rw [hk,trace_eq,eq_sub_iff_add_eq,add_comm]
  exact_mod_cast hr

theorem gram_nullity_from_readings (rh : RiemannHypothesis) {T : ℝ}
    (hT : 0 ≤ T) {M : ℕ} (hM : Bounded 0 T M) :
    (Module.finrank ℂ (LinearMap.ker (gram T).mulVecLin) : ℝ) =
      ∑ m ∈ Finset.Ioc 1 M, invert (corrected 0 T) M M m * ((m:ℝ)-1) := by
  rw [gram_nullity_eq_trace rh, gram_from_readings rh hT hM]

theorem width_le_distinct_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, width T ≤ Real.sqrt 2 *
      ((1 - ThmD.GD 1 + ε) * (Ncount 0 T : ℝ)) := by
  obtain ⟨T₀,h⟩ := ThmD.thmD₀_dist_mult_cumulative ε he
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hc : Fintype.card (Roots T) = Ndist 0 T := by
    rw [show Fintype.card (Roots T) = (cutoff T).card from Fintype.card_coe _]
    exact (Set.ncard_eq_toFinset_card _ (zerosIn_finite 0 T)).symm
  apply (width_le_trace T).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [trace_eq,hc]
  linarith [h T hT]

/-- The offset can depend on T. The coefficient in this upper bound is linear in N. -/
theorem bad_measure_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume.real (bad T h) < Real.sqrt 2 * ((1 - ThmD.GD 1 + ε) * (Ncount 0 T : ℝ)) * h := by
  filter_upwards [width_le_distinct_bound (half_pos he),eventually_count_pos] with T hu hn
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  have hlt := hu.trans_lt (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (show 1 - ThmD.GD 1 + ε/2 < 1 - ThmD.GD 1 + ε by linarith) hn')
    (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)))
  filter_upwards [(width_limit T).eventually_lt_const hlt,self_mem_nhdsWithin] with h hh hp
  exact (div_lt_iff₀ hp).mp hh

/-- A site of order m contributes m(m-1) to the pair excess and m-1 to the trace. -/
theorem twice_trace_le_excess (T : ℝ) :
    2 * (∑ i : Copies T, diag i) ≤ (analyticPairCount T : ℝ) - (Ncount 0 T : ℝ) := by
  have ht : (∑ i : Copies T, diag i) = ∑ ρ ∈ cutoff T, ((zeroMult ρ : ℝ) - 1) := by
    rw [trace_eq, count_eq_sum]
    simp [Roots, Finset.sum_sub_distrib]
  rw [ht,Finset.mul_sum,analyticPairCount_eq_sum_sq,count_eq_sum,Nat.cast_sum,
    Nat.cast_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro ρ hρ
  rw [Nat.cast_pow]
  rcases (show 1 ≤ zeroMult ρ from multiplicity_pos hρ).eq_or_lt with he | hg
  · norm_num [← he]
  · have h2 : (2:ℝ) ≤ zeroMult ρ := by exact_mod_cast (show 2 ≤ zeroMult ρ by omega)
    nlinarith

theorem width_of_pair_estimate {T b : ℝ}
    (hb : (analyticPairCount T : ℝ) ≤ (1+b) * (Ncount 0 T : ℝ)) :
    width T ≤ Real.sqrt 2 * ((b/2) * (Ncount 0 T : ℝ)) := by
  apply (width_le_trace T).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  linarith [twice_trace_le_excess T]

/-- A transfer applicable to either RH or GRH numerical majorants when supplied. -/
theorem width_of_asymptotic_pair_estimate {b : ℝ}
    (hb : ∀ ε > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      (analyticPairCount T : ℝ) ≤ (1+b+ε) * (Ncount 0 T : ℝ)) :
    ∀ ε > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      width T ≤ Real.sqrt 2 * ((b/2 + ε) * (Ncount 0 T : ℝ)) := by
  intro ε he
  filter_upwards [hb (2*ε) (by positivity)] with T h
  have hh := width_of_pair_estimate (T := T) (b := b+2*ε) (by rwa [← add_assoc])
  rwa [show (b+2*ε)/2 = b/2 + ε by ring] at hh

/-- An obstruction for aggregate estimates alone. With k*n interior simple
sites and n interior doubles, even simultaneous fixed improvements to the
distinct fraction and the pair bound leave a positive normalized width.
These are abstract integer histograms, with no zeta realization asserted. -/
theorem aggregate_bounds_allow_doubles {d b : ℝ} (hd : d < 1) (hb : 0 < b) :
    ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      let s := (k:ℝ) * n
      let N := s + 2 * n
      d * N ≤ s + n ∧ s + 4 * n ≤ (1+b) * N ∧
      s / N = (k:ℝ) / (k+2) ∧ (k:ℝ) / (k+2) < 1 ∧
      (s * fullWidth 3 1 + n * fullWidth 3 2) / N = Real.sqrt 2 / (k+2) ∧
      0 < Real.sqrt 2 / (k+2) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1 / (1-d)) (2 / b))
  have h₁ := (div_lt_iff₀ (sub_pos.mpr hd)).mp (lt_of_le_of_lt (le_max_left _ _) hk)
  have h₂ := (div_lt_iff₀ hb).mp (lt_of_le_of_lt (le_max_right _ _) hk)
  refine ⟨k, fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 < (k:ℝ) + 2 := by positivity
  have hd' : d * ((k:ℝ) + 2) ≤ k + 1 := by linarith
  have hb' : (k:ℝ) + 4 ≤ (1+b) * (k+2) := by linarith
  have hs : fullWidth 3 1 = 0 := by
    rw [fullWidth, radiusAt_zero (by norm_num : (2:ℝ)^1 ≤ 3), mul_zero]
  have ht : fullWidth 3 2 = Real.sqrt 2 := double_width
  dsimp only
  rw [← add_mul,hs,ht,mul_zero,zero_add]
  refine ⟨?_,?_,?_,?_,?_,by positivity⟩
  · linarith only [mul_le_mul_of_nonneg_right hd' hp.le]
  · linarith only [mul_le_mul_of_nonneg_right hb' hp.le]
  · exact mul_div_mul_right _ _ hp.ne'
  · exact (div_lt_one hq).mpr (by linarith)
  · rw [mul_comm (n:ℝ) (Real.sqrt 2)]
    exact mul_div_mul_right _ _ hp.ne'

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.Spectrum.ratio_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Spectrum.ratio_limit

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.Spectrum.invert_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Spectrum.invert_eq

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.gram_nullity_from_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gram_nullity_from_readings

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.density_one_iff_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_one_iff_width

/-- info: 'RiemannResearch.RH.Pareto.GramTransport.bad_measure_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bad_measure_upper

end RiemannResearch.RH.Pareto.GramTransport
