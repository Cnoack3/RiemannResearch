import RiemannResearch.Analysis.SquarefreeXiCompanion
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Fidelity
import RiemannResearch.Analysis.ReciprocalLogDerivOrder
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.VerticalWindowCofinality

/-!
# Testing multiplicity at the endpoint of the genus-one companion

The normalization here is the actual genus-one product with one factor per
distinct complex zero, as in SquarefreeXiCompanion. Reindexing by 1 - ρ
cancels the rational factors at 1. The logarithm of the norm then counts
the same positive weight as ActualZeroReciprocalConstant, once per location.
Both signs of the ordinate are included. Only the window corollary needs RH.
-/

noncomputable section
open Filter Zeta23 LiCriterion Hadamard
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CompanionEndpoint
open SquarefreeXiCompanion ActualZeroReciprocalConstant ReciprocalLogDerivOrder
open ActualZeroHorizontalEnergy

def weight (ρ : NontrivialZero) : ℝ :=
  (1 / (ρ.val * (1 - ρ.val)) : ℂ).re

private theorem reflect_mem (ρ : NontrivialZero) :
    IsNontrivialZero (1 - ρ.val) := by
  apply (companion_zero_iff_zeta _).mp
  rw [companion_zero_iff_xi, riemannXi_one_sub, ← companion_zero_iff_xi]
  exact (companion_zero_iff _).mpr ⟨ρ,rfl⟩

private def flip : NontrivialZero ≃ NontrivialZero where
  toFun ρ := ⟨1 - ρ.val, reflect_mem ρ⟩
  invFun ρ := ⟨1 - ρ.val, reflect_mem ρ⟩
  left_inv _ := Subtype.ext (sub_sub_cancel _ _)
  right_inv _ := Subtype.ext (sub_sub_cancel _ _)

theorem weight_pos (ρ : NontrivialZero) : 0 < weight ρ := by
  have hp : 0 < (ρ.val * (1 - ρ.val)).re := by
    rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith [mul_pos ρ.property.2.1 (sub_pos.mpr ρ.property.2.2),sq_nonneg ρ.val.im]
  unfold weight
  rw [one_div, Complex.inv_re]
  exact div_pos hp (Complex.normSq_pos.mpr (fun he => by simp [he] at hp))

private def factor (ρ : NontrivialZero) := weierstrass_E 1 (1 / ρ.val)

private theorem factor_mul (ρ : NontrivialZero) :
    factor ρ * factor (flip ρ) = Complex.exp (1 / (ρ.val * (1 - ρ.val))) := by
  have h0 : ρ.val ≠ 0 := ρ.ne_zero
  have h1 : 1 - ρ.val ≠ 0 := (flip ρ).ne_zero
  change weierstrass_E 1 (1 / ρ.val) * weierstrass_E 1 (1 / (1 - ρ.val)) = _
  rw [weierstrass_E_one,weierstrass_E_one, mul_mul_mul_comm, ← Complex.exp_add,
    show (1 - 1 / ρ.val) * (1 - 1 / (1 - ρ.val)) = 1 by field_simp; ring,
    one_mul, show 1 / ρ.val + 1 / (1 - ρ.val) = 1 / (ρ.val * (1 - ρ.val)) by
      field_simp; ring]

private theorem factors : HasProd factor (companion 1) := by
  rw [companion_eq_product]
  apply Multipliable.hasProd
  exact OrderOne.multipliable_weierstrass_E_one_of_summable_inv_norm_sq
    (z := fun ρ : NontrivialZero => ρ.val) (fun ρ => ρ.ne_zero)
    (xi_genus_one_of_hadamard_order_one XiGrowth.riemannXi_hasFiniteOrder
      XiGrowth.riemannXi_order_le_one) 1

private theorem weighted_sum :
    HasSum (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) * weight ρ)
      reciprocalConstant := by
  have h := paired_reciprocal_summable.hasSum
  rw [paired_reciprocal_tsum] at h
  change HasSum (fun ρ : NontrivialZero => (zeroMult ρ.val : ℂ) /
    (ρ.val * (1 - ρ.val))) (reciprocalConstant : ℂ) at h
  have h' : HasSum (fun ρ : NontrivialZero =>
      ((zeroMult ρ.val : ℂ) / (ρ.val * (1 - ρ.val))).re) reciprocalConstant := by
    simpa only [HasSum, Function.comp_def, Complex.re_sum, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp h
  refine h'.congr_fun ?_
  intro ρ
  symm
  rw [div_eq_mul_one_div, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero]
  rfl

private theorem mult_ge (ρ : NontrivialZero) : (1 : ℝ) ≤ zeroMult ρ.val := by
  exact_mod_cast zetaSeam.one_le_mult ρ.val ρ.property

theorem weight_summable : Summable weight := by
  exact Summable.of_nonneg_of_le (fun ρ => (weight_pos ρ).le)
    (fun ρ => le_mul_of_one_le_left (weight_pos ρ).le (mult_ge ρ)) weighted_sum.summable

/-- Reflection of the product cancels the linear factors at the endpoint.
No hypothesis on the horizontal distribution of the roots is needed. -/
theorem log_norm_companion :
    2 * Real.log ‖companion 1‖ = ∑' ρ : NontrivialZero, weight ρ := by
  have hfl : HasProd (fun ρ => factor (flip ρ)) (companion 1) :=
    (flip.hasProd_iff (f := factor)).mpr factors
  have hpair := factors.mul hfl
  have hn : HasProd (fun ρ => Real.exp (weight ρ)) (‖companion 1‖ ^ 2) := by
    rw [pow_two, ← norm_mul]
    convert hpair.norm using 1
    funext ρ
    rw [factor_mul, Complex.norm_exp]
    rfl
  have hs : HasProd (fun ρ => Real.exp (weight ρ))
      (Real.exp (∑' ρ, weight ρ)) := by
    have ht := (Real.continuous_exp.tendsto _).comp weight_summable.hasSum
    simpa only [HasProd, Function.comp_def, Real.exp_sum] using ht
  have hlog := congrArg Real.log (hn.unique hs)
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hlog
  exact hlog

def deficit : ℝ := reciprocalConstant - 2 * Real.log ‖companion 1‖

theorem deficit_sum :
    HasSum (fun ρ : NontrivialZero =>
      ((zeroMult ρ.val : ℝ) - 1) * weight ρ) deficit := by
  rw [deficit, log_norm_companion]
  simpa only [sub_mul, one_mul] using weighted_sum.sub weight_summable.hasSum

theorem deficit_slope :
    deficit = ∑' ρ : NontrivialZero, (slopeWeight ρ.val - 1) * weight ρ := by
  rw [← deficit_sum.tsum_eq]
  apply tsum_congr
  intro ρ
  rw [slopeWeight_eq_mult ρ.property]

theorem deficit_nonneg : 0 ≤ deficit := by
  rw [← deficit_sum.tsum_eq]
  exact tsum_nonneg fun ρ => mul_nonneg (sub_nonneg.mpr (mult_ge ρ)) (weight_pos ρ).le

theorem deficit_ge (ρ : NontrivialZero) :
    ((zeroMult ρ.val : ℝ) - 1) * weight ρ ≤ deficit := by
  rw [← deficit_sum.tsum_eq]
  exact deficit_sum.summable.le_tsum ρ fun i _ =>
    mul_nonneg (sub_nonneg.mpr (mult_ge i)) (weight_pos i).le

theorem deficit_zero_iff :
    deficit = 0 ↔ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro h z hz
    let ρ : NontrivialZero := ⟨z,hz⟩
    have hl := deficit_ge ρ
    rw [h] at hl
    have he := nonpos_of_mul_nonpos_left hl (weight_pos ρ)
    have hh : zeroMult ρ.val ≤ 1 := by exact_mod_cast (sub_nonpos.mp he)
    exact Nat.le_antisymm hh (zetaSeam.one_le_mult z hz)
  · intro h
    rw [← deficit_sum.tsum_eq]
    have he : (fun ρ : NontrivialZero => ((zeroMult ρ.val : ℝ) - 1) * weight ρ) =
        fun _ => 0 := by
      funext ρ
      simp [h ρ.val ρ.property]
    rw [he,tsum_zero]

/-- A single equality for the canonical genus-one normalization. -/
theorem simple_iff_norm :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔
      ‖companion 1‖ = Real.exp (reciprocalConstant / 2) := by
  have hne : 0 < ‖companion 1‖ := norm_pos_iff.mpr (by
    intro he
    have ht := ((companion_zero_iff_zeta _).mp he).2.2
    simp at ht)
  rw [← deficit_zero_iff, deficit]
  constructor
  · intro h
    rw [show reciprocalConstant / 2 = Real.log ‖companion 1‖ by linarith,
      Real.exp_log hne]
  · intro h
    rw [h,Real.log_exp]
    ring

theorem one_width_iff_norm (rh : RiemannHypothesis) :
    (∀ A : ℝ, ∃ T h : ℝ, A ≤ T ∧ 0 < h ∧ h ≤ T ∧
      MeasureTheory.volume.real (VerticalWindows.V T h) < h) ↔
      ‖companion 1‖ = Real.exp (reciprocalConstant / 2) := by
  rw [VerticalWindows.one_width_iff, and_iff_right rh, simple_iff_norm]

open scoped ComplexConjugate
open ActualZeroOrdinate

theorem weight_on_line (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    weight ρ = 1 / (1 / 4 + ρ.val.im ^ 2) := by
  have hl := RH_implies_on_line rh ρ.property
  have he : ρ.val * (1 - ρ.val) = ((1 / 4 + ρ.val.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, Complex.ofReal_re, hl]
      ring
    · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, Complex.ofReal_im, hl]
      ring
  rw [weight,he,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]

/-- Counting both signs gives the full obstruction of one double zero. -/
theorem deficit_of_multiple (rh : RiemannHypothesis) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) (hm : zeroMult z ≠ 1) :
    2 / (1 / 4 + T ^ 2) ≤ deficit := by
  classical
  obtain ⟨h,hp,ht⟩ := mem_cutoff.mp hz
  have hconj : IsNontrivialZero (conj z) := by
    refine ⟨?_,h.2.1,h.2.2⟩
    rw [Zeta23.riemannZeta_conj h.not_trivial.2,h.1,map_zero]
  have hcm : zeroMult (conj z) = zeroMult z := by
    simp only [zeroMult, analyticOrderAt_zeta_conj h.not_trivial.2]
  let r : NontrivialZero := ⟨z,h⟩
  let s : NontrivialZero := ⟨conj z,hconj⟩
  have hne : r ≠ s := by
    intro he
    have hi : z.im = (conj z).im := congrArg (fun w : NontrivialZero => w.val.im) he
    rw [Complex.conj_im] at hi
    linarith
  have hsum := deficit_sum.summable.sum_le_tsum ({r,s} : Finset NontrivialZero)
    (fun i _ => mul_nonneg (sub_nonneg.mpr (mult_ge i)) (weight_pos i).le)
  rw [deficit_sum.tsum_eq,Finset.sum_pair hne,weight_on_line rh,weight_on_line rh] at hsum
  dsimp only [r,s] at hsum
  rw [hcm,Complex.conj_im,neg_sq] at hsum
  have hm2 : (2:ℝ) ≤ zeroMult z := by
    have h1 := zetaSeam.one_le_mult z h
    exact_mod_cast (show 2 ≤ zeroMult z by omega)
  have hi : 1 / (1/4 + T^2) ≤ 1 / (1/4 + z.im^2) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have ha := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (zeroMult z:ℝ)-1 by linarith)
    (by positivity : (0:ℝ) ≤ 1 / (1/4 + z.im^2))
  rw [div_eq_mul_one_div (2:ℝ)]
  rw [one_mul] at ha
  linarith only [ha,hi,hsum]

/-- A finite set of certified distinct locations can be used in any order.
There is no completeness hypothesis on it and no multiplicity weight. -/
theorem finite_test (rh : RiemannHypothesis) {T : ℝ} (S : Finset NontrivialZero)
    (hs : reciprocalConstant - 2 / (1 / 4 + T ^ 2) < ∑ ρ ∈ S, weight ρ) :
    ∀ z ∈ cutoff T, zeroMult z = 1 := by
  intro z hz
  by_contra hm
  have hd := deficit_of_multiple rh hz hm
  have hb := weight_summable.sum_le_tsum S (fun i _ => (weight_pos i).le)
  rw [← log_norm_companion] at hb
  unfold deficit at hd
  linarith

/-- With RH, this family of finite tests is complete for global simplicity.
A finite witness may use locations above its target height. -/
theorem finite_tests_iff (rh : RiemannHypothesis) :
    (∀ T : ℝ, ∃ S : Finset NontrivialZero,
      reciprocalConstant - 2 / (1 / 4 + T ^ 2) < ∑ ρ ∈ S, weight ρ) ↔
    ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro hw
    suffices hs : ∀ T : ℝ, ∀ z ∈ cutoff T, z.re = 1/2 ∧ zeroMult z = 1 from
      (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp hs).2
    intro T z hz
    obtain ⟨S,hS⟩ := hw T
    exact ⟨RH_implies_on_line rh (mem_cutoff.mp hz).1, finite_test rh S hS z hz⟩
  · intro hall T
    have hd := deficit_zero_iff.mpr hall
    rw [deficit,log_norm_companion] at hd
    have hs : HasSum weight reciprocalConstant := by
      rw [sub_eq_zero.mp hd]
      exact weight_summable.hasSum
    have hlt : reciprocalConstant - 2 / (1/4 + T ^ 2) < reciprocalConstant :=
      sub_lt_self _ (by positivity)
    exact (hs.eventually (lt_mem_nhds hlt)).exists

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.log_norm_companion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_norm_companion

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.deficit_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deficit_slope

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.simple_iff_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_norm

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.one_width_iff_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_width_iff_norm

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.deficit_of_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deficit_of_multiple

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.finite_tests_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_tests_iff

end RiemannResearch.Analysis.CompanionEndpoint
