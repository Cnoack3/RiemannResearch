import RiemannResearch.RH.NymanFiniteTrialResidual
import RiemannResearch.RH.NymanGeneratorModulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # An endpoint cost for rational trial parameters

With zero parameter-weighted coefficient sum, the physical trial vanishes
above its largest parameter. The exact split gives a first-order denominator
cost even for free numerators and pairwise coprime denominators.
-/
noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

variable {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)

theorem zero_moment_endpoint_split {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (ha : ∀ i ∈ S, a i ∈ Icc (0 : ℝ) b) (hm : ∑ i ∈ S, c i * (a i : ℂ) = 0) :
    ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 =
      (∫ t in Ioc (0 : ℝ) b, ‖trialResidualFunction S c a t‖^2) + (1-b) := by
  rw [finiteTrialResidual_norm_sq_split S c a
    (fun i hi => ⟨(ha i hi).1, (ha i hi).2.trans hb.2⟩) hb.1 hb.2]
  congr 1
  calc
    _ = ∫ _t in Ioc b (1 : ℝ), (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht' : 0 < t := hb.1.trans_lt ht.1
      have hg (i : ι) (hi : i ∈ S) :
          c i * generatorFunction (a i) t = (c i * (a i : ℂ)) * (⌊1/t⌋ : ℂ) := by
        have hfl : ⌊a i/t⌋ = 0 := Int.floor_eq_zero_iff.mpr
          ⟨div_nonneg (ha i hi).1 ht'.le,(div_lt_one ht').2 ((ha i hi).2.trans_lt ht.1)⟩
        unfold generatorFunction
        rw [realGenerator_eq_floor_difference, hfl]
        push_cast
        ring
      simp only [trialResidualFunction, Finset.sum_congr rfl hg, ← Finset.sum_mul,
        hm, zero_mul, sub_zero, norm_one, one_pow]
    _ = 1-b := by rw [← intervalIntegral.integral_of_le hb.2, intervalIntegral.integral_const]; simp

theorem denominator_cap_error_lower (b p : ι → ℕ) {P : ℕ} (hP : 0 < P)
    (hproper : ∀ i ∈ S, b i < p i) (hcap : ∀ i ∈ S, p i ≤ P)
    (hm : ∑ i ∈ S, c i * (((b i : ℝ)/p i : ℝ) : ℂ) = 0) :
    1/(P : ℝ) ≤ ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ)/p i)‖^2 := by
  have hPr : (0 : ℝ) < P := by positivity
  have hp1 : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hB : 1-1/(P : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have := (div_le_one hPr).2 hp1
      linarith
    · have : 0 ≤ 1/(P : ℝ) := by positivity
      linarith
  have ha (i : ι) (hi : i ∈ S) : (b i : ℝ)/p i ∈ Icc (0 : ℝ) (1-1/(P : ℝ)) := by
    have hp : (0 : ℝ) < p i := by exact_mod_cast (Nat.zero_le (b i)).trans_lt (hproper i hi)
    have hbi : (b i : ℝ) + 1 ≤ p i := by exact_mod_cast hproper i hi
    have hpi : (p i : ℝ) ≤ P := by exact_mod_cast hcap i hi
    refine ⟨by positivity, ?_⟩
    have hle : 1/(P : ℝ) ≤ 1/(p i : ℝ) := one_div_le_one_div_of_le hp hpi
    have hle' : (b i : ℝ)/p i ≤ 1-1/(p i : ℝ) := by
      apply (div_le_iff₀ hp).2
      rw [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul]
      linarith
    linarith
  rw [zero_moment_endpoint_split S _ c hB ha hm]
  have he : 0 ≤ ∫ t in Ioc (0 : ℝ) (1-1/(P : ℝ)),
      ‖trialResidualFunction S c (fun i => (b i : ℝ)/p i) t‖^2 :=
    integral_nonneg (fun t => sq_nonneg _)
  linarith only [he]

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.zero_moment_endpoint_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zero_moment_endpoint_split
/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.denominator_cap_error_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms denominator_cap_error_lower

end RiemannResearch.RH.Burnol.ContinuousNyman
