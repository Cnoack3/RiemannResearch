import RiemannResearch.Analysis.RunOrbitPair
import RiemannResearch.Analysis.RunOrbitSmall
import RiemannResearch.Analysis.RunBlocks
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar small-value bounds from uniform orbit counts

Source: user-provided compact-orbit argument. Integrating the uniform
finite-block inequality gives the Haar estimate directly. Left invariance
suffices. In particular this applies on the closure of the cyclic
subgroup, without a connectedness or independence assumption.
-/

noncomputable section
open Filter MeasureTheory
namespace RiemannResearch.Analysis.PrimeRuns.Orbit

theorem haar_small {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (g : G) (F : G → ℝ) (hf : Measurable F)
    (h : Rare (fun t x n => |F (g ^ n * x)| < t)) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ μ.real {x | |F x| ≤ ε} < δ) ∧
      μ {x | F x = 0} = 0 := by
  classical
  have bound (δ : ℝ) (hd : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ μ.real {x | |F x| ≤ ε} < δ := by
    obtain ⟨e,he,hK⟩ := h _ (half_pos hd)
    obtain ⟨K,hK,hp⟩ := (hK.and (eventually_gt_atTop 0)).exists
    have hk : (0:ℝ) < K := by exact_mod_cast hp
    let S := {x | |F x| ≤ e / 2}
    have hs : MeasurableSet S := measurableSet_le hf.abs measurable_const
    let U := fun n : ℕ => (fun x : G => g ^ n * x) ⁻¹' S
    have hu (n : ℕ) : MeasurableSet (U n) :=
      hs.preimage (measurePreserving_mul_left μ (g ^ n)).measurable
    let f := fun n => (U n).indicator (1 : G → ℝ)
    have hi (n : ℕ) : Integrable (f n) μ :=
      (integrable_const (1 : ℝ)).indicator (hu n)
    have heq (n : ℕ) : ∫ x, f n x ∂μ = μ.real S := by
      unfold f
      rw [integral_indicator_one (hu n)]
      unfold U Measure.real
      rw [measure_preimage_mul]
    have hsum : (∫ x, ∑ n ∈ Finset.range K, f n x ∂μ) = (K:ℝ) * μ.real S := by
      rw [integral_finsetSum _ (fun n _ => hi n)]
      simp [heq]
    have le (x : G) : (∑ n ∈ Finset.range K, f n x) ≤ δ / 2 * K := by
      have hc := hK e he le_rfl x
      rw [fraction_zero,div_lt_iff₀ hk] at hc
      refine le_trans ?_ hc.le
      rw [← Finset.sum_boole]
      apply Finset.sum_le_sum
      intro n _
      change (U n).indicator 1 x ≤ if |F (g ^ n * x)| < e then (1:ℝ) else 0
      rw [Set.indicator]
      split_ifs with ha hb
      · exact le_rfl
      · exact (hb (lt_of_le_of_lt (show |F (g ^ n * x)| ≤ e/2 from ha)
          (half_lt_self he))).elim
      · exact zero_le_one
      · exact le_rfl
    have hm := integral_mono (integrable_finsetSum (Finset.range K) (fun n _ => hi n))
      (integrable_const (δ / 2 * K)) le
    rw [hsum,integral_const] at hm
    have hunit : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [hunit,one_smul,mul_comm] at hm
    exact ⟨e/2,half_pos he,lt_of_le_of_lt (le_of_mul_le_mul_right hm hk) (half_lt_self hd)⟩
  refine ⟨bound,?_⟩
  apply (measureReal_eq_zero_iff (μ := μ) (s := {x | F x = 0})).mp
  by_contra hn
  obtain ⟨e,he,hlt⟩ := bound _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
  apply hlt.not_ge
  refine measureReal_mono ?_
  intro x hx
  change |F x| ≤ e
  rw [show F x = 0 from hx,abs_zero]
  exact he.le

/-- Complex coordinates on any subgroup of the two-torus. -/
def torusWave (a b θ φ : ℝ) (x : Circle × Circle) : ℝ :=
  2 * (((a : ℂ) * rot (θ/2)) * (x.1 : ℂ)).re +
  2 * (((b : ℂ) * rot (φ/2)) * (x.2 : ℂ)).re

theorem haar_pair (H : Subgroup (Circle × Circle)) (g : H)
    (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {a b θ φ : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hθ : (g.val.1 : ℂ) = rot θ) (hφ : (g.val.2 : ℂ) = rot φ)
    (hirr : Irrational (θ / (2 * Real.pi)) ∨ Irrational (φ / (2 * Real.pi))) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      μ.real {x | |torusWave a b θ φ x.val| ≤ ε} < δ) ∧
      μ {x | torusWave a b θ φ x.val = 0} = 0 := by
  let A := fun x : H => ((a : ℂ) * rot (θ/2)) * (x.val.1 : ℂ)
  let B := fun x : H => ((b : ℂ) * rot (φ/2)) * (x.val.2 : ℂ)
  have hA (x : H) : ‖A x‖ = a := by
    simp [A,Circle.norm_coe,rot_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hB (x : H) : ‖B x‖ = b := by
    simp [B,Circle.norm_coe,rot_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  have hc : Continuous (fun x : H => torusWave a b θ φ x.val) := by
    unfold torusWave
    fun_prop
  apply haar_small μ g _ hc.measurable
  refine (small_pair A B hA hB ha hb hne hirr).mono ?_
  intro t _ x n hh
  have he : torusWave a b θ φ (g ^ n * x).val =
      2 * (A x * rot θ ^ n).re + 2 * (B x * rot φ ^ n).re := by
    clear hh
    have h₁ : (g.val ^ n).1 = g.val.1 ^ n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ,Prod.fst_mul,ih,pow_succ]
    have h₂ : (g.val ^ n).2 = g.val.2 ^ n := by
      clear h₁
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ,Prod.snd_mul,ih,pow_succ]
    simp only [torusWave,Subgroup.coe_mul,Subgroup.coe_pow,Prod.fst_mul,Prod.snd_mul,
      h₁,h₂,Circle.coe_mul,Circle.coe_pow,hθ,hφ,A,B]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  rwa [he] at hh

#print axioms haar_small
#print axioms haar_pair
end RiemannResearch.Analysis.PrimeRuns.Orbit
