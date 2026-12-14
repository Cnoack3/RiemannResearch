import RiemannResearch.Analysis.RunUniformPhase
import RiemannResearch.Analysis.RunSquareBias
import RiemannResearch.Analysis.RunTriangleWindows
import RiemannResearch.Analysis.RunSignIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-uniform law and mixing for periodic tests

Source: Prime Windows and Fixed Zeros, §§2 and 5. The same iterated
expectation gives both triangular prime statistics. Centered observables
contract on every period shorter than one, uniformly in the starting phase.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

private theorem swap_rectangle {F : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry F)) (hu : ∀ a b, |F a b| ≤ 1)
    (a b c d : ℝ) :
    (∫ t in Icc a b, ∫ s in Icc c d, F t s) = ∫ s in Icc c d, ∫ t in Icc a b, F t s := by
  apply integral_integral_swap
  apply (integrable_const (μ := (volume.restrict (Icc a b)).prod
    (volume.restrict (Icc c d))) (1:ℝ)).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact hu p.1 p.2

private theorem tent_length (x s : ℝ) :
    volume.real (Icc x (x+1) ∩ Icc (s-1) s) = tent x s := by
  rw [Icc_inter_Icc,Real.volume_real_Icc,tent]
  rcases le_total s (x+1) with h|h
  · rw [min_eq_right h,max_eq_left (by linarith : s-1 ≤ x),abs_of_nonpos (by linarith)]
    rw [max_comm]
    congr 1
    ring
  · rw [min_eq_left h,max_eq_right (by linarith : x ≤ s-1),abs_of_nonneg (by linarith)]
    rw [max_comm]
    congr 1
    ring

/-- The triangle is exactly the law obtained by adding two unit uniforms. -/
theorem two_uniforms {f : ℝ → ℝ} (hf : Measurable f) (hu : ∀ x, |f x| ≤ 1) (x : ℝ) :
    uniformMean f 2 x = ∫ s in Icc x (x+2), tent x s * f s := by
  let F := fun t : ℝ => (Icc t (t+1)).indicator f
  have hm : Measurable (Function.uncurry F) := by
    let A := {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1+1}
    have ha : MeasurableSet A := (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
    have he : Function.uncurry F = A.indicator (fun p => f p.2) := by
      funext p
      simp [Function.uncurry,F,A,indicator]
    rw [he]
    exact (hf.comp measurable_snd).indicator ha
  have hb (t s : ℝ) : |F t s| ≤ 1 := by
    by_cases h : s ∈ Icc t (t+1)
    · simpa [F,h] using hu s
    · unfold F; rw [indicator_of_notMem h,abs_zero]; exact zero_le_one
  rw [← show (∫ s in Icc x (x+2), ∫ t in Icc x (x+1), F t s) =
      ∫ s in Icc x (x+2), tent x s * f s from by
        apply setIntegral_congr_fun measurableSet_Icc
        intro s _
        have he : (fun t => F t s) = (Icc (s-1) s).indicator (fun _ => f s) := by
          funext t
          have hi : s ∈ Icc t (t+1) ↔ t ∈ Icc (s-1) s := by
            simp only [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
          simp only [F,indicator,hi]
        dsimp only
        rw [he,setIntegral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,tent_length]]
  rw [← swap_rectangle hm hb]
  change (∫ t in x..x+1, uniformMean f 1 t) = _
  rw [intervalIntegral.integral_of_le
    (by linarith : x ≤ x+1),← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hs : Icc t (t+1) ⊆ Icc x (x+2) := Icc_subset_Icc ht.1 (by linarith [ht.2])
  simp only [uniformMean,F]
  rw [intervalIntegral.integral_of_le (by linarith : t ≤ t+1),
    ← integral_Icc_eq_integral_Ioc,setIntegral_indicator measurableSet_Icc,inter_eq_self_of_subset_right hs]

theorem smallProbability_uniform (j n : ℕ) :
    smallProbability j n =
      uniformMean ((smallSet j (1/j) n).indicator (fun _ => (1:ℝ))) 2 n := by
  let S := smallSet j (1/j) n
  have hm := measurableSet_smallSet j (1/j) n
  have hu (s : ℝ) : |S.indicator (fun _ => (1:ℝ)) s| ≤ 1 := by
    by_cases h : s ∈ S <;> simp [indicator,h]
  rw [two_uniforms (measurable_const.indicator hm) hu]
  have h : (fun s => tent n s * S.indicator (fun _ => (1:ℝ)) s) = S.indicator (tent n) := by
    funext s
    by_cases hs : s ∈ S <;> simp [indicator,hs]
  change _ = ∫ s in Icc (n:ℝ) (n+2), tent n s * S.indicator (fun _ => (1:ℝ)) s
  rw [h,setIntegral_indicator hm,inter_eq_self_of_subset_right
    (show S ⊆ Icc (n:ℝ) (n+2) from fun _ ht => ht.1)]
  rfl

theorem bias_uniform (j n : ℕ) : bias j n = uniformMean (observedSign j) 2 n := by
  rw [two_uniforms (observedSign_measurable j) (fun t => (observedSign_abs j t).le),
    bias,intervalIntegral.integral_of_le (by linarith : (n:ℝ) ≤ n+2),
    ← integral_Icc_eq_integral_Ioc]

private theorem shifted_zero_mean {f : ℝ → ℝ} (hf : Measurable f) (hu : ∀ x, |f x| ≤ 1)
    {p : ℝ} (hp : 0 < p) (hzero : ∀ x : ℝ, (∫ t in x..x+p, f t) = 0)
    (k : ℕ) (x : ℝ) : (∫ t in x..x+p, uniformMean f k t) = 0 := by
  induction k generalizing x with
  | zero => exact hzero x
  | succ k ih =>
    let F := fun t s : ℝ => uniformMean f k (s+t)
    have hm : Measurable (Function.uncurry F) :=
      (uniformMean_measurable hf hu k).comp (measurable_snd.add measurable_fst)
    have hb (t s : ℝ) : |F t s| ≤ 1 := uniformMean_bound hu k _
    rw [intervalIntegral.integral_of_le (by linarith : x ≤ x+p),← integral_Icc_eq_integral_Ioc]
    simp_rw [uniformMean_step,← integral_Icc_eq_integral_Ioc]
    rw [swap_rectangle hm hb x (x+p) 0 1]
    have he (s : ℝ) : (∫ t in Icc x (x+p), F t s) = 0 := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
        (by linarith : x ≤ x+p)]
      simp only [F,add_comm s]
      rw [intervalIntegral.integral_comp_add_right,show x+p+s = x+s+p by ring,ih]
    simp_rw [he]
    simp

/-- Every centered bounded periodic test contracts, uniformly in the starting
point. The zero-integral condition is stated on all translates of the period. -/
theorem uniform_period_contraction {f : ℝ → ℝ} (hf : Measurable f) (hu : ∀ x, |f x| ≤ 1)
    {p : ℝ} (hp : 0 < p) (hzero : ∀ x : ℝ, (∫ t in x..x+p, f t) = 0)
    (k : ℕ) (x : ℝ) : |uniformMean f k x| ≤ p^k := by
  induction k generalizing x with
  | zero => simpa only [uniformMean,pow_zero] using hu x
  | succ k ih =>
    have hi := interval_of_unit (uniformMean_measurable hf hu k) (uniformMean_bound hu k)
    have hz (m : ℕ) : (∫ t in x..x+m*p, uniformMean f k t) = 0 := by
      induction m with
      | zero => simp
      | succ m h =>
        rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← intervalIntegral.integral_add_adjacent_intervals
          (hi x (x+m*p)) (hi _ _),h,shifted_zero_mean hf hu hp hzero,zero_add]
    let m := ⌊1/p⌋₊
    have h₁ : (m:ℝ)*p ≤ 1 := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ 1/p))
    have h₂ : 1 < ((m:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    change |∫ t in x..x+1, uniformMean f k t| ≤ p^(k+1)
    rw [pow_succ,← intervalIntegral.integral_add_adjacent_intervals
      (hi x (x+m*p)) (hi _ (x+1)),hz,zero_add]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=uniformMean f k) (a:=x+m*p) (b:=x+1) (C:=p^k)
      (fun t _ => by simpa only [Real.norm_eq_abs] using ih t)
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ x+1-(x+m*p))] at hle
    refine hle.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RiemannResearch.Analysis.PrimeRuns
