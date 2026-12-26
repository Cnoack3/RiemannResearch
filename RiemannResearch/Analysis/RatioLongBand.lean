import RiemannResearch.Analysis.ReflectedRatio
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite signed pair test for the reflected ratio

See RatioBandComparison.md. The embedding of Dirichlet summands, the
smoothed height law and the diagonal estimate enter through explicit
hypotheses. Each ordered pair occurs once. The two cutoffs are distinct.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.RatioLongBand

variable {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def diag (s : Finset ι) (v : ι → H) : ℝ := ∑ i ∈ s, ‖v i‖ ^ 2

def pairs (s : Finset ι) (v : ι → H) (P : ι → ι → Prop) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s.erase i, if P i j then inner ℝ (v i) (v j) else 0

theorem split_energy (s : Finset ι) (v : ι → H) (P : ι → ι → Prop) :
    ‖∑ i ∈ s, v i‖ ^ 2 = diag s v + pairs s v P + pairs s v (fun i j => ¬ P i j) := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  unfold diag pairs
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, ← Finset.add_sum_erase _ _ hi, real_inner_self_eq_norm_sq, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : P i j <;> simp [h]

/-- Uniform bound on the discarded Fourier coefficients, with an
absolute sum budget. No control of the near pairs is assumed. -/
theorem pairs_bound (s : Finset ι) (v : ι → H) (P : ι → ι → Prop)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ∀ j ∈ s, P i j → |inner ℝ (v i) (v j)| ≤ b * c i * c j) :
    |pairs s v P| ≤ b * (∑ i ∈ s, c i) ^ 2 := by
  classical
  unfold pairs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbs : b * (∑ i ∈ s, c i) = ∑ i ∈ s, b * c i := by rw [Finset.mul_sum]
  rw [sq, ← mul_assoc, hbs, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  have hh : ∀ j ∈ s, 0 ≤ b * c i * c j :=
    fun j hj => mul_nonneg (mul_nonneg hb (hc i hi)) (hc j hj)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset i s) (fun j hj _ => hh j hj))
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_of_mem_erase hj
  by_cases hp : P i j
  · simpa [hp] using h i hi j hj' hp
  · simpa [hp] using hh j hj'

theorem near_spacing {n m t : ℝ} (hn : 0 < n) (hm : n + 1 ≤ m)
    (ht : Real.log (m / n) ≤ t) : 1 ≤ n * (Real.exp t - 1) := by
  have he := Real.exp_le_exp.mpr ht
  have hmp : 0 < m := by linarith
  rw [Real.exp_log (div_pos hmp hn)] at he
  have := (div_le_iff₀ hn).mp he
  nlinarith


/-- In the Gaussian-smoothed dyadic mean, use y = T log(i/j) / log T.
All pairs outside |y| ≤ log T are negligible, even at growing length. -/
theorem gaussian_tail (s : Finset ι) (v : ι → H) (y : ι → ι → ℝ)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (L : ℝ) (hL : 4 ≤ L)
    (hw : (∑ i ∈ s, c i) ^ 2 ≤ Real.exp (L ^ 2 / 4))
    (hg : ∀ i ∈ s, ∀ j ∈ s, |inner ℝ (v i) (v j)| ≤
      Real.exp (-(y i j) ^ 2 / 2) * c i * c j) :
    |pairs s v (fun i j => ¬ |y i j| ≤ L)| ≤ Real.exp (-L) := by
  refine (pairs_bound _ _ _ c hc (Real.exp (-L ^ 2 / 2)) (Real.exp_pos _).le ?_).trans ?_
  · intro i hi j hj hij
    have ht := lt_of_not_ge hij
    have hsq : L^2 ≤ (y i j)^2 := by nlinarith [sq_abs (y i j)]
    have he : Real.exp (-(y i j) ^ 2 / 2) ≤ Real.exp (-L ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (hg i hi j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (hc i hi)) (hc j hj))
  · refine (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith

/-- The Laplace transform identifying the continuous part in the single
shift case. The atom at zero contributes the initial 1. -/
theorem single_transform {A z : ℝ} (ha : 0 < A) (hz : 0 < z) :
    (z+A)^2 / (z*(z+2*A)) = 1 + A/2 * (1/z - 1/(z+2*A)) := by
  field_simp
  ring

/-- The unit vector coming from the trivial coefficient and the regular
part together account for the surviving constant 3/4. -/
theorem smoothed_diagonal {A : ℝ} (ha : 0 < A) (B V E : ℝ → ℝ)
    (hv : Tendsto (fun t => V t - B t) atTop (𝓝 (1 / 2)))
    (he : Tendsto E atTop (𝓝 (1 / (2 * A)))) :
    Tendsto (fun t => (1 + A/2 * (V t - E t)) -
      (3/4 + A/2 * (B t + 1/2))) atTop (𝓝 0) := by
  have ht := ((hv.sub he).const_mul (A/2)).const_add (1/4 - A/4)
  rw [show 1/4 - A/4 + A/2 * (1/2 - 1/(2*A)) = 0 by field_simp; ring] at ht
  exact ht.congr' (Eventually.of_forall fun _ => by ring)

/-- Comparison of squared norms using a uniform norm bound and a
vanishing approximation error. -/
theorem square_stability (X Y : ℝ → H) (C : ℝ) (hx : ∀ᶠ t in atTop, ‖X t‖ ≤ C)
    (hy : Tendsto (fun t => ‖X t - Y t‖) atTop (𝓝 0)) :
    Tendsto (fun t => ‖X t‖ ^ 2 - ‖Y t‖ ^ 2) atTop (𝓝 0) := by
  have ht := hy.mul (hy.const_add (2*C))
  rw [zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hx] with t h
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_comm (‖X t‖ + ‖Y t‖)]
  exact mul_le_mul (abs_norm_sub_norm_le (X t) (Y t))
    (by linarith [neg_le_abs (‖X t‖ - ‖Y t‖), abs_norm_sub_norm_le (X t) (Y t)])
    (by positivity) (norm_nonneg _)


/-- The prime-power coefficient before taking absolute values.
The summation indices give the exponents in the ordered factorizations
of a power of one prime. The phase at index i is exp(-2πi xᵢ u). -/
def primePower {m : ℕ} (s : Finset (Fin m → ℕ)) (z : Fin m → ℂ) (h : ℝ) :=
  ∑ b ∈ s, ∏ i, (if b i = 0 then (1:ℂ) else (h:ℂ) * z i ^ b i)

theorem prime_power_bound {m : ℕ} (s : Finset (Fin m → ℕ)) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hs : ∀ b ∈ s, ∃ i, b i ≠ 0) :
    ‖primePower s z h‖ ≤ s.card * h := by
  classical
  unfold primePower
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨i,hi⟩ := hs b hb
  rw [norm_prod]
  have hf (j : Fin m) :
      ‖(if b j = 0 then (1:ℂ) else (h:ℂ) * z j ^ b j)‖ = if b j = 0 then 1 else h := by
    split <;> simp [norm_mul, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
  simp_rw [hf]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_neg hi]
  refine mul_le_of_le_one_right hh (Finset.prod_le_one ?_ ?_)
  · intro j _
    split <;> simp [hh]
  · intro j _
    split <;> simp [hh']


/-- Equation (8) is equivalent to a limit involving just the near
pairs and a deterministic diagonal term, which may diverge. -/
theorem near_iff (D U K : ℝ → H) (s : ℝ → Finset ι) (v : ℝ → ι → H)
    (P : ℝ → ι → ι → Prop) (B : ℝ → ℝ) (b F r d W : ℝ)
    (hd : Tendsto (fun t => ‖D t‖ ^ 2 + 2 * inner ℝ (D t) (U t)) atTop (𝓝 F))
    (hr : Tendsto (fun t => inner ℝ (U t) (K t)) atTop (𝓝 r))
    (hk : Tendsto (fun t => ‖K t‖ ^ 2) atTop (𝓝 d))
    (hp : Tendsto (fun t => ‖D t + U t‖ ^ 2 - ‖∑ i ∈ s t, v t i‖ ^ 2) atTop (𝓝 0))
    (ha : Tendsto (fun t => diag (s t) (v t) - B t) atTop (𝓝 0))
    (hf : Tendsto (fun t => pairs (s t) (v t) (fun i j => ¬ P t i j)) atTop (𝓝 0)) :
    Tendsto (fun t => ‖U t - b • K t‖ ^ 2) atTop (𝓝 (W - F - 2*b*r + b^2*d)) ↔
      Tendsto (fun t => B t + pairs (s t) (v t) (P t)) atTop (𝓝 W) := by
  rw [← ReflectedRatio.joint_match_iff D U K b F r d W hd hr hk]
  have he : Tendsto (fun t => ‖D t + U t‖ ^ 2 -
      (B t + pairs (s t) (v t) (P t))) atTop (𝓝 0) := by
    have h := (hp.add ha).add hf
    simp only [zero_add] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    rw [split_energy (s t) (v t) (P t)]
    ring
  constructor
  · intro h
    simpa only [sub_zero, sub_sub_cancel] using h.sub he
  · intro h
    simpa only [zero_add, sub_add_cancel] using he.add h

theorem one_shift_iff (A : ℝ) (B O : ℝ → ℝ) :
    Tendsto (fun t => 3/4 + A/2 * (B t + 1/2) + O t) atTop (𝓝 (1+A/2)) ↔
      Tendsto (fun t => O t + A/2 * B t) atTop (𝓝 ((1+A)/4)) := by
  constructor
  · intro h
    have he := h.sub_const (3/4 + A/4)
    rw [show 1+A/2-(3/4+A/4) = (1+A)/4 by ring] at he
    exact he.congr' (Eventually.of_forall fun _ => by ring)
  · intro h
    have he := h.add_const (3/4 + A/4)
    rw [show (1+A)/4+(3/4+A/4) = 1+A/2 by ring] at he
    exact he.congr' (Eventually.of_forall fun _ => by ring)

/-- The difference of two cutoffs is determined without the existence
of a limiting mean square for the ratio. -/
theorem cutoff_difference (X B₁ B₂ O₁ O₂ : ℝ → ℝ)
    (h₁ : Tendsto (fun t => X t - (B₁ t + O₁ t)) atTop (𝓝 0))
    (h₂ : Tendsto (fun t => X t - (B₂ t + O₂ t)) atTop (𝓝 0)) :
    Tendsto (fun t => (O₂ t - O₁ t) + (B₂ t - B₁ t)) atTop (𝓝 0) := by
  have h := h₁.sub h₂
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => by ring)

end RiemannResearch.Analysis.RatioLongBand
