import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two quadratic forms for a finite exponential sum

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, (1.8) and (2.5),
supply the pair weight and the comparison problem. See also Goldston and
Suriajaya, arXiv:2205.06503v2, Lemma 1. Here a finite Schur complement
replaces integration. The second pair form has linearly tapered amplitudes.
No spacing, simplicity, or zero counting hypothesis is used.
-/

noncomputable section
namespace FSZPair

variable {ι : Type*}

/-- Real part of (x + iy)(a - ib) / (1 - id). -/
private def kernel (d x y a b : ℝ) : ℝ :=
  (x * a + y * b - d * (y * a - x * b)) / (1 + d ^ 2)

private def px (v x y : ℝ) : ℝ := (x - v * y) / (1 + v ^ 2)
private def py (v x y : ℝ) : ℝ := (y + v * x) / (1 + v ^ 2)

private theorem split_kernel (v w x y a b : ℝ) :
    kernel (v - w) x y a b =
      px v x y * px w a b + py v x y * py w a b +
      kernel (v - w) (v * px v x y) (v * py v x y)
        (w * px w a b) (w * py w a b) := by
  unfold kernel px py
  field_simp
  ring

private def gram (s : Finset ι) (v x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, kernel (v i - v j) (x i) (y i) (x j) (y j)

private theorem outer (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i * f j) = (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem gram_split (s : Finset ι) (v x y : ι → ℝ) (c : ℝ) :
    let p := fun i => px (v i - c) (x i) (y i)
    let q := fun i => py (v i - c) (x i) (y i)
    gram s v x y = (∑ i ∈ s, p i) ^ 2 + (∑ i ∈ s, q i) ^ 2 +
      gram s v (fun i => (v i - c) * p i) (fun i => (v i - c) * q i) := by
  intro p q
  unfold gram
  rw [← outer s p, ← outer s q]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := split_kernel (v i - c) (v j - c) (x i) (y i) (x j) (y j)
  rw [show v i - c - (v j - c) = v i - v j by ring] at h
  exact h

private theorem gram_nonneg (s : Finset ι) (v x y : ι → ℝ) :
    0 ≤ gram s v x y := by
  classical
  induction s using Finset.induction_on generalizing x y with
  | empty => simp [gram]
  | @insert k s hk ih =>
    rw [gram_split _ _ _ _ (v k)]
    refine add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    simp only [gram, Finset.sum_insert hk]
    simpa [gram, kernel] using ih
      (fun i => (v i - v k) * px (v i - v k) (x i) (y i))
      (fun i => (v i - v k) * py (v i - v k) (x i) (y i))

/-- Lorentzian quadratic form with scaled ordinates v = γ / (2β). -/
def form (s : Finset ι) (v z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, z i * z j / (1 + (v i - v j) ^ 2)

theorem form_nonneg (s : Finset ι) (v z : ι → ℝ) : 0 ≤ form s v z := by
  simpa [form, gram, kernel] using gram_nonneg s v z (fun _ => 0)

/-- Exact residual controlling the real exponential sum. -/
private theorem residual (s : Finset ι) (v z : ι → ℝ) (t c : ℝ) :
    gram s v z (fun i => t * (v i - c) * z i) =
      (1 + t) * form s v z + form s v (fun i => t * (v i - c) * z i) -
      t * (∑ i ∈ s, z i) ^ 2 := by
  unfold gram form
  rw [← outer s z]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold kernel
  field_simp
  ring

theorem real_sum_bound (s : Finset ι) (v z : ι → ℝ) (t c : ℝ) :
    t * (∑ i ∈ s, z i) ^ 2 ≤
      (1 + t) * form s v z + form s v (fun i => t * (v i - c) * z i) := by
  have h := gram_nonneg s v z (fun i => t * (v i - c) * z i)
  rw [residual] at h
  exact sub_nonneg.mp h

/-- The squared modulus of an exponential sum with real amplitudes and phases. -/
def energy (s : Finset ι) (a θ : ι → ℝ) : ℝ :=
  (∑ i ∈ s, a i * Real.cos (θ i)) ^ 2 + (∑ i ∈ s, a i * Real.sin (θ i)) ^ 2

/-- Montgomery's pair sum with a real amplitude at each label. -/
def pair (s : Finset ι) (v a θ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, a i * a j * Real.cos (θ i - θ j) / (1 + (v i - v j) ^ 2)

theorem pair_eq (s : Finset ι) (v a θ : ι → ℝ) :
    pair s v a θ = form s v (fun i => a i * Real.cos (θ i)) +
      form s v (fun i => a i * Real.sin (θ i)) := by
  unfold pair form
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]
  ring

theorem pair_nonneg (s : Finset ι) (v a θ : ι → ℝ) : 0 ≤ pair s v a θ := by
  rw [pair_eq]
  exact add_nonneg (form_nonneg _ _ _) (form_nonneg _ _ _)

/-- Set t = 2β/H and c = b/(2β). The two amplitudes are then a and (γ-b)a/H.
Only information at the terminal height enters. -/
theorem two_forms (s : Finset ι) (v a θ : ι → ℝ) (t c : ℝ) :
    t * energy s a θ ≤
      (1 + t) * pair s v a θ + pair s v (fun i => t * (v i - c) * a i) θ := by
  rw [pair_eq, pair_eq, energy, mul_add, mul_add]
  simp only [mul_assoc]
  have h := add_le_add
    (real_sum_bound s v (fun i => a i * Real.cos (θ i)) t c)
    (real_sum_bound s v (fun i => a i * Real.sin (θ i)) t c)
  simp only [mul_assoc] at h
  exact h.trans_eq (by ring)

end FSZPair

end

noncomputable section
namespace FSZPair
open Filter Topology
variable {ι : Type*}

/-- Product of the two Lorentzian multipliers. This is the finite sum
corresponding to the Laplace average in FSZ, proof of Theorem 4. -/
def smooth (s : Finset ι) (v a θ : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, a i * a j * Real.cos (θ i - θ j) /
    (1 + (v i - v j) ^ 2) / (1 + (v i / β - v j / β) ^ 2)

/-- Change of scale for the unnormalized weighted pair statistic. -/
theorem change_scale (s : Finset ι) (v a θ : ι → ℝ) {β : ℝ} (hβ : 0 < β) :
    pair s (fun i => v i / β) a θ =
      pair s v a θ + (β ^ 2 - 1) * (pair s v a θ - smooth s v a θ β) := by
  unfold pair smooth
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_div]
  field_simp
  ring

/-- A one-sided stability budget. The drop is allowed to be negative. -/
def stable (s : Finset ι) (v a θ : ι → ℝ) (β M : ℝ) : Prop :=
  pair s v a θ ≤ M ∧ β ^ 2 * (pair s v a θ - smooth s v a θ β) ≤ M

theorem stable.bound {s : Finset ι} {v a θ : ι → ℝ} {β M : ℝ} (hβ : 1 ≤ β)
    (h : stable s v a θ β M) : pair s (fun i => v i / β) a θ ≤ 2 * M := by
  obtain ⟨ha,hb⟩ := h
  rw [change_scale _ _ _ _ (by linarith : 0 < β)]
  rcases le_total (smooth s v a θ β) (pair s v a θ) with hh | hh
  · linarith
  · have hm := (pair_nonneg s v a θ).trans ha
    have hk := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ β ^ 2 - 1 by nlinarith) (sub_nonpos.mpr hh)
    linarith

/-- Quantitative transfer at a single height T, with v = γ/2.
No maximum over partial heights occurs. -/
theorem stable_energy (s : Finset ι) (v a θ : ι → ℝ) {T β M : ℝ} (hT : 0 < T)
    (hβ : 1 ≤ β) (hsmall : 2 * β ≤ T) (h₀ : stable s v a θ β M)
    (h₁ : stable s v (fun i => 2 * v i / T * a i) θ β M) :
    β * energy s a θ ≤ 3 * T * M := by
  have hp : 0 < β := by linarith
  have h := two_forms s (fun i => v i / β) a θ (2 * β / T) 0
  have he : (fun i => 2 * β / T * (v i / β - 0) * a i) =
      (fun i => 2 * v i / T * a i) := by
    funext i
    field_simp
    ring
  rw [he] at h
  have hq := h₀.bound hβ
  have hr := h₁.bound hβ
  have hu := mul_le_mul_of_nonneg_right
    (show 1 + 2 * β / T ≤ 2 by linarith [(div_le_one hT).mpr hsmall])
    (pair_nonneg s (fun i => v i / β) a θ)
  have hw : 2 * β / T * energy s a θ ≤ 6 * M := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hT] at hw
  linarith

/-- Arbitrarily large fixed multiples β = b L suffice. For zeta take
L = log T and v = γ/2. The filter can also encode uniformity in x.
An O(T L) upper bound on each baseline and an o(T/L) one-sided drop
supply these budgets for every fixed b. -/
theorem fixed_band_transfer {α : Type*} {l : Filter α}
    (s : α → Finset ι) (v a θ : α → ι → ℝ) (T L : α → ℝ)
    (C : ℝ) (hC : 0 < C)
    (h : ∀ b : ℝ, 1 ≤ b → ∀ᶠ x in l,
      0 < T x ∧ 1 ≤ b * L x ∧ 2 * (b * L x) ≤ T x ∧
      stable (s x) (v x) (a x) (θ x) (b * L x) (C * T x * L x) ∧
      stable (s x) (v x) (fun i => 2 * v x i / T x * a x i) (θ x)
        (b * L x) (C * T x * L x)) :
    Tendsto (fun x => energy (s x) (a x) (θ x) / (T x) ^ 2) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := 1 + 3 * C / ε
  have hb : 1 ≤ b := by
    dsimp [b]
    exact le_add_of_nonneg_right (by positivity)
  have hbε : 3 * C < b * ε := by
    dsimp [b]
    rw [add_mul, div_mul_cancel₀ _ hε.ne']
    linarith
  filter_upwards [h b hb] with x hx
  obtain ⟨hT,hβ,hs,h₀,h₁⟩ := hx
  have hb' : 0 < b := by linarith
  have hL : 0 < L x := pos_of_mul_pos_right (by linarith : 0 < b * L x) hb'.le
  have hE : 0 ≤ energy (s x) (a x) (θ x) := by unfold energy; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ b * L x)
  have hw := stable_energy (s x) (v x) (a x) (θ x) hT hβ hs h₀ h₁
  refine hw.trans_lt ?_
  calc
    3 * T x * (C * T x * L x) = 3 * C * ((T x) ^ 2 * L x) := by ring
    _ < b * ε * ((T x) ^ 2 * L x) := mul_lt_mul_of_pos_right hbε (by positivity)
    _ = _ := by ring

end FSZPair

end

section
namespace FSZPair
variable {ι : Type*}

/-- Montgomery's sum with logarithmic argument u = log x. -/
noncomputable def F (s : Finset ι) (γ : ι → ℝ) (u : ℝ) : ℝ :=
  pair s (fun i => γ i / 2) (fun _ => 1) (fun i => γ i * u)

private theorem entry_deriv (a b u : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (2 * r) *
        (Real.cos (a * r - b * r) / (1 + (a / 2 - b / 2) ^ 2)))
      (2 * Real.exp (2 * u) * kernel (a / 2 - b / 2)
        (Real.cos (a * u)) (Real.sin (a * u)) (Real.cos (b * u)) (Real.sin (b * u))) u := by
  have hd := ((hasDerivAt_id' u).const_mul 2).exp.mul
    ((((hasDerivAt_id' u).const_mul a).sub ((hasDerivAt_id' u).const_mul b)).cos.div_const
      (1 + (a / 2 - b / 2) ^ 2))
  refine hd.congr_deriv ?_
  simp only [Pi.sub_apply, mul_one]
  unfold kernel
  rw [Real.cos_sub, Real.sin_sub]
  ring

/-- Positive derivative via the one-sided Cauchy kernel. -/
private theorem exp_mul_F_deriv (s : Finset ι) (γ : ι → ℝ) (u : ℝ) :
    HasDerivAt (fun r => Real.exp (2 * r) * F s γ r)
      (2 * Real.exp (2 * u) * gram s (fun i => γ i / 2)
        (fun i => Real.cos (γ i * u)) (fun i => Real.sin (γ i * u))) u := by
  simp only [F, pair, gram, one_mul, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact entry_deriv (γ i) (γ j) u

theorem exp_mul_F_monotone (s : Finset ι) (γ : ι → ℝ) :
    Monotone (fun u => Real.exp (2 * u) * F s γ u) := by
  refine monotone_of_hasDerivAt_nonneg (exp_mul_F_deriv s γ) fun u => ?_
  exact mul_nonneg (by positivity) (gram_nonneg _ _ _ _)

/-- In the original variable the loss from x = 1 is at worst x⁻² for x ≥ 1. -/
theorem F_lower (s : Finset ι) (γ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-(2 * u)) * F s γ 0 ≤ F s γ u := by
  have h := exp_mul_F_monotone s γ hu
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

end FSZPair

end

section
namespace FSZPair
open Filter Topology
variable {ι : Type*}

theorem energy_eq (s : Finset ι) (a θ : ι → ℝ) :
    energy s a θ = ∑ i ∈ s, ∑ j ∈ s, a i * a j * Real.cos (θ i - θ j) := by
  unfold energy
  rw [← outer, ← outer]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]
  ring

private theorem F_deriv_eq (s : Finset ι) (γ : ι → ℝ) (u : ℝ) :
    deriv (F s γ) u = ∑ i ∈ s, ∑ j ∈ s,
      -Real.sin (γ i * u - γ j * u) * (γ i - γ j) / (1 + (γ i / 2 - γ j / 2) ^ 2) := by
  apply HasDerivAt.deriv
  change HasDerivAt (fun r => F s γ r) _ u
  simp only [F, pair, one_mul]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [mul_one,Pi.sub_apply] using!
    ((((hasDerivAt_id' u).const_mul (γ i)).sub ((hasDerivAt_id' u).const_mul (γ j))).cos.div_const
      (1 + (γ i / 2 - γ j / 2) ^ 2))

/-- Exact recovery by the differential operator 1 − (d/du)² / 4. -/
theorem F_second (s : Finset ι) (γ : ι → ℝ) (u : ℝ) :
    deriv (deriv (F s γ)) u = 4 *
      (F s γ u - energy s (fun _ => 1) (fun i => γ i * u)) := by
  apply HasDerivAt.deriv
  rw [show deriv (F s γ) = (fun r => ∑ i ∈ s, ∑ j ∈ s,
      -Real.sin (γ i * r - γ j * r) * (γ i - γ j) / (1 + (γ i / 2 - γ j / 2) ^ 2))
      from funext (F_deriv_eq s γ)]
  simp only [F, pair, energy_eq, one_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h := (((((hasDerivAt_id' u).const_mul (γ i)).sub
    ((hasDerivAt_id' u).const_mul (γ j))).sin.neg.mul_const (γ i - γ j)).div_const
      (1 + (γ i / 2 - γ j / 2) ^ 2))
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply,mul_one]
  field_simp
  ring

/-- When F = o(T²), cancellation of the exponential sum is equivalent
to vanishing normalized curvature, along arbitrary parameter filters. -/
theorem curvature_iff {α : Type*} {l : Filter α} (s : α → Finset ι)
    (γ : ι → ℝ) (u T : α → ℝ)
    (h : Tendsto (fun x => F (s x) γ (u x) / (T x) ^ 2) l (𝓝 0)) :
    Tendsto (fun x => deriv (deriv (F (s x) γ)) (u x) / (T x) ^ 2) l (𝓝 0) ↔
      Tendsto (fun x => energy (s x) (fun _ => 1) (fun i => γ i * u x) /
        (T x) ^ 2) l (𝓝 0) := by
  constructor
  · intro h'
    have he := h.sub (h'.div_const 4)
    rw [zero_div, sub_zero] at he
    refine he.congr (fun x => ?_)
    rw [F_second]
    ring
  · intro h'
    have he := (h.sub h').const_mul 4
    rw [sub_zero, mul_zero] at he
    refine he.congr (fun x => ?_)
    rw [F_second]
    ring

end FSZPair

end
