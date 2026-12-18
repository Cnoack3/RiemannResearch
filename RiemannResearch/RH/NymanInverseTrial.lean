import RiemannResearch.RH.NymanDilationDifference
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite polynomial inversion of a Nyman dilation difference

Source: user-provided argument for the linearly tapered inverse, following
`NymanDilationDifference` (9f46bf47). The polynomial is indexed backwards:
the coefficient of the identity at length m is f m, the last is f 1.
No hypothesis about zeros or independent saturation enters these bounds.
-/

noncomputable section
open Set
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman

def stepMap {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) (c : ℂ) : Hilbert →L[ℂ] Hilbert :=
  c • dilation b hb

variable {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) (c : ℂ)

theorem step_norm (z : Hilbert) :
    ‖stepMap hb c z‖ = ‖c‖ * Real.sqrt b * ‖z‖ := by
  simp [stepMap, norm_smul, norm_dilation, mul_assoc]

theorem step_pair (z : Hilbert) :
    inner ℂ unitVector (stepMap hb c z) = (c * (b : ℂ)) * inner ℂ unitVector z := by
  simp [stepMap, inner_smul_right, unit_dilation_pair, mul_assoc]

def invTrial (T : Hilbert →L[ℂ] Hilbert) (f : ℕ → ℝ) (x : Hilbert) : ℕ → Hilbert
  | 0 => 0
  | m+1 => f (m+1) • x + T (invTrial T f x m)

def gapWeight (f : ℕ → ℝ) (j : ℕ) : ℝ := f j - f (j-1)

variable (T : Hilbert →L[ℂ] Hilbert) (f : ℕ → ℝ) (x : Hilbert)

private theorem map_real_smul (a : ℝ) (z : Hilbert) :
    T (a • z) = a • T z := (T.restrictScalars ℝ).map_smul a z

theorem invTrial_eq_sum (m : ℕ) :
    invTrial T f x m = ∑ i ∈ Finset.range m, f (m-i) • (T^i) x := by
  induction m with
  | zero => simp [invTrial]
  | succ m ih =>
    rw [invTrial, ih, Finset.sum_range_succ', map_sum, add_comm]
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_zero, one_apply_eq_self]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ', mul_apply_eq_comp, map_real_smul]

private theorem swap_residual {u v w : Hilbert} (h : u - v = w) : v = u - w := by
  rw [← h]
  abel

/-- Arbitrary inverse polynomial. The leading mass need not be one. -/
theorem invTrial_identity (hf : f 0 = 0) (u : Hilbert) (m : ℕ) :
    f m • u - invTrial T f x m =
      T (invTrial T (gapWeight f) u m) + invTrial T f (u - T u - x) m := by
  induction m with
  | zero => simp [invTrial, hf]
  | succ m ih =>
    have h := congrArg T ih
    rw [map_sub, map_add, map_real_smul] at h
    rw [invTrial, invTrial, invTrial, map_add, map_real_smul]
    simp only [gapWeight, Nat.add_sub_cancel] at h ⊢
    rw [sub_smul, smul_sub, smul_sub, swap_residual h]
    abel

def weightSum (g : ℕ → ℝ) (m : ℕ) := ∑ j ∈ Finset.range m, g (j+1)

theorem weightSum_succ (m : ℕ) : weightSum f (m+1) = weightSum f m + f (m+1) :=
  Finset.sum_range_succ _ _

theorem invTrial_norm (hc : ‖c‖ * Real.sqrt b ≤ 1) (hf : ∀ j, 0 ≤ f j) (m : ℕ) :
    ‖invTrial (stepMap hb c) f x m‖ ≤ weightSum f m * ‖x‖ := by
  induction m with
  | zero => simp [invTrial, weightSum]
  | succ m ih =>
    rw [invTrial, weightSum_succ, add_mul, add_comm (_ * ‖x‖)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simp [norm_smul, abs_of_nonneg (hf _)]
    · rw [step_norm]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans ih

private theorem energy_step {r a p : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    a^2 + 2 * (a * (r*p)) + r * (a+r*p)^2 ≤
      r*p^2 + (1+r)/(1-r) * a^2 := by
  have h : 0 < 1 - r := sub_pos.mpr hr1
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hr (by linarith : 0 ≤ 1+r))
    (sq_nonneg (a-(1-r)*p))]

theorem step_pair_norm (hc : ‖c‖ * Real.sqrt b = 1) (z : Hilbert) :
    ‖inner ℂ unitVector (stepMap hb c z)‖ =
      Real.sqrt b * ‖inner ℂ unitVector z‖ := by
  rw [step_pair, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb.1]
  rw [show ‖c‖ * b = Real.sqrt b by
    calc
      _ = ‖c‖ * (Real.sqrt b * Real.sqrt b) := by rw [Real.mul_self_sqrt hb.1.le]
      _ = _ := by rw [← mul_assoc, hc, one_mul]]

/-- The end term is retained in the finite energy bound. -/
theorem invTrial_energy (hb1 : b < 1) (hc : ‖c‖ * Real.sqrt b = 1)
    (hf : ∀ j, 0 ≤ f j) (m : ℕ) :
    let v := invTrial (stepMap hb c) f unitVector m
    ‖v‖^2 + Real.sqrt b * ‖inner ℂ unitVector v‖^2 ≤
      (1+Real.sqrt b)/(1-Real.sqrt b) * weightSum (fun j => f j ^ 2) m := by
  induction m with
  | zero => simp [invTrial, weightSum]
  | succ m ih =>
    let z := invTrial (stepMap hb c) f unitVector m
    let T := stepMap hb c
    let a := f (m+1)
    let r := Real.sqrt b
    let p := ‖inner ℂ unitVector z‖
    have ha : 0 ≤ a := hf _
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr1 : r < 1 := by
      have hs : r^2 = b := Real.sq_sqrt hb.1.le
      nlinarith
    have hu : ‖a • unitVector‖ = a := by simp [norm_smul, abs_of_nonneg ha, unitVector_norm]
    have ht : ‖T z‖ = ‖z‖ := by dsimp [T]; rw [step_norm, hc, one_mul]
    have hp : ‖inner ℂ unitVector (T z)‖ = r*p := step_pair_norm hb c hc z
    have hp' : ‖inner ℂ unitVector (a • unitVector + T z)‖ ≤ a + r*p := by
      rw [inner_add_right, ← hp]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      simpa only [unitVector_norm, hu, one_mul] using
        (norm_inner_le_norm (𝕜 := ℂ) unitVector (a • unitVector))
    have hs : ‖inner ℂ (a • unitVector) (T z)‖ = a * (r*p) := by
      have h : a • unitVector = (a • (1 : ℂ)) • unitVector := by
        rw [smul_assoc, one_smul]
      rw [h, inner_smul_left, norm_mul, Complex.norm_conj, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ha, norm_one, mul_one, hp]
    have he : ‖a • unitVector + T z‖^2 ≤ a^2 + ‖z‖^2 + 2 * (a*(r*p)) := by
      rw [@norm_add_sq ℂ, hu, ht, ← hs]
      have h : RCLike.re (inner ℂ (a • unitVector) (T z)) ≤
          ‖inner ℂ (a • unitVector) (T z)‖ := Complex.re_le_norm _
      linarith only [h]
    change ‖a • unitVector + T z‖^2 + r * ‖inner ℂ unitVector (a • unitVector + T z)‖^2 ≤ _
    rw [weightSum_succ, mul_add]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp' 2) hr
    linarith only [he, h, energy_step (a := a) (p := p) hr hr1, ih]

/-- A mass at time zero can save one entire iterate. -/
theorem invTrial_origin (hf : f 0 = 0) (u : Hilbert) (m : ℕ) :
    f (m+1) • u - invTrial T f x m =
      invTrial T (gapWeight f) u (m+1) + invTrial T f (u - T u - x) m := by
  rw [invTrial, add_assoc, ← invTrial_identity T f x hf]
  simp only [gapWeight, Nat.add_sub_cancel, sub_smul]
  abel

private theorem invTrial_energy_le (hb1 : b < 1) (hc : ‖c‖ * Real.sqrt b = 1)
    (hf : ∀ j, 0 ≤ f j) (m : ℕ) :
    ‖invTrial (stepMap hb c) f unitVector m‖ ≤
      Real.sqrt ((1+Real.sqrt b)/(1-Real.sqrt b) * weightSum (fun j => f j ^ 2) m) := by
  apply Real.le_sqrt_of_sq_le
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
    (invTrial_energy hb c f hb1 hc hf m)

def linearTaper (m j : ℕ) : ℝ := (j : ℝ) / m

theorem linearTaper_coeff {m i : ℕ} (hm : 0 < m) (hi : i < m) :
    linearTaper m (m - i) = 1 - (i : ℝ) / m := by
  rw [linearTaper, Nat.cast_sub hi.le, sub_div, div_self (by positivity)]

theorem linearTaper_gap (m : ℕ) (j : ℕ) :
    gapWeight (linearTaper m) (j+1) = 1 / (m : ℝ) := by
  simp [gapWeight, linearTaper, add_div]

theorem linearTaper_identity {m : ℕ} (hm : 0 < m) :
    unitVector - invTrial T (linearTaper m) x m =
      (1 / (m : ℝ)) • (∑ i ∈ Finset.range m, (T^(i+1)) unitVector) +
        invTrial T (linearTaper m) (unitVector - T unitVector - x) m := by
  have h := invTrial_identity T (linearTaper m) x (by simp [linearTaper]) unitVector m
  rw [show linearTaper m m = 1 by exact div_self (by positivity), one_smul] at h
  rw [h, invTrial_eq_sum, map_sum, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  rw [show m-i = m-i-1+1 by omega, linearTaper_gap, map_real_smul, pow_succ',
    mul_apply_eq_comp]

private theorem linear_mass (m n : ℕ) :
    weightSum (linearTaper m) n = (n : ℝ) * (n+1) / (2*m) := by
  induction n with
  | zero => simp [weightSum]
  | succ n ih =>
    rw [weightSum_succ, ih, linearTaper]
    push_cast
    ring

theorem linearTaper_bound (hb1 : b < 1) (hc : ‖c‖ * Real.sqrt b = 1)
    {m : ℕ} (hm : 0 < m) :
    ‖unitVector - invTrial (stepMap hb c) (linearTaper m) x m‖ ≤
      Real.sqrt ((1+Real.sqrt b)/((1-Real.sqrt b)*m)) +
      ((m : ℝ)+1)/2 * ‖unitVector - stepMap hb c unitVector - x‖ := by
  have hm' : (0 : ℝ) < m := by positivity
  have h := invTrial_identity (stepMap hb c) (linearTaper m) x
    (by simp [linearTaper]) unitVector m
  rw [show linearTaper m m = 1 by exact div_self hm'.ne', one_smul] at h
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [step_norm, hc, one_mul]
    have hg : ∀ j, 0 ≤ gapWeight (linearTaper m) j := by
      rintro (_|j)
      · simp [gapWeight]
      · rw [linearTaper_gap]; positivity
    refine (invTrial_energy_le hb c _ hb1 hc hg m).trans_eq ?_
    simp only [weightSum, linearTaper_gap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    field_simp
  · refine (invTrial_norm hb c (linearTaper m) _ hc.le
      (fun j => by unfold linearTaper; positivity) m).trans_eq ?_
    rw [linear_mass]
    field_simp

/-- A quadratic inverse gives linearly decreasing probabilities on 0,...,m. -/
def quadTaper (n j : ℕ) : ℝ := (j : ℝ) * (j+1) / ((n : ℝ)*(n+1))

theorem quadTaper_gap (n j : ℕ) :
    gapWeight (quadTaper n) (j+1) = 2 * ((j:ℝ)+1) / ((n:ℝ)*(n+1)) := by
  simp only [gapWeight, quadTaper, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

private theorem quad_mass (n m : ℕ) :
    weightSum (quadTaper n) m = (m : ℝ) * (m+1) * (m+2) / (3*((n:ℝ)*(n+1))) := by
  induction m with
  | zero => simp [weightSum]
  | succ m ih =>
    rw [weightSum_succ, ih, quadTaper]
    push_cast
    by_cases hn : n = 0
    · simp [hn]
    field_simp
    ring

private theorem quad_sq (n m : ℕ) :
    weightSum (fun j => gapWeight (quadTaper n) j ^ 2) m =
      2 * (m : ℝ) * (m+1) * (2*m+1) / (3*((n:ℝ)*(n+1))^2) := by
  induction m with
  | zero => simp [weightSum]
  | succ m ih =>
    rw [weightSum_succ, ih, quadTaper_gap]
    push_cast
    by_cases hn : n = 0
    · simp [hn]
    field_simp
    ring

theorem quadTaper_mass (m : ℕ) :
    weightSum (quadTaper (m+1)) m = (m : ℝ)/3 := by
  rw [quad_mass]
  push_cast
  field_simp
  ring

theorem quadTaper_energy (m : ℕ) :
    weightSum (fun j => gapWeight (quadTaper (m+1)) j ^ 2) (m+1) =
      2 * (2*(m:ℝ)+3) / (3*(m+1)*(m+2)) := by
  rw [quad_sq]
  push_cast
  field_simp
  ring

theorem quadTaper_bound (hb1 : b < 1) (hc : ‖c‖ * Real.sqrt b = 1) (m : ℕ) :
    ‖unitVector - invTrial (stepMap hb c) (quadTaper (m+1)) x m‖ ≤
      Real.sqrt ((1+Real.sqrt b)/(1-Real.sqrt b) *
        (2 * (2*(m:ℝ)+3) / (3*(m+1)*(m+2)))) +
      (m : ℝ)/3 * ‖unitVector - stepMap hb c unitVector - x‖ := by
  have h := invTrial_origin (stepMap hb c) (quadTaper (m+1)) x
    (by simp [quadTaper]) unitVector m
  rw [show quadTaper (m+1) (m+1) = 1 by unfold quadTaper; exact div_self (by positivity),
    one_smul] at h
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← quadTaper_energy]
    apply invTrial_energy_le hb c _ hb1 hc
    rintro (_|j)
    · simp [gapWeight]
    · rw [quadTaper_gap]; positivity
  · rw [← quadTaper_mass]
    exact invTrial_norm hb c _ _ hc.le (fun j => by unfold quadTaper; positivity) m

private theorem gap_moment (g : ℕ → ℝ) (hg : g 0 = 0) (m : ℕ) :
    weightSum (fun j => (j : ℝ) * gapWeight g j) (m+1) =
      ((m : ℝ)+1) * g (m+1) - weightSum g m := by
  induction m with
  | zero => simp [weightSum, gapWeight, hg]
  | succ m ih =>
    rw [weightSum_succ, ih, weightSum_succ g m]
    simp only [gapWeight, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- At a fixed horizon, endpoint and coefficient sum, the loss in the
squared-weight bound is exactly the squared distance between the increments. -/
theorem quadTaper_optimal (g : ℕ → ℝ) (hg : g 0 = 0) (m : ℕ) (hend : g (m + 1) = 1)
    (hmass : weightSum g m = (m : ℝ) / 3) :
    let f := quadTaper (m+1)
    weightSum (fun j => gapWeight g j ^ 2) (m+1) =
      weightSum (fun j => gapWeight f j ^ 2) (m+1) +
      weightSum (fun j => (gapWeight g j - gapWeight f j)^2) (m+1) := by
  let f := quadTaper (m+1)
  let d := ((m:ℝ)+1)*((m:ℝ)+2)
  have hf : f (m+1) = 1 := by unfold f quadTaper; exact div_self (by positivity)
  have h : weightSum (fun j => (j : ℝ) * gapWeight g j) (m+1) -
      weightSum (fun j => (j : ℝ) * gapWeight f j) (m+1) = 0 := by
    rw [gap_moment g hg, gap_moment f (by simp [f, quadTaper]), hend, hf, hmass,
      quadTaper_mass, sub_self]
  dsimp only
  rw [← add_zero (weightSum _ _ + _), ← mul_zero (4/d), ← h]
  unfold weightSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [f, d]
  rw [quadTaper_gap]
  push_cast
  field_simp
  ring

/-- Finite Neumann inversion with the exact terminal term. -/
theorem neumann_identity (u : Hilbert) (m : ℕ) :
    u - invTrial T (fun _ => 1) x m =
      (T^m) u + invTrial T (fun _ => 1) (u - T u - x) m := by
  induction m with
  | zero => simp [invTrial]
  | succ m ih =>
    have h := congrArg T ih
    rw [map_sub, map_add] at h
    rw [invTrial, invTrial, one_smul, one_smul, pow_succ',
      mul_apply_eq_comp, swap_residual h]
    abel

theorem norm_step_pow (m : ℕ) :
    ‖(stepMap hb c ^ m) x‖ = (‖c‖ * Real.sqrt b)^m * ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, step_norm, ih, pow_succ']
    ring

theorem neumann_bound (hc : ‖c‖ * Real.sqrt b < 1) (m : ℕ) :
    let q := ‖c‖ * Real.sqrt b
    ‖unitVector - invTrial (stepMap hb c) (fun _ => 1) x m‖ ≤
      q^m + (1-q^m)/(1-q) * ‖unitVector - stepMap hb c unitVector - x‖ := by
  let q := ‖c‖ * Real.sqrt b
  have h : (1-q^m)/(1-q) = ∑ i ∈ Finset.range m, q^i :=
    (div_eq_iff (sub_pos.mpr hc).ne').mpr (geom_sum_mul_neg q m).symm
  dsimp only
  rw [neumann_identity, h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_step_pow, unitVector_norm, mul_one]
  · rw [invTrial_eq_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [one_smul, norm_step_pow]

private theorem quad_numeric {A ε t : ℝ} (hA : 0 < A) (he : 0 < ε) (ht : 0 < t)
    (heq : t ^ 3 * ε ^ 2 = 3 * A) (m : ℕ) (hm : (m : ℝ) ≤ t) (hm' : t ≤ m + 1) :
    Real.sqrt (A * (2 * (2*(m:ℝ)+3) / (3*(m+1)*(m+2)))) + (m:ℝ)/3 * ε ≤ t*ε := by
  have h₁ : A * (2 * (2*(m:ℝ)+3) / (3*(m+1)*(m+2))) ≤ 4*A / (3*t) := by
    have hh : 2*(2*(m:ℝ)+3)*t ≤ 4*(m+1)*(m+2) := by
      nlinarith [mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2*(2*(m:ℝ)+3))]
    field_simp
    nlinarith only [hh, mul_le_mul_of_nonneg_left hh hA.le]
  have h₂ : 4*A / (3*t) = (2*t*ε/3)^2 := by
    field_simp
    nlinarith only [heq]
  have hs := Real.sqrt_le_iff.mpr ⟨(by positivity : 0 ≤ 2*t*ε/3), h₁.trans_eq h₂⟩
  linarith only [hs, mul_le_mul_of_nonneg_right hm he.le]

/-- Optimize the relaxed bound by rounding the real balancing point down.
The hypothesis ε > 0 includes an exact input by allowing any positive budget. -/
theorem quadTaper_optimized (hb1 : b < 1) (hc : ‖c‖ * Real.sqrt b = 1)
    {ε : ℝ} (he : 0 < ε) (hx : ‖unitVector - stepMap hb c unitVector - x‖ ≤ ε) :
    let A := (1+Real.sqrt b)/(1-Real.sqrt b)
    let m := ⌊(3*A/ε^2) ^ (1/3 : ℝ)⌋₊
    ‖unitVector - invTrial (stepMap hb c) (quadTaper (m+1)) x m‖^6 ≤
      9*A^2*ε^2 := by
  let A := (1+Real.sqrt b)/(1-Real.sqrt b)
  have h1 : Real.sqrt b < 1 := by nlinarith [Real.sq_sqrt hb.1.le]
  have hA : 0 < A := div_pos (by positivity) (sub_pos.mpr h1)
  let t := (3*A/ε^2) ^ (1/3 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have heq : t^3 * ε^2 = 3*A := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 3*A/ε^2)]
    norm_num
    field_simp
  let m := ⌊t⌋₊
  have h : ‖unitVector - invTrial (stepMap hb c) (quadTaper (m+1)) x m‖ ≤ t * ε := by
    refine (quadTaper_bound hb c x hb1 hc m).trans ?_
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by positivity))) ?_
    exact quad_numeric hA he ht heq m (Nat.floor_le ht.le) (Nat.lt_floor_add_one t).le
  refine (pow_le_pow_left₀ (norm_nonneg _) h 6).trans_eq ?_
  change (t*ε)^6 = 9*A^2*ε^2
  calc
    _ = (t^3 * ε^2)^2 * ε^2 := by ring
    _ = _ := by rw [heq]; ring

/-- Scalar bound of the original linear inverse at real length s. -/
def linearCost (A ε s : ℝ) := Real.sqrt (A/s) + (s+1)/2 * ε

/-- The exact continuous optimization loss at any positive length.
The positive balancing point is specified algebraically. -/
theorem linearCost_excess {A ε s t : ℝ} (hε : 0 < ε) (hs : 0 < s) (ht : 0 < t)
    (h : t ^ 3 * ε ^ 2 = A) :
    let y := Real.sqrt (t/s)
    linearCost A ε s = (3*t+1)/2 * ε + s*ε/2 * (y-1)^2*(2*y+1) := by
  let y := Real.sqrt (t/s)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ht' : y^2*s = t := by
    rw [show y^2 = t/s from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hs.ne']
  have he : Real.sqrt (A/s) = t*ε*y := by
    have hh : A/s = (t*ε*y)^2 := by
      rw [← h, mul_pow, show y^2 = t/s from Real.sq_sqrt (by positivity)]
      ring
    rw [hh, Real.sqrt_sq (by positivity)]
  dsimp only [linearCost]
  rw [he]
  change t*ε*y + _ = _ + s*ε/2 * (y-1)^2*(2*y+1)
  rw [← ht']
  ring

private theorem linearCost_secant {A ε u v : ℝ} (ha : 0 ≤ A)
    (hu : 0 < u) (hv : 0 < v) :
    2*u*v*(linearCost A ε (v^2) - linearCost A ε (u^2)) =
      (v-u) * (ε*u*v*(u+v) - 2*Real.sqrt A) := by
  unfold linearCost
  rw [Real.sqrt_div ha, Real.sqrt_div ha, Real.sqrt_sq hu.le, Real.sqrt_sq hv.le]
  field_simp
  ring

private theorem linearCost_side {A ε x y t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) (h : t ^ 3 * ε ^ 2 = A)
    (hside : (y ≤ x ∧ x ≤ t) ∨ (t ≤ x ∧ x ≤ y)) :
    linearCost A ε x ≤ linearCost A ε y := by
  let u := Real.sqrt x
  let v := Real.sqrt y
  let w := Real.sqrt t
  have hu : 0 < u := Real.sqrt_pos.mpr hx
  have hv : 0 < v := Real.sqrt_pos.mpr hy
  have hw : 0 < w := Real.sqrt_pos.mpr ht
  have ha : 0 ≤ A := by rw [← h]; positivity
  have hw2 : w^2 = t := Real.sq_sqrt ht.le
  have hs : Real.sqrt A = ε*w^3 := by
    have hh : A = (ε*w^3)^2 := by rw [← h, ← hw2]; ring
    rw [hh, Real.sqrt_sq (by positivity)]
  have sec := linearCost_secant (ε := ε) ha hu hv
  rw [show u^2 = x from Real.sq_sqrt hx.le, show v^2 = y from Real.sq_sqrt hy.le, hs] at sec
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*u*v by positivity)
  rw [sec, show 2 * (ε*w^3) = ε*w*w*(w+w) by ring]
  rcases hside with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have h₃ : v ≤ u := Real.sqrt_le_sqrt h₁
    have h₄ : u ≤ w := Real.sqrt_le_sqrt h₂
    have h₅ := h₃.trans h₄
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₃) (sub_nonpos.mpr (by gcongr))
  · have h₃ : w ≤ u := Real.sqrt_le_sqrt h₁
    have h₄ : u ≤ v := Real.sqrt_le_sqrt h₂
    have h₅ := h₃.trans h₄
    exact mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr (by gcongr))

/-- The best integer bound is obtained by testing at most two adjacent
positive lengths, including the case where the balancing point is below one. -/
theorem linearCost_integer {A ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (h : t ^ 3 * ε ^ 2 = A) {n : ℕ} (hn : 0 < n) :
    let m := max 1 ⌊t⌋₊
    min (linearCost A ε m) (linearCost A ε (m+1)) ≤ linearCost A ε n := by
  let m := max 1 ⌊t⌋₊
  have hm : 1 ≤ m := le_max_left _ _
  have hn' : (0:ℝ) < n := by positivity
  change min (linearCost A ε m) (linearCost A ε ((m:ℝ)+1)) ≤ _
  rcases le_or_gt n m with hnm|hnm
  · apply min_le_of_left_le
    by_cases h1 : m = 1
    · rw [show n = m by omega]
    have he : m = ⌊t⌋₊ := by unfold m at h1 ⊢; omega
    have hm' : 0 < m := hm
    exact linearCost_side hε ht (Nat.cast_pos.mpr hm') hn' h
      (Or.inl ⟨by exact_mod_cast hnm, by rw [he]; exact Nat.floor_le ht.le⟩)
  · apply min_le_of_right_le
    have ht' : t ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one t).le.trans
      (add_le_add (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)
    exact linearCost_side hε ht (by positivity) hn' h
      (Or.inr ⟨ht', by exact_mod_cast (show m+1 ≤ n from hnm)⟩)

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.linearTaper_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearTaper_identity

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.linearTaper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearTaper_bound

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.quadTaper_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadTaper_optimal

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.quadTaper_optimized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadTaper_optimized

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.neumann_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neumann_bound

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.linearCost_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearCost_integer

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.linearCost_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearCost_excess

end RiemannResearch.RH.Burnol.Volterra.NymanRange
