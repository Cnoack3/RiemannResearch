import RiemannResearch.RH.NymanInverseTrial
import RiemannResearch.RH.NymanDilationDifference
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Boundary vector, optimal finite orbit weights and sharper capacity bounds

The critical normalization is assumed explicitly. Saturation remains open.
-/

noncomputable section
open Set
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman

variable {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) (c : ℂ)
variable (T : Hilbert →L[ℂ] Hilbert) (f : ℕ → ℝ) (x : Hilbert)

/-- Separate the signed error pairing and the defect of the operator norm. -/
theorem projection_step_identity (hx : x ∈ closedSpace) :
    let z := unitVector - closedSpace.starProjection unitVector
    let e := unitVector - stepMap hb c unitVector - x
    inner ℂ z e = inner ℂ z (z - stepMap hb c z) ∧
    ‖z - stepMap hb c z‖^2 + (1 - (‖c‖ * Real.sqrt b)^2)*‖z‖^2 =
      2 * (inner ℂ z e).re := by
  let v := closedSpace.starProjection unitVector
  let z := unitVector - v
  let e := unitVector - stepMap hb c unitVector - x
  have hv : v ∈ closedSpace := closedSpace.starProjection_apply_mem _
  have h : inner ℂ z e = inner ℂ z (z - stepMap hb c z) := by
    have he : e = z - stepMap hb c z + (v - stepMap hb c v - x) := by
      dsimp [e,z]
      rw [map_sub]
      abel
    have ho : inner ℂ z (v - stepMap hb c v - x) = 0 :=
      closedSpace.starProjection_inner_eq_zero unitVector _
        (closedSpace.sub_mem (closedSpace.sub_mem hv
          (closedSpace.smul_mem c (dilation_mem hb hv))) hx)
    rw [he, inner_add_right, ho, add_zero]
  refine ⟨h, ?_⟩
  change ‖z - stepMap hb c z‖^2 + _ * ‖z‖^2 = 2 * (inner ℂ z e).re
  rw [h, inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K,
    @norm_sub_sq ℂ, step_norm]
  change _ = 2 * (((‖z‖ : ℂ)^2).re - _)
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  change ‖z‖^2 - 2 * (inner ℂ z (stepMap hb c z)).re + _ + _ = _
  ring

theorem projection_deficit :
    ‖unitVector - closedSpace.starProjection unitVector‖^2 = 1 - productSq := by
  have he := trial_excess_identity (closedSpace.starProjection_apply_mem unitVector)
  change _ = _ + ‖closedSpace.starProjection unitVector -
    closedSpace.starProjection unitVector‖^2 at he
  simpa using he

/-- The distance loss is linear below the critical normalization. -/
theorem contractive_distance (hx : x ∈ closedSpace) :
    (1 - ‖c‖ * Real.sqrt b) * ‖unitVector - closedSpace.starProjection unitVector‖ ≤
      ‖unitVector - stepMap hb c unitVector - x‖ := by
  let z := unitVector - closedSpace.starProjection unitVector
  let e := unitVector - stepMap hb c unitVector - x
  let q := ‖c‖ * Real.sqrt b
  have h : inner ℂ z e = inner ℂ z (z - stepMap hb c z) :=
    (projection_step_identity hb c x hx).1
  have he := re_inner_le_norm (𝕜 := ℂ) z e
  rw [h, inner_sub_right, map_sub, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at he
  have ht := re_inner_le_norm (𝕜 := ℂ) z (stepMap hb c z)
  rw [step_norm] at ht
  change (1-q) * ‖z‖ ≤ ‖e‖
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · rw [← hz, mul_zero]; exact norm_nonneg _
  apply (mul_le_mul_iff_right₀ hz).mp
  nlinarith only [he, ht]

theorem contractive_capacity (hc : ‖c‖ * Real.sqrt b < 1) (hx : x ∈ closedSpace) :
    (1 - ‖c‖ * Real.sqrt b)^2 * (1-productSq) ≤
      ‖unitVector - stepMap hb c unitVector - x‖^2 := by
  rw [← projection_deficit, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hc.le) (norm_nonneg _))
    (contractive_distance hb c x hx) 2

private def stepIso (hc : ‖c‖ * Real.sqrt b = 1) : Hilbert →ₗᵢ[ℂ] Hilbert where
  toLinearMap := (stepMap hb c).toLinearMap
  norm_map' := by
    intro u
    change ‖stepMap hb c u‖ = _
    rw [step_norm, hc, one_mul]

theorem critical_orbit_pair (hc : ‖c‖ * Real.sqrt b = 1) (k l : ℕ) :
    inner ℂ ((stepMap hb c ^ k) unitVector) ((stepMap hb c ^ (k+l)) unitVector) =
      (c * (b : ℂ))^l := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, zero_add]
    induction l with
    | zero => simp [inner_self_eq_norm_sq_to_K, unitVector_norm]
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp, step_pair, ih, pow_succ']
  | succ k ih =>
    rw [Nat.succ_add, pow_succ', pow_succ' _ (k+l), mul_apply_eq_comp, mul_apply_eq_comp]
    exact ((stepIso hb c hc).inner_map_map _ _).trans ih

/-- At positive critical normalization, project the test vector off the
range of the isometry. This retains the signed first-order correction. -/
theorem critical_boundary (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (hx : x ∈ closedSpace) :
    let r := Real.sqrt b
    let z := unitVector - closedSpace.starProjection unitVector
    let s := (inner ℂ z (unitVector - stepMap hb c unitVector - x)).re
    0 ≤ s ∧ ((1-r)*‖z‖^2 + r*s)^2 ≤ (1-r^2)*(2*s) := by
  let T := stepMap hb c
  let u := unitVector
  let z := u - closedSpace.starProjection u
  let r := Real.sqrt b
  let w := u - (r : ℂ) • T u
  let e := u - T u - x
  let s := (inner ℂ z e).re
  have hit : inner ℂ z e = inner ℂ z (z-T z) := (projection_step_identity hb c x hx).1
  have hs : ‖z-T z‖^2 = 2*s := by
    have h := (projection_step_identity hb c x hx).2
    rw [hc, one_pow, sub_self, zero_mul, add_zero] at h
    exact h
  have hu : inner ℂ u z = (‖z‖ : ℂ)^2 := by
    have h : u = z + closedSpace.starProjection u := by dsimp [z]; abel
    have ho : inner ℂ z (closedSpace.starProjection u) = 0 :=
      closedSpace.starProjection_inner_eq_zero u _ (closedSpace.starProjection_apply_mem _)
    calc
      _ = inner ℂ (z + closedSpace.starProjection u) z :=
        congrArg (fun y => inner ℂ y z) h
      _ = _ := by rw [inner_add_left, inner_eq_zero_symm.mp ho, add_zero,
                  inner_self_eq_norm_sq_to_K]; rfl
  have ht (y : Hilbert) : inner ℂ u (T y) = (r:ℂ) * inner ℂ u y := by
    dsimp [u,T,r]
    rw [step_pair, hpos]
  have hi (y : Hilbert) : inner ℂ (T u) (T y) = inner ℂ u y :=
    (stepIso hb c hc).inner_map_map _ _
  have hz : inner ℂ (T u) z = (‖z‖ : ℂ)^2 - inner ℂ e z := by
    have hh : inner ℂ e z = inner ℂ (z - T z) z := by
      rw [← inner_conj_symm, hit, inner_conj_symm]
    have ho : inner ℂ (T (closedSpace.starProjection u)) z = 0 :=
      inner_eq_zero_symm.mp (closedSpace.starProjection_inner_eq_zero u _
        (closedSpace.smul_mem c (dilation_mem hb (closedSpace.starProjection_apply_mem u))))
    have h : inner ℂ (T z) z = inner ℂ (T u) z := by
      rw [show T z = T u - T (closedSpace.starProjection u) from map_sub T _ _]
      rw [inner_sub_left, ho, sub_zero]
    rw [hh, inner_sub_left, h, inner_self_eq_norm_sq_to_K]
    change _ = (‖z‖:ℂ)^2 - ((‖z‖:ℂ)^2 - _)
    ring
  have hw : ‖w‖^2 = 1-r^2 := by
    have huu : inner ℂ u u = 1 := by simp [u, inner_self_eq_norm_sq_to_K, unitVector_norm]
    have hT : ‖T u‖ = 1 := by dsimp [T,u]; rw [step_norm, hc, unitVector_norm, one_mul]
    unfold w
    rw [@norm_sub_sq ℂ, inner_smul_right, ht, huu, norm_smul, hT, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg b), show ‖u‖ = 1 from unitVector_norm]
    change (1:ℝ)^2 - 2 * ((r : ℂ) * (r * 1)).re + (r*1)^2 = 1 - r^2
    simp only [mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hpair : (inner ℂ w (z-T z)).re = (1-r)*‖z‖^2 + r*s := by
    have h : inner ℂ w (z-T z) =
        (1-(r:ℂ))*(‖z‖:ℂ)^2 + (r:ℂ) * inner ℂ e z := by
      unfold w
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, inner_sub_right,
        inner_sub_right (𝕜 := ℂ) (T u) z (T z), ht, hi, hz, hu]
      ring
    rw [h, show inner ℂ e z = starRingEnd ℂ (inner ℂ z e) from (inner_conj_symm _ _).symm]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.conj_re, zero_mul, sub_zero]
    simp [s]
  refine ⟨by nlinarith only [hs, sq_nonneg ‖z-T z‖], ?_⟩
  have ha := re_inner_le_norm (𝕜 := ℂ) w (z-T z)
  change (inner ℂ w (z-T z)).re ≤ _ at ha
  rw [hpair] at ha
  have hr : r ≤ 1 := by nlinarith [show r^2 = b from Real.sq_sqrt hb.1.le, hb.2]
  have h₀ : 0 ≤ s := by nlinarith only [hs, sq_nonneg ‖z-T z‖]
  have h := pow_le_pow_left₀ (add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) h₀)) ha 2
  rw [mul_pow, hw, hs] at h
  exact h

theorem positive_critical_capacity (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (hx : x ∈ closedSpace) :
    (1-Real.sqrt b)^2 * (1-productSq)^3 ≤
      4*(1+Real.sqrt b)^2 * ‖unitVector - stepMap hb c unitVector - x‖^2 := by
  let z := unitVector - closedSpace.starProjection unitVector
  let e := unitVector - stepMap hb c unitVector - x
  let r := Real.sqrt b
  let s := (inner ℂ z e).re
  have h0 : 0 ≤ s := (critical_boundary hb c x hc hpos hx).1
  have h : ((1-r)*‖z‖^2 + r*s)^2 ≤ (1-r^2)*(2*s) :=
    (critical_boundary hb c x hc hpos hx).2
  have hr : r ≤ 1 := by nlinarith [show r^2 = b from Real.sq_sqrt hb.1.le, hb.2]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rw [← projection_deficit]
  change (1-r)^2 * (‖z‖^2)^3 ≤ 4*(1+r)^2 * ‖e‖^2
  rcases hr.eq_or_lt with hr|hr
  · rw [hr]; simp
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · rw [← hz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have h1 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg ‖z‖))
    (le_add_of_nonneg_right (mul_nonneg hr0 h0)) 2
  have h2 : (1-r) * ‖z‖^3 ≤ 2*(1+r)*‖e‖ := by
    apply (mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr hr) hz)).mp
    have hh : s ≤ ‖z‖*‖e‖ := re_inner_le_norm (𝕜 := ℂ) z e
    have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-r^2 by nlinarith)
    nlinarith only [h1, h, ha]
  nlinarith only [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr.le)
    (pow_nonneg hz.le 3)) h2 2]

theorem quarter_capacity (hx : x ∈ closedSpace) :
    (1-productSq)^3 ≤ 36 * ‖unitVector - stepMap (b := 1/4) (by norm_num) 2 unitVector - x‖^2 := by
  have hr : Real.sqrt (1/4) = 1/2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show Real.sqrt 4 = 2 by norm_num]
  have h := positive_critical_capacity (b := 1/4) (by norm_num) 2 x
    (by rw [hr]; norm_num) (by rw [hr]; push_cast; norm_num) hx
  rw [hr] at h
  linarith only [h]

/-- Endpoint correction for an orbit of length m+1. -/
def edgeMass (r : ℝ) (m : ℕ) := (1-r)*(m:ℝ) + (1+r)

def edgeWeight (r : ℝ) (j : ℕ) := (1-r)*(j:ℝ) + r

def edgeVector (T : Hilbert →L[ℂ] Hilbert) (r : ℝ) : ℕ → Hilbert
  | 0 => ((1+r : ℝ):ℂ) • unitVector
  | m+1 => (unitVector - (r:ℂ) • T unitVector) + T (edgeVector T r m)

theorem edgeWeight_mass (r : ℝ) (m : ℕ) :
    weightSum (edgeWeight r) m = (m:ℝ)/2 * edgeMass r m := by
  induction m with
  | zero => simp [weightSum]
  | succ m ih =>
    rw [weightSum_succ, ih]
    unfold edgeMass edgeWeight
    push_cast
    ring

private theorem real_scale (r : ℝ) (z : Hilbert) : r • z = (r:ℂ) • z := by
  have h : r • (1:ℂ) = (r:ℂ) := by simp [Complex.real_smul]
  calc
    _ = (r • (1:ℂ)) • z := by rw [smul_assoc, one_smul]
    _ = _ := by rw [h]

theorem edge_identity (r : ℝ) (m : ℕ) :
    edgeMass r m • unitVector - invTrial T (edgeWeight r) x m =
      edgeVector T r m + invTrial T (edgeWeight r) (unitVector - T unitVector - x) m := by
  induction m with
  | zero => simp [edgeMass, invTrial, edgeVector, real_scale]
  | succ m ih =>
    have h := congrArg T ih
    rw [map_sub, map_add, real_scale, map_smul, ← real_scale] at h
    have swap {u v w : Hilbert} (hh : u - v = w) : v = u - w := by rw [← hh]; abel
    rw [invTrial, edgeVector, invTrial, swap h, ← real_scale]
    unfold edgeMass edgeWeight
    push_cast
    module

private theorem edge_pair_zero (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (v : Hilbert) :
    inner ℂ (unitVector - (Real.sqrt b : ℂ) • stepMap hb c unitVector) (stepMap hb c v) = 0 := by
  have hi : inner ℂ (stepMap hb c unitVector) (stepMap hb c v) = inner ℂ unitVector v :=
    (stepIso hb c hc).inner_map_map _ _
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, hi, step_pair, hpos, sub_self]

theorem edge_pair (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (m j : ℕ) (hj : j ≤ m) :
    inner ℂ (edgeVector (stepMap hb c) (Real.sqrt b) m)
      ((stepMap hb c ^ j) unitVector) = 1+(Real.sqrt b : ℂ) := by
  induction m generalizing j with
  | zero =>
    have h : j = 0 := by omega
    simp [h, edgeVector, inner_smul_left, inner_self_eq_norm_sq_to_K, unitVector_norm]
  | succ m ih =>
    cases j with
    | zero =>
      have he := ih 0 (Nat.zero_le _)
      simp only [pow_zero, one_apply_eq_self] at he ⊢
      have he' : inner ℂ unitVector (edgeVector (stepMap hb c) (Real.sqrt b) m) =
          1+(Real.sqrt b : ℂ) := by rw [← inner_conj_symm, he]; simp
      rw [← inner_conj_symm, edgeVector, inner_add_right, inner_sub_right, inner_smul_right,
        step_pair, step_pair, hpos, he', inner_self_eq_norm_sq_to_K, unitVector_norm]
      push_cast
      simp
      ring
    | succ j =>
      rw [edgeVector, pow_succ', mul_apply_eq_comp, inner_add_left,
        edge_pair_zero hb c hc hpos, zero_add]
      exact ((stepIso hb c hc).inner_map_map _ _).trans (ih j (by omega))

private theorem edge_annihilates (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (m : ℕ) :
    inner ℂ (edgeVector (stepMap hb c) (Real.sqrt b) m)
      (invTrial (stepMap hb c) f (unitVector - stepMap hb c unitVector) m) = 0 := by
  rw [invTrial_eq_sum, inner_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [real_scale, inner_smul_right, map_sub, inner_sub_right,
    ← mul_apply_eq_comp (stepMap hb c ^ i) (stepMap hb c), ← pow_succ,
    edge_pair hb c hc hpos m i hi'.le,
    edge_pair hb c hc hpos m (i+1) hi', sub_self, mul_zero]

theorem edge_norm (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (m : ℕ) :
    ‖edgeVector (stepMap hb c) (Real.sqrt b) m‖^2 =
      edgeMass (Real.sqrt b) m * (1+Real.sqrt b) := by
  let T := stepMap hb c
  let r := Real.sqrt b
  have h := edge_identity T (unitVector - T unitVector) r m
  rw [sub_self, show invTrial T (edgeWeight r) 0 m = 0 by simp [invTrial_eq_sum],
    add_zero] at h
  have hh := congrArg (fun y => inner ℂ (edgeVector T r m) y) h
  have he := edge_pair hb c hc hpos m 0 (Nat.zero_le _)
  simp only [pow_zero, one_apply_eq_self] at he
  dsimp only [T, r] at hh
  rw [inner_sub_right, real_scale, inner_smul_right, he,
    edge_annihilates hb c _ hc hpos, sub_zero, inner_self_eq_norm_sq_to_K] at hh
  apply Complex.ofReal_injective
  push_cast
  exact hh.symm

/-- Exact optimality for the true Gram form among all degree < m inverse
polynomials on the noiseless target. -/
theorem edge_optimal (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (m : ℕ) :
    1 + Real.sqrt b ≤ edgeMass (Real.sqrt b) m *
      ‖unitVector - invTrial (stepMap hb c) f (unitVector - stepMap hb c unitVector) m‖^2 := by
  let v := edgeVector (stepMap hb c) (Real.sqrt b) m
  let z := unitVector - invTrial (stepMap hb c) f (unitVector - stepMap hb c unitVector) m
  have he := edge_pair hb c hc hpos m 0 (Nat.zero_le _)
  simp only [pow_zero, one_apply_eq_self] at he
  have h : inner ℂ v z = ((1 + Real.sqrt b:ℝ):ℂ) := by
    unfold v z
    rw [inner_sub_right, he, edge_annihilates hb c f hc hpos, sub_zero]
    simp
  have hi := norm_inner_le_norm (𝕜 := ℂ) v z
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hi
  have hs := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow, show ‖v‖^2 = _ from edge_norm hb c hc hpos m] at hs
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+Real.sqrt b)).mp
  change _ ≤ _ * (_ * ‖z‖^2)
  nlinarith only [hs]

def edgeTaper (r : ℝ) (m j : ℕ) := (edgeMass r m)⁻¹ * edgeWeight r j

theorem edge_residual (r : ℝ) (m : ℕ) (hd : 0 < edgeMass r m) :
    unitVector - invTrial T (edgeTaper r m) x m =
      (edgeMass r m)⁻¹ • (edgeVector T r m +
        invTrial T (edgeWeight r) (unitVector - T unitVector - x) m) := by
  rw [← edge_identity, smul_sub, inv_smul_smul₀ hd.ne', invTrial_eq_sum, invTrial_eq_sum,
    Finset.smul_sum]
  simp only [edgeTaper, mul_smul]

theorem edge_bound (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (m : ℕ) :
    ‖unitVector - invTrial (stepMap hb c) (edgeTaper (Real.sqrt b) m) x m‖ ≤
      Real.sqrt ((1+Real.sqrt b)/edgeMass (Real.sqrt b) m) +
      (m:ℝ)/2 * ‖unitVector - stepMap hb c unitVector - x‖ := by
  have hr : Real.sqrt b ≤ 1 := by nlinarith [Real.sq_sqrt hb.1.le, hb.2]
  have hd : 0 < edgeMass (Real.sqrt b) m :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) (by positivity)) (by positivity)
  rw [edge_residual _ _ _ _ hd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hd.le)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow, edge_norm hb c hc hpos]
    field_simp
    exact le_rfl
  · have hf : ∀ i, 0 ≤ edgeWeight (Real.sqrt b) i :=
      fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (by positivity)) (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_left (invTrial_norm hb c _ _ hc.le hf m)
      (inv_nonneg.mpr hd.le)).trans_eq ?_
    rw [edgeWeight_mass]
    field_simp

theorem edge_attains (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (m : ℕ) :
    let T := stepMap hb c
    ‖unitVector - invTrial T (edgeTaper (Real.sqrt b) m) (unitVector - T unitVector) m‖^2 =
      (1+Real.sqrt b)/edgeMass (Real.sqrt b) m := by
  have hr : Real.sqrt b ≤ 1 := by nlinarith [Real.sq_sqrt hb.1.le, hb.2]
  have hd : 0 < edgeMass (Real.sqrt b) m :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) (by positivity)) (by positivity)
  dsimp only
  rw [edge_residual _ _ _ _ hd, sub_self, show
    invTrial (stepMap hb c) (edgeWeight (Real.sqrt b)) 0 m = 0 by simp [invTrial_eq_sum],
    add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow,
    edge_norm hb c hc hpos]
  field_simp

/-- The exact geometric boundary correction in the original uniform average. -/
theorem uniform_moments (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) (m : ℕ) :
    let r := Real.sqrt b
    let v := invTrial (stepMap hb c) (fun _ => 1) unitVector m
    inner ℂ unitVector v = ((∑ i ∈ Finset.range m, r^i : ℝ):ℂ) ∧
    (1-r)^2 * ‖v‖^2 = (1-r^2)*(m:ℝ) - 2*r*(1-r^m) := by
  induction m with
  | zero => simp [invTrial]
  | succ m ih =>
    let r := Real.sqrt b
    let T := stepMap hb c
    let v := invTrial T (fun _ => 1) unitVector m
    let p : ℝ := ∑ i ∈ Finset.range m, r^i
    have hp : inner ℂ unitVector v = (p:ℂ) := ih.1
    have he : (1-r)^2 * ‖v‖^2 = (1-r^2)*(m:ℝ) - 2*r*(1-r^m) := ih.2
    have ht : inner ℂ unitVector (T v) = ((r*p:ℝ):ℂ) := by
      dsimp only [T]
      rw [step_pair, hp, hpos, Complex.ofReal_mul]
    have hn : ‖T v‖ = ‖v‖ := by dsimp only [T]; rw [step_norm, hc, one_mul]
    dsimp only
    rw [invTrial, one_smul]
    constructor
    · rw [inner_add_right, ht, Finset.sum_range_succ, inner_self_eq_norm_sq_to_K,
        unitVector_norm]
      have h : 1 + r*p = p + r^m := by
        have hg : p*(1-r) = 1-r^m := geom_sum_mul_neg r m
        linarith only [hg]
      change (↑(1:ℝ):ℂ)^2 + ↑(r*p) = ↑(p + r^m)
      rw [← h]
      push_cast
      ring
    · rw [@norm_add_sq ℂ, unitVector_norm, ht, hn, Nat.cast_succ, pow_succ r m]
      change (1-r)^2 * ((1:ℝ)^2 + 2 * ((↑(r*p):ℂ).re) + ‖v‖^2) = _
      rw [Complex.ofReal_re]
      have hg : p*(1-r) = 1-r^m := geom_sum_mul_neg r m
      nlinarith only [he, congrArg (fun a : ℝ => 2*r*(1-r)*a) hg]

theorem linearTaper_exact (hc : ‖c‖ * Real.sqrt b = 1)
    (hpos : c * (b : ℂ) = (Real.sqrt b : ℂ)) {m : ℕ} (hm : 0 < m) :
    let r := Real.sqrt b
    let T := stepMap hb c
    ((1-r)*m)^2 *
      ‖unitVector - invTrial T (linearTaper m) (unitVector - T unitVector) m‖^2 =
        (1-r^2)*(m:ℝ) - 2*r*(1-r^m) := by
  let T := stepMap hb c
  have h : (∑ i ∈ Finset.range m, (T^(i+1)) unitVector) =
      T (invTrial T (fun _ => 1) unitVector m) := by
    rw [invTrial_eq_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [one_smul, pow_succ', mul_apply_eq_comp]
  dsimp only
  rw [linearTaper_identity _ _ hm, sub_self,
    show invTrial T (linearTaper m) 0 m = 0 by simp [invTrial_eq_sum], add_zero, h,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  unfold T
  rw [step_norm, hc, one_mul, ← (uniform_moments hb c hc hpos m).2]
  field_simp

/-- Retain the cross term. Even the coefficient 36 can be decreased at
positive deficit. -/
theorem quarter_capacity_refined (hx : x ∈ closedSpace) :
    let δ := 1-productSq
    δ^3 ≤ (6-2*δ)^2 * ‖unitVector - stepMap (b := 1/4) (by norm_num) 2 unitVector - x‖^2 := by
  let z := unitVector - closedSpace.starProjection unitVector
  let e := unitVector - stepMap (b := 1/4) (by norm_num) 2 unitVector - x
  let s := (inner ℂ z e).re
  have hr : Real.sqrt (1/4) = 1/2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show Real.sqrt 4 = 2 by norm_num]
  have h := critical_boundary (b := 1/4) (by norm_num) 2 x
    (by rw [hr]; norm_num) (by rw [hr]; push_cast; norm_num) hx
  rw [hr] at h
  have hs : 0 ≤ s := h.1
  have hv : (‖z‖^2+s)^2 ≤ 6*s := by
    have hh : ((1-1/2)*‖z‖^2 + 1/2*s)^2 ≤ (1-(1/2)^2)*(2*s) := h.2
    nlinarith only [hh]
  have hδ : 0 ≤ 6 - 2*‖z‖^2 := by
    by_contra! hn
    have hp : 0 < ‖z‖^2 := by linarith
    nlinarith only [hv, mul_nonpos_of_nonpos_of_nonneg hn.le hs, sq_pos_of_pos hp, sq_nonneg s]
  have he : s ≤ ‖z‖*‖e‖ := re_inner_le_norm (𝕜 := ℂ) z e
  have hfin : ‖z‖^3 ≤ (6-2*‖z‖^2)*‖e‖ := by
    rcases (norm_nonneg z).eq_or_lt with hz|hz
    · rw [← hz, zero_pow (by decide : (3:ℕ) ≠ 0)]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
    apply (mul_le_mul_iff_right₀ hz).mp
    nlinarith only [hv, sq_nonneg s, mul_le_mul_of_nonneg_left he hδ]
  dsimp only
  rw [← projection_deficit]
  change (‖z‖^2)^3 ≤ (6-2*‖z‖^2)^2 * ‖e‖^2
  nlinarith only [pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 3) hfin 2]

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.contractive_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contractive_capacity

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.quarter_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quarter_capacity

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.quarter_capacity_refined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quarter_capacity_refined

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.linearTaper_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearTaper_exact

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.edge_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edge_optimal

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.edge_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edge_attains

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edge_bound

end RiemannResearch.RH.Burnol.Volterra.NymanRange
