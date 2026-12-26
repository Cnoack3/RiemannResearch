import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Basic
import RiemannResearch.Analysis.ReflectedRatio
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Aliasing in a reflected ratio

The circular comparison and its connection with equation (8) are in
RatioBandComparison.md. The connection between lattice quadrature and
restricted correlations is motivated by Lagarias and Rodgers,
https://arxiv.org/abs/1907.03391. Here the first missing band,
the sum over the repeated blocks and its strict limiting loss are explicit.
-/

noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.RatioAlias
open ReflectedRatio

def slope (r : ℝ) := (1 - r) / (1 + r)

/-- For the 2N grid, at frequency N+j with j < N, the missing offsets start at N. -/
def lost (p r : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, ((1 - r) * p * r^i)^2

theorem lost_exact {r : ℝ} (hr : 0 < r) (hr' : r < 1) (p : ℝ) (j : ℕ) :
    lost p r j = p^2 * slope r * (1 - r^(2*j)) := by
  unfold lost slope
  rw [pow_mul]
  simp only [mul_pow, ← Finset.mul_sum, ← pow_mul, Nat.mul_comm _ 2]
  simp only [pow_mul]
  have h : r^2 ≠ 1 := by nlinarith
  rw [geom_sum_eq h]
  field_simp
  ring

def continuousMean (N : ℕ) (r : ℝ) := 1 + N * slope r

/-- One period includes the coherent return at 2N. -/
def gridMean (N : ℕ) (p r : ℝ) :=
  1 + (N * slope r * (1 - p^2) + p^2 * (1-p)^2) / (1-p^4)

theorem first_block {r : ℝ} (hr : 0 < r) (hr' : r < 1) (N : ℕ) :
    (∑ _d ∈ Finset.range N, ∑ i ∈ Finset.range N, ((1-r)*r^i)^2) =
      N * slope r * (1 - (r^N)^2) := by
  have he := lost_exact hr hr' 1 N
  simp only [lost, mul_one, one_pow, one_mul, Nat.mul_comm 2 N, pow_mul] at he
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem return_amplitude {r : ℝ} (hr : r < 1) (N : ℕ) :
    (∑ d ∈ Finset.range N, (1-r)*r^(N+d)) = r^N * (1-r^N) := by
  simp only [pow_add, ← Finset.mul_sum]
  rw [geom_sum_eq hr.ne]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne
  field_simp
  ring

theorem blocks_sum {p : ℝ} (h : 0 < p) (hp : p < 1) (N : ℕ) (r : ℝ) :
    HasSum (fun j : ℕ => (p^4)^j *
      (N * slope r * (1 - p^2) + p^2 * (1-p)^2)) (gridMean N p r - 1) := by
  have h4 := pow_lt_one₀ h.le hp (by decide : (4:ℕ) ≠ 0)
  have hs := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ p^4) h4).mul_right
    ((N:ℝ) * slope r * (1 - p^2) + p^2 * (1-p)^2)
  simpa only [gridMean, add_sub_cancel_left, div_eq_inv_mul] using hs

theorem alias_balance {p : ℝ} (h : 0 < p) (hp : p < 1) (N : ℕ) (r : ℝ) :
    continuousMean N r - gridMean N p r =
      p^2 / (1+p^2) * (N * slope r - slope p) := by
  have hd : 0 < 1-p^4 := sub_pos.mpr (pow_lt_one₀ h.le hp (by decide))
  unfold continuousMean gridMean
  rw [show slope p = (1-p)/(1+p) from rfl]
  field_simp
  ring

theorem slope_lt {A : ℝ} (hA : 0 < A) : slope (Real.exp (-A)) < A / 2 := by
  let f (t : ℝ) := t * (1 + Real.exp (-t)) + 2 * Real.exp (-t) - 2
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    rw [interior_Ici]
    intro t ht
    have hd : deriv f t = 1 - (t+1)*Real.exp (-t) := by
      simp (disch := fun_prop) [f]
      ring
    rw [hd, Real.exp_neg, ← div_eq_mul_inv]
    exact sub_pos.mpr ((div_lt_one (Real.exp_pos t)).mpr
      (Real.add_one_lt_exp (ne_of_gt ht)))
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) hA.le hA
  simp only [f, neg_zero, Real.exp_zero] at h
  unfold slope
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

/-- M = N+J nodes. The new weight w is r^J. -/
def extendedMean (N : ℕ) (p w r : ℝ) :=
  1 + (N * slope r * (1 - w^2) + w^2 * (1-p)^2) / (1-p^2*w^2)

theorem extended_balance {p w : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hw : 0 < w) (hw' : w < 1) (N : ℕ) (r : ℝ) :
    continuousMean N r - extendedMean N p w r =
      w^2 * (1-p^2) / (1-p^2*w^2) * (N * slope r - slope p) := by
  have h1 : p*w < 1 := (mul_lt_of_lt_one_right hp hw').trans hp'
  have hd : 0 < 1-p^2*w^2 := by
    rw [← mul_pow]
    nlinarith [mul_pos hp hw]
  unfold continuousMean extendedMean
  rw [show slope p = (1-p)/(1+p) from rfl]
  have hd' : 1-w^2*p^2 ≠ 0 := by rw [mul_comm (w^2)]; exact hd.ne'
  field_simp [hd.ne', hd']
  ring

theorem slope_limit {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => (n : ℝ) * slope (Real.exp (-A / n))) atTop (𝓝 (A / 2)) := by
  have ht : Tendsto (fun n : ℕ => -A / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => -A / (n : ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_ne_zero (neg_ne_zero.mpr hA.ne') (by positivity)
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)).comp ht'
  have hlim := (hd.const_mul A).div
    (tendsto_const_nhds (x := (1:ℝ)) |>.add (Real.continuous_exp.continuousAt.tendsto.comp ht))
    (by norm_num : (1:ℝ) + Real.exp 0 ≠ 0)
  simp only [Real.exp_zero, mul_one, show (1:ℝ) + 1 = 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Pi.div_apply, Function.comp_apply, zero_add, smul_eq_mul, slope]
  field_simp
  ring

def gap (A p w : ℝ) := w^2 * (1-p^2) / (1-p^2*w^2) * (A/2 - slope p)

theorem gap_pos {A w : ℝ} (hA : 0 < A) (hw : 0 < w) (hw' : w < 1) :
    0 < gap A (Real.exp (-A)) w := by
  have hp := Real.exp_pos (-A)
  have hp' : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb : 0 < 1 - Real.exp (-A)^2 := by nlinarith
  have hd : 0 < 1 - Real.exp (-A)^2*w^2 := by
    have hs : 0 < 1 - w^2 := by nlinarith
    nlinarith [mul_pos (sq_pos_of_pos hp) hs]
  exact mul_pos (div_pos (mul_pos (sq_pos_of_pos hw) hb) hd) (sub_pos.mpr (slope_lt hA))

theorem gap_limit {A w : ℝ} (hA : 0 < A) (hw : 0 < w) (hw' : w < 1) :
    Tendsto (fun n : ℕ => continuousMean n (Real.exp (-A / n)) -
      extendedMean n (Real.exp (-A)) w (Real.exp (-A / n)))
      atTop (𝓝 (gap A (Real.exp (-A)) w)) := by
  have hp := Real.exp_pos (-A)
  have hp' : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [extended_balance hp hp' hw hw']
  exact ((slope_limit hA).sub_const _).const_mul _

/-- The missing mass persists after the same reflected projection on
both sides. The identity preserves the difference of the two squared
residuals for every coefficient, including a fitted coefficient. -/
theorem reflected_loss {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u k : F) (v l : H) (b : ℝ) (hm : ‖k‖ ^ 2 = ‖l‖ ^ 2)
    (hc : inner ℝ u k = inner ℝ v l) :
    ‖u - b • k‖^2 - ‖v - b • l‖^2 = ‖u‖^2 - ‖v‖^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, hm, hc]
  ring

theorem reflected_atom {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (p * ((1-p) - weight p * (1-p^2)))^2 =
      p^2 * (1-p)^6 / (9 * (1+p^2)^2) := by
  have hd : 0 < 1 - p^4 := sub_pos.mpr (pow_lt_one₀ hp.le hp' (by decide))
  unfold weight cross mass
  field_simp
  ring


/-- Finite character orthogonality, before normalizing by the grid size. -/
theorem grid_sum {M : ℕ} [NeZero M] (a : ZMod M) :
    (∑ x : ZMod M, ZMod.stdAddChar (x*a)) = if a = 0 then (M:ℂ) else 0 := by
  by_cases h : a = 0
  · simp [h, ZMod.card]
  rw [if_neg h]
  have he := Equiv.sum_comp (Equiv.addRight (1:ZMod M))
    (fun x => ZMod.stdAddChar (x*a))
  simp only [Equiv.coe_addRight, add_mul, one_mul, AddChar.map_add_eq_mul,
    ← Finset.sum_mul] at he
  have hn : ZMod.stdAddChar a ≠ 1 := by
    intro hc
    exact h (ZMod.injective_stdAddChar (by simpa using hc))
  exact (mul_eq_zero.mp (show (∑ x : ZMod M, ZMod.stdAddChar (x*a)) *
    (ZMod.stdAddChar a - 1) = 0 by rw [mul_sub, he, mul_one, sub_self])).resolve_right
      (sub_ne_zero.mpr hn)

/-- Any two monomials supported in the coordinate box [0,M) have exactly
the continuous Gram entry, even when the total degree is much larger. -/
theorem grid_gram {N M : ℕ} [NeZero M] (a b : Fin N → ℕ)
    (ha : ∀ i, a i < M) (hb : ∀ i, b i < M) :
    (∑ x : Fin N → ZMod M, ∏ i, ZMod.stdAddChar
      (x i * ((a i : ZMod M) - (b i : ZMod M)))) =
      if a = b then (M:ℂ)^N else 0 := by
  classical
  rw [← Fintype.prod_sum (fun (i : Fin N) (s : ZMod M) =>
    ZMod.stdAddChar (s * ((a i : ZMod M) - (b i : ZMod M))))]
  simp_rw [grid_sum]
  split_ifs with he
  · simp [he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hn : (a i : ZMod M) ≠ (b i : ZMod M) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (ha i), ZMod.val_natCast_of_lt (hb i)] at hv
    exact hi hv
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (sub_ne_zero.mpr hn))

end RiemannResearch.Analysis.RatioAlias
