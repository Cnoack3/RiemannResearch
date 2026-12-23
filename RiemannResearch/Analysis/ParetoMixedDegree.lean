import RiemannResearch.Analysis.ParetoMixed
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Necessary degree of the signed Pareto test

Source: the adjacent-gap argument in §6 of `PARETO_MIXED_SIMPLICITY.md`
and the user-provided harmonic refinement. We prove the supporting line
by elementary exponential inequalities. All positive occurrences are
retained, including ties. We use only interior gaps and both orders of
each pair. The bound does not produce a passing degree.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)

namespace RiemannResearch.Analysis.ParetoMixed
open ActualZeroOrdinate PrimeMultiplicity

/-- A global affine minorant on the positive half-line, tangent at one.
The Gaussian need not be convex near zero. -/
theorem gaussian_support {r x : ℝ} (hr : Real.log 4 ≤ r) (hx : 0 ≤ x) :
    Real.exp (-r) * (1 + 2*r - 2*r*x) ≤ Real.exp (-r*x^2) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hr1 : 4/3 ≤ r := by linarith [Real.log_two_gt_d9]
  have hr0 : 0 ≤ r := by linarith
  let z := r * (1 - x^2)
  rw [show -r*x^2 = -r + z by dsimp [z]; ring, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  by_cases hs : x ≤ 1/2
  · have ht := Real.add_one_le_exp (z - Real.log 4)
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 4)] at ht
    have hL : Real.log 4 ≤ 3/2 := by linarith [Real.log_two_lt_d9]
    have hb := mul_nonneg (mul_nonneg hr0 hx) (show 0 ≤ 1 - 2*x by linarith)
    dsimp [z] at ht ⊢
    linarith only [ht, hL, hr, hb]
  by_cases hm : x ≤ 1
  · have hz : 0 ≤ z := mul_nonneg hr0 (by nlinarith)
    have ha : 3 ≤ r*(1+x)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg (1+x))]
    have ht := pow_le_pow_left₀ (show 0 ≤ z/3+1 by positivity) (Real.add_one_le_exp (z/3)) 3
    rw [← Real.exp_nat_mul, show (↑(3:ℕ):ℝ)*(z/3) = z by push_cast; ring] at ht
    have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ r*(1-x)^2 by positivity)
    have hc := pow_nonneg hz 3
    dsimp [z] at ht hc ⊢
    linarith only [ht, hb, hc]
  by_cases hf : 1 + 2*r - 2*r*x ≤ 0
  · exact hf.trans (Real.exp_pos _).le
  have hx2 : x ≤ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ x-1 by linarith)]
  have hz : -2 ≤ z := by
    dsimp [z]
    nlinarith [mul_nonneg (le_of_not_ge hf) (show 0 ≤ 1+x by linarith)]
  have ha : 4 ≤ r*(1+x)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (sq_nonneg (1+x))]
  have ht := pow_le_pow_left₀ (show 0 ≤ z/2+1 by linarith) (Real.add_one_le_exp (z/2)) 2
  rw [← Real.exp_nat_mul, show (↑(2:ℕ):ℝ)*(z/2) = z by push_cast; ring] at ht
  have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ r*(1-x)^2 by positivity)
  dsimp [z] at ht ⊢
  linarith only [ht, hb]

/-- Reciprocal squared widths. The leading 1 is from `kernel 1`,
whereas `window` starts at `width 1`. -/
def S (k : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range k, 1 / width (j+1)^2

theorem S_succ (k : ℕ) : S (k+1) = S k + 1 / width (k+1)^2 := by
  rw [S, Finset.sum_range_succ, S, add_assoc]

theorem S_le (k : ℕ) : S k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    have hw := (width_bounds (k+1)).1
    have hu : 1 / width (k+1)^2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith)
    rw [S_succ, Nat.cast_succ]
    linarith

/-- The harmonic refinement saves strictly over counting factors,
except for the single width-one factor at index zero. -/
theorem S_lt {k : ℕ} (hk : 0 < k) : S k < (k : ℝ) + 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hw := (width_bounds (j+1)).1
  have hw0 : 0 < width (j+1) := zero_lt_one.trans hw
  have hu : 1 / width (j+1)^2 < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith)
  rw [S_succ, Nat.cast_succ]
  linarith only [hu, S_le j]

/-- Generalized harmonic number Hₙ⁽ᵖ⁾ over the reals. -/
def harmonicSum (p n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i:ℝ) + 1)^p

private theorem harmonicSum_succ (p n : ℕ) :
    harmonicSum p (n+1) = harmonicSum p n + 1 / ((n:ℝ) + 1)^p := by
  rw [harmonicSum, Finset.sum_range_succ, harmonicSum]

theorem S_harmonic (k : ℕ) :
    S k = (k:ℝ) + 1 - 2 * (harmonicSum 1 (k+2) - harmonicSum 1 2) +
      harmonicSum 2 (k+2) - harmonicSum 2 2 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [S_succ, ih, show k.succ + 2 = k + 2 + 1 by omega,
      harmonicSum_succ 1 (k+2), harmonicSum_succ 2 (k+2)]
    have hw : 1 / width (k+1)^2 =
        1 - 2 / (((k+2:ℕ):ℝ) + 1) + 1 / (((k+2:ℕ):ℝ) + 1)^2 := by
      unfold width
      push_cast
      field_simp
      ring
    rw [hw, pow_one]
    push_cast
    ring

private theorem single_gaussian {a : ℝ} (ha : 0 < a) (d : ℝ) :
    Real.exp (-(1 / a^2)*d^2) ≤ kernel a d := by
  have h := Real.add_one_le_exp (d^2 / a^2)
  rw [show -(1 / a^2)*d^2 = -(d^2 / a^2) by ring, Real.exp_neg, kernel,
    inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  rw [mul_add, mul_div_cancel₀ _ (by positivity : a^2 ≠ 0)] at he
  linarith

/-- Gaussian minorant of the actual rational product, including the zeroth width. -/
theorem gaussian_le_product (k : ℕ) (d : ℝ) :
    Real.exp (-(S k)*d^2) ≤ window k d * kernel 1 d := by
  induction k with
  | zero => simpa [S, window] using single_gaussian (by norm_num : (0:ℝ) < 1) d
  | succ k ih =>
    have hw : 0 < width (k+1) := lt_trans zero_lt_one (width_bounds _).1
    rw [S_succ, show -(S k + 1 / width (k+1)^2)*d^2 =
      -(S k)*d^2 + -(1 / width (k+1)^2)*d^2 by ring, Real.exp_add, window,
      mul_right_comm (window k d)]
    exact mul_le_mul ih (single_gaussian hw d) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans ih)

/-- Restrict only the inner sum to the positive cutoff. Sorting both
copies preserves every multiplicity, even at a repeated ordinate. -/
theorem cutoff_product_le (rh : RiemannHypothesis) (k : ℕ) (T : ℝ) :
    (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
      window k (cutoffOrdinate T i - cutoffOrdinate T j) *
        kernel 1 (cutoffOrdinate T i - cutoffOrdinate T j)) ≤ A k T - M k T := by
  classical
  have hrow (y : ℝ) :
      (∑ j ∈ Finset.range (Ncount 0 T),
        window k (y - cutoffOrdinate T j) * kernel 1 (y - cutoffOrdinate T j)) ≤
        row k 1 y := by
    let g : {w // w ∈ cutoff T} → NontrivialZero :=
      fun w => ⟨w.val, (mem_cutoff.mp w.property).1⟩
    have hg : Function.Injective g :=
      fun _ _ h => Subtype.ext (congrArg (fun u : NontrivialZero => u.val) h)
    have hs := row_sum rh k (by norm_num : (1:ℝ)/2 < 1) (width_bounds k).1 y
    have hu := hs.summable.sum_le_tsum ((cutoff T).attach.image g)
      (fun w _ => term_nonneg _ _ _ _)
    rw [hs.tsum_eq, Finset.sum_image hg.injOn] at hu
    let f := fun t : ℝ => window k (y - t) * kernel 1 (y - t)
    rw [cutoffOrdinate_sum T f]
    change (∑ c : Copies T, f c.1.1.im) ≤ _
    rw [← realSum_eq_copies T (fun w => f w.im), realSum,
      ← Finset.sum_attach (cutoff T) (fun w => (zeroMult w : ℝ) * f w.im)]
    simpa only [term, g, f, mul_assoc] using hu
  rw [energy_eq, energy, realSum_eq_copies]
  change _ ≤ ∑ c : Copies T, row k 1 (copyOrdinate T c)
  rw [← cutoffOrdinate_sum T (row k 1)]
  exact Finset.sum_le_sum fun i _ => hrow (cutoffOrdinate T i)

/-- Extend a square by its last row and column. The two new adjacent
entries are indexed by distinct labels even when their ordinates coincide. -/
private theorem adjacent_square (f : ℕ → ℕ → ℝ) (hn : ∀ i j, 0 ≤ f i j)
    (hd : ∀ i, f i i = 1) (hs : ∀ i j, f i j = f j i) (m : ℕ) :
    (m:ℝ) + 1 + 2 * ∑ i ∈ Finset.range m, f (i+1) i ≤
      ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), f i j := by
  induction m with
  | zero => simp [hd]
  | succ m ih =>
    have ha := Finset.single_le_sum (f := fun i => f i (m+1))
      (fun i _ => hn i (m+1)) (Finset.self_mem_range_succ m)
    have hb := Finset.single_le_sum (f := f (m+1))
      (fun j _ => hn (m+1) j) (Finset.self_mem_range_succ m)
    rw [hs m (m+1)] at ha
    rw [Finset.sum_range_succ _ (m+1)]
    simp only [Finset.sum_range_succ _ (m+1), Finset.sum_add_distrib, hd]
    rw [Finset.sum_range_succ _ m, Nat.cast_succ]
    linarith only [ha, hb, ih]

/-- Both orders of every interior pair contribute to D. The last interval
from the final occurrence to T is deliberately absent. -/
theorem adjacent_product_le (rh : RiemannHypothesis) (k : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) :
    2 * (∑ i ∈ Finset.range (Ncount 0 T - 1),
      window k (cutoffGap T i) * kernel 1 (cutoffGap T i)) ≤ D k T := by
  let f := fun i j => window k (cutoffOrdinate T i - cutoffOrdinate T j) *
    kernel 1 (cutoffOrdinate T i - cutoffOrdinate T j)
  have hd (i : ℕ) : f i i = 1 := by
    have h0 (n : ℕ) : window n 0 = 1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hw : 0 < width (n+1) := lt_trans zero_lt_one (width_bounds _).1
        simp [window, ih, kernel, hw.ne']
    simp [f, h0, kernel]
  have hs (i j : ℕ) : f i j = f j i := by
    have he (n : ℕ) (x y : ℝ) : window n (x-y) = window n (y-x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [window, window, ih, kernel, kernel, sub_sq_comm x y]
    dsimp [f]
    rw [he k (cutoffOrdinate T i) (cutoffOrdinate T j), kernel, kernel, sub_sq_comm]
  have hn (i j : ℕ) : 0 ≤ f i j := (Real.exp_pos _).le.trans (gaussian_le_product k _)
  have h := adjacent_square f hn hd hs (Ncount 0 T - 1)
  rw [Nat.sub_add_cancel hN, Nat.cast_sub hN, Nat.cast_one] at h
  have hu : (∑ i ∈ Finset.range (Ncount 0 T), ∑ j ∈ Finset.range (Ncount 0 T),
    f i j) ≤ A k T - M k T := cutoff_product_le rh k T
  change 2 * (∑ i ∈ Finset.range (Ncount 0 T - 1), f (i+1) i) ≤ A k T - M k T - _
  linarith only [h, hu]

theorem adjacent_gaussian_le (rh : RiemannHypothesis) (k : ℕ) {T : ℝ}
    (hN : 0 < Ncount 0 T) :
    2 * (∑ i ∈ Finset.range (Ncount 0 T - 1),
      Real.exp (-(S k) * (cutoffGap T i)^2)) ≤ D k T :=
  le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => gaussian_le_product k (cutoffGap T i)) (by norm_num))
    (adjacent_product_le rh k hN)

/-- The affine minorant can be summed using only a bound on the sum of
the gaps. Here m is the number of gaps, not the number of occurrences. -/
theorem gaussian_sum_ge_one {m : ℕ} (hm : 4 ≤ m) {T s : ℝ} (hT : 0 < T)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hspan : ∑ i ∈ Finset.range m, d i ≤ T)
    (hsmall : s ≤ ((m : ℝ) / T) ^ 2 * Real.log m) :
    1 ≤ ∑ i ∈ Finset.range m, Real.exp (-s * (d i)^2) := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  let r := Real.log (m:ℝ)
  have hr : Real.log 4 ≤ r := Real.log_le_log (by norm_num) hm'
  have hr0 : 0 ≤ r := Real.log_nonneg (by linarith)
  let b := (m:ℝ) / T
  have hb : 0 ≤ b := by unfold b; positivity
  have hpoint (i : ℕ) : Real.exp (-r) * (1 + 2*r - 2*r*(b*d i)) ≤
      Real.exp (-s * (d i)^2) := by
    refine (gaussian_support hr (mul_nonneg hb (hd i))).trans (Real.exp_le_exp.mpr ?_)
    change s ≤ b^2 * r at hsmall
    linarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg (d i))]
  have hmass : b * (∑ i ∈ Finset.range m, d i) ≤ (m:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hspan hb).trans_eq ?_
    exact div_mul_cancel₀ _ hT.ne'
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => hpoint i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    (1:ℝ) = Real.exp (-r) * (m:ℝ) := by
      rw [Real.exp_neg, Real.exp_log hm0, inv_mul_cancel₀ hm0.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2*r by positivity)]

/-- The finite threshold uses N−1 genuine gaps. -/
def degreeThreshold (T : ℝ) : ℝ :=
  (((Ncount 0 T : ℝ) - 1) / T)^2 * Real.log ((Ncount 0 T : ℝ) - 1)

/-- At least five occurrences suffice. No simplicity or strict spacing
assumption is made, and T is automatically positive. -/
theorem pass_requires_S (rh : RiemannHypothesis) {T : ℝ} {k : ℕ}
    (hN : 5 ≤ Ncount 0 T) (hp : Pass k T) : degreeThreshold T < S k := by
  have hn : 0 < Ncount 0 T := by omega
  have hfirst := cutoffOrdinate_bounds hn
  have hT : 0 < T := hfirst.1.trans_le hfirst.2
  have hspan : ∑ i ∈ Finset.range (Ncount 0 T - 1), cutoffGap T i ≤ T := by
    simp only [cutoffGap, Finset.sum_range_sub]
    exact (sub_le_self _ hfirst.1.le).trans (cutoffOrdinate_le _ _)
  by_contra! h
  have hsmall : S k ≤ (((Ncount 0 T - 1 : ℕ) : ℝ) / T)^2 *
      Real.log ((Ncount 0 T - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    exact h
  have hsum := gaussian_sum_ge_one (m := Ncount 0 T - 1) (by omega)
    hT (cutoffGap T) (cutoffGap_nonneg T) hspan hsmall
  have hD := adjacent_gaussian_le rh k hn
  unfold Pass at hp
  unfold D at hD
  linarith only [hsum, hD, hp]

theorem pass_requires_harmonic (rh : RiemannHypothesis) {T : ℝ} {k : ℕ}
    (hN : 5 ≤ Ncount 0 T) (hp : Pass k T) :
    degreeThreshold T < (k:ℝ) + 1 - 2 * (harmonicSum 1 (k+2) - harmonicSum 1 2) +
      harmonicSum 2 (k+2) - harmonicSum 2 2 := by
  rw [← S_harmonic]
  exact pass_requires_S rh hN hp

theorem pass_requires_degree (rh : RiemannHypothesis) {T : ℝ} {k : ℕ}
    (hN : 5 ≤ Ncount 0 T) (hp : Pass k T) :
    degreeThreshold T < (k:ℝ) + 1 :=
  (pass_requires_S rh hN hp).trans_le (S_le k)

private theorem gap_count_limit :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℝ) - 1) / (T * Real.log T))
      atTop (𝓝 (1 / (2 * Real.pi))) := by
  have hmain := tendsto_count_div_mainTerm.div_const (2 * Real.pi)
  have hden : Tendsto (fun T : ℝ => T * Real.log T) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hone : Tendsto (fun T : ℝ => 1 / (T * Real.log T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have h := hmain.sub hone
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL := Real.log_pos hT
  have ht : 0 < T := by linarith
  field_simp

private theorem gap_log_limit :
    Tendsto (fun T : ℝ => Real.log ((Ncount 0 T : ℝ) - 1) / Real.log T)
      atTop (𝓝 1) := by
  have hratio := gap_count_limit.log (by positivity)
  have hzero := hratio.div_atTop Real.tendsto_log_atTop
  have hlog : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop
  have h := (hzero.add hlog).add (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add, zero_add] at h
  refine h.congr' ?_
  filter_upwards [gap_count_limit.eventually (lt_mem_nhds (by positivity :
    (0:ℝ) < 1 / (2 * Real.pi))), eventually_gt_atTop (1:ℝ)] with T hn hT
  have ht : 0 < T := by linarith
  have hL := Real.log_pos hT
  have hp : (Ncount 0 T : ℝ) - 1 ≠ 0 := (div_pos_iff_of_pos_right
    (by positivity : 0 < T * Real.log T) |>.mp hn).ne'
  rw [Real.log_div hp (by positivity), Real.log_mul ht.ne' hL.ne']
  field_simp
  ring

/-- The sharp leading constant for this necessary threshold, independent of RH. -/
theorem degreeThreshold_limit :
    Tendsto (fun T : ℝ => degreeThreshold T / (Real.log T)^3) atTop
      (𝓝 (1 / (4 * Real.pi^2))) := by
  have h := (gap_count_limit.pow 2).mul gap_log_limit
  rw [show (1 / (2 * Real.pi))^2 * 1 = 1 / (4 * Real.pi^2) by
    field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have ht : 0 < T := by linarith
  have hL := Real.log_pos hT
  dsimp only [degreeThreshold]
  field_simp

/-- Uniform in the choice of degree, which may depend arbitrarily on T.
This gives the log-cubed obstruction even along a sparse set of passes. -/
theorem pass_requires_log_cube (rh : RiemannHypothesis) {c : ℝ}
    (hc : c < 1 / (4 * Real.pi ^ 2)) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, Pass k T → c * (Real.log T)^3 < (k:ℝ) + 1 := by
  filter_upwards [degreeThreshold_limit.eventually (lt_mem_nhds hc),
    tendsto_height_div_count.eventually (gt_mem_nhds zero_lt_one),
    eventually_count_pos, eventually_gt_atTop (5:ℝ)] with T h hratio hn hT
  have hp : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  have hN : 5 ≤ Ncount 0 T := by
    have hu := (div_lt_iff₀ hp).mp hratio
    exact_mod_cast (show (5:ℝ) ≤ (Ncount 0 T : ℝ) by linarith)
  have hL := Real.log_pos (show 1 < T by linarith)
  intro k hk
  exact ((lt_div_iff₀ (pow_pos hL 3)).mp h).trans (pass_requires_degree rh hN hk)

/--
info: 'RiemannResearch.Analysis.ParetoMixed.pass_requires_harmonic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pass_requires_harmonic

/--
info: 'RiemannResearch.Analysis.ParetoMixed.pass_requires_log_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pass_requires_log_cube

end RiemannResearch.Analysis.ParetoMixed
