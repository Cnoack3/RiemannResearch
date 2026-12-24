import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From individual row couplings to the compact passage field

The strong-approximation input in `RH/PrimePhasePassageAirySheet.md` concerns
the expected maximum discrepancy of one interpolated random-walk row and one
Brownian row on the clock. Here that row-level input gives the second
bounded-Lipschitz comparison of the joint scalar and passage field, with its
stated error and either row orientation. The deterministic estimates allow
dependent row errors. The row-level coupling is an analytic input.
See [Komlós, Major and Tusnády](https://www.renyi.hu/~major/articles/KMT2.pdf).
-/
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.RowCoupling

abbrev Rows (n : ℕ) := Fin n → C(ℝ, ℝ)

def left (n : ℕ) (x : ℝ) : ℝ := 2 * x * (n : ℝ) ^ (-1 / 3 : ℝ)
def right (n : ℕ) (y : ℝ) : ℝ := 1 + 2 * y * (n : ℝ) ^ (-1 / 3 : ℝ)

/- The signed residual after linearizing the DOV square-root shape. The
normalization in Dauvergne–Ortmann–Virág, The Directed Landscape,
Theorem 1.3, supplies the application of this algebraic identity. -/
theorem sqrt_centering_remainder {u : ℝ} (hu : -1 ≤ u) :
    2 * (Real.sqrt (1 + u) - 1 - u / 2) =
      -(u ^ 2) / (1 + Real.sqrt (1 + u)) ^ 2 := by
  let s := Real.sqrt (1 + u)
  change 2 * (s - 1 - u / 2) = -(u ^ 2) / (1 + s) ^ 2
  have hs : s ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : 1 + s ≠ 0 := by positivity
  have hFactor : u = (s - 1) * (1 + s) := by nlinarith [hs]
  calc
    2 * (s - 1 - u / 2) = -((s - 1) ^ 2) := by nlinarith [hs]
    _ = -(u ^ 2) / (1 + s) ^ 2 := by
      rw [hFactor]
      apply (eq_div_iff (pow_ne_zero _ hs₁)).2
      ring

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.RowCoupling.sqrt_centering_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_centering_remainder

/-- Both endpoints and every feasible switch eventually belong to the clock. -/
theorem eventually_endpoints (K : Set (ℝ × ℝ)) [CompactSpace K] :
    ∀ᶠ n : ℕ in atTop, ∀ z : K,
      -1 ≤ left n z.val.1 ∧ left n z.val.1 ≤ right n z.val.2 ∧ right n z.val.2 ≤ 2 := by
  let bound := fun z : K => |2 * z.val.1| + |2 * z.val.2|
  have hc : Continuous bound := by unfold bound; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_range hc).bddAbove
  have hs := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul M
  filter_upwards [hs.eventually_le_const (by simp : M * 0 < (1 : ℝ))] with n h z
  let t := (n : ℝ) ^ (-1 / 3 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hin : bound z * t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hM (Set.mem_range_self z)) ht).trans
      (by simpa only [t, Function.comp_apply, neg_div] using h)
  have hpair : |2 * z.val.1 * t| + |2 * z.val.2 * t| ≤ 1 := by
    simpa [bound, abs_mul, abs_of_nonneg ht, add_mul] using hin
  unfold left right
  change -1 ≤ 2 * z.val.1 * t ∧ 2 * z.val.1 * t ≤ 1 + 2 * z.val.2 * t ∧
    1 + 2 * z.val.2 * t ≤ 2
  constructor
  · linarith [neg_abs_le (2 * z.val.1 * t), abs_nonneg (2 * z.val.2 * t)]
  constructor
  · linarith [le_abs_self (2 * z.val.1 * t), neg_abs_le (2 * z.val.2 * t)]
  · linarith [le_abs_self (2 * z.val.2 * t), abs_nonneg (2 * z.val.1 * t)]

/-- The same parabolic normalization as the actual prime field, on ordered rows. -/
def field (K : Set (ℝ × ℝ)) {n : ℕ} (w : Rows n) : C(K, ℝ) :=
  ⟨fun z => (n : ℝ) ^ (1 / 6 : ℝ) *
    (passage (fun j t => w j t) (left n z.val.1) (right n z.val.2)
      - 2 * Real.sqrt n - 2 * (z.val.2 - z.val.1) * (n : ℝ) ^ (1 / 6 : ℝ)), by
    have hp := continuous_passage (X := K) (fun _ i t => w i t)
      (fun i => (w i).continuous.comp continuous_snd)
      (fun z => left n z.val.1) (fun z => right n z.val.2)
      (by unfold left; fun_prop) (by unfold right; fun_prop)
    exact continuous_const.mul ((hp.sub continuous_const).sub (by fun_prop))⟩

/-- The normalized field uses only row increments on the physical clock window. -/
theorem field_eq_of_increment_eq (K : Set (ℝ × ℝ)) {n : ℕ} (w v : Rows n)
    (hK : ∀ p : K, -1 ≤ left n p.val.1 ∧ left n p.val.1 ≤ right n p.val.2 ∧
      right n p.val.2 ≤ 2)
    (hinc : ∀ (i : Fin n) (u z : ℝ), -1 ≤ u → u ≤ z → z ≤ 2 →
      w i z - w i u = v i z - v i u) :
    field K w = field K v := by
  ext p
  obtain ⟨hleft, hab, hright⟩ := hK p
  have hp : passage (fun i t => w i t) (left n p.val.1) (right n p.val.2) =
      passage (fun i t => v i t) (left n p.val.1) (right n p.val.2) :=
    passage_eq_of_increment_eq (fun i t => w i t) (fun i t => v i t) hab
      (fun i u z hu huz hz => hinc i u z (hleft.trans hu) huz (hz.trans hright))
  simp only [field, ContinuousMap.coe_mk, hp]

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.RowCoupling.field_eq_of_increment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms field_eq_of_increment_eq

theorem field_prime (K : Set (ℝ × ℝ)) (n m : ℕ) (γ : ℝ) (order : RowOrder) :
    field K (fun i : Fin n =>
      (⟨primeRow m γ (order.index i), by unfold primeRow; fun_prop⟩ : C(ℝ, ℝ))) =
    restrictedField K n m γ order := by
  ext z
  rfl

def scalar {n : ℕ} (w : Rows n) : ℝ :=
  (∑ i : Fin n, (w i 2 - w i (-1))) / Real.sqrt (3 * (n : ℝ))

def pair (K : Set (ℝ × ℝ)) {n : ℕ} (w : Rows n) : ℝ × C(K, ℝ) :=
  (scalar w, field K w)

/-- The scalar and field formed from the concrete prime rows are the repository's
two observables simultaneously, including reversed row order. -/
theorem pair_prime (K : Set (ℝ × ℝ)) (n m : ℕ) (γ : ℝ) (order : RowOrder) :
    pair K (fun i : Fin n =>
      (⟨primeRow m γ (order.index i), by unfold primeRow; fun_prop⟩ : C(ℝ, ℝ))) =
    (primeScalar n m γ, restrictedField K n m γ order) := by
  apply Prod.ext
  · change (∑ i : Fin n, (primeRow m γ (order.index i) 2 -
        primeRow m γ (order.index i) (-1))) / Real.sqrt (3 * (n : ℝ)) = _
    rw [primeScalar_eq_row_displacements]
    congr 1
    let f := fun j : ℕ => primeRow m γ j 2 - primeRow m γ j (-1)
    change (∑ i : Fin n, f (order.index i)) = ∑ i ∈ Finset.range n, f i
    rw [← Fin.sum_univ_eq_sum_range f n]
    cases order with
    | increasing => rfl
    | decreasing => exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun i => f i)
  · exact field_prime K n m γ order

/-- On the entire compact the error is at most twice the scaled sum of
the row discrepancies. Product distance also controls the scalar coordinate. -/
theorem pair_dist_le (K : Set (ℝ × ℝ)) [CompactSpace K] {n : ℕ} (hn : 0 < n)
    (w v : Rows n) (e : Fin n → ℝ)
    (hK : ∀ z : K, -1 ≤ left n z.val.1 ∧ left n z.val.1 ≤ right n z.val.2 ∧ right n z.val.2 ≤ 2)
    (he : ∀ i t, t ∈ Icc (-1 : ℝ) 2 → |w i t - v i t| ≤ e i) :
    dist (pair K w) (pair K v) ≤ 2 * (n : ℝ) ^ (1 / 6 : ℝ) * ∑ i, e i := by
  have he0 (i : Fin n) : 0 ≤ e i := (abs_nonneg _).trans (he i 0 (by constructor <;> norm_num))
  have hsum : 0 ≤ ∑ i, e i := Finset.sum_nonneg (fun i _ => he0 i)
  have hscale : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbound : 0 ≤ 2 * (n : ℝ) ^ (1 / 6 : ℝ) * ∑ i, e i := by positivity
  change max (dist (scalar w) (scalar v)) (dist (field K w) (field K v)) ≤ _
  apply max_le
  · have hs : |(∑ i, (w i 2 - w i (-1))) - ∑ i, (v i 2 - v i (-1))| ≤ 2 * ∑ i, e i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have h₂ := abs_le.mp (he i 2 (by constructor <;> norm_num))
      have h₀ := abs_le.mp (he i (-1) (by constructor <;> norm_num))
      exact abs_le.mpr (by constructor <;> linarith)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs1 : (1 : ℝ) ≤ Real.sqrt (3 * (n : ℝ)) := by
      nlinarith only [Real.sqrt_nonneg (3 * (n : ℝ)),
        Real.sq_sqrt (by positivity : 0 ≤ 3 * (n : ℝ)), hn1]
    have hnscale := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [Real.dist_eq, scalar, scalar, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (3 * (n : ℝ)))).mpr
    have h1 : 2 * ∑ i, e i ≤ 2 * (n : ℝ) ^ (1 / 6 : ℝ) * ∑ i, e i := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hnscale) hsum]
    exact hs.trans (h1.trans (le_mul_of_one_le_right hbound hs1))
  · apply (ContinuousMap.dist_le hbound).mpr
    intro z
    obtain ⟨h₁, hab, h₂⟩ := hK z
    have hp := passage_stability hn (fun i t => w i t) (fun i t => v i t)
      (fun i => (w i).continuous) (fun i => (v i).continuous) hab e
      (fun i t ht => he i t ⟨h₁.trans ht.1,ht.2.trans h₂⟩)
    rw [Real.dist_eq]
    change |(n : ℝ) ^ (1 / 6 : ℝ) * (_ - _ - _) - (n : ℝ) ^ (1 / 6 : ℝ) * (_ - _ - _)| ≤ _
    rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_mul,
      abs_of_nonneg hscale]
    simpa [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hp hscale

/-- Integrating the pathwise comparison on any coupling space gives the
bounded-Lipschitz comparison of the joint observables from row-level data. -/
theorem integral_pair_test_le (K : Set (ℝ × ℝ)) [CompactSpace K] {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (w v : Ω → Rows n)
    (e : Fin n → Ω → ℝ)
    (hK : ∀ z : K, -1 ≤ left n z.val.1 ∧ left n z.val.1 ≤ right n z.val.2 ∧ right n z.val.2 ≤ 2)
    (he : ∀ᵐ ω ∂μ, ∀ i t, t ∈ Icc (-1 : ℝ) 2 → |w ω i t - v ω i t| ≤ e i ω)
    (hi : ∀ i, Integrable (e i) μ)
    {L : ℝ≥0} (f : ℝ × C(K, ℝ) → ℝ) (hf : LipschitzWith L f)
    (hw : Integrable (fun ω => f (pair K (w ω))) μ)
    (hv : Integrable (fun ω => f (pair K (v ω))) μ) :
    |(∫ ω, f (pair K (w ω)) ∂μ) - ∫ ω, f (pair K (v ω)) ∂μ| ≤
      (L : ℝ) * (2 * (n : ℝ) ^ (1 / 6 : ℝ)) * ∑ i, ∫ ω, e i ω ∂μ := by
  let c := (L : ℝ) * (2 * (n : ℝ) ^ (1 / 6 : ℝ))
  have hs : Integrable (fun ω => ∑ i, e i ω) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hb : ∀ᵐ ω ∂μ, |f (pair K (w ω)) - f (pair K (v ω))| ≤ c * ∑ i, e i ω := by
    filter_upwards [he] with ω h
    have h₁ := hf.dist_le_mul (pair K (w ω)) (pair K (v ω))
    rw [Real.dist_eq] at h₁
    apply h₁.trans
    simpa [c,mul_assoc] using
      mul_le_mul_of_nonneg_left (pair_dist_le K hn _ _ _ hK h) L.coe_nonneg
  rw [← integral_sub hw hv]
  calc
    _ ≤ ∫ ω, |f (pair K (w ω)) - f (pair K (v ω))| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := μ) (fun ω => f (pair K (w ω)) - f (pair K (v ω)))
    _ ≤ ∫ ω, c * ∑ i, e i ω ∂μ := integral_mono_ae (hw.sub hv).abs (hs.const_mul c) hb
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]

/-- An expected error bound of `C log(2+m)/√m` per interpolated row
gives precisely the `brownianError` appearing in the scheduled joint theorem. -/
theorem kmt_row_budget {n m : ℕ} (hn : 0 < n) {C : ℝ} (L : ℝ≥0) (ε : Fin n → ℝ)
    (h : ∀ i, ε i ≤ C * Real.log (2 + (m : ℝ)) / Real.sqrt m) :
    (L : ℝ) * (2 * (n : ℝ) ^ (1/6:ℝ)) * ∑ i, ε i ≤
      (2 * (L : ℝ) * C) * brownianError n m := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (f := ε) (g := fun _ => C * Real.log (2 + (m : ℝ)) / Real.sqrt m) (fun i _ => h i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (7 / 6 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) * n := by
    rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.rpow_add hn', Real.rpow_one]
  calc
    _ ≤ (L : ℝ) * (2 * (n : ℝ) ^ (1/6:ℝ)) *
        ((n : ℝ) * (C * Real.log (2 + (m : ℝ)) / Real.sqrt m)) :=
      mul_le_mul_of_nonneg_left (by simpa using hs) (by positivity)
    _ = _ := by unfold brownianError; rw [hp]; ring

/-- The pushforward tests of the two row ensembles satisfy the precise
Haar-to-Brownian term of `JointComparisons` once a row-level strong
approximation has been supplied on a probability space. -/
theorem kmt_pushforward_test (K : Set (ℝ × ℝ)) [CompactSpace K]
    [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]
    {n m : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (w v : Ω → Rows n)
    (hw : AEMeasurable (fun ω => pair K (w ω)) μ)
    (hv : AEMeasurable (fun ω => pair K (v ω)) μ) (e : Fin n → Ω → ℝ)
    (hK : ∀ z : K, -1 ≤ left n z.val.1 ∧ left n z.val.1 ≤ right n z.val.2 ∧ right n z.val.2 ≤ 2)
    (her : ∀ᵐ ω ∂μ, ∀ i t, t ∈ Icc (-1 : ℝ) 2 → |w ω i t - v ω i t| ≤ e i ω)
    (hi : ∀ i, Integrable (e i) μ) {C : ℝ}
    (hmean : ∀ i, (∫ ω, e i ω ∂μ) ≤ C * Real.log (2 + (m : ℝ)) / Real.sqrt m)
    {L : ℝ≥0} (f : ℝ × C(K, ℝ) → ℝ) (hf : LipschitzWith L f)
    (hb : ∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) :
    |(∫ x, f x ∂(μ.map fun ω => pair K (w ω))) -
      ∫ x, f x ∂(μ.map fun ω => pair K (v ω))| ≤
      (2 * (L : ℝ) * C) * brownianError n m := by
  obtain ⟨M,hM⟩ := hb
  have hint (g : Ω → ℝ × C(K, ℝ)) (hg : AEMeasurable g μ) :
      Integrable (fun ω => f (g ω)) μ := by
    refine (integrable_const (μ := μ) (M + |f 0|)).mono'
      (hf.continuous.measurable.comp_aemeasurable hg).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    calc
      |f (g ω)| = |(f (g ω) - f 0) + f 0| := by rw [sub_add_cancel]
      _ ≤ |f (g ω) - f 0| + |f 0| := abs_add_le _ _
      _ ≤ M + |f 0| := add_le_add (by simpa only [Real.dist_eq] using hM (g ω) 0) le_rfl
  rw [integral_map hw hf.continuous.aestronglyMeasurable,
      integral_map hv hf.continuous.aestronglyMeasurable]
  exact (integral_pair_test_le K hn w v e hK her hi f hf (hint _ hw) (hint _ hv)).trans
    (kmt_row_budget hn L _ hmean)

end RiemannResearch.Analysis.PrimePhasePassage.RowCoupling
