import RiemannResearch.Analysis.PrimeOrbitResolvent
import Mathlib.Tactic

/-! # Second variation at a simple Haar level -/
noncomputable section
open Filter MeasureTheory Zeta23 Module.End
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open CompactWindow


def SimpleAt (h : HilbertSpace) (i : Index) : Prop :=
  ∀ j, mass h i = mass h j → j = i

variable {h : HilbertSpace} {i : Index} {M : ℝ}

theorem simple_projection (hi : SimpleAt h i) (x : HilbertSpace) :
    (level h (mass h i)).starProjection x = x i • unitVec i := by
  ext j
  rw [level_project]
  by_cases hji : j = i
  · subst j
    simp [unitVec]
  simp [unitVec, lp.coeFn_single, hji, show mass h i ≠ mass h j from fun e => hji (hi j e)]

theorem simple_finrank (hi : SimpleAt h i) :
    Module.finrank ℂ (level h (mass h i)) = 1 := by
  have he : level h (mass h i) = Submodule.span ℂ {unitVec i} := by
    apply le_antisymm
    · intro x hx
      exact Submodule.mem_span_singleton.mpr ⟨x i,(simple_projection hi x).symm.trans
        (Submodule.starProjection_eq_self_iff.mpr hx)⟩
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (unit_mem rfl))
  rw [he, finrank_span_singleton (by simp [← norm_ne_zero_iff])]

variable (hg : Isolated h (mass h i) M)

/-- A normalized empirical eigenvector and its exact Schur identities.
The unknown outside the distinguished coordinate is y. -/
theorem schur (hi : SimpleAt h i) {A : Operator} {z : ℂ}
    (hz : HasEigenvalue A.toLinearMap z)
    (hs : M * (‖A - haarOp h‖ + ‖z - (mass h i : ℂ)‖) ≤ 1 / 2)
    (hd : (A - haarOp h) (unitVec i) i = 0) :
    ∃ y : HilbertSpace,
      z - (mass h i : ℂ) = (A - haarOp h) y i ∧
      y - reduced hg ((A - haarOp h) (unitVec i)) =
        reduced hg ((A - haarOp h) y - (z - (mass h i : ℂ)) • y) ∧
      ‖y‖ ≤ 2 * M * ‖A - haarOp h‖ := by
  let E := A - haarOp h
  let δ := z - (mass h i : ℂ)
  let e := unitVec i
  have he : reduced hg e = 0 := by
    ext j
    rw [reduced_apply]
    by_cases hj : j = i
    · subst j; simp
    simp [e, unitVec, hj]
  have small (v : HilbertSpace) : ‖reduced hg (E v - δ • v)‖ ≤ 1 / 2 * ‖v‖ := by
    refine (reduced_bound hg _).trans ?_
    calc
      _ ≤ M * (‖E‖ * ‖v‖ + ‖δ‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (E.le_opNorm v) (norm_smul δ v).le)) hg.1.le
      _ ≤ _ := by rw [← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have red (v : HilbertSpace) (hv : A v = z • v) :
      reduced hg (E v - δ • v) = v - v i • e := by
    have hid : E v - δ • v = (mass h i : ℂ) • v - haarOp h v := by
      dsimp only [E, δ]
      rw [sub_apply, hv, sub_smul]; abel
    rw [hid, reduced_left, simple_projection hi]
  obtain ⟨v,hv,hv0⟩ := hz.exists_hasEigenvector
  have ev : A v = z • v := mem_eigenspace_iff.mp hv
  have vi : v i ≠ 0 := by
    intro hv'
    have h0 := small v
    rw [red v ev, hv', zero_smul, sub_zero] at h0
    linarith [norm_pos_iff.mpr hv0]
  let x := (v i)⁻¹ • v
  have xi : x i = 1 := inv_mul_cancel₀ vi
  have ex : A x = z • x := by
    unfold x
    rw [map_smul, ev, smul_comm]
  let y := x - e
  have hxy : e + y = x := add_sub_cancel _ _
  have hy : y - reduced hg (E e) = reduced hg (E y - δ • y) := by
    have h0 := red x ex
    rw [xi, one_smul] at h0
    change reduced hg (E x - δ • x) = y at h0
    have hid : reduced hg (E e) + reduced hg (E y - δ • y) = y := by
      refine Eq.trans ?_ h0
      rw [← hxy, map_add E, smul_add]
      simp only [map_sub, map_add, map_smul, he, smul_zero]
      abel
    exact sub_eq_iff_eq_add'.mpr hid.symm
  refine ⟨y,?_,hy,?_⟩
  · have h0 : E x i = δ := by
      change A x i - haarOp h x i = _
      rw [ex, haar_apply]
      change z * x i - _ = _
      rw [xi, mul_one, mul_one]
    rw [← hxy, map_add] at h0
    change E e i + E y i = δ at h0
    exact (by rw [show E e i = 0 from hd, zero_add] at h0; exact h0.symm)
  have h1 := small y
  rw [← hy] at h1
  have h2 := (reduced_bound hg (E e)).trans
    (mul_le_mul_of_nonneg_left (E.le_opNorm e) hg.1.le)
  rw [show ‖e‖ = 1 from unitVec_norm _, mul_one] at h2
  change ‖y‖ ≤ 2 * M * ‖E‖
  linarith [norm_le_norm_sub_add y (reduced hg (E e))]

def quadratic (F : Operator) : ℂ := F (reduced hg (F (unitVec i))) i

theorem coordinate_le (F : Operator) (x : HilbertSpace) (j : Index) :
    ‖F x j‖ ≤ ‖F‖ * ‖x‖ :=
  (lp.norm_apply_le_norm (by norm_num) (F x) j).trans (F.le_opNorm x)

theorem cubic_error (hi : SimpleAt h i) {A : Operator} {z : ℂ}
    (hz : HasEigenvalue A.toLinearMap z)
    (hs : M * (‖A - haarOp h‖ + ‖z - (mass h i : ℂ)‖) ≤ 1 / 2)
    (hd : (A - haarOp h) (unitVec i) i = 0) :
    ‖z - (mass h i : ℂ) - quadratic hg (A - haarOp h)‖ ≤ 4 * M^2 * ‖A - haarOp h‖^3 := by
  obtain ⟨y,he,hy,hb⟩ := schur hg hi hz hs hd
  let E := A - haarOp h
  let δ := z - (mass h i : ℂ)
  have hm := hg.1
  have hd' : ‖δ‖ ≤ ‖E‖ := by
    have hx : 2 * M * ‖E‖ ≤ 1 := by
      change M * (‖E‖ + ‖δ‖) ≤ 1 / 2 at hs
      nlinarith [mul_nonneg hm.le (norm_nonneg δ)]
    rw [show δ = E y i from he]
    exact (coordinate_le _ _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb.trans hx))
  have hr : ‖E y - δ • y‖ ≤ (‖E‖ + ‖E‖) * (2 * M * ‖E‖) := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, add_mul]
    apply add_le_add
    · exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    exact mul_le_mul hd' hb (norm_nonneg _) (norm_nonneg _)
  have hid : δ - quadratic hg E = E (reduced hg (E y - δ • y)) i := by
    change δ - E (reduced hg (E (unitVec i))) i = _
    change y - reduced hg (E (unitVec i)) = reduced hg (E y - δ • y) at hy
    rw [← hy, map_sub]
    change δ - _ = E y i - _
    rw [show δ = E y i from he]
  rw [hid]
  apply (coordinate_le _ _ _).trans
  refine (mul_le_mul_of_nonneg_left ((reduced_bound hg _).trans
    (mul_le_mul_of_nonneg_left hr hm.le)) (norm_nonneg _)).trans_eq ?_
  change _ = 4 * M^2 * ‖E‖^3
  ring

theorem quadratic_change (F B : Operator) :
    ‖quadratic hg F - quadratic hg B‖ ≤ M * (‖F‖ + ‖B‖) * ‖F - B‖ := by
  let e := unitVec i
  have b (C D : Operator) : ‖C (reduced hg (D e)) i‖ ≤ ‖C‖ * (M * ‖D‖) := by
    have hD := D.le_opNorm e
    rw [show ‖e‖ = 1 from unitVec_norm _,mul_one] at hD
    exact (coordinate_le _ _ _).trans (mul_le_mul_of_nonneg_left
      ((reduced_bound hg _).trans (mul_le_mul_of_nonneg_left hD hg.1.le)) (norm_nonneg _))
  have he : quadratic hg F - quadratic hg B =
      F (reduced hg ((F-B) e)) i + (F-B) (reduced hg (B e)) i := by
    rw [sub_apply, map_sub, map_sub]
    change _ = (quadratic hg F - F (reduced hg (B e)) i) +
      (F (reduced hg (B e)) i - quadratic hg B)
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (b F (F-B)) (b (F-B) B)).trans_eq (by ring))

def columnTerm (h : HilbertSpace) (B : Operator) (i j : Index) : ℝ :=
  ‖B (unitVec i) j‖ ^ 2 / (mass h i - mass h j)

theorem quadratic_series {B : Operator} (hb : B.IsSymmetric) :
    HasSum (fun j => (columnTerm h B i j : ℂ)) (quadratic hg B) := by
  have he : ⟪B (unitVec i), reduced hg (B (unitVec i))⟫_ℂ = quadratic hg B :=
    (hb _ _).trans (unitVec_inner _ _)
  rw [← he]
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).congr_fun ?_
  intro j
  rw [RCLike.inner_apply, reduced_apply]
  have hn (z : ℂ) : z * conj z = (‖z‖ : ℂ)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  rw [columnTerm, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
    ← hn, div_eq_mul_inv]
  ring

theorem quadratic_series_real {B : Operator} (hb : B.IsSymmetric) :
    Summable (columnTerm h B i) ∧ quadratic hg B = ((∑' j, columnTerm h B i j : ℝ) : ℂ) := by
  have hs := quadratic_series hg hb
  have hr : Summable (columnTerm h B i) := by
    simpa using (Complex.reCLM.hasSum hs).summable
  exact ⟨hr, hs.unique (Complex.ofRealCLM.hasSum hr.hasSum)⟩

include hg in
theorem simple_window (hi : SimpleAt h i) [FiniteDimensional ℂ (level h (mass h i))]
    {A : Operator} (hc : IsCompactOperator A) (ha : A.IsSymmetric)
    {r : ℝ} (hr : ‖A - haarOp h‖ < r) (hs : M * (‖A - haarOp h‖ + r) < 1) :
    ∃ z : ℂ, HasEigenvalue A.toLinearMap z ∧ ‖z - (mass h i : ℂ)‖ ≤ r ∧
      Module.finrank ℂ (eigenspace A.toLinearMap z) = 1 ∧
      ∀ w, HasEigenvalue A.toLinearMap w → ‖w - (mass h i : ℂ)‖ ≤ r → w = z := by
  let d := (mass h i : ℂ)
  have hr0 := (norm_nonneg _).trans hr.le
  have hq : ‖A (unitVec i) - d • unitVec i‖ < r * ‖unitVec i‖ := by
    change ‖A _ - (mass h i : ℂ) • _‖ < _
    rw [← haar_unit]
    exact ((A - haarOp h).le_opNorm _).trans_lt
      (mul_lt_mul_of_pos_right hr (by simp))
  obtain ⟨z,hz,hzr⟩ := exists_near hc ha hr0 hq
  obtain ⟨f,hf⟩ := cluster_rank hg hc ha hr0 hs
  have := FiniteDimensional.of_injective f hf
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  rw [simple_finrank hi] at h1
  have hzle : eigenspace A.toLinearMap z ≤ window A d r := eig_le hzr
  have := Submodule.finiteDimensional_of_le hzle
  have hn : 0 < Module.finrank ℂ (eigenspace A.toLinearMap z) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hz)
  have h2 := Submodule.finrank_mono hzle
  have heq := Submodule.eq_of_le_of_finrank_eq hzle (le_antisymm h2 (h1.trans hn))
  refine ⟨z,hz,hzr,le_antisymm (h2.trans h1) hn,?_⟩
  intro w hw hwr
  obtain ⟨v,hv,hv0⟩ := hw.exists_hasEigenvector
  have hv' : v ∈ eigenspace A.toLinearMap z := heq.ge (eig_le hwr hv)
  exact smul_left_injective ℂ hv0 ((mem_eigenspace_iff.mp hv).symm.trans
    (mem_eigenspace_iff.mp hv'))

include hg in
theorem scaled_error (hi : SimpleAt h i) {A F B : Operator} {z : ℂ}
    {T : ℝ} (ht : 1 < T) (he : A = perturb h (step T) F)
    (hz : HasEigenvalue A.toLinearMap z)
    (hs : M * (‖A - haarOp h‖ + ‖z - (mass h i : ℂ)‖) ≤ 1 / 2)
    (hd : (A - haarOp h) (unitVec i) i = 0) :
    ‖(Real.log T : ℂ)^2 * (z - (mass h i : ℂ)) - quadratic hg B‖ ≤
      4 * M^2 * step T * ‖F‖^3 + M * (‖F‖ + ‖B‖) * ‖F - B‖ := by
  have hc := cubic_error hg hi hz hs hd
  have h1 : (Real.log T : ℂ) * (step T : ℂ) = 1 := by
    rw [step, Complex.ofReal_inv, mul_inv_cancel₀]
    exact_mod_cast (Real.log_pos ht).ne'
  have h2 : (Real.log T : ℂ)^2 * quadratic hg (A - haarOp h) = quadratic hg F := by
    rw [he, perturb, add_sub_cancel_left]
    simp only [quadratic, smul_apply, map_smul]
    change _ * ((step T : ℂ) * ((step T : ℂ) * _)) = _
    rw [← mul_assoc, ← mul_assoc, pow_two,
      mul_assoc (Real.log T : ℂ) (Real.log T : ℂ) (step T : ℂ), h1, mul_one, h1, one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (quadratic hg F) _).trans
    (add_le_add ?_ (quadratic_change hg F B))
  rw [← h2, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
  rw [he,perturb_norm _ _ (step_pos ht)]
  have hl := (Real.log_pos ht).ne'
  unfold step
  field_simp
  exact le_rfl

def SimpleBranch (A : ℝ → Operator) (d r : ℝ) (z : ℝ → ℂ) : Prop :=
  ∀ᶠ T in atTop, HasEigenvalue (A T).toLinearMap (z T) ∧ ‖z T - (d : ℂ)‖ ≤ r ∧
    Module.finrank ℂ (eigenspace (A T).toLinearMap (z T)) = 1 ∧
    ∀ w, HasEigenvalue (A T).toLinearMap w → ‖w - (d : ℂ)‖ ≤ r → w = z T

include hg in
theorem simple_limit (hi : SimpleAt h i) [FiniteDimensional ℂ (level h (mass h i))]
    {A F : ℝ → Operator} {B : Operator} (hf : Tendsto F atTop (𝓝 B))
    (he : ∀ᶠ T in atTop, A T = perturb h (step T) (F T))
    (hc : ∀ᶠ T in atTop, IsCompactOperator (A T))
    (ha : ∀ T, (A T).IsSymmetric)
    (hd : ∀ T, (A T - haarOp h) (unitVec i) i = 0) :
    ∃ r > 0, ∃ z, SimpleBranch A (mass h i) r z ∧
      Tendsto (fun T => (Real.log T : ℂ) * (z T - (mass h i : ℂ))) atTop (𝓝 0) ∧
      Tendsto (fun T => (Real.log T : ℂ)^2 * (z T - (mass h i : ℂ))) atTop
        (𝓝 (quadratic hg B)) := by
  classical
  let r := 1 / (4 * M)
  have hm := hg.1
  have hr : 0 < r := by unfold r; positivity
  have h0 : Tendsto (fun T => ‖A T - haarOp h‖) atTop (𝓝 0) := by
    have h := step_zero.mul hf.norm
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [he,eventually_gt_atTop (1 : ℝ)] with T hT ht
    rw [hT, perturb_norm _ _ (step_pos ht)]
  have hsmall : ∀ᶠ T in atTop, M * (‖A T - haarOp h‖ + r) < 1 / 2 := by
    have ht := (h0.add_const r).const_mul M
    have hu : M * (0 + r) < 1 / 2 := by
      rw [zero_add, show M * r = 1 / 4 by unfold r; field_simp]
      norm_num
    exact ht.eventually (gt_mem_nhds hu)
  let P (T : ℝ) (z : ℂ) := HasEigenvalue (A T).toLinearMap z ∧
    ‖z - (mass h i : ℂ)‖ ≤ r ∧ Module.finrank ℂ (eigenspace (A T).toLinearMap z) = 1 ∧
    ∀ w, HasEigenvalue (A T).toLinearMap w → ‖w - (mass h i : ℂ)‖ ≤ r → w = z
  let z := fun T => Classical.epsilon (P T)
  have hz : SimpleBranch A (mass h i) r z := by
    filter_upwards [hc,hsmall,h0.eventually (gt_mem_nhds hr)] with T hT hs hR
    exact Classical.epsilon_spec (p := P T)
      (simple_window hg hi hT (ha T) hR (hs.trans (by norm_num)))
  have hz2 : Tendsto (fun T => (Real.log T : ℂ)^2 * (z T - (mass h i : ℂ))) atTop
      (𝓝 (quadratic hg B)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := ((step_zero.const_mul (4 * M^2)).mul (hf.norm.pow 3)).add
      (((hf.norm.add_const ‖B‖).const_mul M).mul ((hf.sub_const B).norm))
    simp only [mul_zero, zero_mul, sub_self, norm_zero, add_zero] at ht
    apply squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) _ ht
    filter_upwards [he,hz,hsmall,eventually_gt_atTop (1 : ℝ)] with T hT hzT hs htT
    exact scaled_error hg hi htT hT hzT.1
      ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hzT.2.1) hm.le).trans hs.le) (hd T)
  refine ⟨r,hr,z,hz,?_,hz2⟩
  have ht := ((Complex.continuous_ofReal.tendsto _).comp step_zero).mul hz2
  rw [Complex.ofReal_zero,zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hl : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hT).ne'
  change (step T : ℂ) * _ = _
  rw [step, Complex.ofReal_inv]
  field_simp

def secondTerm (h : HilbertSpace) (i j : Index) : ℝ :=
  ‖(h j * star (h i)) * blockResponse j.1 i.1 j.2 i.2‖ ^ 2 / (mass h i - mass h j)

theorem columnTerm_eq {B : Operator} (hb : Tendsto (logOp h) atTop (𝓝 B)) (i : Index) :
    columnTerm h B i = secondTerm h i := by
  funext j
  rw [columnTerm, secondTerm, response_entry hb]

/-- The selected real eigenvalue is eventually unique and simple in a fixed
window. The summand at i is zero by total division. -/
theorem simple_second_order (hs : Summable (weightedEntryMass h)) (hi : SimpleAt h i)
    (hp : 0 < mass h i) :
    Summable (secondTerm h i) ∧ ∃ r > 0, ∃ l : ℝ → ℝ,
      SimpleBranch (actual h) (mass h i) r (fun T => (l T : ℂ)) ∧
      Tendsto (fun T => Real.log T * (l T - mass h i)) atTop (𝓝 0) ∧
      Tendsto (fun T => Real.log T ^ 2 * (l T - mass h i)) atTop
        (𝓝 (∑' j, secondTerm h i j)) := by
  obtain ⟨M,hg⟩ := isolated_of_pos h hp
  obtain ⟨B,hb,_⟩ := exists_response h hs
  have := level_finite h hp
  obtain ⟨hr,hq⟩ := quadratic_series_real hg (response_symm hb)
  rw [columnTerm_eq hb] at hr hq
  have he : ∀ T, (actual h T - haarOp h) (unitVec i) i = 0 := by
    intro T
    change covariance h (empiricalProbability T) (unitVec i) i -
      covariance h primeHaar (unitVec i) i = 0
    rw [covariance_diagonal, covariance_diagonal, sub_self]
  obtain ⟨r,hr',z,hz,h1,h2⟩ := simple_limit hg hi hb (actual_perturb h)
    (eventually_count_pos.mono fun _ hn => compact_actual h hn)
    (fun _ => covariance_symm _ _) he
  rw [hq] at h2
  refine ⟨hr,r,hr',fun T => (z T).re,?_,?_,?_⟩
  · filter_upwards [hz] with T ht
    have hz' : conj (z T) = z T :=
      (covariance_symm h (empiricalProbability T)).conj_eigenvalue_eq_self ht.1
    let P (a : ℂ) := HasEigenvalue (actual h T).toLinearMap a ∧
      ‖a - (mass h i : ℂ)‖ ≤ r ∧ Module.finrank ℂ (eigenspace (actual h T).toLinearMap a) = 1 ∧
      ∀ w, HasEigenvalue (actual h T).toLinearMap w → ‖w - (mass h i : ℂ)‖ ≤ r → w = a
    exact (congrArg P (Complex.conj_eq_iff_re.mp hz')).mpr ht
  · simpa [Function.comp_def, Complex.mul_re] using (Complex.continuous_re.tendsto _).comp h1
  · simpa [← Complex.ofReal_pow, Function.comp_def, Complex.mul_re] using
      (Complex.continuous_re.tendsto _).comp h2

end RiemannResearch.Analysis.PrimeOrbitCovariance
