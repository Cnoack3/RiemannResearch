import RiemannResearch.Probability.WindowPrincipalDeterminantComparison
import RiemannResearch.RH.SparseParetoWindowCompression
import RiemannResearch.RH.SparseParetoMellin
import RiemannResearch.Analysis.VanishingTraceDeterminant
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Infinite local Fredholm series for the selected arithmetic modes

All determinants in the series are finite principal Gram minors of the
actual restricted columns. The variable w equals z - 1 in a count PGF.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate ComplexOrder

namespace RiemannResearch.RH.Pareto.SparseMellin

open MellinFrequency
open ProbabilityTheory.ContinuousProjectionDPP (windowCount windowCompression)

/-- Gram's determinant inequality, with zero columns allowed. -/
theorem gram_det_bound {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ι → H) :
    ‖(Matrix.gram ℂ v).det‖ ≤ ∏ i, ‖v i‖ ^ 2 := by
  cases isEmpty_or_nonempty ι with
  | inl h => let := h; simp
  | inr h =>
    let := h
    let r : ι → ℂ := fun i => (‖v i‖ : ℂ)
    let u : ι → H := fun i => (r i)⁻¹ • v i
    let A := Matrix.gram ℂ u
    have hr (i : ι) : ‖r i‖ = ‖v i‖ := by simp [r]
    have hu (i : ι) : ‖u i‖ ≤ 1 := by
      by_cases hi : v i = 0
      · simp [u, hi]
      · simp [u, norm_smul, hr, norm_ne_zero_iff.mpr hi]
    have recover (i : ι) : r i • u i = v i := by
      by_cases hi : v i = 0
      · simp [u, hi]
      · have hn : r i ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
        simp [u, smul_smul, hn]
    have hA := Matrix.posSemidef_gram ℂ u
    have htrace : A.trace.re = ∑ i, ‖u i‖ ^ 2 := by
      simp only [A, Matrix.trace, Matrix.diag, Matrix.gram_apply, Complex.re_sum]
      exact Finset.sum_congr rfl (fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (u i)).symm)
    have htr : A.trace.re ≤ (Fintype.card ι : ℝ) := by
      calc
        _ = ∑ i, ‖u i‖ ^ 2 := htrace
        _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
        _ = _ := by simp
    have htr0 : 0 ≤ A.trace.re := by
      rw [htrace]
      exact Finset.sum_nonneg (fun i _ => sq_nonneg ‖u i‖)
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hm : A.trace.re / (Fintype.card ι : ℝ) ≤ 1 :=
      (div_le_one hcard).2 htr
    have hd : 0 ≤ A.det.re ∧ A.det.im = 0 := RCLike.nonneg_iff.mp hA.det_nonneg
    have hre : A.det = (A.det.re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hd.2)
    have hdet : ‖A.det‖ ≤ 1 := by
      calc
        _ = A.det.re := (congrArg norm hre).trans (Complex.norm_of_nonneg hd.1)
        _ ≤ _ := (RiemannResearch.Analysis.VanishingTraceDeterminant.det_le_mean_trace_pow hA).trans
          (by simpa using pow_le_pow_left₀ (div_nonneg htr0 hcard.le) hm (Fintype.card ι))
    let C : Matrix ι ι ℂ := Matrix.of fun i j => r j * A i j
    have he : Matrix.gram ℂ v = Matrix.of fun i j => r i * C i j := by
      ext i j
      change inner ℂ (v i) (v j) = r i * (r j * inner ℂ (u i) (u j))
      calc
        _ = inner ℂ (r i • u i) (r j • u j) := by rw [recover, recover]
        _ = _ := by
          rw [inner_smul_left, inner_smul_right]
          rw [show (starRingEnd ℂ) (r i) = r i from Complex.conj_ofReal _]
    rw [he, Matrix.det_mul_column, show C.det = (∏ i, r i) * A.det from Matrix.det_mul_row r A]
    simp only [norm_mul, norm_prod, hr]
    calc
      _ ≤ (∏ i, ‖v i‖) * ((∏ i, ‖v i‖) * 1) := by gcongr
      _ = _ := by simp [pow_two, Finset.prod_mul_distrib]

def localMinor (B : Set ℝ) (s : Finset ℕ) : ℂ :=
  (Matrix.gram ℂ (fun i : s => column B i.val)).det

def minorTerm (B : Set ℝ) (w : ℂ) (s : Finset ℕ) : ℂ := w ^ s.card * localMinor B s

def prefixPolynomial (B : Set ℝ) (w : ℂ) (N : ℕ) : ℂ :=
  ∑ s ∈ (Finset.range N).powerset, minorTerm B w s

def localFredholm (B : Set ℝ) (w : ℂ) : ℂ :=
  ∑' s : Finset ℕ, minorTerm B w s

theorem minorTerm_norm_le (B : Set ℝ) (w : ℂ) (s : Finset ℕ) :
    ‖minorTerm B w s‖ ≤ ∏ i ∈ s, ‖w‖ * mass B i := by
  have h : ‖localMinor B s‖ ≤ ∏ i ∈ s, mass B i := by
    simpa only [localMinor, column_sq, Finset.prod_coe_sort] using
      gram_det_bound (fun i : s => column B i.val)
  calc
    _ = ‖w‖ ^ s.card * ‖localMinor B s‖ := by simp [minorTerm]
    _ ≤ ‖w‖ ^ s.card * ∏ i ∈ s, mass B i := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by simp [Finset.prod_mul_distrib]

private theorem product_bound {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R)
    (w : ℂ) (s : Finset ℕ) :
    (∏ i ∈ s, (1 + ‖w‖ * mass B i)) ≤ Real.exp (‖w‖ * ∑' i, mass B i) := by
  calc
    _ ≤ ∏ i ∈ s, Real.exp (‖w‖ * mass B i) := by
      apply Finset.prod_le_prod
      · intro i _; exact add_nonneg zero_le_one (mul_nonneg (norm_nonneg _) (mass_nonneg _ _))
      · intro i _; simpa only [add_comm] using Real.add_one_le_exp (‖w‖ * mass B i)
    _ = Real.exp (‖w‖ * ∑ i ∈ s, mass B i) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((mass_summable hB).sum_le_tsum s (fun i _ => mass_nonneg B i)) (norm_nonneg _))

theorem fredholm_norm_summable {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) (w : ℂ) :
    Summable (fun s : Finset ℕ => ‖minorTerm B w s‖) := by
  apply summable_of_sum_le (fun _ => norm_nonneg _) (c := Real.exp (‖w‖ * ∑' i, mass B i))
  intro T
  let D := T.biUnion id
  have hT : T ⊆ D.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (fun i hi => Finset.mem_biUnion.mpr ⟨s, hs, hi⟩)
  calc
    _ ≤ ∑ s ∈ T, ∏ i ∈ s, ‖w‖ * mass B i := Finset.sum_le_sum fun s _ => minorTerm_norm_le _ _ s
    _ ≤ ∑ s ∈ D.powerset, ∏ i ∈ s, ‖w‖ * mass B i :=
      Finset.sum_le_sum_of_subset_of_nonneg hT fun s _ _ =>
        Finset.prod_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (mass_nonneg B i))
    _ = ∏ i ∈ D, (1 + ‖w‖ * mass B i) := (Finset.prod_one_add D).symm
    _ ≤ _ := product_bound hB w D

private theorem prefix_cofinal :
    Tendsto (fun N : ℕ => (Finset.range N).powerset) atTop atTop := by
  apply tendsto_atTop.2
  intro T
  let D := T.biUnion id
  filter_upwards [eventually_ge_atTop (D.sup id + 1)] with N hN
  intro s hs
  apply Finset.mem_powerset.mpr
  intro i hi
  have hiD : i ∈ D := Finset.mem_biUnion.mpr ⟨s, hs, hi⟩
  have hle : i ≤ D.sup id := Finset.le_sup (f := id) hiD
  exact Finset.mem_range.mpr (by omega)

theorem prefixPolynomial_tendsto {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) (w : ℂ) :
    Tendsto (prefixPolynomial B w) atTop (𝓝 (localFredholm B w)) :=
  (show Tendsto (fun T : Finset (Finset ℕ) => ∑ s ∈ T, minorTerm B w s) atTop
    (𝓝 (localFredholm B w)) from (fredholm_norm_summable hB w).of_norm.hasSum).comp prefix_cofinal

private theorem det_all_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (w : ℂ) :
    (1 + w • M).det =
      ∑ s : Finset ι, w ^ s.card * (M.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  classical
  let D := (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ)
  rw [add_comm]
  change D ((fun i => (w • M) i) + (fun i => (1 : Matrix ι ι ℂ) i)) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ((w • M).submatrix (fun i : s => i.val) (fun i : s => i.val)).det :=
      Matrix.det_piecewise_one_eq_submatrix_det _ s
    _ = _ := by
      change (w • M.submatrix (fun i : s => i.val) (fun i : s => i.val)).det = _
      simp

private theorem window_gram (B : Set ℝ) (N : ℕ) :
    windowCompression frequencyMeasure (features N) B =
      Matrix.gram ℂ (fun i : Fin N => column B i.val) := by
  ext i j
  rw [Matrix.gram_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [column_ae B i.val, column_ae B j.val] with t hi hj
  rw [hi, hj]
  simp [features, RCLike.inner_apply, mul_comm]

theorem det_eq_prefixPolynomial (B : Set ℝ) (N : ℕ) (w : ℂ) :
    (1 + w • windowCompression frequencyMeasure (features N) B).det = prefixPolynomial B w N := by
  classical
  rw [window_gram, det_all_minors]
  unfold prefixPolynomial
  let e : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  apply Finset.sum_bij (fun s _ => s.map e)
  · intro s _
    apply Finset.mem_powerset.mpr
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr i.isLt
  · intro s _ t _ he
    exact Finset.map_injective e he
  · intro s hs
    let t : Finset (Fin N) := Finset.univ.filter fun i => i.val ∈ s
    refine ⟨t, Finset.mem_univ _, ?_⟩
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      have hn : j < N := Finset.mem_range.mp (Finset.mem_powerset.mp hs hj)
      exact Finset.mem_map.mpr ⟨⟨j, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  · intro s _
    simp only [minorTerm, Finset.card_map]
    apply congrArg (fun d : ℂ => w ^ s.card * d)
    exact Matrix.det_submatrix_equiv_self (Finset.equivMap e s)
      (Matrix.gram ℂ (fun i : s.map e => column B i.val))

/-- For every complex parameter the true finite count PGFs tend to the
explicit, absolutely convergent series of selected local Gram minors. -/
theorem count_pgf_tendsto {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R)
    (hm : MeasurableSet B) (z : ℂ) :
    Tendsto (fun N => ∫ x, z ^ windowCount B x ∂finiteLaw N) atTop
      (𝓝 (localFredholm B (z - 1))) := by
  have he (N : ℕ) : (∫ x, z ^ windowCount B x ∂finiteLaw N) = prefixPolynomial B (z - 1) N :=
    (finite_count_fredholm N hm z).trans (det_eq_prefixPolynomial B N (z - 1))
  simpa only [he] using (prefixPolynomial_tendsto hB (z - 1))

private theorem prefix_step_bound {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) (w : ℂ) (N : ℕ) :
    ‖prefixPolynomial B w (N + 1) - prefixPolynomial B w N‖ ≤
      (‖w‖ * mass B N) * Real.exp (‖w‖ * ∑' i, mass B i) := by
  let D := (Finset.range N).powerset
  have missing (s : Finset ℕ) (hs : s ∈ D) : N ∉ s :=
    fun hn => Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_powerset.mp hs hn))
  have dis : Disjoint D (D.image (insert N)) := by
    apply Finset.disjoint_left.mpr
    intro s hs h
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
    exact missing _ hs (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert N) (D : Set (Finset ℕ)) := by
    intro s hs t ht he
    simpa only [Finset.erase_insert (missing s hs), Finset.erase_insert (missing t ht)] using
      congrArg (fun a : Finset ℕ => a.erase N) he
  have diff : prefixPolynomial B w (N + 1) - prefixPolynomial B w N =
      ∑ s ∈ D, minorTerm B w (insert N s) := by
    unfold prefixPolynomial
    rw [Finset.range_add_one, Finset.powerset_insert]
    change (∑ s ∈ D ∪ D.image (insert N), minorTerm B w s) -
      (∑ s ∈ D, minorTerm B w s) = _
    rw [Finset.sum_union dis, Finset.sum_image inj]
    abel
  rw [diff]
  calc
    _ ≤ ∑ s ∈ D, ‖minorTerm B w (insert N s)‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ D, (‖w‖ * mass B N) * ∏ i ∈ s, ‖w‖ * mass B i := by
      apply Finset.sum_le_sum
      intro s hs
      simpa only [Finset.prod_insert (missing s hs)] using minorTerm_norm_le B w (insert N s)
    _ = (‖w‖ * mass B N) * ∏ i ∈ Finset.range N, (1 + ‖w‖ * mass B i) := by
      rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_bound hB w (Finset.range N))
      (mul_nonneg (norm_nonneg _) (mass_nonneg _ _))

/-- The Fredholm truncation costs the actual omitted mass, at every rank. -/
theorem localFredholm_error_mass {B : Set ℝ} {R N : ℕ} (hB : B ⊆ box R) (w : ℂ) :
    ‖localFredholm B w - prefixPolynomial B w N‖ ≤
      (‖w‖ * Real.exp (‖w‖ * ∑' i, mass B i)) * (∑' k : ℕ, mass B (k+N)) := by
  let C := ‖w‖ * Real.exp (‖w‖ * ∑' i, mass B i)
  let F := prefixPolynomial B w
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have step (m : ℕ) : ‖F (m + 1) - F m‖ ≤ C * mass B m := by
    calc
      _ ≤ (‖w‖ * mass B m) * Real.exp (‖w‖ * ∑' i, mass B i) :=
        prefix_step_bound hB w m
      _ = _ := by dsimp [C]; ring
  have finite (m : ℕ) : ‖F (m + N) - F N‖ ≤ C * ∑ k ∈ Finset.range m, mass B (k + N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, show m + 1 + N = m + N + 1 by omega]
      calc
        _ = ‖(F (m + N) - F N) + (F (m + N + 1) - F (m + N))‖ := by
          congr 1
          abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih (step (m + N)))
  have shift : Tendsto (fun m : ℕ => m + N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    omega
  have limit := ((prefixPolynomial_tendsto hB w).comp shift).sub_const (F N)
  apply le_of_tendsto limit.norm
  refine Eventually.of_forall fun m => (finite m).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact ((summable_nat_add_iff N).2 (mass_summable hB)).sum_le_tsum _ (fun i _ => mass_nonneg B (i+N))

theorem localFredholm_error {B : Set ℝ} {R N : ℕ} (hB : B ⊆ box R) (hN : R ≤ N) (w : ℂ) :
    ‖localFredholm B w - prefixPolynomial B w N‖ ≤
      (‖w‖ * Real.exp (‖w‖ * ∑' i, mass B i)) * (2 * (1 / 2 : ℝ) ^ N) := by
  exact (localFredholm_error_mass (N:=N) hB w).trans
    (mul_le_mul_of_nonneg_left (mass_tail hB hN).2 (by positivity))

theorem count_pgf_error {B : Set ℝ} {R N : ℕ} (hB : B ⊆ box R)
    (hm : MeasurableSet B) (hN : R ≤ N) (z : ℂ) :
    ‖localFredholm B (z - 1) - ∫ x, z ^ windowCount B x ∂finiteLaw N‖ ≤
      (‖z - 1‖ * Real.exp (‖z - 1‖ * ∑' i, mass B i)) * (2 * (1 / 2 : ℝ) ^ N) := by
  rw [finite_count_fredholm _ hm, det_eq_prefixPolynomial]
  exact localFredholm_error hB hN _

open RHLinalg RiemannResearch.WindowComparison
open scoped ComplexOrder ENNReal

theorem windowCompression_rtrace_eq_prefixMass (B : Set ℝ) (N : ℕ) :
    rtrace (windowCompression frequencyMeasure (features N) B) =
      ∑ j ∈ Finset.range N, mass B j := by
  rw [window_gram]
  change (Matrix.gram ℂ (fun i : Fin N => column B i.val)).trace.re = _
  calc
    _ = ∑ i : Fin N, ‖column B i.val‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.gram_apply, Complex.re_sum]
      exact Finset.sum_congr rfl (fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (column B i.val)).symm)
    _ = _ := by simp only [column_sq, Fin.sum_univ_eq_sum_range]

theorem windowCompression_prefix_contraction (B : Set ℝ) (hB : MeasurableSet B) (N : ℕ) :
    (1 - windowCompression frequencyMeasure (features N) B).PosSemidef := by
  refine ProbabilityTheory.ContinuousProjectionDPP.one_sub_windowCompression_posSemidef
    frequencyMeasure (features N) (fun i => modeFeature_memLp (index i.val)) ?_ hB
  intro i j
  calc
    _ = ∫ t, star (feature i.val t) * feature j.val t ∂frequencyMeasure := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t =>
        congrArg (fun a : ℂ => a * feature j.val t) (starRingEnd_apply (feature i.val t))
    _ = _ := by simpa only [Fin.val_inj] using feature_gram i.val j.val

/-- The finite sparse count PGF minus its limiting Fredholm series is bounded
by the exact omitted mode mass. The lower factor retains the reference
determinant. This applies to every bounded measurable window and every rank. -/
theorem sparse_count_pgf_ordered_tail_bounds {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R)
    (hBm : MeasurableSet B) (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let p := (∫ x, (z : ℂ) ^ windowCount B x ∂finiteLaw N).re
    let reference := (localFredholm B ((z : ℂ) - 1)).re
    let δ := ∑' j : ℕ, mass B (j + N)
    (1 - z) * reference * δ ≤ p - reference ∧ p - reference ≤ (1 - z) * δ := by
  let q := 1 - z
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  have hparam : -(q : ℂ) = (z : ℂ) - 1 := by
    dsimp [q]
    push_cast
    ring
  let Q (n : ℕ) := windowCompression frequencyMeasure (features n) B
  let H (n : ℕ) := thinnedVoidDet (Q n) q
  have hreal (n : ℕ) :
      (∫ x, (z : ℂ) ^ windowCount B x ∂finiteLaw n).re = H n := by
    rw [finite_count_fredholm n hBm, ← hparam]
    change (1 + (-(q : ℂ)) • Q n).det.re = (1 - (q : ℂ) • Q n).det.re
    rw [neg_smul, sub_eq_add_neg]
  have hpos (n : ℕ) : (Q n).PosSemidef :=
    ProbabilityTheory.ContinuousProjectionDPP.windowCompression_posSemidef
      frequencyMeasure (features n) (fun i => modeFeature_memLp (index i.val)) B
  have hfinite (m : ℕ) :
      q * H (m + N) * (∑ j ∈ Finset.range m, mass B (j + N)) ≤ H N - H (m + N) ∧
        H N - H (m + N) ≤ q * (∑ j ∈ Finset.range m, mass B (j + N)) := by
    let e : Fin N ↪ Fin (m + N) :=
      ⟨fun j => ⟨j.val, by have := j.isLt; omega⟩,
        fun _ _ h => Fin.ext (congrArg (fun x : Fin (m + N) => x.val) h)⟩
    have he : (Q (m + N)).submatrix e e = Q N := rfl
    have ht : rtrace (Q (m + N)) - rtrace (Q N) = ∑ j ∈ Finset.range m, mass B (j + N) := by
      change rtrace (windowCompression frequencyMeasure (features (m + N)) B) -
        rtrace (windowCompression frequencyMeasure (features N) B) = _
      simp only [windowCompression_rtrace_eq_prefixMass]
      rw [Nat.add_comm m N, Finset.sum_range_add, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
    have h := thinnedVoidDet_principal_trace_gap_bounds
      (hpos (m + N)) (windowCompression_prefix_contraction B hBm (m + N)) e hq
    dsimp only at h
    rw [he, ht] at h
    exact h
  have hH : Tendsto H atTop (𝓝 ((localFredholm B ((z : ℂ) - 1)).re)) := by
    have h := (Complex.continuous_re.tendsto _).comp (prefixPolynomial_tendsto hB (-(q : ℂ)))
    rw [← hparam]
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change (prefixPolynomial B (-(q : ℂ)) n).re = (1 - (q : ℂ) • Q n).det.re
    rw [sub_eq_add_neg, ← neg_smul, det_eq_prefixPolynomial]
  have hshift : Tendsto (fun m : ℕ => m + N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    omega
  have hm := hH.comp hshift
  have hconst : Tendsto (fun _ : ℕ => H N) atTop (𝓝 (H N)) := tendsto_const_nhds
  have hdiff := hconst.sub hm
  have hsum := ((summable_nat_add_iff N).2 (mass_summable hB)).hasSum.tendsto_sum_nat
  dsimp only
  rw [hreal N]
  exact ⟨le_of_tendsto_of_tendsto' ((hm.const_mul q).mul hsum) hdiff (fun m => (hfinite m).1),
    le_of_tendsto_of_tendsto' hdiff (hsum.const_mul q) (fun m => (hfinite m).2)⟩

/-- For the hole test, the difference is between zero and the nuclear norm
of the actual discarded compression. -/
theorem sparse_hole_gap_le_tail_traceNorm {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R)
    (hBm : MeasurableSet B) (N : ℕ) :
    let gap := (∫ x, (0 : ℂ) ^ windowCount B x ∂finiteLaw N).re -
      (localFredholm B (-1)).re
    0 ≤ gap ∧ gap ≤ (Analysis.HilbertNuclear.traceNorm (compression B - head B N)).toReal := by
  have hb := sparse_count_pgf_ordered_tail_bounds hB hBm N (z := 0) ⟨le_rfl, zero_le_one⟩
  simp only [Complex.ofReal_zero, zero_sub, sub_zero, one_mul] at hb
  have hp : 0 ≤ (localFredholm B (-1)).re := by
    have h := (Complex.continuous_re.tendsto _).comp (prefixPolynomial_tendsto hB (-1))
    apply ge_of_tendsto h
    refine Eventually.of_forall fun n => ?_
    change 0 ≤ (prefixPolynomial B (-1) n).re
    rw [← det_eq_prefixPolynomial, neg_smul, one_smul, ← sub_eq_add_neg]
    simpa only [thinnedVoidDet, Complex.ofReal_one, one_smul] using thinnedVoidDet_nonneg
      (ProbabilityTheory.ContinuousProjectionDPP.windowCompression_posSemidef
        frequencyMeasure (features n) (fun i => modeFeature_memLp (index i.val)) B)
      (windowCompression_prefix_contraction B hBm n) ⟨zero_le_one, le_rfl⟩
  dsimp only
  rw [compression_tail_traceNorm_eq_mass hB,
    ENNReal.toReal_ofReal (tsum_nonneg fun j => mass_nonneg B (j + N))]
  exact ⟨(mul_nonneg hp (tsum_nonneg fun j => mass_nonneg B (j + N))).trans hb.1, hb.2⟩

end RiemannResearch.RH.Pareto.SparseMellin
