import RiemannResearch.RH.ParetoResiduePolynomialRows
import RiemannResearch.RH.ParetoResidueSpatialTransfer
import RiemannResearch.RH.ParetoResidueFredholmRate
import RiemannResearch.Probability.WindowFredholmComparison
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

/-! # Quantitative ordinary and reduced-Palm residue laws
All finite stages use period N+1. A critical zero is required only for the legal
Palm comparison. The signed arithmetic deficit is retained as a summand. -/

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology ComplexOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis HilbertNuclear ProbabilityTheory.ContinuousProjectionDPP

inductive ResidueWindowKind | ordinary | palm
namespace ResidueWindowKind

def classSpace (k : ResidueWindowKind) (N : ℕ) (c : ℝ) : Submodule ℂ (ClassFiber N) :=
  match k with | .ordinary => ⊤ | .palm => palmClassSpace N c

def frequencyProjection : ResidueWindowKind → BandSpace →L[ℂ] BandSpace
  | .ordinary => ContinuousLinearMap.id ℂ _
  | .palm => (ℂ ∙ bandRow 0)ᗮ.starProjection

def error (k : ResidueWindowKind) (N : ℕ) (c R : ℝ) : ℝ :=
  match k with | .ordinary => residueWindowError N c R | .palm => 8 * residueWindowError N c R

def spatialTarget (k : ResidueWindowKind) {W : Set ℝ} {R : ℝ} (h : W ⊆ Icc (-R) R) :
    GramWindow.Space (volume.restrict W) →L[ℂ] GramWindow.Space (volume.restrict W) :=
  match k with | .ordinary => residueSineSpatial h | .palm => residuePalmSineSpatial h

def modelKernel (k : ResidueWindowKind) (x y : ℝ) : ℂ :=
  inner ℂ (k.frequencyProjection (bandRow x)) (k.frequencyProjection (bandRow y))

private theorem contraction (k : ResidueWindowKind) (v : BandSpace) : ‖k.frequencyProjection v‖ ≤ ‖v‖ := by
  cases k with
  | ordinary => exact le_rfl
  | palm => exact (ℂ ∙ bandRow 0)ᗮ.norm_starProjection_apply_le _

private theorem self_re {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : F) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

private theorem oneBand (x : ℝ) : ‖bandRow x‖ ^ 2 = 1 := by
  calc
    ‖bandRow x‖ ^ 2 = (inner ℂ (bandRow x) (bandRow x)).re := (self_re _).symm
    _ = 1 := by rw [bandRow_inner, residueSine_diag, Complex.one_re]

private theorem top_proj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (v : F) : (⊤ : Submodule ℂ F).starProjection v = v :=
  Submodule.starProjection_eq_self_iff.mpr (by simp)

theorem entrywise (k : ResidueWindowKind) {N : ℕ} {c R x y : ℝ}
    (hl : 1 ≤ Real.log ((N : ℝ) + 1)) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hp : k = .palm → residueWindowError N c R ≤ 1 / 2) :
    ‖kernel (actualClassMode N c (k.classSpace N c)) x y - k.modelKernel x y‖ ≤ k.error N c R := by
  cases k with
  | ordinary =>
    change ‖kernel (actualClassMode N c ⊤) x y - inner ℂ (bandRow x) (bandRow y)‖ ≤ _
    simp only [actualClassMode_kernel, top_proj, chartClassVector_inner, bandRow_inner]
    exact unfoldedResidue_window_error (c := c) hl hx hy
  | palm =>
    change ‖kernel (actualClassMode N c (palmClassSpace N c)) x y -
      inner ℂ (bandPalmRow x) (bandPalmRow y)‖ ≤ _
    rw [actualPalmMode_kernel, bandPalmRow_inner]
    exact unfoldedPalm_window_error hl hx hy (hp rfl)

private theorem eta_nonneg {N : ℕ} {c R : ℝ} (hR : 0 ≤ R) (hl : 1 ≤ Real.log ((N : ℝ) + 1)) :
    0 ≤ residueWindowError N c R :=
  (norm_nonneg _).trans (unfoldedResidue_window_error (c := c) hl
    (x := 0) (y := 0) (by simpa using hR) (by simpa using hR))

private theorem diag_upper (k : ResidueWindowKind) {N : ℕ} {c R x : ℝ}
    (hl : 1 ≤ Real.log ((N : ℝ) + 1)) (hx : |x| ≤ R) :
    (kernel (actualClassMode N c (k.classSpace N c)) x x).re ≤ 1 + residueWindowError N c R := by
  have hh := (Complex.abs_re_le_norm _).trans (unfoldedResidue_window_error (c := c) hl hx hx)
  rw [residueSine_diag, Complex.sub_re, Complex.one_re, ← chartClassVector_inner, self_re] at hh
  rw [actualClassMode_kernel, self_re]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((k.classSpace N c).norm_starProjection_apply_le _) 2).trans
    (by linarith [(abs_le.mp hh).2])

/-- The constructive three-block rate. The compact min--max variant in the
paper improves the coefficient 3 to 2. -/
def compressionRate (w e R : ℝ) (m : ℕ) : ℝ :=
  w * e + 3 * (Real.sqrt m * (w * e)) + 2 * (w * bandTail R m)

/-- A finite search certificate for the global minimum of the three-block
envelope. The stopping test only uses the monotone part of the next degree. -/
theorem compressionRate_le_all_of_scan {w e R : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e)
    {best cut : ℕ}
    (hs : ∀ j : ℕ, 0 < j → j < cut → compressionRate w e R best ≤ compressionRate w e R j)
    (hstop : compressionRate w e R best ≤ w * e + 3 * (Real.sqrt cut * (w * e))) :
    ∀ j : ℕ, 0 < j → compressionRate w e R best ≤ compressionRate w e R j := by
  intro j hj
  by_cases h : j < cut
  · exact hs j hj h
  have hcut : cut ≤ j := Nat.le_of_not_gt h
  have hroot : Real.sqrt cut ≤ Real.sqrt j := Real.sqrt_le_sqrt (by exact_mod_cast hcut)
  have hhead := mul_le_mul_of_nonneg_right hroot (mul_nonneg hw he)
  have htail : 0 ≤ bandTail R j := by unfold bandTail; positivity
  have hmono := add_le_add (le_refl (w * e))
    (mul_le_mul_of_nonneg_left hhead (by norm_num : (0 : ℝ) ≤ 3))
  have hn : 0 ≤ 2 * (w * bandTail R j) := mul_nonneg (by norm_num) (mul_nonneg hw htail)
  exact hstop.trans (hmono.trans (le_add_of_nonneg_right hn))


/-- Positive window mass and kernel budget make the integer search terminate
and attain its global minimum at a positive degree. -/
theorem exists_min_compressionRate {w e : ℝ} (R : ℝ) (hw : 0 < w) (he : 0 < e) :
    ∃ i : ℕ, 0 < i ∧ ∀ j : ℕ, 0 < j → compressionRate w e R i ≤ compressionRate w e R j := by
  classical
  have hwe := mul_pos hw he
  obtain ⟨cut, hcut⟩ := exists_nat_ge ((compressionRate w e R 1 / (w * e)) ^ 2)
  have hr : compressionRate w e R 1 / (w * e) ≤ Real.sqrt cut :=
    Real.le_sqrt_of_sq_le hcut
  have hstop : compressionRate w e R 1 ≤ w * e + 3 * (Real.sqrt cut * (w * e)) := by
    linarith only [(div_le_iff₀ hwe).mp hr, hwe.le,
      mul_nonneg (Real.sqrt_nonneg cut) hwe.le]
  let s := Finset.Icc 1 (max cut 1)
  have hone : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (compressionRate w e R) ⟨1, hone⟩
  refine ⟨i, (Finset.mem_Icc.mp hi).1, ?_⟩
  exact compressionRate_le_all_of_scan hw.le he.le
    (fun j hj hjcut => hmin j (Finset.mem_Icc.mpr
      ⟨hj, hjcut.le.trans (le_max_left cut 1)⟩)) ((hmin 1 hone).trans hstop)

theorem auxiliary_trace_rate (k : ResidueWindowKind) {N : ℕ} {c R : ℝ}
    (hR : 0 ≤ R) (hl : 1 ≤ Real.log ((N : ℝ) + 1))
    (hp : k = .palm → residueWindowError N c R ≤ 1 / 2)
    {W : Set ℝ} (hW : MeasurableSet W) (h : W ⊆ Icc (-R) R) (m : ℕ) :
    traceNorm (residueSpatial N c (k.classSpace N c) h - k.spatialTarget h) ≤
      ENNReal.ofReal (compressionRate (volume.real W) (k.error N c R) R m) := by
  let μ := volume.restrict W
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using (measure_mono h).trans_lt isCompact_Icc.measure_lt_top⟩
  let S := k.classSpace N c
  let v := projectedResidueRow N c S
  let u := fun x => k.frequencyProjection (bandRow x)
  have cv : Continuous v := S.starProjection.continuous.comp (chartClassVector_continuous N c)
  have cu : Continuous u := k.frequencyProjection.continuous.comp continuous_bandRow
  let hv := polynomialWindowMem cv h
  let hu := polynomialWindowMem cu h
  have ke (x : ℝ) (hx : x ∈ W) (y : ℝ) (hy : y ∈ W) :
      ‖inner ℂ (v x) (v y) - inner ℂ (u x) (u y)‖ ≤ k.error N c R := by
    simpa only [v, u, S, projectedResidueRow, modelKernel, actualClassMode_kernel] using
      k.entrywise hl (abs_le.mpr (h hx)) (abs_le.mpr (h hy)) hp
  have e0 : 0 ≤ k.error N c R := by
    cases k <;> simp only [error] <;> have := eta_nonneg (c := c) hR hl <;> positivity
  obtain ⟨p, hp'⟩ := band_polynomial_approx k.frequencyProjection k.contraction m
  obtain ⟨ι, hi, ⟨basis⟩⟩ := exists_countable_band_basis
  letI : Countable ι := hi
  have htail : (∫ x, ‖u x - polynomialRow m p x‖ ^ 2 ∂μ) ≤ volume.real W * bandTail R m := by
    have hh := norm_integral_le_of_norm_le_const (μ := μ) ((ae_restrict_mem (μ := volume) hW).mono
      fun x hx => (Real.norm_of_nonneg (sq_nonneg ‖u x - polynomialRow m p x‖)).le.trans
        (hp' (abs_le.mpr (h hx))))
    exact (le_abs_self _).trans (by simpa [μ, mul_comm] using hh)
  have cert := GramWindow.polynomial_comparison
    (stdOrthonormalBasis ℂ (ClassFiber N)).toHilbertBasis basis (polynomialSpace h m)
    hv hu (polynomialWindowMem (continuous_polynomialRow m p) h)
    (polynomial_synthesis_mem h m p) (polynomialSpace_rank h m) e0
    ((ae_restrict_mem (μ := volume) hW).mono fun x hx =>
      (ae_restrict_mem (μ := volume) hW).mono fun y hy => ke y hy x hx)
    ((ae_restrict_mem (μ := volume) hW).mono fun x hx => by
      have hh := (Complex.abs_re_le_norm _).trans (ke x hx x hx)
      simpa only [Complex.sub_re, self_re] using hh) htail
  have ty : k.spatialTarget h = GramWindow.operator hu := by cases k <;> rfl
  have ha : residueSpatial N c (k.classSpace N c) h = GramWindow.operator hv := rfl
  rw [ha, ty]
  simpa [compressionRate, μ] using cert

/-- Integer choice requiring only the factorial inequality. -/
theorem auxiliary_trace_rate_of_degree (k : ResidueWindowKind) {N : ℕ} {c R : ℝ}
    (hR : 0 ≤ R) (hl : 1 ≤ Real.log ((N : ℝ) + 1))
    (hp : k = .palm → residueWindowError N c R ≤ 1 / 2)
    {W : Set ℝ} (hW : MeasurableSet W) (h : W ⊆ Icc (-R) R) (m : ℕ)
    (hm : ((2 * Real.pi * R) ^ m / (m.factorial : ℝ)) ^ 2 ≤ k.error N c R) :
    traceNorm (residueSpatial N c (k.classSpace N c) h - k.spatialTarget h) ≤
      ENNReal.ofReal (volume.real W * k.error N c R*
        (1 + 3 * Real.sqrt m + 2 / (2 * (m : ℝ) + 1))) := by
  apply (k.auxiliary_trace_rate hR hl hp hW h m).trans
  apply ENNReal.ofReal_le_ofReal
  unfold compressionRate bandTail
  have ht := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ 2 * (m : ℝ) + 1)
  calc
    _ ≤ volume.real W * k.error N c R + 3 * (Real.sqrt m * (volume.real W * k.error N c R))+
        2 * (volume.real W * (k.error N c R / (2 * (m : ℝ) + 1))) := by gcongr
    _ = _ := by ring

theorem factorial_degree_exists {R e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ ((2 * Real.pi * R) ^ m / (m.factorial : ℝ)) ^ 2 ≤ e := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (2 * Real.pi * R)).summable.tendsto_atTop_zero
  have hh : Tendsto (fun m : ℕ => ((2 * Real.pi * R) ^ m / (m.factorial : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using h.pow 2
  exact ((eventually_gt_atTop 0).and (hh.eventually (gt_mem_nhds he))).exists.imp
    (fun m p => ⟨p.1, p.2.le⟩)

/-- Least positive degree whose squared unrestricted Taylor remainder lies
below the finite-stage kernel budget. This avoids a Lambert function in Lean. -/
noncomputable def toleranceDegree (R e : ℝ) (he : 0 < e) : ℕ := by
  classical
  exact Nat.find (factorial_degree_exists (R := R) he)

theorem toleranceDegree_spec (R e : ℝ) (he : 0 < e) :
    0 < toleranceDegree R e he ∧
      ((2 * Real.pi * R) ^ (toleranceDegree R e he) /
        ((toleranceDegree R e he).factorial : ℝ)) ^ 2 ≤ e := by
  classical
  exact Nat.find_spec (factorial_degree_exists (R := R) he)

theorem toleranceDegree_min {R e : ℝ} (he : 0 < e) {j : ℕ} (hj : 0 < j)
    (hbudget : ((2 * Real.pi * R) ^ j / (j.factorial : ℝ)) ^ 2 ≤ e) :
    toleranceDegree R e he ≤ j := by
  classical
  exact Nat.find_min' (factorial_degree_exists (R := R) he) ⟨hj, hbudget⟩

/-- The least degree is asymptotic to L/(2 log L), in explicit two-sided
bracket form valid for every pair of strict bounding coefficients. -/
theorem toleranceDegree_asymptotic_brackets {R a d : ℝ} (hR : 0 < R)
    (ha : 0 < a) (ha' : a < 1 / 2) (hd : 1 / 2 < d) :
    ∀ᶠ L : ℝ in atTop,
      let m := toleranceDegree R (Real.exp (-L)) (Real.exp_pos _)
      a * L / Real.log L < (m : ℝ) ∧ m ≤ ⌈d * L / Real.log L⌉₊ := by
  have hb : 0 < 2 * Real.pi * R := by positivity
  filter_upwards [PlaneWave.eventually_ceil_factorial_budget hd hb,
    PlaneWave.eventually_small_degree_exceeds_budget ha ha' hb] with L hup hlo
  let m := toleranceDegree R (Real.exp (-L)) (Real.exp_pos _)
  have hm := toleranceDegree_spec R (Real.exp (-L)) (Real.exp_pos _)
  constructor
  · apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge hm.2) (hlo m hm.1 h)
  · exact toleranceDegree_min (Real.exp_pos _) hup.1 hup.2

theorem auxiliary_trace_rate_toleranceDegree (k : ResidueWindowKind) {N : ℕ} {c R : ℝ}
    (hR : 0 ≤ R) (hl : 1 ≤ Real.log ((N : ℝ) + 1))
    (hp : k = .palm → residueWindowError N c R ≤ 1 / 2)
    {W : Set ℝ} (hW : MeasurableSet W) (h : W ⊆ Icc (-R) R) (he : 0 < k.error N c R) :
    let e := k.error N c R
    let m := toleranceDegree R e he
    traceNorm (residueSpatial N c (k.classSpace N c) h - k.spatialTarget h) ≤
      ENNReal.ofReal (volume.real W * e * (1 + 3 * Real.sqrt m + 2 / (2 * (m : ℝ) + 1))) :=
  k.auxiliary_trace_rate_of_degree hR hl hp hW h _ (toleranceDegree_spec R _ he).2

/-- Explicit integer logarithmic cutoff applied to the actual spatial law. -/
theorem auxiliary_trace_rate_log_degree (k : ResidueWindowKind) {N : ℕ} {c R : ℝ}
    (hR : 0 < R) (hl : 1 ≤ Real.log ((N : ℝ) + 1))
    (hp : k = .palm → residueWindowError N c R ≤ 1 / 2)
    {W : Set ℝ} (hW : MeasurableSet W) (h : W ⊆ Icc (-R) R) {m : ℕ} (hm : m ≠ 0)
    (he : 0 < k.error N c R)
    (cut : -Real.log (k.error N c R) ≤ 2 * (m : ℝ) * (Real.log m - 1 - Real.log (2 * Real.pi * R))) :
    traceNorm (residueSpatial N c (k.classSpace N c) h - k.spatialTarget h) ≤
      ENNReal.ofReal (volume.real W * k.error N c R * (1 + 3 * Real.sqrt m + 2 / (2 * (m : ℝ) + 1))) :=
  k.auxiliary_trace_rate_of_degree hR.le hl hp hW h m
    (PlaneWave.factorial_budget_of_log_test hm (by positivity) he cut)

/-- Uniform on compact sets of complex count parameters, including zero. -/
theorem auxiliary_generating_rate (k : ResidueWindowKind) {N : ℕ} {c R : ℝ}
    (hR : 0 ≤ R) (hl : 1 ≤ Real.log ((N : ℝ) + 1))
    (hp : k = .palm → residueWindowError N c R ≤ 1 / 2)
    {W : Set ℝ} (hW : MeasurableSet W) (h : W ⊆ Icc (-R) R) (z : ℂ) :
    let s := ‖z - 1‖ * volume.real W
    let M := 1 + residueWindowError N c R
    ‖(∫ p, z ^ windowCount W p ∂actualClassLaw N c (k.classSpace N c)) -
      windowFredholm W k.modelKernel (z - 1)‖ ≤ k.error N c R * (s * (1 + M * s) * Real.exp (M * s)) := by
  have hn := eta_nonneg (c := c) hR hl
  have e0 : 0 ≤ k.error N c R := by cases k <;> simp only [error] <;> positivity
  apply actualClass_generating_error (k.classSpace N c) _
    (k.frequencyProjection.continuous.comp continuous_bandRow) hW
    ((measure_mono h).trans_lt isCompact_Icc.measure_lt_top) (by positivity) e0
  · exact fun x hx => k.diag_upper hl (abs_le.mpr (h hx))
  · intro x _
    rw [self_re]
    exact (pow_le_pow_left₀ (norm_nonneg _) (k.contraction _) 2).trans
      ((oneBand x).le.trans (by linarith))
  · exact fun x hx y hy => k.entrywise hl (abs_le.mpr (h hx)) (abs_le.mpr (h hy)) hp

def legalDeficit (k : ResidueWindowKind) (N : ℕ) (c : ℝ) (W : Set ℝ) : ℝ :=
  ∫ x in W, (kernel (actualClassMode N c (k.classSpace N c)) x x).re - legalQuotientDiagonal N c x

private theorem legal_inclusion (k : ResidueWindowKind) {N : ℕ} {c : ℝ}
    (hz : k = .palm → riemannZeta (MellinFrequency.criticalPoint c) = 0) :
    complexLegalClassSpace N ≤ k.classSpace N c := by
  cases k with
  | ordinary => exact le_top
  | palm => exact complexLegalClassSpace_le_palm (hz rfl)

theorem legal_distance_eq (k : ResidueWindowKind) {N : ℕ} {c R : ℝ}
    (hz : k = .palm → riemannZeta (MellinFrequency.criticalPoint c) = 0)
    {W : Set ℝ} (h : W ⊆ Icc (-R) R) :
    traceNorm (residueSpatial N c (k.classSpace N c) h -
      residueSpatial N c (complexLegalClassSpace N) h) = ENNReal.ofReal (k.legalDeficit N c W) := by
  rw [residueSpatial_traceNorm_gap _ _ _ (k.legal_inclusion hz) h]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [actualClassMode_kernel, ← legalClassKernel_diag_eq_legalQuotientDiagonal,
      legalClassKernel, self_re, projectedResidueRow]

private theorem trace_deficit_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A B L : E →L[ℂ] E)
    {r d : ℝ≥0∞} (hab : traceNorm (A - B) ≤ r) (hal : traceNorm (A - L) = d) :
    traceNorm (L - B) ≤ d + r ∧ d ≤ traceNorm (L - B) + r := by
  have hla : traceNorm (L - A) = d := (traceNorm_sub_comm L A).trans hal
  constructor
  · exact (traceNorm_triangle L A B).trans (add_le_add hla.le hab)
  · calc
      d = traceNorm (A - L) := hal.symm
      _ ≤ traceNorm (A - B) + traceNorm (B - L) := traceNorm_triangle A B L
      _ ≤ r + traceNorm (B - L) := add_le_add hab (le_refl (traceNorm (B - L)))
      _ = traceNorm (L - B) + r :=
        (congrArg (r + ·) (traceNorm_sub_comm B L)).trans (add_comm _ _)

/-- Both triangle directions retain the exact positive legal deficit. -/
theorem legal_trace_rate (k : ResidueWindowKind) {N : ℕ} {c R : ℝ}
    (hR : 0 ≤ R) (hl : 1 ≤ Real.log ((N : ℝ) + 1))
    (hp : k = .palm → residueWindowError N c R ≤ 1 / 2)
    (hz : k = .palm → riemannZeta (MellinFrequency.criticalPoint c) = 0)
    {W : Set ℝ} (hW : MeasurableSet W) (h : W ⊆ Icc (-R) R) (m : ℕ) :
    let d := ENNReal.ofReal (k.legalDeficit N c W)
    let r := ENNReal.ofReal (compressionRate (volume.real W) (k.error N c R) R m)
    let L := residueSpatial N c (complexLegalClassSpace N) h
    traceNorm (L - k.spatialTarget h) ≤ d + r ∧ d ≤ traceNorm (L - k.spatialTarget h) + r := by
  exact trace_deficit_bounds (residueSpatial N c (k.classSpace N c) h)
    (k.spatialTarget h) (residueSpatial N c (complexLegalClassSpace N) h)
    (k.auxiliary_trace_rate hR hl hp hW h m) (k.legal_distance_eq (N := N) hz h)

private theorem matrix_order (k : ResidueWindowKind) {N : ℕ} {c : ℝ}
    (hz : k = .palm → riemannZeta (MellinFrequency.criticalPoint c) = 0) (W : Set ℝ) :
    (classWindowRepresentative N c W (k.classSpace N c) -
      classWindowRepresentative N c W (complexLegalClassSpace N)).PosSemidef := by
  cases k with
  | ordinary =>
    simpa only [classSpace, classWindowRepresentative, top_proj] using
      gram_sub_gram_classProjection (complexLegalClassSpace N) (classWindowRootColumn N c W)
  | palm => exact actualLegalWindow_le_reducedPalm N c (hz rfl) W

private theorem matrix_gap (k : ResidueWindowKind) (N : ℕ) (c : ℝ) (W : Set ℝ) :
    RHLinalg.rtrace (classWindowRepresentative N c W (k.classSpace N c) -
      classWindowRepresentative N c W (complexLegalClassSpace N)) = k.legalDeficit N c W := by
  let S := k.classSpace N c
  have ih (V : Submodule ℂ (ClassFiber N)) :
      Integrable (fun x => (kernel (actualClassMode N c V) x x).re) :=
    (kernel_diagonal_integrable (actualClassMode N c V) (actualClassMode_memLp c V)).re
  have il : Integrable (legalQuotientDiagonal N c) := by
    refine (ih (complexLegalClassSpace N)).congr (ae_of_all _ fun x => ?_)
    change (kernel (actualClassMode N c (complexLegalClassSpace N)) x x).re =
      legalQuotientDiagonal N c x
    rw [actualLegalMode_kernel, legalClassKernel_diag_eq_legalQuotientDiagonal]
  change (_ - _ : Matrix (Fin N) (Fin N) ℂ).trace.re = _
  rw [Matrix.trace_sub, Complex.sub_re, classWindowRepresentative_trace_real, actualLegalWindow_trace,
    legalDeficit, integral_sub (ih S).integrableOn il.integrableOn]
  simp only [S, actualClassMode_kernel]

/-- Arithmetic enters as the exact legal deficit; the auxiliary term is
linear in the ordinary or Palm entrywise error even at a hole. -/
theorem legal_generating_rate (k : ResidueWindowKind) {N : ℕ} {c R : ℝ}
    (hR : 0 ≤ R) (hl : 1 ≤ Real.log ((N : ℝ) + 1))
    (hp : k = .palm → residueWindowError N c R ≤ 1 / 2)
    (hz : k = .palm → riemannZeta (MellinFrequency.criticalPoint c) = 0)
    {W : Set ℝ} (hW : MeasurableSet W) (h : W ⊆ Icc (-R) R) (z : ℂ) :
    let s := ‖z - 1‖ * volume.real W
    let M := 1 + residueWindowError N c R
    ‖(∫ p, z ^ windowCount W p ∂actualClassLaw N c (complexLegalClassSpace N)) -
      windowFredholm W k.modelKernel (z - 1)‖ ≤
      ‖z - 1‖ * k.legalDeficit N c W * Real.exp (M * s) +
      k.error N c R * (s * (1 + M * s) * Real.exp (M * s)) := by
  letI : IsFiniteMeasure (volume.restrict W) :=
    ⟨by simpa using (measure_mono h).trans_lt isCompact_Icc.measure_lt_top⟩
  let Q := classWindowRepresentative N c W (k.classSpace N c)
  let L := classWindowRepresentative N c W (complexLegalClassSpace N)
  let M := 1 + residueWindowError N c R
  let A := ∫ p, z ^ windowCount W p ∂actualClassLaw N c (k.classSpace N c)
  have ord := k.matrix_order (N := N) hz W
  have hh := RiemannResearch.WindowComparison.ordered_fredholm_difference_le
    (classWindowRepresentative_pos _ _ _ _) (classWindowRepresentative_pos _ _ _ _) ord (z - 1)
  rw [k.matrix_gap] at hh
  have hpos : 0 ≤ k.legalDeficit N c W := (k.matrix_gap N c W) ▸ (RCLike.nonneg_iff.mp ord.trace_nonneg).1
  have htrace : RHLinalg.rtrace Q ≤ M * volume.real W := by
    change (classWindowRepresentative _ _ _ _).trace.re ≤ _
    rw [classWindowRepresentative_trace_real]
    have hh' := norm_integral_le_of_norm_le_const ((ae_restrict_mem (μ := volume) hW).mono
      fun x hx => by
        have hb := k.diag_upper (c := c) hl (abs_le.mpr (h hx))
        simp only [actualClassMode_kernel, self_re] at hb
        exact (Real.norm_of_nonneg (sq_nonneg _)).le.trans hb)
    simp only [measureReal_restrict_apply_univ] at hh'
    simp only [self_re]
    exact (le_abs_self _).trans hh'
  have harg : ‖z - 1‖ * RHLinalg.rtrace Q ≤ M * (‖z - 1‖ * volume.real W) :=
    (mul_le_mul_of_nonneg_left htrace (norm_nonneg _)).trans_eq (by ring)
  dsimp only
  apply (show ‖_ - _‖ ≤ ‖_ - A‖ + ‖A - _‖ from by simpa only [dist_eq_norm] using dist_triangle _ A _).trans
  apply add_le_add _ (k.auxiliary_generating_rate hR hl hp hW h z)
  dsimp only [A]
  rw [actualClassLaw_count_generating _ _ hW, actualClassLaw_count_generating _ _ hW]
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (mul_nonneg (norm_nonneg _) hpos))

/-- Arbitrary, possibly composite periods, varying degrees and moving complex
generating parameters. The center condition is the only asymptotic input. -/
theorem rates_slowCenter (k : ResidueWindowKind) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun n => (1 + |c n|) / Real.log ((N n : ℝ) + 1)) atTop (𝓝 0))
    {W : Set ℝ} {R : ℝ} (hR : 0 ≤ R) (hW : MeasurableSet W) (h : W ⊆ Icc (-R) R)
    (m : ℕ → ℕ) (z : ℕ → ℂ) :
    ∀ᶠ n in atTop,
      let e := k.error (N n) (c n) R
      let M := 1 + residueWindowError (N n) (c n) R
      let s := ‖z n - 1‖ * volume.real W
      traceNorm (residueSpatial (N n) (c n) (k.classSpace (N n) (c n)) h - k.spatialTarget h) ≤
        ENNReal.ofReal (compressionRate (volume.real W) e R (m n)) ∧
      ‖(∫ p, z n ^ windowCount W p ∂actualClassLaw (N n) (c n) (k.classSpace (N n) (c n))) -
        windowFredholm W k.modelKernel (z n - 1)‖ ≤ e * (s * (1 + M * s) * Real.exp (M * s)) := by
  have hn := tendsto_atTop_mono (f := fun n => (N n : ℝ))
    (g := fun n => (N n : ℝ) + 1) (fun n => by linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have hl := (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop (1 : ℝ))
  have he := (residueWindowError_tendsto hN hc R).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1 / 2))
  filter_upwards [hl, he] with n hL hE
  exact ⟨k.auxiliary_trace_rate hR hL (fun _ => hE.le) hW h (m n),
    k.auxiliary_generating_rate hR hL (fun _ => hE.le) hW h (z n)⟩

end ResidueWindowKind
end RiemannResearch.RH.Pareto.ResidueMellin
