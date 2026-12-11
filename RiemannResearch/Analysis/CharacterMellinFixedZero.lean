import RiemannResearch.Analysis.GeometricCharacterMellin
import RiemannResearch.RH.NymanProjectionTrialCost
import Mathlib.Analysis.MellinTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite approximation test at a fixed Dirichlet point

The balanced pair at integer scale r is B(x/r) - 4 B(x/(4r)). It vanishes
below r, including for the principal character. In the reciprocal coordinate
t = 1/x this makes the entire Mellin integral an evaluation on (0, 1].
The exact evaluation-vector energy gives a quantitative test at a specified
point. Window-determinant convergence supplies no estimate for this distance.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace RiemannResearch.ImprimitiveEuler.CharacterTrial
open RiemannResearch.RH.Burnol RiemannResearch.RH.Burnol.ContinuousNyman
open RiemannResearch.RH.Burnol.Volterra.NymanRange RiemannResearch.WeightedMellin
open GeometricMellin

def reciprocalFunction {M : ℕ} (χ : DirichletCharacter ℂ M) (r y : ℝ) : ℂ :=
  physicalPair χ r (4 * r) 1 4 y⁻¹

private theorem reciprocal_memLp {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r : ℝ) (hr : 0 < r) : MemLp (reciprocalFunction χ r) 2 intervalMeasure := by
  have hu : Measurable (fun y : ℝ => y⁻¹ / r) := by fun_prop
  have hv : Measurable (fun y : ℝ => y⁻¹ / (4 * r)) := by fun_prop
  have hm : Measurable (reciprocalFunction χ r) := by
    change Measurable (fun y : ℝ =>
      (1 : ℂ) * centered χ (y⁻¹ / r) - (4 : ℂ) * centered χ (y⁻¹ / (4 * r)))
    exact (measurable_const.mul ((centered_measurable χ).comp hu)).sub
      (measurable_const.mul ((centered_measurable χ).comp hv))
  refine MemLp.of_bound hm.aestronglyMeasurable (5 * (2 * (M : ℝ) + 1)) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with y hy
  have h₁ := centered_bound χ (div_nonneg (inv_nonneg.mpr hy.1.le) hr.le)
  have h₄ := centered_bound χ (div_nonneg (inv_nonneg.mpr hy.1.le)
    (show 0 ≤ 4 * r by positivity))
  simp only [reciprocalFunction, physicalPair, one_mul]
  calc
    _ ≤ ‖centered χ (y⁻¹ / r)‖ + ‖(4 : ℂ) * centered χ (y⁻¹ / (4 * r))‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_mul]; norm_num at * <;> linarith

def reciprocalRow {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r : {r : ℝ // 1 ≤ r}) : Hilbert :=
  (reciprocal_memLp χ r (zero_lt_one.trans_le r.property)).toLp _

theorem interval_as_mellin (x : Hilbert) {f : ℝ → ℂ}
    (hx : ⇑x =ᵐ[intervalMeasure] f) (s : ℂ) :
    intervalMellin x s = mellin ((Ioc (0 : ℝ) 1).indicator f) s := by
  rw [intervalMellin, mellin]
  simp_rw [← indicator_smul, smul_eq_mul, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

theorem reciprocal_mellin_of_character_or_strip {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r : {r : ℝ // 1 ≤ r}) {s : ℂ} (hs : 0 < s.re) (hd : χ ≠ 1 ∨ s.re < 1) :
    intervalMellin (reciprocalRow χ r) s =
      ((r.val : ℂ) ^ (-s) - 4 * ((4 * r.val : ℝ) : ℂ) ^ (-s)) * (χ.LFunction s / s) := by
  let f := physicalPair χ r.val (4 * r.val) 1 4
  have hr : 0 < r.val := zero_lt_one.trans_le r.property
  have h₄ : 0 < 4 * r.val := by positivity
  have he := interval_as_mellin (reciprocalRow χ r) (reciprocal_memLp χ r hr).coeFn_toLp s
  have hI : mellin ((Ioc (0 : ℝ) 1).indicator (reciprocalFunction χ r)) s =
      mellin (fun u => f u⁻¹) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change (u : ℂ) ^ (s - 1) • (Ioc (0 : ℝ) 1).indicator (reciprocalFunction χ r) u =
      (u : ℂ) ^ (s - 1) • f u⁻¹
    by_cases h : u ≤ 1
    · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, h⟩)]
      rfl
    · have hi : u⁻¹ < 1 := by rw [← one_div]; exact (div_lt_one hu).mpr (lt_of_not_ge h)
      have hz : f u⁻¹ = 0 := by
        simpa only [f, mul_one] using
          physical_pair_zero_before χ hr (hi.trans_le r.property) (1 : ℂ)
      rw [indicator_of_notMem (show u ∉ Ioc (0 : ℝ) 1 from fun h' => h h'.2), hz]
  have hb := centered_hasMellin_LFunction χ hs hd
  have hscale (a : ℝ) (ha : 0 < a) :
      MellinConvergent (fun y => centered χ (y / a)) (-s) := by
    simpa only [div_eq_mul_inv, mul_comm _ a⁻¹] using
      (MellinConvergent.comp_mul_left (inv_pos.mpr ha)).mpr hb.1
  have hc := hasMellin_const_smul (hscale (4 * r.val) h₄) (4 : ℂ)
  have hsub := hasMellin_sub (hscale r.val hr) hc.1
  have hform : mellin f (-s) =
      mellin (fun y => centered χ (y / r.val)) (-s) -
        (4 : ℂ) * mellin (fun y => centered χ (y / (4 * r.val))) (-s) := by
    change mellin (fun y => (1 : ℂ) * centered χ (y / r.val) -
      (4 : ℂ) * centered χ (y / (4 * r.val))) (-s) = _
    simpa only [one_mul, smul_eq_mul] using
      hsub.2.trans (congrArg (fun z : ℂ => mellin (fun y => centered χ (y / r.val)) (-s) - z) hc.2)
  rw [he, hI, mellin_comp_inv, hform, dilation_mellin _ hr, dilation_mellin _ h₄, hb.2]
  ring

theorem reciprocal_mellin {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r : {r : ℝ // 1 ≤ r}) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    intervalMellin (reciprocalRow χ r) s =
      ((r.val : ℂ) ^ (-s) - 4 * ((4 * r.val : ℝ) : ℂ) ^ (-s)) * (χ.LFunction s / s) :=
  reciprocal_mellin_of_character_or_strip χ r hs (Or.inr hs')

/-- For nonprincipal characters every balanced row is orthogonal to the unit target. -/
theorem balanced_row_inner_unit_zero {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (hχ : χ ≠ 1) (r : {r : ℝ // 1 ≤ r}) :
    inner ℂ unitVector (reciprocalRow χ r) = 0 := by
  have hs : (1 / 2 : ℝ) < (1 : ℂ).re := by norm_num
  have hk : evaluationKernel (1 : ℂ) hs = unitVector := by
    apply Lp.ext
    have he : ⇑(evaluationKernel (1 : ℂ) hs) =ᵐ[intervalMeasure]
        fun t : ℝ => star ((t : ℂ) ^ ((1 : ℂ) - 1)) := by
      unfold evaluationKernel
      exact MemLp.coeFn_toLp _
    filter_upwards [he, unitVector_ae] with t ht h1
    simp [ht, h1]
  rw [← hk, ← intervalMellin_eq_inner _ hs,
    reciprocal_mellin_of_character_or_strip χ r (by norm_num) (Or.inl hχ)]
  have hr : (r.val : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le r.property).ne'
  simp only [Complex.cpow_neg_one, Complex.ofReal_mul, show ((4 : ℝ) : ℂ) = 4 by norm_num]
  field_simp [hr]
  <;> ring

/-- Every finite nonprincipal balanced trial has squared error exactly one
plus its own squared norm. Its least possible error is attained by the zero trial. -/
theorem nonprincipal_balanced_trial_error {n M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (hχ : χ ≠ 1)
    (r : Fin n → {r : ℝ // 1 ≤ r}) (a : Fin n → ℂ) :
    ‖unitVector - ∑ i, a i • reciprocalRow χ (r i)‖ ^ 2 =
      1 + ‖∑ i, a i • reciprocalRow χ (r i)‖ ^ 2 := by
  have hz : inner ℂ unitVector (∑ i, a i • reciprocalRow χ (r i)) = 0 := by
    simp [inner_sum, inner_smul_right, balanced_row_inner_unit_zero χ hχ]
  rw [@norm_sub_sq ℂ, hz, unitVector_norm]
  simp

#print axioms nonprincipal_balanced_trial_error

theorem zero_evaluation_error_lower (g : Hilbert) {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hz : intervalMellin g ρ = 0) : (2 * ρ.re - 1) / ‖ρ‖ ^ 2 ≤ ‖unitVector - g‖ ^ 2 := by
  have hpos : 0 < ρ.re := by linarith
  have hunit : intervalMellin unitVector ρ = 1 / ρ :=
    (interval_as_mellin unitVector unitVector_ae ρ).trans (hasMellin_one_Ioc hpos).2
  have hg : inner ℂ (evaluationKernel ρ hρ) g = 0 := by rwa [← intervalMellin_eq_inner _ hρ]
  have hp : 0 < 2 * ρ.re - 1 := by linarith
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (evaluationKernel ρ hρ) (unitVector - g)) 2
  rw [inner_sub_right, ← intervalMellin_eq_inner unitVector hρ, hunit, hg, sub_zero,
    mul_pow, evaluationKernel_energy hρ] at hh
  calc
    (2 * ρ.re - 1) / ‖ρ‖ ^ 2 = (2 * ρ.re - 1) * ‖(1 : ℂ) / ρ‖ ^ 2 := by
      rw [norm_div, norm_one, div_pow, one_pow]
      ring
    _ ≤ (2 * ρ.re - 1) * ((1 / (2 * ρ.re - 1)) * ‖unitVector - g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hh hp.le
    _ = _ := by field_simp [hp.ne']

theorem fixed_zero_error_lower {n M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r : Fin n → {r : ℝ // 1 ≤ r}) (a : Fin n → ℂ) {ρ : ℂ}
    (hρ : 1 / 2 < ρ.re) (hρ' : ρ.re < 1) (hz : χ.LFunction ρ = 0) :
    (2 * ρ.re - 1) / ‖ρ‖ ^ 2 ≤ ‖unitVector - ∑ i, a i • reciprocalRow χ (r i)‖ ^ 2 := by
  have hpos : 0 < ρ.re := by linarith
  have hzero (i : Fin n) : inner ℂ (evaluationKernel ρ hρ) (reciprocalRow χ (r i)) = 0 := by
    rw [← intervalMellin_eq_inner _ hρ, reciprocal_mellin χ (r i) hpos hρ', hz, zero_div, mul_zero]
  apply zero_evaluation_error_lower _ hρ
  simp [intervalMellin_eq_inner _ hρ, inner_sum, inner_smul_right, hzero]

theorem nonzero_of_trial_error {n M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r : Fin n → {r : ℝ // 1 ≤ r}) (a : Fin n → ℂ) {ρ : ℂ}
    (hρ : 1 / 2 < ρ.re) (hρ' : ρ.re < 1)
    (he : ‖unitVector - ∑ i, a i • reciprocalRow χ (r i)‖ ^ 2 < (2 * ρ.re - 1) / ‖ρ‖ ^ 2) :
    χ.LFunction ρ ≠ 0 := fun hz => (not_lt_of_ge (fixed_zero_error_lower χ r a hρ hρ' hz)) he

theorem trial_zero_before_first_scale {n M : ℕ} (χ : DirichletCharacter ℂ M)
    (r : Fin n → ℝ) (a : Fin n → ℂ) {R x : ℝ} (hR : 0 < R) (hr : ∀ i, R ≤ r i)
    (hx : x < R) : ∑ i, a i * physicalPair χ (r i) (4 * r i) 1 4 x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hz : physicalPair χ (r i) (4 * r i) 1 4 x = 0 := by
    simpa only [mul_one] using
      physical_pair_zero_before χ (hR.trans_le (hr i)) (hx.trans_le (hr i)) (1 : ℂ)
  rw [hz, mul_zero]

private theorem reciprocal_sum_rep {n M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r : Fin n → {r : ℝ // 1 ≤ r}) (a : Fin n → ℂ) (S : Finset (Fin n)) :
    ((∑ i ∈ S, a i • reciprocalRow χ (r i) : Hilbert) : ℝ → ℂ) =ᵐ[intervalMeasure]
      fun t => ∑ i ∈ S, a i * reciprocalFunction χ (r i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 intervalMeasure] with t ht
    simpa only [Finset.sum_empty, Pi.zero_apply] using ht
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i • reciprocalRow χ (r i)) (∑ j ∈ S, a j • reciprocalRow χ (r j)),
      Lp.coeFn_smul (a i) (reciprocalRow χ (r i)),
      (reciprocal_memLp χ (r i) (zero_lt_one.trans_le (r i).property)).coeFn_toLp, ih]
      with t hadd hsmul hrow hrest
    change reciprocalRow χ (r i) t = reciprocalFunction χ (r i) t at hrow
    simp only [Finset.sum_insert hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    rw [hadd, hsmul, hrow, hrest]

/-- The complete loss on the interval missed by every dilation is independent
of the coefficients. The remaining integral retains their interference. -/
theorem trial_error_split_at_first_scale {n M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (r : Fin n → {r : ℝ // 1 ≤ r}) (a : Fin n → ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hr : ∀ i, R ≤ (r i).val) :
    ‖unitVector - ∑ i, a i • reciprocalRow χ (r i)‖ ^ 2 = 1 - 1 / R +
      ∫ t in Ioc (0 : ℝ) (1 / R), ‖1 - ∑ i, a i * reciprocalFunction χ (r i) t‖ ^ 2 := by
  let z := unitVector - ∑ i, a i • reciprocalRow χ (r i)
  let F := fun t : ℝ => ‖1 - ∑ i, a i * reciprocalFunction χ (r i) t‖ ^ 2
  have hp := zero_lt_one.trans_le hR
  have hl : 0 ≤ 1 / R := by positivity
  have hu : 1 / R ≤ 1 := (div_le_one hp).mpr hR
  have he : (fun t : ℝ => ‖z t‖ ^ 2) =ᵐ[intervalMeasure] F := by
    filter_upwards [Lp.coeFn_sub unitVector (∑ i, a i • reciprocalRow χ (r i)),
      unitVector_ae, reciprocal_sum_rep χ r a Finset.univ] with t ht h1 hsum
    simp only [z, ht, Pi.sub_apply, h1, hsum, F]
  have hI : IntegrableOn F (Ioc (0 : ℝ) 1) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)).congr he
  have htotal : ‖z‖ ^ 2 = ∫ t in Ioc (0 : ℝ) 1, F t := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_congr_ae he
  have initial : (∫ t in Ioc (1 / R) 1, F t) = 1 - 1 / R := by
    have eqn (t : ℝ) (ht : t ∈ Ioc (1 / R) 1) : F t = 1 := by
      have ht' := hl.trans_lt ht.1
      have hx : t⁻¹ < R := by
        rw [← one_div]
        exact (div_lt_iff₀ ht').mpr (by linarith only [(div_lt_iff₀ hp).mp ht.1, mul_comm t R])
      have hz := trial_zero_before_first_scale χ (fun i => (r i).val) a hp hr hx
      simpa [F, reciprocalFunction, hz]
    rw [setIntegral_congr_fun measurableSet_Ioc eqn, setIntegral_const, Real.volume_real_Ioc_of_le hu]
    simp
  have i0 : IntervalIntegrable F volume 0 (1 / R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hI.mono_set (fun _ h => ⟨h.1, h.2.trans hu⟩))
  have i1 : IntervalIntegrable F volume (1 / R) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr (hI.mono_set (fun _ h => ⟨hl.trans_lt h.1, h.2⟩))
  have split := intervalIntegral.integral_add_adjacent_intervals i0 i1
  rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_of_le zero_le_one, initial] at split
  change ‖z‖ ^ 2 = 1 - 1 / R + ∫ t in Ioc (0 : ℝ) (1 / R), F t
  linarith only [htotal, split]

/-- With escaping minimum dilation, every choice of coefficients eventually
fails the arithmetic exclusion threshold of any fixed right-strip point. -/
theorem escaping_scales_miss_fixed_threshold {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {n : ℕ → ℕ} (r : (k : ℕ) → Fin (n k) → {r : ℝ // 1 ≤ r}) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (hr : ∀ k i, R k ≤ (r k i).val)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1) :
    ∀ᶠ k in atTop, ∀ a : Fin (n k) → ℂ, (2 * s.re - 1) / ‖s‖ ^ 2 <
      ‖unitVector - ∑ i, a i • reciprocalRow χ (r k i)‖ ^ 2 := by
  have hn : 0 < ‖s‖ ^ 2 := pow_pos (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by linarith))) _
  have hsmall : (2 * s.re - 1) / ‖s‖ ^ 2 < 1 := by
    apply (div_lt_one hn).mpr
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hs'), sq_nonneg s.im]
  have hlim : Tendsto (fun k => 1 - 1 / R k) atTop (𝓝 1) := by
    simpa using (show Tendsto (fun k => (1 : ℝ) - 1 / R k) atTop (𝓝 (1 - 0)) from
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hR))
  filter_upwards [hR.eventually_ge_atTop 1, hlim.eventually_const_lt hsmall] with k hk he
  intro a
  rw [trial_error_split_at_first_scale χ (r k) a hk (hr k)]
  exact he.trans_le (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))

#print axioms trial_error_split_at_first_scale
#print axioms escaping_scales_miss_fixed_threshold
end RiemannResearch.ImprimitiveEuler.CharacterTrial
