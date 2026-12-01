import RiemannResearch.RH.ParetoOrdinatePairError

/-! Macroscopic rectangles of the globally normalized signed Pareto Gram sum.
    Slabs use differences of sums at actual height cutoffs. All occurrences
    retain multiplicity. No pair-correlation hypothesis enters the limit. -/
noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap

private theorem macro_scale_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ => a * T) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b / a)] with T hT
  simpa [mul_comm] using (div_le_iff₀ ha).mp hT

theorem macro_count_ratio_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ => (Ncount 0 (a*T) : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 a) := by
  let m (t : ℝ) := t * Real.log t / (2 * Real.pi)
  have hscale := macro_scale_atTop ha
  have hN : Tendsto (fun t : ℝ => (Ncount 0 t : ℝ) / m t) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  have hinv : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlog : Tendsto (fun t : ℝ => (1 : ℝ) + Real.log a * (Real.log t)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (Real.log a))
  have h := (((hN.comp hscale).div hN (by norm_num : (1 : ℝ) ≠ 0))).mul (hlog.const_mul a)
  simp only [div_one, mul_one, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hscale.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_count_pos] with t ht hta hn
  have ht0 := (zero_lt_one.trans ht).ne'
  have hm : m t ≠ 0 :=
    (div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)).ne'
  have hma : m (a*t) ≠ 0 :=
    (div_pos (mul_pos (zero_lt_one.trans hta) (Real.log_pos hta)) (by positivity)).ne'
  have hcount : (Ncount 0 t : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : a * (1 + Real.log a * (Real.log t)⁻¹) = m (a*t) / m t := by
    dsimp [m]
    rw [Real.log_mul ha.ne' ht0]
    field_simp [ht0, (Real.log_pos ht).ne', Real.pi_ne_zero]
    ring
  change (((Ncount 0 (a*t) : ℝ) / m (a*t)) / ((Ncount 0 t : ℝ) / m t)) *
      (a * (1 + Real.log a * (Real.log t)⁻¹)) = _
  rw [he]
  field_simp [hm, hma, hcount]

/-- The projected prefix sum divided by the global count. -/
def macroPrefix (T a : ℝ) : ThresholdHilbert :=
  (Ncount 0 T : ℝ)⁻¹ • ∑ i : Copies (a*T),
    closedSpaceᗮ.starProjection (cosineRow (copyOrdinate (a*T) i))

/-- Prefix inner products are the signed double sum with the global square normalizer. -/
theorem macro_prefix_inner_eq_pair_sum (T a b : ℝ) :
    inner ℝ (macroPrefix T a) (macroPrefix T b) =
      (∑ i : Copies (a*T), ∑ j : Copies (b*T),
        residualGram (copyOrdinate (a*T) i) (copyOrdinate (b*T) j)) / (Ncount 0 T : ℝ)^2 := by
  unfold macroPrefix
  rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp_rw [inner_sum]
  unfold residualGram
  ring

/-- A signed inner product of differences of actual occurrence-prefix sums. -/
def macroBlock (T a b c d : ℝ) : ℝ :=
  inner ℝ (macroPrefix T b - macroPrefix T a) (macroPrefix T d - macroPrefix T c)

private def macroDefect : ThresholdHilbert := closedSpaceᗮ.starProjection (paretoPointHilbert 0)

theorem macro_prefix_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T => macroPrefix T a) atTop (𝓝 (a • macroDefect)) := by
  have hscale := macro_scale_atTop ha
  have hproj := (closedSpaceᗮ.starProjection.continuous.continuousAt.tendsto.comp
    first_recovery_tendsto).comp hscale
  have h := (macro_count_ratio_tendsto ha).smul hproj
  apply h.congr'
  filter_upwards [hscale.eventually eventually_count_pos] with T hn
  have hN : (Ncount 0 (a*T) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change ((Ncount 0 (a*T) : ℝ) / (Ncount 0 T : ℝ)) •
    closedSpaceᗮ.starProjection (recovery (a*T) 0) = _
  rw [recovery_zero_eq_mean, map_smul, map_sum, smul_smul]
  have hcoeff : ((Ncount 0 (a*T) : ℝ) / (Ncount 0 T : ℝ)) * (Ncount 0 (a*T) : ℝ)⁻¹ =
      (Ncount 0 T : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hN, one_mul]
  rw [hcoeff]
  rfl

theorem macro_prefix_zero (T : ℝ) : macroPrefix T 0 = 0 := by
  let _ : IsEmpty (Copies 0) :=
    ⟨fun i => (not_lt_of_ge (mem_cutoff.mp i.1.2).2.2) (mem_cutoff.mp i.1.2).2.1⟩
  simp [macroPrefix]

theorem macro_prefix_tendsto_nonneg {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun T => macroPrefix T a) atTop (𝓝 (a • macroDefect)) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa only [macro_prefix_zero, zero_smul] using
      (tendsto_const_nhds (x := (0 : ThresholdHilbert)) (f := (atTop : Filter ℝ)))
  · exact macro_prefix_tendsto h

/-- Rectangle mass equals area times the first-site vacancy in the limit. -/
theorem macro_block_tendsto {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Tendsto (fun T => macroBlock T a b c d) atTop
      (𝓝 (((b-a)*(d-c)) * ((1 - IntegerDPP.limitingKernel 0 0) / 2))) := by
  have hx := (macro_prefix_tendsto_nonneg hb).sub (macro_prefix_tendsto_nonneg ha)
  have hy := (macro_prefix_tendsto_nonneg hd).sub (macro_prefix_tendsto_nonneg hc)
  have h := hx.inner (𝕜 := ℝ) hy
  simpa only [macroBlock, ← sub_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, macroDefect, first_site_residual_sq, mul_assoc, mul_left_comm, mul_comm] using h

/-- Cancellation on any one positive-area macroscopic block is equivalent to RH. -/
theorem rh_iff_macro_block_zero {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 0 ≤ c) (hcd : c < d) :
    RiemannHypothesis ↔ Tendsto (fun T => macroBlock T a b c d) atTop (𝓝 0) := by
  rw [rh_iff_first_site_vacancy_zero]
  have h := macro_block_tendsto ha (ha.trans hab.le) hc (hc.trans hcd.le)
  constructor
  · intro hzero
    simpa [hzero] using h
  · intro hzero
    have he := tendsto_nhds_unique h hzero
    exact (mul_eq_zero.mp he).resolve_left (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)).ne'

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.macro_block_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms macro_block_tendsto

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_iff_macro_block_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_iff_macro_block_zero

/-- A cofinal one-sided arithmetic upper bound on a single disjoint quarter
rectangle suffices to remove the first-site defect. The upper bound is the
remaining RH obligation, and involves the actual legal residual Gram kernel. -/
theorem rh_iff_cofinal_quarter_block_upper :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧
      macroBlock T (1/4) (1/2) (3/4) 1 ≤ ε := by
  let v : ℝ := (((1 / 2 : ℝ) - 1/4) * (1 - 3/4)) *
    ((1 - IntegerDPP.limitingKernel 0 0) / 2)
  have hv : 0 ≤ v := by
    dsimp [v]
    rw [← first_site_residual_sq]
    positivity
  have ht : Tendsto (fun T : ℝ => macroBlock T (1/4) (1/2) (3/4) 1) atTop (𝓝 v) :=
    macro_block_tendsto (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hi := rh_iff_macro_block_zero (a := (1/4 : ℝ)) (b := 1/2) (c := 3/4) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · intro h ε hε B
    obtain ⟨C,hC⟩ := eventually_atTop.mp ((hi.mp h).eventually_lt_const hε)
    exact ⟨max B C,le_max_left _ _,(hC _ (le_max_right _ _)).le⟩
  · intro h
    have he : v = 0 := by
      by_contra hn
      have hp : 0 < v := lt_of_le_of_ne hv (Ne.symm hn)
      obtain ⟨B,hB⟩ := eventually_atTop.mp (ht.eventually (Ioi_mem_nhds (show v/2 < v by linarith)))
      obtain ⟨T,hBT,hT⟩ := h (v/2) (by linarith) B
      exact (not_lt_of_ge hT) (hB T hBT)
    exact hi.mpr (he ▸ ht)

end RiemannResearch.RH.Pareto.OrdinateCosine
