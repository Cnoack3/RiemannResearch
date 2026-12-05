import RiemannResearch.Analysis.ReflectedPassageSubpower

/-!
# Growth of the entire cumulative reflected origin

This module matches RH/ReflectedPassageOriginRigidity.md. The maximum
includes 1 and uses the raw unit-interval passage divided by √(2m).
Its logarithmic growth relative to the last prime of the actual array
is the supremum of |Re ρ − 1/2| over all positive-height zeros.
The cumulative maximum takes all these zeros through T on one array
with any diverging schedule of row counts. Analytic multiplicity does
not change this maximum. The proof uses the four-phase PNT construction
through ReflectedPassagePrimeRows. No weak limit law is required.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Logarithm of the last included prime of the cubic array, for n ≥ 1. -/
def lastLog (n : ℕ) : ℝ := logCell (n^3) (n-1) (3*n^3-1)

theorem lastLog_pos (n : ℕ) : 0 < lastLog n := by
  unfold lastLog logCell
  apply Real.log_pos
  exact_mod_cast (orderedPrime _).property.one_lt

private theorem logCell_mono_index {m j k r s : ℕ} (hi : j*(3*m)+r ≤ k*(3*m)+s) :
    logCell m j r ≤ logCell m k s := by
  unfold logCell
  apply Real.log_le_log
  · exact_mod_cast (orderedPrime _).property.pos
  · exact_mod_cast orderedPrime_strictMono.monotone hi

private theorem row_le_lastLog {n : ℕ} (j : Fin n) {r : ℕ} (hr : r < 3*n^3) :
    logCell (n^3) j r ≤ lastLog n := by
  unfold lastLog
  apply logCell_mono_index
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (show j.val ≤ n - 1 by have := j.isLt; omega))
  omega

private theorem lastLog_le_omitted {n : ℕ} (hn : 0 < n) :
    lastLog n ≤ logCell (n^3) n 0 := by
  unfold lastLog
  apply logCell_mono_index
  calc
    (n-1)*(3*n^3)+(3*n^3-1) ≤ (n-1)*(3*n^3)+3*n^3 := Nat.add_le_add_left (Nat.sub_le _ _) _
    _ = (n-1+1)*(3*n^3) := by rw [Nat.add_mul,Nat.one_mul]
    _ = n*(3*n^3)+0 := by rw [Nat.sub_add_cancel hn,Nat.add_zero]

/-- One row selected at the fixed test ordinate 1 already bounds the gap
between the log of the last included prime and the first omitted log. -/
theorem eventually_omitted_le_lastLog :
    ∀ᶠ n : ℕ in atTop, logCell (n^3) n 0 ≤ lastLog n + (2*Real.pi+1) := by
  filter_upwards [reflectedRowVisibility_top 1 one_pos, eventually_gt_atTop (0 : ℕ)] with n h hn
  obtain ⟨j,hj⟩ := h
  have h0 : 0 < 3*n^3 := by positivity
  have hr := (hj 0 h0).1
  have ht := row_le_lastLog j h0
  rw [div_one] at hr
  linarith

theorem lastLog_tendsto_atTop : Tendsto lastLog atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [reflectedTopLog_tendsto_atTop.eventually_ge_atTop (a+(2*Real.pi+1)),
    eventually_omitted_le_lastLog] with n hl hr
  linarith

/-- Include zero in the supremum to make nonnegativity independent of a
separate theorem supplying a positive-height zero. -/
def positiveDisplacements : Set ℝ :=
  {d | d = 0 ∨ ∃ T : ℝ, ∃ ρ ∈ ActualZeroOrdinate.cutoff T, d = |ρ.re-1/2|}

def maximalDisplacement : ℝ := sSup positiveDisplacements

private theorem displacements_nonempty : positiveDisplacements.Nonempty := ⟨0,Or.inl rfl⟩

private theorem displacements_bdd : BddAbove positiveDisplacements := by
  refine ⟨1/2,?_⟩
  rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
  · norm_num
  · obtain ⟨⟨_,h₀,h₁⟩,_,_⟩ := mem_cutoff.mp hρ
    rw [abs_le]
    constructor <;> linarith

theorem maximalDisplacement_nonneg : 0 ≤ maximalDisplacement :=
  le_csSup displacements_bdd (Or.inl rfl)

theorem displacement_le_maximal {T : ℝ} {ρ : ℂ} (h : ρ ∈ ActualZeroOrdinate.cutoff T) :
    |ρ.re-1/2| ≤ maximalDisplacement :=
  le_csSup displacements_bdd (Or.inr ⟨T,ρ,h,rfl⟩)

theorem maximalDisplacement_eq_zero_iff_RH : maximalDisplacement = 0 ↔ RiemannHypothesis := by
  have hc : (∀ T : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff T, ρ.re = 1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  constructor
  · intro h
    apply hc.mp
    intro T ρ hρ
    have hv := displacement_le_maximal hρ
    rw [h] at hv
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hv (abs_nonneg _)))
  · intro h
    refine le_antisymm (csSup_le displacements_nonempty ?_) maximalDisplacement_nonneg
    rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
    · exact le_rfl
    · rw [hc.mpr h T ρ hρ,sub_self,abs_zero]

private theorem exists_displacement_gt {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∃ H : ℝ, ∃ ρ ∈ ActualZeroOrdinate.cutoff H, b < |ρ.re-1/2| := by
  by_contra! h
  apply hd.not_ge
  apply csSup_le displacements_nonempty
  rintro _ (rfl|⟨H,ρ,hρ,rfl⟩)
  · exact hb
  · exact h H ρ hρ

/-- This normalization divides the raw passage by √(2m), with m=n³. -/
def originAt (order : RowOrder) (n : ℕ) (ρ : ℂ) : ℝ :=
  reflectedOrigin order n (n^3) (ρ.re-1/2) ρ.im / Real.sqrt 2

private def originScores (order : RowOrder) (n : ℕ) (T : ℝ) : Finset ℝ :=
  insert 1 ((ActualZeroOrdinate.cutoff T).image (originAt order n))

/-- The normalized origin maximum is at least 1, including on an empty prefix. -/
def prefixOriginMax (order : RowOrder) (n : ℕ) (T : ℝ) : ℝ :=
  (originScores order n T).max' ⟨1,Finset.mem_insert_self _ _⟩

theorem one_le_prefixOriginMax (order : RowOrder) (n : ℕ) (T : ℝ) :
    1 ≤ prefixOriginMax order n T :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem originAt_le_prefixOriginMax (order : RowOrder) (n : ℕ) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) : originAt order n ρ ≤ prefixOriginMax order n T := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ρ,hρ,rfl⟩)

theorem prefixOriginMax_upper (order : RowOrder) {n : ℕ} (hn : 0 < n) (T : ℝ) :
    prefixOriginMax order n T ≤ Real.exp (maximalDisplacement * logCell (n^3) n 0) := by
  have hlog := (lastLog_pos n).le.trans (lastLog_le_omitted hn)
  have htwo : 0 < Real.sqrt (2:ℝ) := by positivity
  apply Finset.max'_le
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl|hb
  · exact Real.one_le_exp (mul_nonneg maximalDisplacement_nonneg hlog)
  obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hb
  apply (div_le_iff₀ htwo).mpr
  rw [mul_comm (Real.exp _)]
  apply (reflectedOrigin_top_upper order hn (by positivity) _ _).trans
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (displacement_le_maximal hρ) hlog)) htwo.le

/-- The cumulative maximum has precisely the growth exponent of the extreme
horizontal displacement. The supremum need not be attained. -/
theorem prefixOriginMax_log_growth (order : RowOrder) (N : ℝ → ℕ)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun T : ℝ => Real.log (prefixOriginMax order (N T) T) / lastLog (N T)) atTop
      (𝓝 maximalDisplacement) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb0 : 0 ≤ b
    · obtain ⟨H,ρ,hρ,hd⟩ := exists_displacement_gt hb0 hb
      obtain ⟨hz,hpos,hh⟩ := mem_cutoff.mp hρ
      have hg := (reflectedOrigin_over_power_diverges order hd hpos).comp hN
      have htwo : 0 < Real.sqrt (2:ℝ) := by positivity
      filter_upwards [hg.eventually_gt_atTop (Real.sqrt 2), hN.eventually_gt_atTop 0,
        eventually_ge_atTop H] with T hg hn hT
      have ht : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hpos,hh.trans hT⟩
      have hpower : Real.exp (b * logCell ((N T)^3) (N T) 0) < originAt order (N T) ρ := by
        apply (lt_div_iff₀ htwo).mpr
        rw [mul_comm]
        exact (lt_div_iff₀ (Real.exp_pos _)).mp hg
      have hbnd : Real.exp (b * lastLog (N T)) < prefixOriginMax order (N T) T :=
        ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (lastLog_le_omitted hn) hb0)).trans_lt
          hpower).trans_le (originAt_le_prefixOriginMax order (N T) ht)
      apply (lt_div_iff₀ (lastLog_pos _)).mpr
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hbnd
    · filter_upwards with T
      exact (lt_of_not_ge hb0).trans_le
        (div_nonneg (Real.log_nonneg (one_le_prefixOriginMax _ _ _)) (lastLog_pos _).le)
  · intro b hb
    have hd : 0 < b-maximalDisplacement := sub_pos.mpr hb
    filter_upwards [hN.eventually_gt_atTop 0, hN.eventually eventually_omitted_le_lastLog,
      (lastLog_tendsto_atTop.comp hN).eventually_gt_atTop
        (maximalDisplacement*(2*Real.pi+1)/(b-maximalDisplacement))] with T hn hh hl
    have ht := prefixOriginMax_upper order hn T
    have hp := Real.log_le_log (zero_lt_one.trans_le (one_le_prefixOriginMax order (N T) T)) ht
    rw [Real.log_exp] at hp
    have hu := mul_le_mul_of_nonneg_left hh maximalDisplacement_nonneg
    have hv := (div_lt_iff₀ hd).mp hl
    apply (div_lt_iff₀ (lastLog_pos _)).mpr
    change _ < lastLog (N T)*(b-maximalDisplacement) at hv
    nlinarith only [hp,hu,hv]

theorem prefixOriginMax_zero_growth_iff_RH (order : RowOrder) (N : ℝ → ℕ)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun T : ℝ => Real.log (prefixOriginMax order (N T) T) / lastLog (N T)) atTop
      (𝓝 0) ↔ RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  have ht := prefixOriginMax_log_growth order N hN
  exact ⟨fun h => tendsto_nhds_unique ht h,fun h => by rwa [h] at ht⟩

/-- Multiplicity-weighted cumulative positive excess above the critical cap.
There is no division by the number of zero occurrences. -/
def totalOriginExcess (order : RowOrder) (T : ℝ) : ℝ :=
  realSum T (fun ρ => max 0 (originAt order (rows T) ρ-1))

private theorem originAt_sub_one_le_total (order : RowOrder) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) : originAt order (rows T) ρ - 1 ≤ totalOriginExcess order T := by
  let f := fun ρ => max 0 (originAt order (rows T) ρ - 1)
  have hmult : (1:ℝ) ≤ (zeroMult ρ:ℝ) := by
    exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)
  calc
    _ ≤ f ρ := le_max_right _ _
    _ ≤ (zeroMult ρ:ℝ) * f ρ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmult (show 0 ≤ f ρ from le_max_left _ _)
    _ ≤ _ := Finset.single_le_sum (f := fun w => (zeroMult w:ℝ) * f w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)) hρ

/-- The cumulative excess vanishes identically on nonempty arrays under RH. -/
theorem totalOriginExcess_eq_zero_of_RH (order : RowOrder) {T : ℝ} (hn : 0 < rows T)
    (h : RiemannHypothesis) : totalOriginExcess order T = 0 := by
  have hu := prefixOriginMax_upper order hn T
  rw [maximalDisplacement_eq_zero_iff_RH.mpr h,zero_mul,Real.exp_zero] at hu
  unfold totalOriginExcess realSum
  apply Finset.sum_eq_zero
  intro ρ hρ
  have hle := (originAt_le_prefixOriginMax order (rows T) hρ).trans hu
  simp [max_eq_left (sub_nonpos.mpr hle)]

theorem cofinal_totalOriginExcess_bound_iff_RH (order : RowOrder) :
    (∃ B : ℝ, ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ totalOriginExcess order T ≤ B) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨B,hB⟩
    apply (cofinalReflectedOriginBound_iff_RH order).mp
    refine ⟨(B+1)*Real.sqrt 2,fun H => ?_⟩
    obtain ⟨T,hT,hb⟩ := hB H
    refine ⟨T,hT,fun ρ hρ => ?_⟩
    have hle := (originAt_sub_one_le_total order hρ).trans hb
    exact (div_le_iff₀ (by positivity : (0:ℝ) < Real.sqrt 2)).mp
      (show originAt order (rows T) ρ ≤ B+1 by linarith)
  · intro h
    refine ⟨0,fun H => ?_⟩
    obtain ⟨T,hn,hT⟩ := ((cubic_schedule_limits.rows_atTop.eventually_gt_atTop 0).and
      (eventually_ge_atTop H)).exists
    exact ⟨T,hT,(totalOriginExcess_eq_zero_of_RH order hn h).le⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalReflectedOriginBound_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalReflectedOriginBound_iff_RH

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.cofinalReflectedSubpower_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinalReflectedSubpower_iff_RH

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.prefixOriginMax_log_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefixOriginMax_log_growth
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.prefixOriginMax_zero_growth_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefixOriginMax_zero_growth_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
