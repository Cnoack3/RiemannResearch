import RiemannResearch.RH.SparseParetoZeroThinning

/-! # Logarithmic thinning of actual signed occurrences

Uniformly over physical centers, a fixed unfolded window lies inside one
physical unit interval for all sufficiently large T. The unconditional local
zero-count estimate sharpens the thinning condition to s log(2T+3) → 0.
Independent uniform marks and clipped retention thresholds realize an actual
empty-selection probability even at heights outside the asymptotic range.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology ENNReal unitInterval

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
open RiemannResearch.Analysis.AriasRodgersHeight
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.Analysis.ThreePrimeFirstGap

def retention (x : ℝ) : I :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Joint empty-selection probability by conditioning on the uniform height. -/
def independentHole (B : Set ℝ) (R : ℕ) (s T : ℝ) : ℝ :=
  ∫ t, (volume : Measure ((↑(Finset.range (coveringRank R T))) → I)).real
    (univ.pi fun j => Ioi (retention (s * labelWeight B T t j.val))) ∂heightMeasure T

/-- The integrated conditional probability equals the probability of a single
measurable event on the joint space of centers and independent marks. -/
theorem independentHole_eq_joint {B : Set ℝ} (hm : MeasurableSet B) (R : ℕ) (s T : ℝ) :
    independentHole B R s T =
      ((heightMeasure T).prod
        (volume : Measure (↥(Finset.range (coveringRank R T)) → I))).real
        {p | ∀ j, retention (s * labelWeight B T p.1 j.val) < p.2 j} := by
  let A : Set (ℝ × (↥(Finset.range (coveringRank R T)) → I)) :=
    {p | ∀ j, retention (s * labelWeight B T p.1 j.val) < p.2 j}
  have ha : MeasurableSet A := by
    change MeasurableSet {p : ℝ × (↥(Finset.range (coveringRank R T)) → I) | ∀ j, _}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have h : Measurable (fun t => labelWeight B T t j.val) :=
      (intensity_continuous.measurable.indicator hm).comp
        (measurable_const.mul (measurable_const.sub measurable_id))
    change MeasurableSet {p : ℝ × (↥(Finset.range (coveringRank R T)) → I) |
      max 0 (min 1 (s * labelWeight B T p.1 j.val)) < (p.2 j : ℝ)}
    exact measurableSet_lt (measurable_const.max (measurable_const.min
      (measurable_const.mul (h.comp measurable_fst))))
      (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))
  have hf (t : ℝ) : Prod.mk t ⁻¹' A = univ.pi
      (fun j : ↥(Finset.range (coveringRank R T)) =>
        Ioi (retention (s * labelWeight B T t j.val))) := by
    ext u
    simp [A, Set.mem_pi]
  change independentHole B R s T =
    ((heightMeasure T).prod (volume : Measure (↥(Finset.range (coveringRank R T)) → I))).real A
  rw [measureReal_def, Measure.prod_apply ha, ← integral_toReal
    (measurable_measure_prodMk_left (ν := volume) ha).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)]
  unfold independentHole
  simp only [hf, measureReal_def]

theorem independentHole_eq {B : Set ℝ} {R : ℕ} {s T : ℝ}
    (h : ∀ t j, s * labelWeight B T t j ∈ Icc (0 : ℝ) 1) :
    independentHole B R s T = thinnedHole B R s T := by
  unfold thinnedHole independentHole
  apply integral_congr_ae
  apply ae_of_all
  intro t
  rw [conditionalHole_eq_probability (h t)]
  apply congrArg (fun A : Set ((↥(Finset.range (coveringRank R T))) → I) => volume.real A)
  apply congrArg (fun f => univ.pi f)
  funext j
  apply congrArg Ioi
  apply Subtype.ext
  exact (max_eq_right (le_min zero_le_one (h t j.val).1)).trans
    (min_eq_right (h t j.val).2)

/-- Each positive label contributing to a fixed microscopic window lies
inside the unit interval (t − 1/2, t + 1/2]. -/
theorem labelWeightSum_local {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R)
    {C : ℝ} (hC : ∀ x, diagonalTest B x ∈ Icc (0 : ℝ) C)
    {T t : ℝ} (hT : 1 < T) (ht : t ∈ Icc T (2*T)) (hw : 2*(R : ℝ) < unfoldingScale T) :
    labelWeightSum B R T t ≤ (Ncount (t-1/2) (t-1/2+1) : ℝ) * C := by
  classical
  let L := unfoldingScale T
  let a := t-1/2
  let u := Ncount 0 a
  let v := Ncount 0 (a+1)
  let J := Finset.range (coveringRank R T)
  have ha : 0 ≤ a := by dsimp [a]; linarith [ht.1]
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have hs (j : ℕ) (hj : labelWeight B T t j ≠ 0) : j ∈ Finset.Ico u v := by
    have hx : scaledPosition T t (Int.ofNat j) ∈ B := by
      by_contra h
      apply hj
      exact Set.indicator_of_notMem h
        (fun x : ℝ => (1 / (2 * Real.pi)) * (sparseKernel x x).re)
    obtain ⟨hl,hu⟩ := hb hx
    change -(R : ℝ) ≤ L * (ordinate j - t) at hl
    change L * (ordinate j - t) ≤ R at hu
    have hδ : (R : ℝ)/L < 1/2 := (div_lt_iff₀ hL).mpr (by linarith)
    have hd := (div_le_iff₀ hL).mpr (show -(R : ℝ) ≤ (ordinate j-t)*L by linarith)
    have hu' := (le_div_iff₀ hL).mpr (show (ordinate j-t)*L ≤ R by linarith)
    rw [neg_div] at hd
    have hlo : a < ordinate j := by dsimp [a]; linarith
    have hhi : ordinate j ≤ a+1 := by dsimp [a]; linarith
    exact Finset.mem_Ico.mpr
      ⟨le_of_not_gt (fun h => (not_le_of_gt hlo) ((ordinate_le_iff_count j a).mpr h)),
       (ordinate_le_iff_count j (a+1)).mp hhi⟩
  let A := J.filter (· ∈ Finset.Ico u v)
  have he : labelWeightSum B R T t = ∑ j ∈ A, labelWeight B T t j := by
    change (∑ j ∈ J, _) = _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnot
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨hj,hs j h⟩)
  have hcount := Ncount_add (a := 0) (b := a) (c := a+1) ha (by linarith)
  change v = u + Ncount a (a+1) at hcount
  have hcard : A.card ≤ Ncount a (a+1) := by
    have hc := Finset.card_le_card (show A ⊆ Finset.Ico u v from fun j hj =>
      (Finset.mem_filter.mp hj).2)
    rwa [Nat.card_Ico, show v - u = Ncount a (a+1) by omega] at hc
  rw [he]
  calc
    _ ≤ ∑ _j ∈ A, C := Finset.sum_le_sum fun j _ => (hC _).2
    _ = (A.card : ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      ((hC 0).1.trans (hC 0).2)

/-- Logarithmic rank control yields a first-order hole comparison as soon
as the marked retention scale times log(2T+3) tends to zero. -/
theorem independentHole_logarithmic_fredholm {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R)
    (hm : MeasurableSet B) {s : ℝ → ℝ} (hpos : ∀ᶠ T in atTop, 0 < s T)
    (hs : Tendsto s atTop (𝓝 0))
    (hlog : Tendsto (fun T => s T * Real.log (2 * T + 3)) atTop (𝓝 0)) :
    Tendsto (fun T => (independentHole B R (s T) T - (localFredholm B (-(s T : ℂ))).re)/s T)
      atTop (𝓝 0) := by
  obtain ⟨C, hCpos, hC⟩ := diagonalTest_bound hb
  obtain ⟨D, hDpos, hD⟩ := local_zero_count
  let K := fun T : ℝ => Real.log (2 * T + 3) * (D*C)
  let F := fun T : ℝ => (localFredholm B (-(s T : ℂ))).re
  have scale : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2*Real.pi)
  have sc : Tendsto (fun T => s T*C) atTop (𝓝 0) := by simpa only [zero_mul] using hs.mul_const C
  have hu : Tendsto (fun T => s T * K T * zeroMean B T) atTop (𝓝 0) := by
    simpa only [K, ← mul_assoc, zero_mul] using
      (hlog.mul_const (D*C)).mul (zeroMean_tendsto_mass hb hm)
  have hbounds : ∀ᶠ T in atTop, 0 ≤ zeroMean B T - (1-independentHole B R (s T) T)/s T ∧
      zeroMean B T - (1-independentHole B R (s T) T)/s T ≤ s T*K T*zeroMean B T := by
    filter_upwards [eventually_gt_atTop (1:ℝ), scale.eventually_gt_atTop (2*(R:ℝ)),
      hpos, sc.eventually_lt_const zero_lt_one] with T hT hw hp hc
    have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
    have hfar : (R:ℝ)/unfoldingScale T < T :=
      ((div_lt_one hL).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) R])).trans hT
    rw [independentHole_eq (fun t j => ⟨mul_nonneg hp.le (hC _).1,
      (mul_le_mul_of_nonneg_left (hC _).2 hp.le).trans hc.le⟩)]
    apply thinnedHole_remainder_of_height_bound hb hm hT hfar hC hp hc.le
    have hmem : ∀ᵐ t ∂heightMeasure T, t ∈ Ioo T (2*T) :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
    filter_upwards [hmem] with t ht
    apply (labelWeightSum_local hb hC hT ⟨ht.1.le, ht.2.le⟩ hw).trans
    apply le_trans (mul_le_mul_of_nonneg_right (hD (t-1/2)) hCpos.le)
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t-1/2)]
    change D*Real.log (t-1/2+3)*C ≤ Real.log (2 * T + 3)*(D*C)
    have hlg : Real.log (t-1/2+3) ≤ Real.log (2 * T + 3) :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hDpos) hCpos.le) (sub_nonneg.mpr hlg)]
  have hdiff := tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ)))
    hu (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have hpos' : ∀ᶠ T in atTop, s T ∈ Ioc (0 : ℝ) 1 :=
    hpos.and ((hs.eventually_lt_const zero_lt_one).mono fun _ h => h.le)
  have hdiff' : Tendsto (fun T => zeroMean B T - (1-independentHole B R (s T) T)/s T -
      (zeroMean B T - (1-F T)/s T)) atTop (𝓝 0) := by
    simpa only [sub_self] using hdiff.sub (microscopic_zero_fredholm_response hb hm hs hpos')
  apply hdiff'.congr
  intro T
  dsimp only [F]
  ring

/-- At thinning 1/log²(2T+3) the discrepancy is o(1/log²(2T+3)). -/
theorem independentHole_log_sq {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hm : MeasurableSet B) :
    let s := fun T : ℝ => (Real.log (2 * T + 3))⁻¹ ^ 2
    Tendsto (fun T => (independentHole B R (s T) T - (localFredholm B (-(s T : ℂ))).re)/s T)
      atTop (𝓝 0) := by
  dsimp only
  have ha : Tendsto (fun T : ℝ => 2 * T + 3) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (0:ℝ)] with T hT h0
    linarith
  have hl := Real.tendsto_log_atTop.comp ha
  have hpos := hl.eventually_gt_atTop (0:ℝ)
  have hi := tendsto_inv_atTop_zero.comp hl
  apply independentHole_logarithmic_fredholm hb hm
  · exact hpos.mono fun T h => sq_pos_of_pos (inv_pos.mpr h)
  · simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0)] using hi.pow 2
  · apply hi.congr'
    filter_upwards [hpos] with T h
    change (Real.log (2 * T + 3))⁻¹ = _
    field_simp [(show Real.log (2 * T + 3) ≠ 0 from h.ne')]

end RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
