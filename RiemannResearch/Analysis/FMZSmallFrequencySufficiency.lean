import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw

/-!
# Small frequencies in the critical Sobolev ordinate law

Section 5 of the critical Sobolev FMZ endpoint note. The adaptive radius absorbs
nonzero phases below the Landau band. The arithmetic inverse-weight bound
implies the resulting tail condition for each fixed critical Sobolev test.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate

/-- Mass on the punctured frequency interval of radius `exp (-X)`. -/
def nearZeroMass {ι : Type*} (u b : ι → ℝ) (X : ℝ) : ℝ :=
  ∑' k, if 0 < |u k| ∧ |u k| ≤ Real.exp (-X) then b k else 0

/-- Critical inverse-weight mass of the nonzero frequencies near the origin. -/
def smallFrequencyInverseMass {d : ℕ} (u : (Fin d → ℤ) → ℝ) (X : ℝ) : ℝ :=
  nearZeroMass u (fun k => ((1 + ‖k‖) ^ (d + 2))⁻¹) X

private theorem cut_summable {ι : Type*} {b : ι → ℝ} (hb : Summable b)
    (hpos : ∀ k, 0 ≤ b k) (P : ι → Prop) [DecidablePred P] :
    Summable (fun k => if P k then b k else 0) := by
  apply hb.of_norm_bounded
  intro k
  split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hpos k), hpos]

/-- A radial weak first tail and a punctured small-frequency weak first tail
give the signed law without a pointwise Diophantine floor on the test. -/
theorem actual_FMZ_of_small_frequency_tail {ι : Type*} (a : ι → ℂ) (r u : ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ k, 0 ≤ r k) (ha : Summable fun k => ‖a k‖)
    (hweak : Tendsto (fun x : ℝ => x * modeTail a r x) atTop (𝓝 0))
    (hsmall : Tendsto (fun x : ℝ => x * nearZeroMass u (fun k => ‖a k‖) x)
      atTop (𝓝 0))
    (hgrowth : ∀ k, a k ≠ 0 → |u k| ≤ M * r k)
    (hlandau : RealLandauBand) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    Tendsto (fun T : ℝ => ∑' k, a k * ordinateMode T (u k)) atTop
      (𝓝 (∑' k, a k * mainMode (u k))) := by
  let w (k : ι) := max (r k) (-Real.log |u k|)
  have hwr (k : ι) : r k ≤ w k := le_max_left _ _
  have hwlog (k : ι) : -Real.log |u k| ≤ w k := le_max_right _ _
  have htail (x : ℝ) (hx : 0 ≤ x) :
      modeTail a w x ≤ modeTail a r x + nearZeroMass u (fun k => ‖a k‖) x := by
    unfold modeTail nearZeroMass
    have hs := cut_summable ha (fun k => norm_nonneg (a k))
      (fun k => 0 < |u k| ∧ |u k| ≤ Real.exp (-x))
    rw [← (modeTail_summable ha r x).tsum_add hs]
    apply (modeTail_summable ha w x).tsum_le_tsum _ ((modeTail_summable ha r x).add hs)
    intro k
    by_cases hkw : x < w k
    · rw [if_pos hkw]
      by_cases hkr : x < r k
      · rw [if_pos hkr]
        split_ifs <;> linarith [norm_nonneg (a k)]
      · have hl : x < -Real.log |u k| := by
          rcases lt_max_iff.mp hkw with H | H
          · exact (hkr H).elim
          · exact H
        have hu : 0 < |u k| := abs_pos.mpr fun hu => by simp [hu, not_lt.mpr hx] at hl
        have he : |u k| ≤ Real.exp (-x) := by
          calc
            _ = Real.exp (Real.log |u k|) := (Real.exp_log hu).symm
            _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
        rw [if_neg hkr, if_pos ⟨hu, he⟩, zero_add]
    · rw [if_neg hkw]
      split_ifs <;> positivity
  have hw : ∀ k, 0 ≤ w k := fun k => (hr k).trans (hwr k)
  have ht : Tendsto (fun x : ℝ => x * modeTail a w x) atTop (𝓝 0) := by
    have hsum : Tendsto (fun x : ℝ => x * modeTail a r x +
        x * nearZeroMass u (fun k => ‖a k‖) x) atTop (𝓝 0) := by
      simpa only [add_zero] using hweak.add hsmall
    apply squeeze_zero' _ _ hsum
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg hx (modeTail_nonneg ..)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (htail x hx) hx
  apply actual_FMZ_of_weak_tail (slope := slope) a w u (A := 1) (M := M) (by norm_num) hM hw ha ht
  · exact fun k hk => (hgrowth k hk).trans (mul_le_mul_of_nonneg_left (hwr k) hM)
  · intro k _ hk
    calc
      Real.exp (-(1 * (1 + w k))) ≤ Real.exp (Real.log |u k|) :=
        Real.exp_le_exp.mpr (by linarith only [hwlog k])
      _ = |u k| := Real.exp_log (abs_pos.mpr hk)
  · exact hlandau
  · exact hslope
  · exact hD

/-- Punctured small-frequency energy vanishes as the intervals shrink,
including for vectors with exact integer relations. -/
theorem tendsto_nearZeroMass {ι : Type*} (u b : ι → ℝ) (hb : Summable b)
    (hpos : ∀ k, 0 ≤ b k) :
    Tendsto (nearZeroMass u b) atTop (𝓝 0) := by
  have hp (k : ι) : Tendsto (fun x : ℝ =>
      if 0 < |u k| ∧ |u k| ≤ Real.exp (-x) then b k else 0) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases hu : 0 < |u k|
    · filter_upwards [eventually_gt_atTop (-Real.log |u k|)] with x hx
      have he : Real.exp (-x) < |u k| := by
        calc
          _ < Real.exp (Real.log |u k|) := Real.exp_lt_exp.mpr (by linarith)
          _ = _ := Real.exp_log hu
      simp [not_le.mpr he]
    · exact Eventually.of_forall fun x => by simp [hu]
  have hm : ∀ᶠ x : ℝ in atTop, ∀ k,
      ‖if 0 < |u k| ∧ |u k| ≤ Real.exp (-x) then b k else 0‖ ≤ b k := by
    apply Eventually.of_forall
    intro x k
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hpos k), hpos]
  change Tendsto (fun x : ℝ => ∑' k, if 0 < |u k| ∧ |u k| ≤ Real.exp (-x) then b k else 0)
    atTop (𝓝 0)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hb hp hm

/-- The vector-specific inverse-weight criterion gives the required punctured
tail decay for every test of finite critical energy. -/
theorem small_frequency_tail_of_inverse_mass {d : ℕ} (u : (Fin d → ℤ) → ℝ)
    {a : (Fin d → ℤ) → ℂ} (ha : Summable (FMZCriticalSobolev.energy a))
    {C : ℝ} (hC : ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass u X ≤ C) :
    Tendsto (fun X : ℝ => X * nearZeroMass u (fun k => ‖a k‖) X) atTop (𝓝 0) := by
  classical
  let E := FMZCriticalSobolev.energy a
  let g := fun k : Fin d → ℤ => ((1 + ‖k‖)^(d+2))⁻¹
  have hE (k) : 0 ≤ E k := by dsimp [E, FMZCriticalSobolev.energy]; positivity
  have hg (k) : 0 ≤ g k := by dsimp [g]; positivity
  have hs : Summable g := by
    have h := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
      (ι := Fin d) (-((d+2 : ℕ) : ℝ)) (by simp)
    refine h.congr fun k => ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hlim := tendsto_nearZeroMass u E ha hE
  have hmajor : Tendsto (fun X : ℝ => Real.sqrt (nearZeroMass u E X * C)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.mul_const C)
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    apply mul_nonneg hX
    unfold nearZeroMass
    exact tsum_nonneg (fun k => by split_ifs <;> positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    let P := fun k : Fin d → ℤ => 0 < |u k| ∧ |u k| ≤ Real.exp (-X)
    change X * (∑' k, if P k then ‖a k‖ else 0) ≤ _
    rw [← tsum_mul_left]
    apply Real.tsum_le_of_sum_le
    · intro k
      change 0 ≤ X * (if P k then ‖a k‖ else 0)
      have hx : 0 ≤ X := by linarith
      split_ifs <;> positivity
    · intro s
      let t := s.filter P
      have hcut (k) (hk : k ∈ t) : P k := (Finset.mem_filter.mp hk).2
      have heq : (∑ k ∈ s, X * (if P k then ‖a k‖ else 0)) = X * ∑ k ∈ t, ‖a k‖ := by
        rw [← Finset.mul_sum, Finset.sum_filter]
      rw [heq]
      have hcut_le (b : (Fin d → ℤ) → ℝ) (hb : Summable b) (hpos : ∀ k, 0 ≤ b k) :
          (∑ k ∈ t, b k) ≤ nearZeroMass u b X := by
        calc
          _ = ∑ k ∈ t, if P k then b k else 0 :=
            Finset.sum_congr rfl fun k hk => (if_pos (hcut k hk)).symm
          _ ≤ _ := (cut_summable hb hpos P).sum_le_tsum t (fun k _ => by
            split_ifs <;> simp [hpos])
      have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t (r := fun k => ‖a k‖)
        (f := E) (g := g) (fun k _ => hE k) (fun k _ => hg k) (fun k _ => by
          dsimp [E, g, FMZCriticalSobolev.energy]
          rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one])
      have HE : 0 ≤ nearZeroMass u E X := tsum_nonneg (fun k => by
        change 0 ≤ if P k then E k else 0
        split_ifs <;> simp [hE])
      have hprod := H.trans (mul_le_mul (hcut_le E ha hE) (hcut_le g hs hg)
        (Finset.sum_nonneg fun k _ => hg k) HE)
      have hb : X^2 * nearZeroMass u g X ≤ C := hC X hX
      have hx : 0 ≤ X := by linarith
      have hnon := mul_nonneg hx (Finset.sum_nonneg (fun k (_ : k ∈ t) => norm_nonneg (a k)))
      calc
        _ = Real.sqrt ((X * ∑ k ∈ t, ‖a k‖)^2) := (Real.sqrt_sq hnon).symm
        _ ≤ _ := by
          apply Real.sqrt_le_sqrt
          calc
            _ = X^2 * (∑ k ∈ t, ‖a k‖)^2 := by ring
            _ ≤ X^2 * (nearZeroMass u E X * nearZeroMass u g X) :=
              mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
            _ = nearZeroMass u E X * (X^2 * nearZeroMass u g X) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hb HE

/-- The signed law for an individual torus test under the punctured small-frequency
condition, with the published FMZ and Simonič estimates as explicit arguments. -/
theorem criticalSobolev_FMZ_of_small_frequency_tail {d : ℕ} (α : Fin d → ℝ)
    (a : (Fin d → ℤ) → ℂ) (henergy : Summable (FMZCriticalSobolev.energy a))
    (hsmall : Tendsto (fun x : ℝ => x * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) x)
      atTop (𝓝 0)) (hFMZ : FMZRealLandauFormula) (hSim : SimonicDyadicSource) :
    Tendsto (fun T : ℝ => (ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) := by
  have ha := FMZCriticalSobolev.summable_norm_of_energy henergy
  simp_rw [centeredOrbitTest_exchange _ _ ha]
  apply actual_FMZ_of_small_frequency_tail (slope := 1 / 4) a (fun k => ‖k‖) (angularFrequency α)
    (M := (2 * Real.pi) * ∑ i, |α i|) (by positivity) norm_nonneg ha
    (FMZCriticalSobolev.tendsto_radius_mul_tail henergy) hsmall
  · intro k _
    exact angularFrequency_bound α k
  · exact realLandauBand_of_FMZ_formula hFMZ
  · norm_num
  · exact uniformSelbergDensity_quarter_of_simonic hSim

/-- Sufficiency in the all-critical-tests inverse-weight criterion. -/
theorem criticalSobolev_FMZ_of_small_inverse_mass {d : ℕ} (α : Fin d → ℝ)
    {C : ℝ} (hC : ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass (angularFrequency α) X ≤ C)
    (hFMZ : FMZRealLandauFormula) (hSim : SimonicDyadicSource)
    (a : (Fin d → ℤ) → ℂ) (henergy : Summable (FMZCriticalSobolev.energy a)) :
    Tendsto (fun T : ℝ => (ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k))) :=
  criticalSobolev_FMZ_of_small_frequency_tail α a henergy
    (small_frequency_tail_of_inverse_mass _ henergy hC) hFMZ hSim

end RiemannResearch.Analysis.GeneralFrequencyFMZ
