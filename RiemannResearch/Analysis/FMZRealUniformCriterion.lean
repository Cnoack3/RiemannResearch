import RiemannResearch.Analysis.FMZRealUnconditional
import RiemannResearch.Analysis.FMZRealDualBounds

/-!
# Exact uniform critical FMZ criterion

Every fixed critical test converges when the scaled punctured inverse mass
is bounded. Uniform convergence over the critical unit ball holds exactly
when this scaled inverse mass tends to zero.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint

private lemma inverseMass_nonneg {d : ℕ} (v : Mode d → ℝ) (X : ℝ) :
    0 ≤ smallFrequencyInverseMass v X := by
  unfold smallFrequencyInverseMass nearZeroMass
  apply tsum_nonneg
  intro k; split_ifs <;> positivity

/-- The finite-height row mass is the square of the exact unit-ball norm.
The two sides concern all real heights and include maps with nontrivial kernels. -/
theorem critical_signed_row_tendsto_zero_iff {d : ℕ} (α : Fin d → ℝ) :
    Tendsto (fun T : ℝ => rowMass T (angularHom α) weight) atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X ^ 2 * smallFrequencyInverseMass (angularHom α) X) atTop (𝓝 0) := by
  classical
  let v := angularHom α
  let m := fun X => smallFrequencyInverseMass v X
  let Z := fun T => rowMass T v weight
  have hZ T : 0 ≤ Z T := tsum_nonneg (fun k => div_nonneg (sq_nonneg _) (weight_pos k).le)
  have hm X : 0 ≤ m X := inverseMass_nonneg _ _
  constructor
  · intro h
    obtain ⟨c, hc, hl⟩ := eventually_small_mass_le_signed_row
    have hlim : Tendsto (fun X : ℝ => Z (Real.exp X) / c) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_div] using (h.comp Real.tendsto_exp_atTop).div_const c
    apply squeeze_zero' (Eventually.of_forall (fun X => mul_nonneg (sq_nonneg _) (hm X))) _ hlim
    filter_upwards [hl] with X hx
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm] using hx v
  · intro h
    by_cases ha : ∃ i, α i ≠ 0
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨b, A, D, hb, hA, hD, he⟩ := eventually_real_signed_estimate α i hi
      let X := fun T : ℝ => Real.log T / 4
      have hXt : Tendsto X atTop atTop := Real.tendsto_log_atTop.atTop_div_const (by norm_num)
      have hcl : Tendsto (fun T : ℝ => Real.sqrt (clippedRowMass v b T)) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using (clippedRowMass_tendsto_zero v hb).sqrt
      have hs : Tendsto (fun T : ℝ => A * (Real.log T * Real.sqrt (m (X T)))) atTop (𝓝 0) := by
        have hh := ((h.comp hXt).sqrt).const_mul (4 * A)
        rw [Real.sqrt_zero, mul_zero] at hh
        apply hh.congr'
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hX : 0 ≤ X T := div_nonneg (Real.log_nonneg hT) (by norm_num)
        change (4 * A) * Real.sqrt ((X T) ^ 2 * m (X T)) = _
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX]; dsimp only [X]; ring
      have H : Tendsto (fun T : ℝ => Real.sqrt (Z T)) atTop (𝓝 0) := by
        apply squeeze_zero' (Eventually.of_forall fun T => Real.sqrt_nonneg (Z T)) _
          (by simpa only [add_zero, mul_zero] using (hcl.add hs).add (criticalSignedRate_tendsto_zero.const_mul D))
        filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T hest hT
        obtain ⟨a, hea, hu, hval⟩ := (isGreatest_signedError (zero_lt_one.trans hT) v weight weight_pos (inverse_summable d)).1
        change (∑' k, energy a k) ≤ 1 at hu
        have hN : energyNorm a ≤ 1 := by simpa only [energyNorm, Real.sqrt_one] using Real.sqrt_le_sqrt hu
        have hc := (clippedMass_le_dual a hea v hb T).trans
          ((mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _)).trans_eq (one_mul _))
        have hn := (nearZeroMass_le_dual a hea v (X T)).trans
          ((mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _)).trans_eq (one_mul _))
        have hA' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Real.log_pos hT).le) hA
        have hr : 0 ≤ criticalSignedRate T := by
          unfold criticalSignedRate
          exact div_nonneg (by positivity) (Real.rpow_nonneg (Real.log_pos hT).le _)
        have hD' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hD.le) hr
        rw [mul_one] at hD'
        change ‖signedError T v a‖ = Real.sqrt (Z T) at hval
        rw [← hval]
        exact (hest a hea).trans (add_le_add (add_le_add hc hA') hD')
      have hh := H.pow 2
      simpa only [Real.sq_sqrt (hZ _), zero_pow (by decide : 2 ≠ 0)] using hh
    · have hzero : ∀ i, α i = 0 := by simpa only [not_exists, not_not] using ha
      have hv (k : Mode d) : angularHom α k = 0 := by
        change angularFrequency α k = 0
        simp [angularFrequency, hzero]
      simp [rowMass, hv, signedMode, ordinateMode, mainMode, orient, tendsto_const_nhds]

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.critical_signed_row_tendsto_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms critical_signed_row_tendsto_zero_iff

/-- The height in the signed error estimate can be chosen uniformly for
all critical unit-ball tests exactly under vanishing scaled inverse mass. -/
theorem uniform_critical_tests_iff_vanishing_small_inverse_mass {d : ℕ} (α : Fin d → ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (energy a) →
      energyNorm a ≤ 1 → ‖signedError T (angularHom α) a‖ < ε) ↔
    Tendsto (fun X : ℝ => X ^ 2 * smallFrequencyInverseMass (angularHom α) X) atTop (𝓝 0) := by
  rw [← critical_signed_row_tendsto_zero_iff]
  let Z := fun T => rowMass T (angularHom α) weight
  have hz T : 0 ≤ Z T := tsum_nonneg fun k => div_nonneg (sq_nonneg _) (weight_pos k).le
  constructor
  · intro hall
    have hroot : Tendsto (fun T => Real.sqrt (Z T)) atTop (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · intro y hy
        exact Eventually.of_forall fun T => hy.trans_le (Real.sqrt_nonneg _)
      · intro ε hε
        filter_upwards [hall ε hε, eventually_gt_atTop (0 : ℝ)] with T hT hp
        obtain ⟨a,ha,hu,hval⟩ := (isGreatest_signedError hp (angularHom α) weight weight_pos
          (inverse_summable d)).1
        change (∑' k, energy a k) ≤ 1 at hu
        have hn : energyNorm a ≤ 1 := by simpa only [energyNorm, Real.sqrt_one] using Real.sqrt_le_sqrt hu
        change ‖signedError T (angularHom α) a‖ = Real.sqrt (Z T) at hval
        exact hval ▸ hT a ha hn
    have hh := hroot.pow 2
    simpa only [Real.sq_sqrt (hz _),zero_pow (by decide : 2 ≠ 0)] using hh
  · intro he ε hε
    have hroot : Tendsto (fun T => Real.sqrt (Z T)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using he.sqrt
    filter_upwards [hroot.eventually_lt_const hε, eventually_gt_atTop (0 : ℝ)] with T ht hp a ha hn
    have h0 : 0 ≤ ∑' k, energy a k := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (weight_pos k).le
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
    have hu : (∑' k, energy a k) ≤ 1 := by simpa only [energyNorm,Real.sq_sqrt h0,one_pow] using hh
    exact ((isGreatest_signedError hp (angularHom α) weight weight_pos (inverse_summable d)).2
      ⟨a,ha,hu,rfl⟩).trans_lt ht

/-- A discrete frequency image gives uniform convergence over the full
critical ball, including repeated frequencies and exact zero modes. -/
theorem critical_signed_row_of_frequency_gap {d : ℕ} (α : Fin d → ℝ)
    {b : ℝ} (hb : 0 < b) (hgap : ∀ k, angularHom α k ≠ 0 → b ≤ |angularHom α k|) :
    Tendsto (fun T : ℝ => rowMass T (angularHom α) weight) atTop (𝓝 0) := by
  apply (critical_signed_row_tendsto_zero_iff α).2
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (-Real.log b)] with X hX
  have he : Real.exp (-X) < b := by
    calc
      _ < Real.exp (Real.log b) := Real.exp_lt_exp.mpr (by linarith)
      _ = _ := Real.exp_log hb
  have hm : smallFrequencyInverseMass (angularHom α) X = 0 := by
    have hnot (k : Mode d) : ¬(0 < |angularHom α k| ∧ |angularHom α k| ≤ Real.exp (-X)) :=
      fun hk => (not_le_of_gt he) ((hgap k (abs_pos.mp hk.1)).trans hk.2)
    simp only [smallFrequencyInverseMass, nearZeroMass, if_neg (hnot _), tsum_zero]
  simp [hm]

/-- Every nonzero real circle rotation satisfies the uniform critical law. -/
theorem one_real_frequency_critical_signed_row (α : Fin 1 → ℝ) (hα : α 0 ≠ 0) :
    Tendsto (fun T : ℝ => rowMass T (angularHom α) weight) atTop (𝓝 0) := by
  let c := 2 * Real.pi * α 0
  apply critical_signed_row_of_frequency_gap α (b := |c|) (abs_pos.mpr (mul_ne_zero (by positivity) hα))
  intro k hk
  have he : angularHom α k = (k 0 : ℝ) * c := by
    change angularFrequency α k = (k 0 : ℝ) * c
    simp [angularFrequency, Fin.sum_univ_one, c] <;> ring
  have hn : k 0 ≠ 0 := by intro hz; exact hk (by simp [he,hz])
  have hn' : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |k 0| by have hh : 0 < |k 0| := abs_pos.mpr hn; omega)
  calc
    _ ≤ |(k 0 : ℝ)| * |c| := le_mul_of_one_le_left (abs_nonneg _) hn'
    _ = |(k 0 : ℝ) * c| := (abs_mul _ _).symm
    _ = _ := congrArg abs he.symm

end RiemannResearch.Analysis.GeneralFrequencyFMZ
