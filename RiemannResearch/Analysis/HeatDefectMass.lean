import RiemannResearch.Analysis.ShortHeatDeterminant

/-!
# One positive-part sum on the original Gaussian block

There is no half correction in the comparison hypothesis. An absolute
error of one is allowed on the entire block. The arithmetic assertion
counts the total excess over the proposed determinant sign.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate MontgomeryFormFactor

def defectMass (P : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (k^2 / 2), max 0 (P k m ^ 2 - P k (2*m))

theorem defectMass_small {P : ℕ → ℕ → ℝ} (hs : UnitComparison P) (h : RiemannHypothesis) :
    ∀ᶠ k : ℕ in atTop, defectMass P k ≤ 3 * (k:ℝ)^2 / 2 := by
  filter_upwards [hs, trace_small_of_RH h] with k he ht
  have ha (r : ℕ) (hr : 0 < r) (hr' : r ≤ k^2) :
      -(5/4:ℝ) ≤ P k r ∧ P k r ≤ 5/4 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (he r hr hr')
    obtain ⟨h₃,h₄⟩ := abs_le.mp (ht r hr)
    constructor <;> linarith
  unfold defectMass
  apply le_trans (b := ∑ _m ∈ Finset.Icc 1 (k^2 / 2), (3:ℝ))
  · apply Finset.sum_le_sum
    intro m hm
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hm
    obtain ⟨a,b⟩ := ha m (by omega) (by omega)
    have c := (ha (2*m) (by omega) (by omega)).1
    apply max_le (by norm_num)
    linarith only [c,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]
  · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hle : 2 * ((k^2 / 2 : ℕ) : ℝ) ≤ (k:ℝ)^2 := by
      exact_mod_cast (show 2 * (k^2/2) ≤ k^2 by omega)
    linarith

theorem defectMass_large {P : ℕ → ℕ → ℝ} (hs : UnitComparison P)
    {T b : ℝ} (hb : 0 < b) {ρ : ℂ} (hz : ρ ∈ cutoff T) (hρ : b < ρ.re - 1/2) :
    ∀ᶠ k : ℕ in atTop, heatScale b k 2 / 4 < defectMass P k := by
  filter_upwards [shortBound_fails hs hb.le hz hρ] with k h
  unfold ShortBound at h
  push Not at h
  obtain ⟨m,hm,hM,hbad⟩ := h
  have hs' : heatScale b k 2 ≤ heatScale b k (2*m) := by
    rw [heatScale_pow,heatScale_pow]
    exact pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (by omega)
  have he : max 0 (P k m ^ 2 - P k (2*m)) ≤ defectMass P k := by
    unfold defectMass
    have hmI : m ∈ Finset.Icc 1 (k^2 / 2) := Finset.mem_Icc.mpr ⟨hm,by omega⟩
    exact Finset.single_le_sum (f := fun i : ℕ => max 0 (P k i ^ 2 - P k (2*i)))
      (fun _ _ => le_max_left _ _) hmI
  apply lt_of_lt_of_le _ ((le_max_right _ _).trans he)
  linarith only [hs',hbad]

theorem cofinal_defectMass_iff_RH {P : ℕ → ℕ → ℝ} (hs : UnitComparison P) :
    (∃ᶠ k : ℕ in atTop, defectMass P k ≤ 3 * (k:ℝ)^2 / 2) ↔ RiemannHypothesis := by
  refine ⟨fun h => ?_,fun h => (defectMass_small hs h).frequently⟩
  apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
  intro T z hz
  have hright (w : ℂ) (hw : w ∈ cutoff T) : w.re ≤ 1/2 := by
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between (sub_pos.mpr hd)
    have hlim : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    obtain ⟨k,hk,hu,hb₃⟩ := (h.and_eventually ((defectMass_large hs hb hw hb').and
      ((hlim.const_mul_atTop hb).eventually_ge_atTop 3))).exists
    have he := Real.add_one_le_exp (b * ((2:ℝ) * (k:ℝ)^4))
    rw [heatScale,Nat.cast_ofNat] at hu
    linarith only [hk,hu,he,mul_le_mul_of_nonneg_right hb₃ (sq_nonneg (k:ℝ))]
  have hr := hright _ (reflect_mem hz)
  rw [Zeta23.reflect_re] at hr
  linarith only [hr,hright z hz]

theorem cofinal_prime_defectMass_iff_RH (hs : UniformComparison) :
    (∃ᶠ k : ℕ in atTop, defectMass primeReading k ≤ 3 * (k:ℝ)^2 / 2) ↔ RiemannHypothesis :=
  cofinal_defectMass_iff_RH hs.unit

#print axioms cofinal_prime_defectMass_iff_RH

end RiemannResearch.Analysis.GaussianPrimePowerTest
