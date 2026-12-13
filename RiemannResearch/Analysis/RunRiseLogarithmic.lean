import RiemannResearch.Analysis.StrideParity
import RiemannResearch.Analysis.RiseVisibility
import RiemannResearch.Analysis.RunRiseEnergy
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunTrough
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunRiseGenerating
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

/-!
# Logarithmically many prime progressions suffice
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Theorems 4 and 6.
The branching is within any one rate class, without a simplicity input.
-/
noncomputable section
open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open PositiveTaylor PrimePhasePassage.SharedArray ActualZeroOrdinate

theorem alias_capacity {j : ℕ} {b d : ℝ} (hb : 0 < b) (hd : b ≤ d)
    (hne : (leaders j d).Nonempty) {V : Finset ℕ}
    (hv : ∀ v ∈ V, Odd v ∧ 0 < v ∧ 4 + (v + 1).factorization 2 = j)
    (ht : ∀ v ∈ V, Tendsto (riseCoeff v b) atTop (𝓝 0)) :
    2^V.card ≤ 2 * (leaders j d).card := by
  let X := leaders j d ×ˢ (Finset.univ : Finset Bool)
  have hx : X.Nonempty := hne.product Finset.univ_nonempty
  have hc : X.card = 2 * (leaders j d).card := by
    simp [X, Finset.card_product, mul_comm]
  rw [← hc]
  apply stride_branching V X (cycleFrequency j) hx (fun v h => (hv v h).1)
  intro v h i hi
  obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hi).1
  have him : i ∈ signedModes j := Finset.mem_product.mpr ⟨hi',Finset.mem_univ _⟩
  obtain ⟨k,hk,he,hw⟩ := odd_partner (hv v h).2.1 (hv v h).2.2 hb (ht v h) him
    (hd.trans_eq hi''.symm)
  exact ⟨k,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
    ⟨(Finset.mem_product.mp hk).1,he.trans hi''⟩,Finset.mem_univ _⟩,hw⟩

/-- This is a prefix of the same prescribed list, with no adaptive choice. -/
def logTests (j : ℕ) := testList j (Nat.clog 2 j)

theorem logTests_card (j : ℕ) : (logTests j).card = Nat.clog 2 j := by
  rw [logTests, testList, Finset.card_image_of_injective _ (testValuation_strictMono j).injective,
    Finset.card_range]

theorem testValuation_odd {j : ℕ} (hj : 5 ≤ j) (k : ℕ) :
    Odd (testValuation j k) ∧ 0 < testValuation j k ∧
      4 + (testValuation j k + 1).factorization 2 = j := by
  obtain ⟨hp,he⟩ := testValuation_spec (by omega : 4 ≤ j) k
  have hd : 2 ∣ testValuation j k + 1 := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at he
    omega
  obtain ⟨m,hm⟩ := hd
  exact ⟨⟨m-1, by omega⟩,hp,he⟩

theorem logTests_spec {j v : ℕ} (hj : 5 ≤ j) (hv : v ∈ logTests j) :
    Odd v ∧ 0 < v ∧ 4 + (v + 1).factorization 2 = j := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
  exact testValuation_odd hj k

theorem family_term_iff_rates {j : ℕ} (hj : 5 ≤ j) {b : ℝ} (hb : 0 < b)
    {V : Finset ℕ} (hv : ∀ v ∈ V, Odd v ∧ 0 < v ∧ 4 + (v + 1).factorization 2 = j)
    (hk : j ≤ 2^V.card) :
    (∀ v ∈ V, Tendsto (riseCoeff v b) atTop (𝓝 0)) ↔
      ∀ z ∈ modes j, rate j z < b := by
  constructor
  · intro ht z hz
    by_contra! hd
    have hn : (leaders j (rate j z)).Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
    have hc := alias_capacity hb hd hn hv ht
    have hm := leading_test_budget (by omega : 4 ≤ j) (hb.le.trans hd)
    omega
  · intro hr v hw
    obtain ⟨_,hp,he⟩ := hv v hw
    have h := (Complex.continuous_ofReal.tendsto _).comp
      (rise_small_of_rates hp he hb.le hr)
    rw [Complex.ofReal_zero] at h
    exact h

theorem log_term_iff_rates {j : ℕ} (hj : 5 ≤ j) {b : ℝ} (hb : 0 < b) :
    (∀ v ∈ logTests j, Tendsto (riseCoeff v b) atTop (𝓝 0)) ↔
      ∀ z ∈ modes j, rate j z < b := by
  apply family_term_iff_rates hj hb (fun _ h => logTests_spec hj h)
  rw [logTests_card]
  exact Nat.le_pow_clog (by decide : 1 < 2) j

theorem log_radii_iff_sparse {j : ℕ} (hj : 5 ≤ j) {b : ℝ} (hb : 0 < b) :
    (∀ v ∈ logTests j, 1 < riseRadius v b) ↔ SparseRises j b := by
  rw [sparse_rises_iff_rates (by omega : 4 ≤ j) hb.le]
  constructor
  · exact fun h => (log_term_iff_rates hj hb).mp fun v hv =>
      (rise_summable_of_radius (h v hv)).tendsto_atTop_zero
  · intro hr v hv
    obtain ⟨_,hp,he⟩ := logTests_spec hj hv
    obtain ⟨c,_,hc,hc'⟩ := rise_radius_of_rates hb hr
    apply lt_of_lt_of_le _ (hc' v hp he)
    rw [ENNReal.one_lt_ofReal, Real.one_lt_exp_iff]
    exact mul_pos (stride_pos _) (sub_pos.mpr hc)

/-- At most ceil(log₂ j) progressions, all at the start of the original list. -/
theorem log_radii_iff_RH :
    (∃ᶠ j : ℕ in atTop, ∀ v ∈ logTests j, 1 < riseRadius v (1 / (j : ℝ))) ↔
      RiemannHypothesis := by
  rw [← sparse_rises_iff_RH]
  apply frequently_congr
  filter_upwards [eventually_ge_atTop 5] with j hj
  have hp : 0 < j := by omega
  exact log_radii_iff_sparse hj (by positivity)

theorem log_energy_closed_iff_RH :
    (∃ᶠ j : ℕ in atTop, RegularOn (riseEnergy (logTests j) (1 / (j : ℝ)))
      (Icc 0 1)) ↔ RiemannHypothesis := by
  simp_rw [riseEnergy, closed_interval_iff]
  exact log_radii_iff_RH

theorem log_energy_open_iff_RH :
    (∃ᶠ j : ℕ in atTop, RegularOn (riseEnergy (logTests j) (1 / (j : ℝ)))
      (Ico 0 1)) ↔ RiemannHypothesis := by
  simp_rw [riseEnergy, open_interval_iff]
  constructor
  · intro h
    have ht : Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have ht' := ht.add ht
    rw [add_zero] at ht'
    have hs : ∃ᶠ j : ℕ in atTop, SparseRises j (1 / (j : ℝ) + 1 / (j : ℝ)) := by
      apply (h.and_eventually (eventually_ge_atTop 5)).mono
      rintro j ⟨hj,h5⟩
      have hp : 0 < j := by omega
      have hb : 0 < 1 / (j : ℝ) := by positivity
      apply (sparse_rises_iff_rates (by omega : 4 ≤ j) (add_pos hb hb).le).mpr
      exact (log_term_iff_rates h5 (add_pos hb hb)).mp
        fun v hv => term_test_of_unit_disk hb (hj v hv)
    have hd := (sparse_rises_iff_strip le_rfl ht'
      (Eventually.of_forall fun j => by positivity)).mp hs
    exact maximalDisplacement_eq_zero_iff_RH.mp
      (le_antisymm hd maximalDisplacement_nonneg)
  · intro h
    exact (log_radii_iff_RH.mpr h).mono fun _ hj v hv => (hj v hv).le

#print axioms alias_capacity
#print axioms family_term_iff_rates
#print axioms log_term_iff_rates
#print axioms log_radii_iff_RH
#print axioms log_energy_closed_iff_RH
#print axioms log_energy_open_iff_RH

end RiemannResearch.Analysis.PrimeRuns
