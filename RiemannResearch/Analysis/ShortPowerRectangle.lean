import RiemannResearch.Analysis.DiskPowerDetection
import RiemannResearch.Analysis.NegativeRectangleHorizon
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single one-sided contour test with a sublinear frequency list

The list length depends only on the height. The proof uses the actual
Ingham tail only to shorten the list. At a putative fixed displacement
the complementary bulk is exponentially small after rescaling, and the
remaining copies satisfy the disk power lemma with no spacing condition.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate DiskPowerDetection MontgomeryFormFactor

/-- A normalized residue, with the maximum displacement D factored out. -/
def scaledResidue (u D : ℝ) (ρ : ℂ) : ℂ :=
  Complex.exp ((-u : ℂ) * (ρ - 1 / 2) - (u * D : ℝ))

theorem scaledResidue_norm (u D : ℝ) (ρ : ℂ) :
    ‖scaledResidue u D ρ‖ = Real.exp (u * (1 / 2 - ρ.re - D)) := by
  rw [scaledResidue, Complex.norm_exp]
  congr 1
  simp
  ring

theorem scaledResidue_power_sum (T u D : ℝ) (m : ℕ) :
    (∑ c : Copies T, (scaledResidue u D c.1.1 ^ m).re) =
      Real.exp (-(m * u * D)) * (landauSum T (-(m * u))).re := by
  rw [landauSum, sum_eq_copies, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have he : scaledResidue u D c.1.1 ^ m =
      (Real.exp (-(m * u * D)) : ℂ) *
        Complex.exp (((-(m * u) : ℝ) : ℂ) * (c.1.1 - 1 / 2)) := by
    rw [scaledResidue, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- A peak on a subset, with the exact complement and an explicit cost
for dropping it. The number of tests depends only on the selected set. -/
theorem peak_with_complement {ι : Type*} [Fintype ι] (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) {i : ι} (hi : i ∈ s) (he : ‖z i‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (hsmall : ∀ j, j ∉ s → ‖z j‖ ≤ r) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 8 * s.card ∧
      1 / 4 < (∑ j, (z j ^ m).re) + Fintype.card ι * r := by
  classical
  obtain ⟨m,hm,hL,hp⟩ := one_sided_peak (fun j : ↥s => z j) (fun j => hz j)
    ⟨i,hi⟩ he
  rw [Fintype.card_coe] at hL
  refine ⟨m,hm,hL,?_⟩
  have hs : (∑ j : ↥s, (z j ^ m).re) = ∑ j ∈ s, (z j ^ m).re := by
    exact Finset.sum_attach s (fun j => (z j ^ m).re)
  rw [hs] at hp
  have hd : ∑ j ∈ s, (z j ^ m).re ≤ ∑ j, ((z j ^ m).re + r) := by
    have hs' : Finset.univ.filter (fun j => j ∈ s) = s := by ext; simp
    conv_lhs => rw [← hs', Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ s
    · rw [if_pos hj]
      exact le_add_of_nonneg_right hr
    rw [if_neg hj]
    have hpw : ‖z j ^ m‖ ≤ r := by
      rw [norm_pow]
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [pow_succ]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz j))).trans
        (hsmall j hj)
    linarith only [hpw, (abs_le.mp (Complex.abs_re_le_norm (z j ^ m))).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hd
  exact hp.trans_le hd

/-- The exact signed trace is large on some multiple indexed by the
exceptional copies alone. All other copies are charged at the bulk rate. -/
theorem short_landau_peak {T u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ)
    {ρ : ℂ} (hρ : ρ ∈ cutoff T) (hd : 2 * δ ≤ 1 / 2 - ρ.re)
    (hc : (Ncount 0 T : ℝ) ≤ Real.exp (δ * u) / 4) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 8 *
      ((Finset.univ : Finset (Copies T)).filter (fun c => δ < 1 / 2 - c.1.1.re)).card ∧
      Real.exp (δ * u) / 4 < (landauSum T (-(m*u))).re + Ncount 0 T := by
  classical
  let d : Copies T → ℝ := fun c => 1 / 2 - c.1.1.re
  let a : Copies T := ⟨⟨ρ,hρ⟩,⟨0,multiplicity_pos hρ⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d
    (show (Finset.univ : Finset (Copies T)).Nonempty from ⟨a,Finset.mem_univ _⟩)
  have hdi : 2 * δ ≤ d i := hd.trans (hi a (Finset.mem_univ a))
  let s := Finset.univ.filter (fun c => δ < d c)
  let z : Copies T → ℂ := fun c => scaledResidue u (d i) c.1.1
  have hz (j : Copies T) : ‖z j‖ ≤ 1 := by
    dsimp only [z]
    rw [scaledResidue_norm, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr (hi j (Finset.mem_univ _)))
  have he : ‖z i‖ = 1 := by
    simp only [z, scaledResidue_norm, d, sub_self, mul_zero, Real.exp_zero]
  have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
  have hb (j : Copies T) (hj : j ∉ s) : ‖z j‖ ≤ Real.exp (-(δ * u)) := by
    have hsmall : d j ≤ δ :=
      le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    dsimp only [z]
    rw [scaledResidue_norm, Real.exp_le_exp]
    change u * (d j - d i) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (show d j - d i ≤ -δ by linarith) hu]
  obtain ⟨m,hm,hL,hp⟩ := peak_with_complement s z hz hs he (Real.exp_pos _).le hb
  refine ⟨m,hm,hL,?_⟩
  dsimp only [z] at hp
  rw [scaledResidue_power_sum, card_copies] at hp
  by_contra! h
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hE : Real.exp (-(m * u * d i)) ≤ Real.exp (-(δ * u)) := by
    apply Real.exp_le_exp.mpr
    have hdu : 0 ≤ u * d i := mul_nonneg hu (by linarith)
    linarith only [le_mul_of_one_le_left hdu hm',
      mul_le_mul_of_nonneg_left (show δ ≤ d i by linarith) hu]
  have hprod : Real.exp (-(δ * u)) * (Real.exp (δ * u) / 4) = 1 / 4 := by
    rw [← mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rcases le_total 0 (landauSum T (-(m*u))).re with hpos | hneg
  · linarith only [hp,hprod,mul_le_mul_of_nonneg_right hE hpos,
      mul_le_mul_of_nonneg_left h (Real.exp_pos (-(δ * u))).le]
  · linarith only [hp,hprod,mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos (-(m*u*d i))).le hneg,
      mul_le_mul_of_nonneg_left hc (Real.exp_pos (-(δ * u))).le]

/-- The full contour differs from the finite measurement only on the upward edge. -/
theorem short_trace_error (T : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ‖landauSum T (-u) - finiteMarkedPrimePrefix 4 1 T (-u)‖ ≤ markedPrefixRadius 2 := by
  have hb : cutoff 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzero, hp, hle⟩ := mem_cutoff.mp hz
    exact (not_lt_of_ge hle) (one_lt_im_of_positive_zero hzero hp)
  have h := norm_markedPrimePrefix_sub_finite (q := 2) le_rfl
    (show -u ≤ Real.log (2 : ℕ) from (neg_nonpos.mpr hu).trans (Real.log_nonneg (by norm_num)))
    zero_lt_one hb T
  rw [markedPrimePrefix_eq_landauSum zero_lt_one hb] at h
  exact h

def shortFrequencies (T : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊

def powerReading (T : ℝ) (m : ℕ) : ℝ :=
  (finiteMarkedPrimePrefix 4 1 T (-(m * (Real.log T)^2))).re

def positivePowerMass (T : ℝ) : ℝ :=
  ∑ m ∈ shortFrequencies T, max (powerReading T m) 0

theorem eventually_positivePowerMass_le (h : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, positivePowerMass T ≤ T^2 := by
  have hline :=
    (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mpr h
  filter_upwards [eventually_short_horizon_count_radius_le_sq] with T ht
  have hr := markedPrefixRadius_nonneg (q := 2) le_rfl
  have hb (m : ℕ) : max (powerReading T m) 0 ≤ (Ncount 0 T : ℝ) + markedPrefixRadius 2 := by
    let u : ℝ := m * (Real.log T)^2
    have hn : ‖landauSum T (-u)‖ ≤ (Ncount 0 T : ℝ) := by
      unfold landauSum
      refine (ActualZeroOrdinate.norm_sum_le T _).trans ?_
      conv_rhs => rw [← realSum_one T]
      apply realSum_mono
      intro z hz
      rw [exp_centered_eq, hline T z hz, sub_self, mul_zero, Real.exp_zero,
        Complex.ofReal_one, mul_one, ZeroOrdinate.phase_norm]
    have hs := (abs_le.mp ((Complex.abs_re_le_norm _).trans
      (short_trace_error T (show 0 ≤ u by unfold u; positivity)))).1
    rw [Complex.sub_re] at hs
    apply max_le _ (by positivity)
    change (finiteMarkedPrimePrefix 4 1 T (-u)).re ≤ _
    linarith only [hs, ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hn]
  unfold positivePowerMass
  refine (Finset.sum_le_sum (fun m _ => hb m)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, shortFrequencies, Nat.card_Icc, Nat.add_sub_cancel]
  exact ht

theorem eventually_powerReading_gt {B : ℝ} {z : ℂ} (hz : z ∈ cutoff B)
    (hd : 0 < 1 / 2 - z.re) :
    ∀ᶠ T : ℝ in atTop, ∃ m ∈ shortFrequencies T, T^2 < powerReading T m := by
  let δ := (1 / 2 - z.re) / 2
  have hp : 0 < δ := half_pos hd
  filter_upwards [eventually_ge_atTop B, eventually_left_copies_short_horizon hp,
    eventually_count_sq_radius_lt_exp hp] with T ht hL hbig
  have hρ := ActualZeroCoshMass.cutoff_subset_of_le ht hz
  have hr := markedPrefixRadius_nonneg (q := 2) le_rfl
  have hn := Real.exp_pos (δ * (Real.log T)^2)
  obtain ⟨m,hm,hM,hs⟩ := short_landau_peak (sq_nonneg (Real.log T)) hp hρ
    (by unfold δ; linarith) (by linarith [sq_nonneg T])
  refine ⟨m, Finset.mem_Icc.mpr ⟨hm,hM.trans hL⟩, ?_⟩
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans (short_trace_error T
    (show 0 ≤ (m:ℝ) * (Real.log T)^2 by positivity)))).2
  rw [Complex.sub_re] at he
  unfold powerReading
  linarith only [hs,he,hbig,hn]

/-- The alternative is uniform in all sufficiently large heights.
The arithmetic upper bound along any cofinal subsequence is still open. -/
theorem cofinal_powerReading_iff_RH :
    (∃ᶠ T : ℝ in atTop, ∀ m ∈ shortFrequencies T, powerReading T m ≤ T^2) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
    intro B z hz
    have he (w : ℂ) (hw : w ∈ cutoff B) : 1 / 2 ≤ w.re := by
      by_contra! hbad
      obtain ⟨T,hb,m,hm,hm'⟩ := (h.and_eventually
        (eventually_powerReading_gt hw (sub_pos.mpr hbad))).exists
      exact (not_lt_of_ge (hb m hm)) hm'
    have hf := he _ (reflect_mem hz)
    rw [Zeta23.reflect_re] at hf
    linarith only [he z hz, hf]
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [eventually_positivePowerMass_le h] with T ht m hm
    exact (le_max_left _ _).trans ((Finset.single_le_sum
      (f := fun m => max (powerReading T m) 0) (fun _ _ => le_max_right _ _) hm).trans ht)

theorem cofinal_positivePowerMass_iff_RH :
    (∃ᶠ T : ℝ in atTop, positivePowerMass T ≤ T^2) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply cofinal_powerReading_iff_RH.mp
    refine h.mono (fun T ht m hm => ?_)
    exact (le_max_left _ _).trans ((Finset.single_le_sum
      (f := fun m => max (powerReading T m) 0) (fun _ _ => le_max_right _ _) hm).trans ht)
  · exact fun h => (eventually_positivePowerMass_le h).frequently

#print axioms cofinal_powerReading_iff_RH
#print axioms cofinal_positivePowerMass_iff_RH

end RiemannResearch.Analysis.PrimeCountingWindow
