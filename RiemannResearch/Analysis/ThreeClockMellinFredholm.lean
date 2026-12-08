import RiemannResearch.Analysis.PrimeMellinIntegratedPrefix
import RiemannResearch.Analysis.PrimeMellinWindowEnergy
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Probability.ContinuousProjectionJointWindows
import RiemannResearch.RH.MellinFrequencyWindowEscape
import Mathlib.Tactic.FinCases

/-!
# A three-interval signed Mellin test on the Pareto projection DPP

Each half-open height interval supplies an unnormalised charge from the signed
prime contour. Use those charges as the three arguments of the joint count
generating function on fixed frequency windows of the actual legal Pareto
process. Ranks and heights can tend to infinity independently, and the two
height seams can move. The limiting dichotomy concerns this marked test on
unscaled windows. A comparison with an unfolded sine law requires an
arithmetic estimate.
-/

noncomputable section
open MeasureTheory Filter Set Matrix Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ThreeClockMellinFredholm

open ActualZeroOrdinate ActualZeroCoshMass PrimeCountingWindow PrimeMellinJumps
open PrimeMellinWindowEnergy PrimeMellinSlidingEnergy PrimeMellinIntegratedPrefix
open RiemannResearch.RH.Pareto.MellinFrequency
open ProbabilityTheory.ContinuousProjectionDPP

/-- Two labelled positions reflected across the critical line. This finite test
configuration carries no assertion about the existence of a zeta zero. -/
def reflectedLabels (γ d : ℝ) : Fin 2 → ℂ :=
  ![⟨1 / 2 + d, γ⟩, ⟨1 / 2 - d, γ⟩]

/-- Even every observable of the exact two ordinates gives the same answer
before and after horizontal reflection-displacement. The two Mellin charges
are nevertheless distinguished by a single nonzero frequency. -/
theorem no_ordinate_only_pair_decoder (γ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ¬ ∃ F : (Fin 2 → ℝ) → ℝ, ∀ d : ℝ, |d| < 1 / 2 →
      F (fun j => (reflectedLabels γ d j).im) =
        ∑ j, coshDefect u (reflectedLabels γ d j) := by
  rintro ⟨F,hF⟩
  have hi (d : ℝ) : (fun j => (reflectedLabels γ d j).im) = (fun _ : Fin 2 => γ) := by
    funext j
    fin_cases j <;> rfl
  have hz := hF 0 (by norm_num)
  have hp := hF (1 / 4) (by norm_num)
  rw [hi] at hz hp
  have he (d : ℝ) : (∑ j, coshDefect u (reflectedLabels γ d j)) = 2 * (Real.cosh (u*d)-1) := by
    rw [Fin.sum_univ_two]
    change (Real.cosh (u * (1 / 2 + d - 1 / 2)) - 1) +
      (Real.cosh (u * (1 / 2 - d - 1 / 2)) - 1) = _
    rw [show (1 / 2 : ℝ) + d - 1 / 2 = d by ring, show (1 / 2 : ℝ) - d - 1 / 2 = -d by ring,
      mul_neg, Real.cosh_neg]
    ring
  rw [he, mul_zero, Real.cosh_zero] at hz
  rw [he] at hp
  have hpos := Real.one_lt_cosh.mpr (mul_ne_zero hu (by norm_num : (1 / 4 : ℝ) ≠ 0))
  linarith

/-- Signed and demodulated charge on the half-open height interval (a,b]. -/
def slabCharge (A u a b : ℝ) : ℝ :=
  signedPrefixIncrement u a b (fun v => markedPrimePrefix A v u)
    (fun v => markedPrimePrefix A v 0)

theorem slabCharge_eq_sum_through {A a b T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (hT : b ≤ T) (u : ℝ) :
    slabCharge A u a b = ∑ x ∈ windowHeights 0 T,
      if a < x ∧ x ≤ b then jumpExcess A u x else 0 := by
  have h := slidingJump_eq_signedPrefixIncrement hA hb T u a (sub_nonneg.mpr hab)
  have he : a + (b - a) = b := by ring
  simpa only [slabCharge, slidingJump_eq, he, min_eq_left hT, min_eq_left (hab.trans hT)] using h.symm

/-- Moving a seam preserves the full signed charge, including atoms on the seam. -/
theorem slabCharge_add {A a b c : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (hbc : b ≤ c) (u : ℝ) :
    slabCharge A u a b + slabCharge A u b c = slabCharge A u a c := by
  rw [slabCharge_eq_sum_through hA hb hab hbc, slabCharge_eq_sum_through hA hb hbc le_rfl,
    slabCharge_eq_sum_through hA hb (hab.trans hbc) le_rfl, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> grind

theorem slabCharge_nonneg {A a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (u : ℝ) : 0 ≤ slabCharge A u a b := by
  rw [slabCharge_eq_sum_through hA hb hab le_rfl]
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [jumpExcess_nonneg hA hb]

/-- The two reflected zeros at one ordinate enter with their full analytic orders. -/
theorem reflected_pair_le_slabCharge {A a b : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {ρ : ℂ} (hz : IsNontrivialZero ρ) (hpos : 0 < ρ.im)
    (haρ : a < ρ.im) (hρb : ρ.im ≤ b) (hoff : ρ.re ≠ 1 / 2) (u : ℝ) :
    2 * singleCharge u ρ ≤ slabCharge A u a b := by
  have hcut : ρ ∈ cutoff b := mem_cutoff.mpr ⟨hz, hpos, hρb⟩
  have hf : ρ ∈ ordinateFiber ρ.im :=
    Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, hpos, le_rfl⟩, rfl⟩
  have hrf := reflect_mem_fiber hf
  have hne : ρ ≠ reflect ρ := by
    intro h
    have hr := congrArg Complex.re h
    rw [Zeta23.reflect_re] at hr
    exact hoff (by linarith)
  have hrc : singleCharge u (reflect ρ) = singleCharge u ρ := by
    rw [singleCharge, singleCharge, zetaSeam.mult_reflect ρ hz]
    simp only [coshDefect, Zeta23.reflect_re]
    rw [show u * (1 - ρ.re - 1 / 2) = -(u * (ρ.re - 1 / 2)) by ring, Real.cosh_neg]
  have hpair : 2 * singleCharge u ρ ≤ jumpExcess A u ρ.im := by
    rw [jumpExcess, prime_jump_excess_eq hA hb]
    calc
      _ = ∑ z ∈ ({ρ, reflect ρ} : Finset ℂ), singleCharge u z := by
        simp [hne, hrc, two_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hf, hrf⟩)
        (fun z _ _ => singleCharge_nonneg u z)
  have hm : ρ.im ∈ windowHeights 0 b :=
    Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hcut, hpos.le⟩, rfl⟩
  rw [slabCharge_eq_sum_through hA hb (haρ.le.trans hρb) le_rfl]
  apply hpair.trans
  have h := Finset.single_le_sum (s := windowHeights 0 b)
    (f := fun x => if a < x ∧ x ≤ b then jumpExcess A u x else 0)
    (fun x _ => by split_ifs <;> simp [jumpExcess_nonneg hA hb]) hm
  simpa only [if_pos (show a < ρ.im ∧ ρ.im ≤ b from ⟨haρ, hρb⟩)] using h

/-- Charges for three compatible cuts, with inclusive right endpoints. -/
def charges (A u s₁ s₂ T : ℝ) : Fin 3 → ℝ :=
  ![slabCharge A u 0 s₁, slabCharge A u s₁ s₂, slabCharge A u s₂ T]

theorem charges_nonneg {A s₁ s₂ T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (h₁ : 0 ≤ s₁) (h₂ : s₁ ≤ s₂) (h₃ : s₂ ≤ T) (u : ℝ) (i : Fin 3) :
    0 ≤ charges A u s₁ s₂ T i := by
  fin_cases i
  · exact slabCharge_nonneg hA hb h₁ u
  · exact slabCharge_nonneg hA hb h₂ u
  · exact slabCharge_nonneg hA hb h₃ u

theorem exists_slab_of_off_line {A s₁ s₂ T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {ρ : ℂ} (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1 / 2) (u : ℝ) :
    ∃ i : Fin 3, 2 * singleCharge u ρ ≤ charges A u s₁ s₂ T i := by
  obtain ⟨hz,hpos,hT⟩ := mem_cutoff.mp hρ
  by_cases h₁ : ρ.im ≤ s₁
  · exact ⟨0, reflected_pair_le_slabCharge hA hb hz hpos hpos h₁ hoff u⟩
  by_cases h₂ : ρ.im ≤ s₂
  · exact ⟨1, reflected_pair_le_slabCharge hA hb hz hpos (lt_of_not_ge h₁) h₂ hoff u⟩
  exact ⟨2, reflected_pair_le_slabCharge hA hb hz hpos (lt_of_not_ge h₂) hT hoff u⟩

private theorem slabCharge_of_RH {A a b u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hab : a ≤ b) (hu : u ≠ 0) (hrh : RiemannHypothesis) : slabCharge A u a b = 0 := by
  have hj (x : ℝ) : jumpExcess A u x = 0 :=
    sub_eq_zero.mpr ((all_one_prime_jumps_iff_RH hA hb hu).mpr hrh x)
  rw [slabCharge_eq_sum_through hA hb hab le_rfl]
  simp [hj]

theorem charges_of_RH {A u s₁ s₂ T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (h₁ : 0 ≤ s₁) (h₂ : s₁ ≤ s₂) (h₃ : s₂ ≤ T) (hu : u ≠ 0)
    (hrh : RiemannHypothesis) : charges A u s₁ s₂ T = 0 := by
  funext i
  fin_cases i
  · exact slabCharge_of_RH hA hb h₁ hu hrh
  · exact slabCharge_of_RH hA hb h₂ hu hrh
  · exact slabCharge_of_RH hA hb h₃ hu hrh

/-- The counting Fredholm determinant formed from the actual Pareto frequency compressions. -/
def paretoFredholm (n : ℕ) (W : Fin 3 → Set ℝ) (z : Fin 3 → ℝ) : ℂ :=
  (1 + ∑ j, ((z j : ℂ) - 1) • mellinWindowCompression n (W j)).det

/-- Joint count functional on one Pareto configuration. -/
def countFunctional (n : ℕ) (W : Fin 3 → Set ℝ) (z : Fin 3 → ℝ) : ℝ :=
  ∫ x, ∏ j, z j ^ mellinWindowCount n (W j) x ∂mellinLaw n

theorem countFunctional_eq_det (n : ℕ) (W : Fin 3 → Set ℝ)
    (hW : ∀ i, MeasurableSet (W i)) (hd : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (z : Fin 3 → ℝ) :
    (countFunctional n W z : ℂ) =
      (1 + ∑ j, ((z j : ℂ) - 1) • mellinWindowCompression n (W j)).det := by
  rw [countFunctional, ← integral_complex_ofReal]
  simp only [Complex.ofReal_prod, Complex.ofReal_pow]
  exact jointWindowCount_generating_det (angularFeatures n) (fun i => modeFeature_memLp i.val)
    (angularFeatures_gram n) W hW hd (fun j => (z j : ℂ))

private theorem integrable_product (n : ℕ) (W : Fin 3 → Set ℝ)
    (hW : ∀ i, MeasurableSet (W i)) (z : Fin 3 → ℝ) :
    Integrable (fun x => ∏ j, z j ^ mellinWindowCount n (W j) x) (mellinLaw n) := by
  have hm (j : Fin 3) : Measurable (fun x => z j ^ mellinWindowCount n (W j) x) :=
    (measurable_of_countable (fun k : ℕ => z j ^ k)).comp (mellinWindowCount_measurable n (hW j))
  apply Integrable.of_bound (Finset.measurable_prod _ fun j _ => hm j).aestronglyMeasurable
    (∏ j, (max 1 |z j|)^n)
  exact Filter.Eventually.of_forall fun x => by
    rw [norm_prod]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro j _
    rw [norm_pow, Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left 1 _) (mellinWindowCount_le n (W j) x))

private theorem pow_increment_lower {b y : ℝ} (hb : 1 ≤ b) (hy : 0 ≤ y) (m : ℕ) :
    b^m + (m : ℝ)*y ≤ (b+y)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hby : 1 ≤ b + y := by linarith
    have hm : 0 ≤ (m : ℝ) * y := mul_nonneg (Nat.cast_nonneg m) hy
    have hpow : 1 ≤ (b+y)^m := one_le_pow₀ hby
    rw [pow_succ, pow_succ, Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (zero_le_one.trans hb),
      mul_le_mul_of_nonneg_right hpow hy, mul_le_mul_of_nonneg_left hb hm]

/-- Add Mellin charge to any positive counting test with arguments at least one.
All correlations between the windows remain in the two determinants. -/
theorem shifted_test_gap (n : ℕ) (W : Fin 3 → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    (b J : Fin 3 → ℝ) (hb : ∀ i, 1 ≤ b i) (hJ : ∀ i, 0 ≤ J i) (i : Fin 3) :
    J i * (∫ x, (mellinWindowCount n (W i) x : ℝ) ∂mellinLaw n) ≤
      countFunctional n W (fun j => b j + J j) - countFunctional n W b := by
  have hC : Integrable (fun x => (mellinWindowCount n (W i) x : ℝ)) (mellinLaw n) := by
    apply Integrable.of_bound ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (mellinWindowCount_measurable n (hW i))).aestronglyMeasurable (n : ℝ)
    exact Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using (Nat.cast_le.mpr (mellinWindowCount_le n (W i) x) :
        (mellinWindowCount n (W i) x : ℝ) ≤ n)
  have hpoint (x : Fin n → ℝ) : J i * (mellinWindowCount n (W i) x : ℝ) ≤
      (∏ j, (b j + J j) ^ mellinWindowCount n (W j) x) - ∏ j, b j ^ mellinWindowCount n (W j) x := by
    let f := fun j => b j ^ mellinWindowCount n (W j) x
    let g := fun j => (b j + J j) ^ mellinWindowCount n (W j) x
    have hf (j : Fin 3) : 1 ≤ f j := one_le_pow₀ (hb j)
    have hfg (j : Fin 3) : f j ≤ g j :=
      pow_le_pow_left₀ (zero_le_one.trans (hb j)) (le_add_of_nonneg_right (hJ j)) _
    let S := Finset.univ.erase i
    have hS : 1 ≤ ∏ j ∈ S, f j := Finset.one_le_prod (fun j _ => hf j)
    have hSg : (∏ j ∈ S, f j) ≤ ∏ j ∈ S, g j :=
      Finset.prod_le_prod (fun j _ => zero_le_one.trans (hf j)) (fun j _ => hfg j)
    have hp := pow_increment_lower (hb i) (hJ i) (mellinWindowCount n (W i) x)
    change f i + _ ≤ g i at hp
    change _ ≤ (∏ j, g j) - ∏ j, f j
    rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ f (Finset.mem_univ i)]
    have hbase := mul_le_mul_of_nonneg_right hp (zero_le_one.trans hS)
    have hsum := mul_le_mul_of_nonneg_left hSg ((zero_le_one.trans (hf i)).trans (hfg i))
    have hscale := mul_le_mul_of_nonneg_left hS
      (mul_nonneg (Nat.cast_nonneg (mellinWindowCount n (W i) x)) (hJ i))
    nlinarith only [hbase, hsum, hscale]
  have h := integral_mono (hC.const_mul (J i))
    ((integrable_product n W hW _).sub (integrable_product n W hW b)) hpoint
  simpa only [Pi.sub_apply, countFunctional, integral_const_mul, integral_sub
    (integrable_product n W hW _) (integrable_product n W hW b)] using h

theorem positive_test_lower (n : ℕ) (W : Fin 3 → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    (J : Fin 3 → ℝ) (hJ : ∀ i, 0 ≤ J i) (i : Fin 3) :
    1 + J i * (∫ x, (mellinWindowCount n (W i) x : ℝ) ∂mellinLaw n) ≤
      countFunctional n W (fun j => 1 + J j) := by
  have h := shifted_test_gap n W hW (fun _ => 1) J (fun _ => le_rfl) hJ i
  have h0 : countFunctional n W (fun _ => 1) = 1 := by simp [countFunctional]
  rw [h0] at h
  linarith

/-- A damped joint count has an exponential upper bound on each charged interval. -/
theorem damped_test_upper (n : ℕ) (W : Fin 3 → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    (J : Fin 3 → ℝ) (hJ : ∀ i, 0 ≤ J i) (i : Fin 3) {δ : ℝ} (hδ : 0 ≤ δ)
    (hi : δ ≤ J i) :
    countFunctional n W (fun j => Real.exp (-J j)) ≤
      Real.exp (-((1 - Real.exp (-δ)) *
        (∫ x, (mellinWindowCount n (W i) x : ℝ) ∂mellinLaw n))) := by
  let q := Real.exp (-δ)
  have hq : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ)
  have hc (x : Fin n → ℝ) : (∏ j, Real.exp (-J j) ^ mellinWindowCount n (W j) x) ≤
      q ^ mellinWindowCount n (W i) x := by
    calc
      _ ≤ ∏ j : Fin 3, if j = i then q ^ mellinWindowCount n (W i) x else 1 := by
        apply Finset.prod_le_prod (fun j _ => pow_nonneg (Real.exp_pos _).le _)
        intro j _
        by_cases he : j = i
        · subst j
          simpa using pow_le_pow_left₀ (Real.exp_pos _).le
            (Real.exp_le_exp.mpr (neg_le_neg hi)) (mellinWindowCount n (W i) x)
        · rw [if_neg he]
          exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hJ j)))
      _ = _ := by simp
  have hqi : Integrable (fun x => q ^ mellinWindowCount n (W i) x) (mellinLaw n) := by
    apply Integrable.of_bound
      ((measurable_of_countable (fun k : ℕ => q ^ k)).comp
        (mellinWindowCount_measurable n (hW i))).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      change ‖q ^ mellinWindowCount n (W i) x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (show 0 ≤ q from (Real.exp_pos _).le) _)]
      exact pow_le_one₀ (Real.exp_pos _).le hq
  apply (integral_mono (integrable_product n W hW _) hqi hc).trans
  rw [mellinWindowCount_generating n (hW i) q, (mellinWindowCount_moments n (hW i)).1,
    Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro k _
    have he := mellinWindowEigenvalues_mem_Icc n (hW i) k
    nlinarith only [he.2, mul_nonneg (Real.exp_pos (-δ)).le he.1]
  · intro k _
    have he := Real.add_one_le_exp (-((1-q) * mellinWindowEigenvalues n (W i) k))
    linarith only [he]

private theorem exists_eventually_charged_interval {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (s₁ s₂ T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hoff : ¬ RiemannHypothesis) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∃ i : Fin 3, δ ≤ charges A u (s₁ k) (s₂ k) (T k) i := by
  have hline : ¬ ∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 := fun h =>
    hoff ((MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH).mp h)
  push Not at hline
  obtain ⟨H, ρ, hρ, hβ⟩ := hline
  refine ⟨2 * singleCharge u ρ, mul_pos (by norm_num)
    (mul_pos (Nat.cast_pos.mpr (multiplicity_pos hρ)) (coshDefect_pos hu hβ)), ?_⟩
  filter_upwards [(tendsto_atTop.1 hT) H] with k hk
  exact exists_slab_of_off_line hA hb (cutoff_subset_of_le hk hρ) hβ u

/-- A nonempty window has at least one point. The exact hole probability
and the expected count are computed under the native frequency law. -/
theorem occupancy_le_mean (n : ℕ) {W : Set ℝ} (hW : MeasurableSet W) :
    1 - (mellinLaw n).real {x | mellinWindowCount n W x = 0} ≤
      ∫ x, (mellinWindowCount n W x : ℝ) ∂mellinLaw n := by
  rw [mellinWindowCount_hole n hW, (mellinWindowCount_moments n hW).1]
  let p := mellinWindowEigenvalues n W
  have hp := mellinWindowEigenvalues_mem_Icc n hW
  have h (S : Finset (Fin n)) : 1 - (∏ i ∈ S, (1 - p i)) ≤ ∑ i ∈ S, p i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hprod : (∏ j ∈ S, (1 - p j)) ≤ 1 :=
        Finset.prod_le_one (fun j _ => sub_nonneg.mpr (hp j).2)
          (fun j _ => sub_le_self _ (hp j).1)
      nlinarith only [ih, mul_le_mul_of_nonneg_left hprod (hp i).1]
  exact h Finset.univ

/-- On moving windows, ordinary hole probabilities supply an occupancy floor.
If the charged and uncharged joint count tests can be made arbitrarily close
along cofinal indices, the reflected detector vanishes. -/
theorem moving_window_comparison_iff_RH {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (r : ℕ → ℕ) (s₁ s₂ T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hs : ∀ k, 0 ≤ s₁ k ∧ s₁ k ≤ s₂ k ∧ s₂ k ≤ T k)
    (W : ℕ → Fin 3 → Set ℝ) (hW : ∀ k j, MeasurableSet (W k j))
    (b : ℕ → Fin 3 → ℝ) (hb₁ : ∀ k j, 1 ≤ b k j)
    {m : ℝ} (hm : 0 < m)
    (hocc : ∀ᶠ k in atTop, ∀ i, m ≤
      1 - (mellinLaw (r k)).real {x | mellinWindowCount (r k) (W k i) x = 0}) :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
      countFunctional (r k) (W k) (fun i => b k i + charges A u (s₁ k) (s₂ k) (T k) i) -
        countFunctional (r k) (W k) (b k) < ε := by
  constructor
  · intro hrh ε hε
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro k
    simp [charges_of_RH hA hb (hs k).1 (hs k).2.1 (hs k).2.2 hu hrh, hε]
  · intro h
    by_contra hoff
    obtain ⟨δ, hδ, hmark⟩ := exists_eventually_charged_interval hA hb hu s₁ s₂ T hT hoff
    apply h (δ*m) (mul_pos hδ hm)
    filter_upwards [hmark, hocc] with k hk hmk
    obtain ⟨i,hi⟩ := hk
    have hl := (hmk i).trans (occupancy_le_mean (r k) (hW k i))
    exact not_lt.mpr ((mul_le_mul hi hl hm.le
      (charges_nonneg hA hb (hs k).1 (hs k).2.1 (hs k).2.2 u i)).trans
      (shifted_test_gap (r k) (W k) (hW k) (b k) _ (hb₁ k)
        (charges_nonneg hA hb (hs k).1 (hs k).2.1 (hs k).2.2 u) i))

/-- A common finite Fredholm limit for the ordinary and Mellin-weighted tests
closes the moving-window route when every interval has positive occupancy. -/
theorem rh_of_common_fredholm_limit {A u m : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (r : ℕ → ℕ) (s₁ s₂ T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hs : ∀ k, 0 ≤ s₁ k ∧ s₁ k ≤ s₂ k ∧ s₂ k ≤ T k)
    (W : ℕ → Fin 3 → Set ℝ) (hW : ∀ k j, MeasurableSet (W k j))
    (hd : ∀ k i j, i ≠ j → Disjoint (W k i) (W k j))
    (b : ℕ → Fin 3 → ℝ) (hb₁ : ∀ k j, 1 ≤ b k j) (hm : 0 < m)
    (hocc : ∀ᶠ k in atTop, ∀ i, m ≤
      1 - (mellinLaw (r k)).real {x | mellinWindowCount (r k) (W k i) x = 0})
    {F : ℂ} (hplain : Tendsto (fun k => paretoFredholm (r k) (W k) (b k)) atTop (𝓝 F))
    (hmarked : Tendsto (fun k => paretoFredholm (r k) (W k)
      (fun i => b k i + charges A u (s₁ k) (s₂ k) (T k) i)) atTop (𝓝 F)) :
    RiemannHypothesis := by
  have hzero := Complex.continuous_re.continuousAt.tendsto.comp (hmarked.sub hplain)
  have he (k : ℕ) (z : Fin 3 → ℝ) :
      paretoFredholm (r k) (W k) z = (countFunctional (r k) (W k) z : ℂ) :=
    (countFunctional_eq_det (r k) (W k) (hW k) (hd k) z).symm
  simp only [Function.comp_def, he, Complex.sub_re, Complex.ofReal_re, sub_self] at hzero
  apply (moving_window_comparison_iff_RH hA hb hu r s₁ s₂ T hT hs W hW b hb₁ hm hocc).mpr
  intro ε hε
  exact (hzero.eventually (gt_mem_nhds hε)).frequently

/-- If a reflected pair exists, every diverging rank and height schedule amplifies
it on at least one fixed window, even when the seams vary arbitrarily. -/
theorem three_clock_limits_of_not_RH {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (W : Fin 3 → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    (hm : ∀ i, frequencyMeasure (W i) ≠ 0)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) (s₁ s₂ T : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) (hs : ∀ k, 0 ≤ s₁ k ∧ s₁ k ≤ s₂ k ∧ s₂ k ≤ T k)
    (hoff : ¬ RiemannHypothesis) :
    Tendsto (fun k => countFunctional (r k) W (fun j => 1 + charges A u (s₁ k) (s₂ k) (T k) j))
      atTop atTop ∧
    Tendsto (fun k => countFunctional (r k) W
      (fun j => Real.exp (-charges A u (s₁ k) (s₂ k) (T k) j))) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hmark⟩ := exists_eventually_charged_interval hA hb hu s₁ s₂ T hT hoff
  let J := fun k => charges A u (s₁ k) (s₂ k) (T k)
  let M := fun k i => ∫ x, (mellinWindowCount (r k) (W i) x : ℝ) ∂mellinLaw (r k)
  have hJ (k : ℕ) := charges_nonneg hA hb (hs k).1 (hs k).2.1 (hs k).2.2 u
  have hM (i : Fin 3) : Tendsto (fun k => M k i) atTop atTop :=
    (unscaled_window_mean_atTop (hW i) (hm i)).comp hr
  constructor
  · apply tendsto_atTop.2
    intro b
    have hall : ∀ᶠ k in atTop, ∀ i : Fin 3, b ≤ δ * M k i := by
      apply (Filter.eventually_all).mpr
      intro i
      exact (tendsto_atTop.1 ((hM i).const_mul_atTop hδ)) b
    filter_upwards [hmark, hall] with k hk hkm
    obtain ⟨i,hi⟩ := hk
    have hm0 : 0 ≤ M k i := integral_nonneg fun x => Nat.cast_nonneg _
    have hle := mul_le_mul_of_nonneg_right hi hm0
    have htest := positive_test_lower (r k) W hW (J k) (hJ k) i
    change _ ≤ countFunctional (r k) W (fun j => 1 + J k j)
    linarith only [hkm i, hle, htest]
  · apply tendsto_order.2
    constructor
    · intro b hb0
      exact Filter.Eventually.of_forall fun k => hb0.trans_le
        (integral_nonneg fun x => Finset.prod_nonneg fun i _ => pow_nonneg (Real.exp_pos _).le _)
    · intro b hb0
      have hc : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
      have hall : ∀ᶠ k in atTop, ∀ i : Fin 3, Real.exp (-((1 - Real.exp (-δ)) * M k i)) < b := by
        apply (Filter.eventually_all).mpr
        intro i
        exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((hM i).const_mul_atTop hc)).eventually
          (gt_mem_nhds hb0)
      filter_upwards [hmark, hall] with k hk hkm
      obtain ⟨i,hi⟩ := hk
      exact (damped_test_upper (r k) W hW (J k) (hJ k) i hδ.le hi).trans_lt (hkm i)

/-- Durations 1, 2, 3 on the physical frequency clock. -/
def clockWindows : Fin 3 → Set ℝ := ![Ioc 0 1, Ioc 1 3, Ioc 3 6]

theorem clockWindows_measurable (i : Fin 3) : MeasurableSet (clockWindows i) := by
  fin_cases i <;> exact measurableSet_Ioc

theorem clockWindows_disjoint (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (clockWindows i) (clockWindows j) := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
    (apply Set.disjoint_left.mpr; intro t ht hu; simp [clockWindows] at ht hu; linarith)

theorem clockWindows_mass (i : Fin 3) : frequencyMeasure (clockWindows i) ≠ 0 := by
  have hinterval {a b : ℝ} (hab : a < b) : frequencyMeasure (Ioc a b) ≠ 0 := by
    rw [frequencyMeasure, Measure.smul_apply, smul_eq_mul, Real.volume_Ioc]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab))
  fin_cases i <;> apply hinterval <;> norm_num

/-- One prime and one literal 1/2/3 clock suffice. Boundedness on an unbounded
subsequence for the growing test, or a positive floor on such a subsequence
for the damped test, is equivalent to RH. -/
theorem logTwo_clock_criteria :
    ∃ A : ℝ, 0 < A ∧ cutoff A = ∅ ∧ ∀ (r : ℕ → ℕ) (T : ℕ → ℝ),
      Tendsto r atTop atTop → Tendsto T atTop atTop → (∀ k, 0 ≤ T k) →
      let J := fun k => charges A (Real.log 2) (T k / 6) (T k / 2) (T k)
      (RiemannHypothesis ↔ ∃ B : ℝ, ∃ᶠ k in atTop,
        countFunctional (r k) clockWindows (fun i => 1 + J k i) ≤ B) ∧
      (RiemannHypothesis ↔ ∃ η : ℝ, 0 < η ∧ ∃ᶠ k in atTop,
        η ≤ countFunctional (r k) clockWindows (fun i => Real.exp (-J k i))) := by
  obtain ⟨A,hA,_,hb⟩ := exists_empty_lower_landau_cutoff
  refine ⟨A,hA,hb,?_⟩
  intro r T hr hT h0
  dsimp only
  have hu : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hs (k : ℕ) : 0 ≤ T k / 6 ∧ T k / 6 ≤ T k / 2 ∧ T k / 2 ≤ T k := by
    exact ⟨by linarith [h0 k], by linarith [h0 k], by linarith [h0 k]⟩
  have hz (h : RiemannHypothesis) (k : ℕ) :=
    charges_of_RH hA hb (hs k).1 (hs k).2.1 (hs k).2.2 hu h
  have limits := three_clock_limits_of_not_RH hA hb hu clockWindows clockWindows_measurable
    clockWindows_mass r hr (fun k => T k / 6) (fun k => T k / 2) T hT hs
  constructor
  · constructor
    · intro h
      refine ⟨1, Filter.Eventually.frequently (Filter.Eventually.of_forall fun k => ?_)⟩
      simp [hz h k, countFunctional]
    · rintro ⟨B,hB⟩
      by_contra h
      have he := (limits h).1.eventually (eventually_gt_atTop B)
      exact hB (he.mono fun _ hx => not_le.mpr hx)
  · constructor
    · intro h
      refine ⟨1, zero_lt_one, Filter.Eventually.frequently (Filter.Eventually.of_forall fun k => ?_)⟩
      simp [hz h k, countFunctional]
    · rintro ⟨η,hη,he⟩
      by_contra h
      exact he (((limits h).2.eventually (gt_mem_nhds hη)).mono
        fun _ hx => not_le.mpr hx)

/-- info: 'RiemannResearch.Analysis.ThreeClockMellinFredholm.countFunctional_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms countFunctional_eq_det

/-- info: 'RiemannResearch.Analysis.ThreeClockMellinFredholm.three_clock_limits_of_not_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_clock_limits_of_not_RH

/-- info: 'RiemannResearch.Analysis.ThreeClockMellinFredholm.logTwo_clock_criteria' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logTwo_clock_criteria

/-- info: 'RiemannResearch.Analysis.ThreeClockMellinFredholm.moving_window_comparison_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moving_window_comparison_iff_RH

/-- info: 'RiemannResearch.Analysis.ThreeClockMellinFredholm.rh_of_common_fredholm_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_common_fredholm_limit

end RiemannResearch.Analysis.ThreeClockMellinFredholm
