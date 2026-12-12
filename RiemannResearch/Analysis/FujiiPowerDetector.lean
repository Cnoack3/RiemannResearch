import RiemannResearch.Analysis.HardyZSignStopLoss
import RiemannResearch.Analysis.StopLossBandMoments

/-!
# Quantitative loss for horizontal collisions from a single Fujii moment

The source for the count moment at 2/log U is Arias de Reyna and Rodgers,
Corollary 35, https://arxiv.org/abs/2311.13441. This literature input is
an explicit hypothesis below. Order p+2 gives the exponent p/(p+1), with
one constant uniform over marked sets. We use the entire prefix, including
analytic multiplicities and the two endpoints of every ordered pair.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs MicroscopicRankCover
open PrimeCountingWindow

def exponent (p : ℕ) : ℝ := 1 - (↑(p+1) : ℝ)⁻¹

theorem exponent_nonneg (p : ℕ) : 0 ≤ exponent p :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))

/-- A masked pair must be horizontal and touch a marked copy.
No regularity or independence of the choice of marks is required. -/
def Masked (T : ℝ) (D : Finset (Copies T)) (f : Copies T → Copies T → ℕ) : Prop :=
  ∀ i j, f i j ≠ 0 → f i j = 1 ∧ copyOrdinate T i = copyOrdinate T j ∧ (i ∈ D ∨ j ∈ D)

open Classical in
theorem masked_le_incident {T : ℝ} {D : Finset (Copies T)} {f : Copies T → Copies T → ℕ}
    (h : Masked T D f) :
    ((∑ i, ∑ j, f i j : ℕ) : ℝ) / (Ncount 0 T : ℝ) ≤
      ∑ e ∈ incident Finset.univ D, (Ncount 0 T : ℝ)⁻¹ * gapWeight T e.1 e.2 := by
  let S : Finset (Copies T) := Finset.univ
  let F := fun e : Copies T × Copies T => (Ncount 0 T : ℝ)⁻¹ * (f e.1 e.2 : ℝ)
  have hz : (∑ e ∈ (S \ D) ×ˢ (S \ D), F e) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp he
    have hzero : f e.1 e.2 = 0 := by
      by_contra hne
      exact ((h _ _ hne).2.2).elim (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2
    simp [F,hzero]
  have hd := signed_deletion_identity S D (Finset.subset_univ _) F
  rw [hz, sub_zero] at hd
  calc
    _ = ∑ e ∈ S ×ˢ S, F e := by
      simp only [S,F,Finset.sum_product, Nat.cast_sum, div_eq_inv_mul, Finset.mul_sum]
    _ = _ := hd
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (Ncount 0 T : ℝ)⁻¹)
      by_cases he : f e.1 e.2 = 0
      · simpa only [he,Nat.cast_zero] using gapWeight_nonneg T e.1 e.2
      · obtain ⟨h1,h2,_⟩ := h _ _ he
        change e.1.1.1.im = e.2.1.1.im at h2
        simp [h1, gapWeight, h2]

/-- Moment p+2, used only at the one fixed physical width 2/log U. -/
def Moment (p : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ DyadicOrdinateCountMoment p 2 C

theorem masked_power {p : ℕ} (hf : Moment p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ (D : Finset (Copies T))
      (f : Copies T → Copies T → ℕ), Masked T D f →
      ((∑ i, ∑ j, f i j : ℕ) : ℝ) / (Ncount 0 T : ℝ) ≤
        B * ((D.card : ℝ) / (Ncount 0 T : ℝ)) ^ exponent p := by
  classical
  obtain ⟨C,hC,hf⟩ := hf
  have hw : BoundedRankWindowMoment (1 / Real.pi) p := by
    apply boundedRankWindowMoment_of_dyadic p (by positivity) hC
    rwa [show 2 * Real.pi * (1 / Real.pi) = 2 by field_simp [Real.pi_ne_zero]]
  obtain ⟨R,hR,hrow⟩ := microscopic_rowMoment_of_windowMoment p hw
  refine ⟨2 * R ^ (↑(p+1) : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [hrow] with T hr
  intro D f h
  have hb := incident_mass_le Finset.univ D (Finset.subset_univ _) (gapWeight T)
    (gapWeight_nonneg T) (gapWeight_symm T)
    (m := (Ncount 0 T : ℝ)⁻¹) (δ := (D.card : ℝ) / (Ncount 0 T : ℝ))
    (q := (↑(p+1) : ℝ)) (R := R) (by positivity) (by simp)
    (by simp [div_eq_mul_inv, nsmul_eq_mul])
    (by simpa only [Real.rpow_natCast] using hr)
  exact (masked_le_incident h).trans (hb.trans_eq (by unfold exponent; ring))

/-- Distinct-root ordered collisions meeting an arbitrary moving region. -/
theorem omitted_power {p : ℕ} (hf : Moment p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ E : Set ℂ,
      (omittedCollisions T E : ℝ) / (Ncount 0 T : ℝ) ≤
        B * (((omittedLabels T E).card : ℝ) / (Ncount 0 T : ℝ)) ^ exponent p := by
  obtain ⟨B,hB,hb⟩ := masked_power hf
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with T h
  intro E
  rw [← sum_omittedPairIndicator]
  apply h _ (fun i j => omittedPairIndicator E i.1.1 j.1.1)
  intro i j hij
  dsimp only [omittedPairIndicator] at hij ⊢
  split_ifs with hpair
  · exact ⟨rfl,hpair.2.1,by simpa [omittedLabels] using hpair.1⟩
  · exact (hij (if_neg hpair)).elim

theorem selberg_power {p : ℕ} {a : ℝ} (hd : UniformSelbergDensity a) (hf : Moment p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ d ∈ Icc (0 : ℝ) (1 / 2),
      (omittedCollisions T (outsideStrip d) : ℝ) / (Ncount 0 T : ℝ) ≤
        K * Real.exp (-(a * exponent p) * Real.log T * d) := by
  obtain ⟨B,hB,hb⟩ := omitted_power hf
  obtain ⟨A,hA,ha⟩ := eventually_normalized_strictTail_of_uniformSelberg a hd
  refine ⟨B * A ^ exponent p, by positivity, ?_⟩
  filter_upwards [hb,ha] with T hpair htail
  intro d hd'
  have h := htail d hd'
  rw [outside_label_count] at h
  apply (hpair (outsideStrip d)).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h
    (exponent_nonneg p)) hB).trans_eq
  rw [Real.mul_rpow hA (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc]
  congr 2
  ring

private theorem simple_unique {T : ℝ} {i j : Copies T}
    (hi : i ∈ simpleCriticalCopies T) (hj : j ∈ simpleCriticalCopies T)
    (he : copyOrdinate T i = copyOrdinate T j) : i = j := by
  obtain ⟨ha,hm⟩ := (Finset.mem_filter.mp hi).2
  have hb := (Finset.mem_filter.mp hj).2.1
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  have hij : i = j := Subtype.ext (Complex.ext (ha.trans hb.symm) he)
  subst j
  have hk := k.isLt
  have hl := l.isLt
  change zeroMult i.1 = 1 at hm
  have hkl : k = l := Fin.ext (by omega)
  rw [hkl]

/-- Ordered ties include the distinct copies of the same multiple root.
Every such tie touches a copy outside the simple-critical subset. -/
theorem excess_power {p : ℕ} (hf : Moment p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) ≤
        B * (((Ncount 0 T : ℝ) - simpleCriticalCount T) / (Ncount 0 T : ℝ)) ^ exponent p := by
  obtain ⟨B,hB,hb⟩ := masked_power hf
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with T h
  classical
  let D := (Finset.univ : Finset (Copies T)) \ simpleCriticalCopies T
  have hc : D.card + simpleCriticalCount T = Ncount 0 T := by
    rw [← card_copies, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have he : (D.card : ℝ) = (Ncount 0 T : ℝ) - simpleCriticalCount T := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hc
  rw [← he]
  unfold occurrenceExcess
  apply h D
  intro i j hij
  dsimp only at hij ⊢
  split_ifs with hh
  · refine ⟨rfl,hh.2,?_⟩
    by_contra! hn
    simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hn
    exact hh.1 (simple_unique hn.1 hn.2 hh.2)
  · exact (hij (if_neg hh)).elim

/-- Quantitative transfer from ANY tested grid, including the cost of
inexact mollified values, to the complete horizontal second moment. -/
theorem excess_power_of_test {p : ℕ} (hf : Moment p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ (G : Grid T) (w x : ℕ → ℝ),
      (∀ i ≤ G.n, 0 ≤ w i) →
      (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) ≤
        B * ((3 / 2 * ((Ncount 0 T : ℝ) - G.test w x) - rightStrictTail T 0) /
          (Ncount 0 T : ℝ)) ^ exponent p := by
  obtain ⟨B,hB,hb⟩ := excess_power hf
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with T h
  intro G w x hw
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hB
  have hs : (simpleCriticalCount T : ℝ) ≤ Ncount 0 T := by
    exact_mod_cast (simpleCriticalCount_le_criticalLineCount T).trans
      (criticalLineCount_le_count T)
  apply Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _))
    _ (exponent_nonneg p)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [corrected_sandwich T, (G.test_le hw x).trans G.observed_le]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.masked_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms masked_power

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.selberg_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selberg_power

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.excess_power_of_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms excess_power_of_test

end RiemannResearch.Analysis.CriticalSignDetector
