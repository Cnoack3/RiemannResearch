import RiemannResearch.Analysis.SingletonOrdinateContour
import RiemannResearch.Analysis.ActualOrdinatePairLimits
import RiemannResearch.Analysis.TwoPrimeCompactCollision
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.MontgomeryLocalMass

/-!
# The two-prime Parseval test on consecutive singleton rectangles

At fixed height, use the all-label sum of squared Fourier amplitudes at
differences of log frequencies of words 2^i 3^j. This is the all-pairs
Parseval identity in TwoPrimeCompactCollision. The amplitudes use the real
ordinates. A signed Mellin prefix at a nonzero frequency carries horizontal
marks and is not assumed to equal those amplitudes. The mixed test below
uses the signed inclusive prefix at frequency zero. The localized word sum
also uses nonzero-frequency readings with their exact horizontal corrections.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate TwoPrimeCompactCollision

/-- Counting ordered equal-height pairs including self-pairs yields either
one new pair or at least five. The latter includes at least three self-pairs
and at least two ordered collisions between different labels. -/
theorem singletonWindow_collision_alternative {a b : ℝ} (ha : 0 ≤ a)
    (h : ConsecutiveSingletonHeights a b) :
    (Ncount a b = 1 ∧ actualCollision b = actualCollision a + 1) ∨
      (3 ≤ Ncount a b ∧ actualCollision a + 5 ≤ actualCollision b) := by
  have hn := Ncount_add ha h.lt.le
  have hca := actualCollision_eq_count_add_excess a
  have hcb := actualCollision_eq_count_add_excess b
  have hinc := singletonWindow_excess h
  have hiff := singletonWindow_one_iff_excess_eq ha h
  rcases singletonWindow_count_alternative ha h with he | hb
  · have heq := hiff.mp he
    exact Or.inl ⟨he, by omega⟩
  · have hne : actualCollision b - Ncount 0 b ≠ actualCollision a - Ncount 0 a :=
      fun hzero => (by omega : Ncount a b ≠ 1) (hiff.mpr hzero)
    obtain ⟨ka, hka⟩ := actualCollision_sub_count_even a
    obtain ⟨kb, hkb⟩ := actualCollision_sub_count_even b
    exact Or.inr ⟨hb, by omega⟩

/-- Full-prefix Parseval at b gives an exact local test against the collision
count at a. No subtraction of two finite energies with uncontrolled signs
is used. Positivity makes any one passing level a certificate. -/
theorem singletonWindow_tower_iff_one {a b : ℝ} (ha : 0 ≤ a)
    (h : ConsecutiveSingletonHeights a b) :
    (∃ M : ℕ, compactEnergy (copyOrdinate b) M < (actualCollision a : ℝ) + 5) ↔
      Ncount a b = 1 := by
  constructor
  · rintro ⟨M, hm⟩
    rcases singletonWindow_collision_alternative ha h with hh | hh
    · exact hh.1
    · have hl : (actualCollision a : ℝ) + 5 ≤ (actualCollision b : ℝ) := by
        exact_mod_cast hh.2
      exact ((hl.trans (actualCollision_le_compactEnergy b M)).not_gt hm).elim
  · intro hone
    rcases singletonWindow_collision_alternative ha h with hh | hh
    · have he : (actualCollision b : ℝ) = (actualCollision a : ℝ) + 1 := by exact_mod_cast hh.2
      have hlt : (actualCollision b : ℝ) < (actualCollision a : ℝ) + 5 := by linarith
      exact ((compactEnergy_tendsto (copyOrdinate b)).eventually_lt_const hlt).exists
    · omega

/-- Induction step from a previously clear prefix. Read its count by the
signed prime contour truncated at X and test the all-pair tower at b.
The analytic obligation is an upper estimate for the actual tower energy. -/
theorem singletonWindow_tower_truncatedBase_iff_one {X : ℕ} (hX : 1 ≤ X)
    {A a b : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅) (ha : A ≤ a)
    (h : ConsecutiveSingletonHeights a b) (hclean : actualCollision a = Ncount 0 a) :
    (∃ M : ℕ, compactEnergy (copyOrdinate b) M <
      truncatedPrefix X A a + 5 - 1 / (Real.pi * X)) ↔ Ncount a b = 1 := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hp : 1 < Real.pi * (X : ℝ) := calc
    1 < Real.pi := by linarith [Real.pi_gt_three]
    _ = Real.pi * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have herr := abs_le.mp (abs_truncatedPrefix_sub_count_le hX hA hbase a)
  have hsmall : 1 / (Real.pi * X) < 1 := (div_lt_one (by positivity)).mpr hp
  constructor
  · rintro ⟨M, hm⟩
    apply (singletonWindow_tower_iff_one (hA.le.trans ha) h).mp
    exact ⟨M, by rw [hclean]; linarith⟩
  · intro hone
    rcases singletonWindow_collision_alternative (hA.le.trans ha) h with hh | hh
    · have hcb : (actualCollision b : ℝ) = (Ncount 0 a : ℝ) + 1 := by
        rw [hclean] at hh
        exact_mod_cast hh.2
      have hbound : (actualCollision b : ℝ) <
          truncatedPrefix X A a + 5 - 1 / (Real.pi * X) := by
        linarith only [hcb, herr.1, hsmall]
      exact ((compactEnergy_tendsto (copyOrdinate b)).eventually_lt_const hbound).exists
    · omega


/-- The multiplicity-weighted all-pair tower formed from only the labels in (a,b]. -/
def windowTowerEnergy (a b : ℝ) (M : ℕ) : ℝ :=
  compactEnergy (fun c : MontgomeryLocalMass.WindowCopies a b => c.1.1.im) M

/-- Unmarked physical amplitude from two complete signed contour readings.
The signed change in the horizontal marking correction is retained. -/
def signedWindowAmplitude (A a b u : ℝ) : ℂ :=
  (markedPrimePrefix A b u - markedPrimePrefix A a u) -
    (coshCorrection b u - coshCorrection a u)

theorem windowAmplitude_eq_signed {A a b : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ) :
    OrdinateCollisionCertificate.occurrenceAmplitude
      (fun c : MontgomeryLocalMass.WindowCopies a b => c.1.1.im) u =
        signedWindowAmplitude A a b u := by
  classical
  let W := (zerosIn_finite a b).toFinset
  let f (ρ : ℂ) := (zeroMult ρ : ℂ) * ZeroOrdinate.phase u ρ.im
  have hw : W = cutoff b \ cutoff a := by
    ext ρ
    simp only [W, Set.Finite.mem_toFinset, Finset.mem_sdiff, mem_cutoff]
    change (IsNontrivialZero ρ ∧ a < ρ.im ∧ ρ.im ≤ b) ↔
      (IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ b) ∧ ¬(IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ a)
    constructor
    · rintro ⟨hz, hl, hr⟩
      exact ⟨⟨hz, ha.trans_lt hl, hr⟩, fun h => hl.not_ge h.2.2⟩
    · rintro ⟨⟨hz, hp, hr⟩, hn⟩
      exact ⟨hz, lt_of_not_ge (fun he => hn ⟨hz, hp, he⟩), hr⟩
  have hsub : cutoff a ⊆ cutoff b := by
    intro ρ hρ
    obtain ⟨hz, hp, hl⟩ := mem_cutoff.mp hρ
    exact mem_cutoff.mpr ⟨hz, hp, hl.trans hab⟩
  have hcount : OrdinateCollisionCertificate.occurrenceAmplitude
      (fun c : MontgomeryLocalMass.WindowCopies a b => c.1.1.im) u = ∑ ρ ∈ W, f ρ := by
    change (∑ c : (ρ : {z : ℂ // z ∈ W}) × Fin (zeroMult ρ.val),
      ZeroOrdinate.phase u c.1.1.im) = _
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Finset.sum_attach W f
  have hd : ordinateSum b u - ordinateSum a u = ∑ ρ ∈ W, f ρ := by
    change (∑ ρ ∈ cutoff b, f ρ) - (∑ ρ ∈ cutoff a, f ρ) = _
    rw [hw, ← Finset.sum_sdiff (f := f) hsub]
    abel
  rw [hcount, ← hd, exact_signed_correction, exact_signed_correction, signedWindowAmplitude,
    markedPrimePrefix_eq_landauSum hA hbase, markedPrimePrefix_eq_landauSum hA hbase]
  ring

/-- Every local tower level is the exact finite quadratic sum of corrected
signed readings at rational 2,3-word frequencies. -/
theorem windowTower_eq_signed_words {A a b : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    (ha : 0 ≤ a) (hab : a ≤ b) (M : ℕ) :
    windowTowerEnergy a b M =
      (∑ j : Fin (M + 1) × Fin (M + 1), ∑ k : Fin (M + 1) × Fin (M + 1),
        Complex.normSq (signedWindowAmplitude A a b (wordFrequency j - wordFrequency k))) /
        ((M + 1 : ℕ) : ℝ) ^ 4 := by
  rw [windowTowerEnergy, compactEnergy_eq_fourier]
  simp_rw [windowAmplitude_eq_signed hA hbase ha hab]

/-- Nonnegative collision kernels include the self-pairs. The square of the
number of window labels bounds every squared Fourier amplitude. -/
theorem windowTower_bounds (a b : ℝ) (M : ℕ) :
    (Ncount a b : ℝ) ≤ windowTowerEnergy a b M ∧
      windowTowerEnergy a b M ≤ (Ncount a b : ℝ) ^ 2 := by
  classical
  let y := fun c : MontgomeryLocalMass.WindowCopies a b => c.1.1.im
  have he := OrdinateCollisionCertificate.occurrenceCollision_eq_card_add_excess y
  rw [MontgomeryLocalMass.card_windowCopies] at he
  have hl := TorusCollisionReconstruction.phaseCollision_le_fejerEnergy
    (fun i => unitPhase 2 (y i)) (fun i => unitPhase 3 (y i))
    (fun i => norm_unitPhase 2 (y i)) (fun i => norm_unitPhase 3 (y i)) M
  rw [phaseCollision_eq_ordinate] at hl
  have hc : Ncount a b ≤ OrdinateCollisionCertificate.occurrenceCollision y := by omega
  refine ⟨(show (Ncount a b : ℝ) ≤ (OrdinateCollisionCertificate.occurrenceCollision y : ℝ)
      by exact_mod_cast hc).trans hl, ?_⟩
  have hword (v : ℝ) : Complex.normSq (OrdinateCollisionCertificate.occurrenceAmplitude y v) ≤
      (Ncount a b : ℝ) ^ 2 := by
    rw [OrdinateCollisionCertificate.occurrenceAmplitude_normSq]
    calc
      _ ≤ ∑ _i : MontgomeryLocalMass.WindowCopies a b,
            ∑ _j : MontgomeryLocalMass.WindowCopies a b, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Real.cos_le_one _
      _ = (Fintype.card (MontgomeryLocalMass.WindowCopies a b) : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, pow_two]
      _ = _ := by rw [MontgomeryLocalMass.card_windowCopies]
  change compactEnergy y M ≤ _
  rw [compactEnergy_eq_fourier]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ _j : Fin (M + 1) × Fin (M + 1), ∑ _k : Fin (M + 1) × Fin (M + 1), (Ncount a b : ℝ) ^ 2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        hword (wordFrequency j - wordFrequency k)
    _ = _ := by simp [nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul] <;> ring

/-- Localizing before taking the tower energy removes the large global
self-pair contribution. Every fixed width gives an exact singleton test. -/
theorem singletonWindow_localTower_iff_one {a b : ℝ} (ha : 0 ≤ a)
    (h : ConsecutiveSingletonHeights a b) (M : ℕ) :
    windowTowerEnergy a b M < 2 ↔ Ncount a b = 1 := by
  obtain ⟨hl, hu⟩ := windowTower_bounds a b M
  constructor
  · intro htest
    rcases singletonWindow_count_alternative ha h with he | he
    · exact he
    · have hc : (3 : ℝ) ≤ (Ncount a b : ℝ) := by exact_mod_cast he
      linarith
  · intro he
    rw [he, Nat.cast_one, one_pow] at hu
    linarith

/-- Fix the height before sending the two prime tower widths to infinity.
The result is the true tie probability for a uniformly sampled ordered pair. -/
theorem normalizedTower_fixed_height {T : ℝ} (hn : 2 ≤ Ncount 0 T) :
    Tendsto (fun M : ℕ => (compactEnergy (copyOrdinate T) M - (Ncount 0 T : ℝ)) /
      ((Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1))) atTop
      (𝓝 (1 - unequalOrdinatePairFraction T)) := by
  rw [unequalOrdinatePairFraction_defect hn]
  have hle : Ncount 0 T ≤ actualCollision T := by
    have hall := actualCollision_eq_count_add_excess T
    omega
  rw [Nat.cast_sub hle]
  exact ((compactEnergy_tendsto (copyOrdinate T)).sub_const (Ncount 0 T : ℝ)).div_const _

/-- The fixed-height Parseval limit followed by the height limit is zero
on the full ordered-pair scale. No uniform estimate in a prescribed tower
width and no interchange of the two limits is asserted. -/
theorem normalizedTower_iterated_limit :
    Tendsto (fun T : ℝ => limUnder atTop (fun M : ℕ =>
      (compactEnergy (copyOrdinate T) M - (Ncount 0 T : ℝ)) /
        ((Ncount 0 T : ℝ) * ((Ncount 0 T : ℝ) - 1)))) atTop (𝓝 0) := by
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_unequalOrdinatePairFraction
  simp only [sub_self] at hz
  apply hz.congr'
  filter_upwards [eventually_two_ordinate_labels] with T ht
  exact (normalizedTower_fixed_height ht).limUnder_eq.symm

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.singletonWindow_collision_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonWindow_collision_alternative

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.singletonWindow_tower_iff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonWindow_tower_iff_one

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.singletonWindow_tower_truncatedBase_iff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonWindow_tower_truncatedBase_iff_one

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.normalizedTower_iterated_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalizedTower_iterated_limit

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.windowTower_eq_signed_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms windowTower_eq_signed_words

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.singletonWindow_localTower_iff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singletonWindow_localTower_iff_one

end RiemannResearch.Analysis.PrimeCountingWindow
