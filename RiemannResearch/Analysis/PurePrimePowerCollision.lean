import RiemannResearch.Analysis.ConsecutivePrimeKernelBandwidth
import RiemannResearch.Analysis.GrowingPrimeCosineMoments
import RiemannResearch.Analysis.ActualConsecutiveGapCriterion
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateTriangularIntegral

/-!
# Pure prime powers and collisions of consecutive zero occurrences

We average one normalized geometric square per prime. Source for the certificate:
the user's prime-resonance argument. The normalized sums use
`TorusCollisionReconstruction.modeMean`. The Fourier traces retain chronological
order and analytic multiplicities. The fixed-height limits use finite sums only.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PurePrimePowerCollision

open ActualZeroOrdinate ActualZeroCollisionCertificate ConsecutiveTwoPrimeCollision
open TwoPrimeCompactCollision TorusCollisionReconstruction PrimePhaseTorus PrimeOrbitCosine

/-- Interior edges in the sorted list of analytic zero occurrences. -/
abbrev edges (T : ℝ) := Finset.range (Ncount 0 T - 1)

/-- A pair consists of an edge index and one of the first `P` primes. -/
def pairs (T : ℝ) (P : ℕ) := (edges T) ×ˢ firstPrimes P

def averageScore (T : ℝ) (P M : ℕ) : ℝ :=
  (∑ x ∈ pairs T P, primeKernel x.2 M (cutoffGap T x.1)) / P

def resonantPrimes (P : ℕ) (d : ℝ) : Finset ℕ :=
  (firstPrimes P).filter (fun p => unitPhase p d = 1)

def resonantPairs (T : ℝ) (P : ℕ) :=
  (pairs T P).filter (fun x => unitPhase x.2 (cutoffGap T x.1) = 1)

def nonresonantPairs (T : ℝ) (P : ℕ) :=
  (pairs T P).filter (fun x => unitPhase x.2 (cutoffGap T x.1) ≠ 1)

/-- Resonances on nonzero gaps, counted with their edge labels. -/
def extraResonances (T : ℝ) (P : ℕ) : ℕ :=
  ∑ j ∈ edges T, if cutoffGap T j = 0 then 0 else (resonantPrimes P (cutoffGap T j)).card

def resonanceMass (T : ℝ) (P : ℕ) : ℝ := ((resonantPairs T P).card : ℝ) / P

private theorem phase_at_zero (p : ℕ) : unitPhase p 0 = 1 := by
  rw [unitPhase, fourier_primePhase]
  simp

/-- The character's identity element has physical phase an integral multiple of 2π. -/
theorem phase_eq_one_iff (p : ℕ) (d : ℝ) :
    unitPhase p d = 1 ↔ ∃ k : ℤ, Real.log p * d = (k : ℝ) * (2 * Real.pi) := by
  have hcircle : unitPhase p d = 1 ↔ primePhase p d = 0 := by
    have h0 : primePhase p 0 = 0 := by simp [primePhase]
    rw [← phase_at_zero p, ← h0]
    constructor
    · intro h
      simp only [unitPhase, fourier_one] at h
      exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)
    · intro h
      exact congrArg (fourier 1) h
  rw [hcircle, primePhase, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  have hdiv : Real.log p / (2 * Real.pi) * d = Real.log p * d / (2 * Real.pi) := by ring
  rw [hdiv]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,(div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hk.symm⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,((div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mpr hk).symm⟩

/-- Unique factorization excludes a common exact period at two distinct primes. -/
theorem resonant_prime_unique {d : ℝ} (hd : d ≠ 0) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : unitPhase p d = 1) (hqd : unitPhase q d = 1) :
    p = q := by
  by_contra hne
  apply hd
  apply (unitPhase_eq_iff hp hq hne d 0).mp
  simpa only [phase_at_zero] using And.intro hpd hqd

theorem resonantPrimes_card_le_one (P : ℕ) {d : ℝ} (hd : d ≠ 0) :
    (resonantPrimes P d).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp, hpd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqd⟩ := Finset.mem_filter.mp hq
  exact resonant_prime_unique hd ((firstPrimes_spec P).2 p hp).1
    ((firstPrimes_spec P).2 q hq).1 hpd hqd

private theorem resonantPrimes_zero (P : ℕ) : (resonantPrimes P 0).card = P := by
  simpa [resonantPrimes, phase_at_zero] using (firstPrimes_spec P).1

private theorem card_by_edge (T : ℝ) (P : ℕ) :
    (resonantPairs T P).card = ∑ j ∈ edges T, (resonantPrimes P (cutoffGap T j)).card := by
  calc
    _ = ∑ x ∈ pairs T P, if unitPhase x.2 (cutoffGap T x.1) = 1 then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp [resonantPairs]
    _ = _ := by
      rw [pairs, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp [resonantPrimes]

/-- Each tie contributes all `P` prime coordinates. -/
theorem resonantPairs_card (T : ℝ) (P : ℕ) :
    (resonantPairs T P).card = zeroInteriorGapCount T * P + extraResonances T P := by
  rw [card_by_edge]
  calc
    _ = ∑ j ∈ edges T, ((if cutoffGap T j = 0 then P else 0) +
          (if cutoffGap T j = 0 then 0 else (resonantPrimes P (cutoffGap T j)).card)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : cutoffGap T j = 0 <;> simp [h, resonantPrimes_zero]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [zeroInteriorGapCount, edges, extraResonances]

theorem extraResonances_le (T : ℝ) (P : ℕ) :
    extraResonances T P ≤ (Ncount 0 T - 1) - zeroInteriorGapCount T := by
  have ht : zeroInteriorGapCount T = ∑ j ∈ edges T, if cutoffGap T j = 0 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [zeroInteriorGapCount, edges]
  have h : extraResonances T P + zeroInteriorGapCount T ≤ Ncount 0 T - 1 := by
    rw [extraResonances, ht, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _j ∈ edges T, 1 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : cutoffGap T j = 0
        · simp [hj]
        · simpa [hj] using resonantPrimes_card_le_one P hj
      _ = _ := by simp [edges]
  omega

theorem resonanceMass_eq (T : ℝ) {P : ℕ} (hP : 0 < P) :
    resonanceMass T P = (zeroInteriorGapCount T : ℝ) + (extraResonances T P : ℝ) / P := by
  have h : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [resonanceMass, resonantPairs_card, Nat.cast_add, Nat.cast_mul, add_div,
    mul_div_cancel_right₀ _ h]

theorem resonanceMass_bounds (T : ℝ) {P : ℕ} (hP : 0 < P) :
    (zeroInteriorGapCount T : ℝ) ≤ resonanceMass T P ∧
      resonanceMass T P ≤ (zeroInteriorGapCount T : ℝ) +
        (((Ncount 0 T - 1) - zeroInteriorGapCount T : ℕ) : ℝ) / P := by
  rw [resonanceMass_eq T hP]
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast extraResonances_le T P)
    (Nat.cast_nonneg _)

private theorem kernel_of_resonance (p : ℕ) {d : ℝ} {M : ℕ} (hM : 0 < M)
    (hz : unitPhase p d = 1) : primeKernel p M d = 1 := by
  have h : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp [primeKernel, hz, h]

private theorem kernel_limit (p : ℕ) (d : ℝ) :
    Tendsto (fun m : ℕ => primeKernel p (m + 1) d) atTop
      (𝓝 (if unitPhase p d = 1 then (1 : ℝ) else 0)) := by
  have h := Complex.continuous_normSq.continuousAt.tendsto.comp
    (modeMean_tendsto (unitPhase p d) (norm_unitPhase p d))
  by_cases hz : unitPhase p d = 1 <;>
    simpa only [Function.comp_def, primeKernel, modeMean, hz, ite_true, ite_false,
      Complex.normSq_one, Complex.normSq_zero] using h

/-- Fixed-height limit for a prescribed number of primes. -/
theorem tendsto_averageScore (T : ℝ) (P : ℕ) :
    Tendsto (fun m : ℕ => averageScore T P (m + 1)) atTop (𝓝 (resonanceMass T P)) := by
  have h : (∑ x ∈ pairs T P, if unitPhase x.2 (cutoffGap T x.1) = 1 then (1 : ℝ) else 0) =
      ((resonantPairs T P).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [resonantPairs]
  rw [resonanceMass, ← h]
  exact (tendsto_finsetSum _ (fun x _ => kernel_limit x.2 (cutoffGap T x.1))).div_const _

/-- Taking the width limit first and then exhausting the primes recovers the tie count. -/
theorem tendsto_resonanceMass (T : ℝ) :
    Tendsto (fun k : ℕ => resonanceMass T (k + 1)) atTop (𝓝 (zeroInteriorGapCount T : ℝ)) := by
  have h : Tendsto (fun k : ℕ => (extraResonances T (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hn : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    apply squeeze_zero (fun k => by positivity) _ (hn.const_div_atTop ((Ncount 0 T - 1 : ℕ) : ℝ))
    intro k
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (extraResonances_le T (k + 1)).trans (Nat.sub_le _ _)
  simpa only [resonanceMass_eq T (Nat.succ_pos _), add_zero] using
    h.const_add (zeroInteriorGapCount T : ℝ)

/-- Exact equality at finite width, including the complete nonresonant remainder. -/
theorem averageScore_exact (T : ℝ) (P : ℕ) {M : ℕ} (hM : 0 < M) :
    averageScore T P M = resonanceMass T P +
      (∑ x ∈ nonresonantPairs T P, primeKernel x.2 M (cutoffGap T x.1)) / P := by
  have hp := Finset.sum_filter_add_sum_filter_not (pairs T P)
    (fun x => unitPhase x.2 (cutoffGap T x.1) = 1) (fun x => primeKernel x.2 M (cutoffGap T x.1))
  have hr : (∑ x ∈ resonantPairs T P, primeKernel x.2 M (cutoffGap T x.1)) =
      ((resonantPairs T P).card : ℝ) := by
    calc
      _ = ∑ _x ∈ resonantPairs T P, (1 : ℝ) := Finset.sum_congr rfl fun x hx =>
        kernel_of_resonance _ hM (Finset.mem_filter.mp hx).2
      _ = _ := by simp
  unfold averageScore resonanceMass
  rw [← hp, ← add_div, ← hr]
  rfl

theorem resonanceMass_le_score (T : ℝ) (P : ℕ) {M : ℕ} (hM : 0 < M) :
    resonanceMass T P ≤ averageScore T P M := by
  rw [averageScore_exact T P hM]
  exact le_add_of_nonneg_right (div_nonneg
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Nat.cast_nonneg _))

/-- Sharp existence test even if there are fewer primes than gaps. -/
theorem exists_strict_width_iff (T : ℝ) {P : ℕ} (hP : 0 < P) :
    (∃ M : ℕ, 0 < M ∧ averageScore T P M < 1) ↔
      zeroInteriorGapCount T = 0 ∧ extraResonances T P < P := by
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  have hf : resonanceMass T P < 1 ↔ zeroInteriorGapCount T = 0 ∧ extraResonances T P < P := by
    rw [resonanceMass_eq T hP]
    constructor
    · intro h
      have hz : (zeroInteriorGapCount T : ℝ) < 1 :=
        (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hPr.le)).trans_lt h
      have hn : zeroInteriorGapCount T < 1 := by exact_mod_cast hz
      have hzero : zeroInteriorGapCount T = 0 := by omega
      rw [hzero, Nat.cast_zero, zero_add, div_lt_one hPr] at h
      exact ⟨hzero, by exact_mod_cast h⟩
    · rintro ⟨hz, hr⟩
      rw [hz, Nat.cast_zero, zero_add, div_lt_one hPr]
      exact_mod_cast hr
  rw [← hf]
  constructor
  · rintro ⟨M, hM, hs⟩
    exact (resonanceMass_le_score T P hM).trans_lt hs
  · intro h
    obtain ⟨m, hm⟩ := ((tendsto_averageScore T P).eventually_lt_const h).exists
    exact ⟨m + 1, Nat.succ_pos _, hm⟩

theorem exists_strict_iff_no_ties (T : ℝ) :
    (∃ P M : ℕ, 0 < P ∧ 0 < M ∧ averageScore T P M < 1) ↔ zeroInteriorGapCount T = 0 := by
  constructor
  · rintro ⟨P, M, hP, hM, hs⟩
    exact ((exists_strict_width_iff T hP).mp ⟨M,hM,hs⟩).1
  · intro hz
    let P := (Ncount 0 T - 1) + 1
    have hP : 0 < P := Nat.succ_pos _
    have hr : extraResonances T P < P :=
      ((extraResonances_le T P).trans (Nat.sub_le _ _)).trans_lt (Nat.lt_succ_self _)
    obtain ⟨M,hM,hs⟩ := (exists_strict_width_iff T hP).mpr ⟨hz,hr⟩
    exact ⟨P,M,hP,hM,hs⟩

/-- More primes than interior edges suffice at every sufficiently large width. -/
theorem eventually_strict_of_prime_count (T : ℝ) {P : ℕ} (hP : Ncount 0 T - 1 < P)
    (hz : zeroInteriorGapCount T = 0) : ∀ᶠ m : ℕ in atTop, averageScore T P (m+1) < 1 := by
  have hp : 0 < P := (Nat.zero_le _).trans_lt hP
  have hr : extraResonances T P < P :=
    ((extraResonances_le T P).trans (Nat.sub_le _ _)).trans_lt hP
  apply (tendsto_averageScore T P).eventually_lt_const
  rw [resonanceMass_eq T hp, hz, Nat.cast_zero, zero_add, div_lt_one (by exact_mod_cast hp)]
  exact_mod_cast hr

/-- Every nontrivial zero is critical and analytically simple precisely when strict
pure-prime certificates occur at arbitrarily large heights. -/
theorem cofinal_pure_prime_iff_global :
    (∃ᶠ T : ℝ in atTop, ∃ P M : ℕ, 0 < P ∧ 0 < M ∧ averageScore T P M < 1) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← MontgomeryFormFactor.frequently_collision_lt_count_add_two_iff_global]
  apply Filter.frequently_congr
  filter_upwards with T
  rw [exists_strict_iff_no_ties, zeroInteriorGapCount_eq_zero_iff, ← actualCollision_eq_count_iff]
  have he := actualCollision_eq_count_add_excess T
  obtain ⟨k, hk⟩ := actualCollision_sub_count_even T
  omega

/-- Chordal distance of the observed prime phase from exact resonance. -/
def phaseChord (T : ℝ) (x : ℕ × ℕ) := ‖unitPhase x.2 (cutoffGap T x.1) - 1‖

/-- Finite reciprocal-chord sum over nonresonant pairs only. -/
def inverseChordCost (T : ℝ) (P : ℕ) : ℝ :=
  ∑ x ∈ nonresonantPairs T P, 4 / (phaseChord T x)^2

/-- An explicit width can be extracted whenever the exact resonance count leaves slack. -/
theorem score_remainder_cost (T : ℝ) (P : ℕ) {M : ℕ} (hM : 0 < M) :
    averageScore T P M - resonanceMass T P ≤ inverseChordCost T P / (M : ℝ)^2 / P := by
  rw [averageScore_exact T P hM, add_sub_cancel_left]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [inverseChordCost, Finset.sum_div]
  apply Finset.sum_le_sum
  intro x hx
  have hne : unitPhase x.2 (cutoffGap T x.1) ≠ 1 := (Finset.mem_filter.mp hx).2
  have hc : 0 < phaseChord T x := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (sq_pos_of_pos hc)]
  exact primeKernel_chord_bound _ _ hM _

theorem strict_of_chord_cost (T : ℝ) {P M : ℕ} (hP : 0 < P) (hM : 0 < M)
    (hbudget : inverseChordCost T P <
      ((P : ℝ) - ((resonantPairs T P).card : ℝ)) * (M : ℝ)^2) :
    averageScore T P M < 1 := by
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  have hcost := (div_lt_iff₀ (by positivity : 0 < (M : ℝ)^2)).mpr hbudget
  have hr := score_remainder_cost T P hM
  rw [resonanceMass] at hr
  have hu : ((resonantPairs T P).card : ℝ) / P + inverseChordCost T P / (M : ℝ)^2 / P < 1 := by
    rw [← add_div, div_lt_one hPr]
    linarith
  linarith

/-- Near pairs exclude every exact resonance, including all ties. -/
def nearPairs (T : ℝ) (P : ℕ) (η : ℝ) :=
  (nonresonantPairs T P).filter (fun x => phaseChord T x < η)

def farPairs (T : ℝ) (P : ℕ) (η : ℝ) :=
  (nonresonantPairs T P).filter (fun x => ¬ phaseChord T x < η)

/-- Error bound with the actual near and far populations and an arbitrary positive cutoff. -/
theorem score_sub_mass_le (T : ℝ) {P M : ℕ} (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    averageScore T P M - resonanceMass T P ≤
      (((nearPairs T P η).card : ℝ) + ((farPairs T P η).card : ℝ) *
        (4 / ((M : ℝ)^2 * η^2))) / P := by
  rw [averageScore_exact T P hM, add_sub_cancel_left]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsplit := Finset.sum_filter_add_sum_filter_not (nonresonantPairs T P)
    (fun x => phaseChord T x < η) (fun x => primeKernel x.2 M (cutoffGap T x.1))
  rw [← hsplit]
  apply add_le_add
  · calc
      _ ≤ ∑ _x ∈ nearPairs T P η, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => primeKernel_le_one _ _ hM _
      _ = _ := by simp
  · calc
      _ ≤ ∑ _x ∈ farPairs T P η, (4 / ((M : ℝ)^2 * η^2)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hfar : η ≤ phaseChord T x := le_of_not_gt (Finset.mem_filter.mp hx).2
        rw [le_div_iff₀ (by positivity)]
        calc
          _ ≤ primeKernel x.2 M (cutoffGap T x.1) * (M : ℝ)^2 * (phaseChord T x)^2 := by
            have hsq : η^2 ≤ (phaseChord T x)^2 := by gcongr
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hsq
              (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
          _ ≤ 4 := primeKernel_chord_bound _ _ hM _
      _ = _ := by simp [nsmul_eq_mul]

open OrdinateCollisionCertificate

/-- Fourier expansion of one prime. Both exponents belong to that same prime. -/
theorem primeKernel_cosine (p M : ℕ) (d : ℝ) :
    primeKernel p M d =
      (∑ a : Fin M, ∑ b : Fin M, Real.cos (((a.val : ℝ) - b.val) * Real.log p * d)) /
        (M : ℝ)^2 := by
  let f : Fin M → ℝ := fun a => (a.val : ℝ) * Real.log p
  have ha : occurrenceAmplitude f d = ∑ a ∈ Finset.range M, unitPhase p d ^ a := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => unitPhase p d ^ a)]
    apply Finset.sum_congr rfl
    intro a _
    have h := unitPhase_powers p p a.val 0 d
    simpa [f, occurrencePhase, mul_comm d] using h.symm
  rw [primeKernel, Complex.normSq_div, Complex.normSq_natCast, ← ha, occurrenceAmplitude_normSq]
  simp only [f, sub_mul, pow_two]

/-- Signed trace on the actual adjacent gaps. Its only frequencies are integer multiples
of individual prime logarithms. -/
theorem averageScore_cosine_trace (T : ℝ) (P M : ℕ) :
    averageScore T P M =
      (∑ p ∈ firstPrimes P, ∑ a : Fin M, ∑ b : Fin M, ∑ j ∈ edges T,
        Real.cos (((a.val : ℝ) - b.val) * Real.log p * cutoffGap T j)) /
        (M : ℝ)^2 / P := by
  simp only [averageScore, pairs, Finset.sum_product, primeKernel_cosine, ← Finset.sum_div]
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

end RiemannResearch.Analysis.PurePrimePowerCollision
