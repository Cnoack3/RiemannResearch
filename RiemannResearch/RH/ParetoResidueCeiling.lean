import RiemannResearch.RH.ParetoCRTGramTransfer
import RiemannResearch.RH.RamanujanFiniteSpanBridge

/-!
# Integer ceiling certificates for Pareto residue trials

Source: user-provided prefix and infinite-tail construction, November 2026.
Signed residue numerators have a common positive denominator. Missing conductors
can be assigned coefficient zero. The ceiling scale is independent of that
denominator. Site zero has Pareto weight zero.
-/

namespace RiemannResearch.RH.Pareto.ResidueCeiling

open CoefficientStabilization

/-- Numerator on raw residues, starting with conductor `i + 2`. -/
def rawValue (i : ℕ) (a : List ℤ) (k : ℕ) : ℤ :=
  match a with
  | [] => 0
  | c :: cs => c * (k % (i + 2) : ℕ) + rawValue (i + 1) cs k

noncomputable def rawVector (i : ℕ) (a : List ℤ) : ThresholdHilbert :=
  match a with
  | [] => 0
  | c :: cs => (c : ℝ) • rawResidueAtom i + rawVector (i + 1) cs

theorem rawVector_mem (i : ℕ) (a : List ℤ) {n : ℕ} (h : i + a.length ≤ n) :
    rawVector i a ∈ finiteSpace n := by
  induction a generalizing i with
  | nil => exact (finiteSpace n).zero_mem
  | cons c cs ih =>
    simp only [List.length_cons] at h
    have hi : i < n := by omega
    exact (finiteSpace n).add_mem ((finiteSpace n).smul_mem _ ((finiteSpace n).smul_mem _
      (Submodule.subset_span ⟨(⟨i, hi⟩ : Fin n), rfl⟩))) (ih (i + 1) (by omega))

theorem rawVector_apply (i : ℕ) (a : List ℤ) (k : ℕ) :
    hilbertSequence (rawVector i a) k = (rawValue i a k : ℝ) := by
  induction a generalizing i with
  | nil => simp [rawVector, rawValue, ← anchoredEvaluationCLM_apply]
  | cons c cs ih =>
    rw [← anchoredEvaluationCLM_apply]
    simp only [rawVector, map_add, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply,
      rawResidueAtom_sequence, residue, ih, rawValue, Int.cast_add, Int.cast_mul, Int.cast_natCast]

/-- A global signed interval using the endpoint values 0 and d-1 of each residue. -/
def endpoints (i : ℕ) (a : List ℤ) : ℤ × ℤ :=
  match a with
  | [] => (0, 0)
  | c :: cs =>
    let tail := endpoints (i + 1) cs
    (min c 0 * (i + 1 : ℕ) + tail.1, max c 0 * (i + 1 : ℕ) + tail.2)

theorem rawValue_bounds (i : ℕ) (a : List ℤ) (k : ℕ) :
    (endpoints i a).1 ≤ rawValue i a k ∧ rawValue i a k ≤ (endpoints i a).2 := by
  induction a generalizing i with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons c cs ih =>
    let r : ℤ := (k % (i + 2) : ℕ)
    let b : ℤ := (i + 1 : ℕ)
    have hr : 0 ≤ r := Int.natCast_nonneg _
    have hle : r ≤ b := by
      change ((k % (i + 2) : ℕ) : ℤ) ≤ ((i + 1 : ℕ) : ℤ)
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt k (by omega : 0 < i + 2))
    have h : min c 0 * b ≤ c * r ∧ c * r ≤ max c 0 * b := by
      by_cases hc : c ≤ 0
      · rw [min_eq_left hc, max_eq_right hc, zero_mul]
        exact ⟨mul_le_mul_of_nonpos_left hle hc, mul_nonpos_of_nonpos_of_nonneg hc hr⟩
      · have hc' := le_of_not_ge hc
        rw [min_eq_right hc', max_eq_left hc', zero_mul]
        exact ⟨mul_nonneg hc' hr, mul_le_mul_of_nonneg_left hle hc'⟩
    exact ⟨add_le_add h.1 (ih (i + 1)).1, add_le_add h.2 (ih (i + 1)).2⟩

/-- Total reset at a site where some of the residue counters wrap. -/
def resetSum (i : ℕ) (a : List ℤ) (j : ℕ) : ℤ :=
  match a with
  | [] => 0
  | c :: cs => (if i + 2 ∣ j then c * (i + 2 : ℕ) else 0) + resetSum (i + 1) cs j

private theorem residue_step (d k : ℕ) (hd : 0 < d) :
    ((k + 1) % d : ℕ) = ((k % d : ℕ) : ℤ) + 1 - (if d ∣ k + 1 then (d : ℤ) else 0) := by
  have hk := Nat.mod_lt k hd
  have hm : (k + 1) % d = (k % d + 1) % d := (Nat.mod_add_mod k d 1).symm
  by_cases h : k % d + 1 = d
  · have hz : (k + 1) % d = 0 := by rw [hm, h, Nat.mod_self]
    rw [if_pos (Nat.dvd_iff_mod_eq_zero.mpr hz), hz]
    omega
  · have hl : k % d + 1 < d := by omega
    rw [Nat.mod_eq_of_lt hl] at hm
    have hn : ¬ d ∣ k + 1 := by
      intro hh
      have := Nat.dvd_iff_mod_eq_zero.mp hh
      omega
    rw [if_neg hn, hm]
    push_cast
    ring

/-- One signed update at each site, using only conductors dividing the new site. -/
theorem rawValue_succ (i : ℕ) (a : List ℤ) (k : ℕ) :
    rawValue i a (k + 1) = rawValue i a k + a.sum - resetSum i a (k + 1) := by
  induction a generalizing i with
  | nil => simp [rawValue, resetSum]
  | cons c cs ih =>
    simp only [rawValue, resetSum, List.sum_cons, residue_step _ _ (by omega : 0 < i + 2),
      ih (i + 1)]
    split <;> ring

/-- One integer ceiling at a positive physical site. -/
def ceilingTerm (W : ℕ) (E : ℕ → ℤ) (k : ℕ) : ℕ :=
  let q := k * (k + 1)
  (W * (E k).natAbs ^ 2 + q - 1) / q

def ceilingSum (W : ℕ) (E : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | H + 1 => ceilingSum W E H + ceilingTerm W E (H + 1)

private theorem le_ceiling_mul (x q : ℕ) (hq : 0 < q) : x ≤ ((x + q - 1) / q) * q := by
  have h := Nat.mod_add_div (x + q - 1) q
  have h' := Nat.mod_lt (x + q - 1) hq
  rw [Nat.mul_comm q] at h
  omega

private theorem weighted_term_le (W D k : ℕ) (E : ℕ → ℤ)
    (hW : 0 < W) (hD : 0 < D) (hk : 0 < k) :
    positiveWeight k * ((E k : ℝ) / D) ^ 2 ≤ (ceilingTerm W E k : ℝ) / (W * (D : ℝ) ^ 2) := by
  have hnat : W * (E k).natAbs ^ 2 ≤ ceilingTerm W E k * (k * (k + 1)) :=
    le_ceiling_mul _ _ (by positivity)
  have hs : ((E k).natAbs : ℝ) ^ 2 = (E k : ℝ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_sq (E k))
  have hreal : (W : ℝ) * ((E k).natAbs : ℝ) ^ 2 ≤
      (ceilingTerm W E k : ℝ) * ((k : ℝ) * (k + 1)) := by exact_mod_cast hnat
  rw [hs] at hreal
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  unfold positiveWeight
  rw [div_pow, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hreal (sq_nonneg (D : ℝ))]

/-- Complete norm enclosure, including the tail beyond the last certified site. -/
theorem norm_sq_le_ceiling (x : ThresholdHilbert) (E : ℕ → ℤ) (D W H B : ℕ)
    (hD : 0 < D) (hW : 0 < W) (hE : ∀ k, 0 < k → hilbertSequence x k = (E k : ℝ) / D)
    (hB : ∀ k, |E k| ≤ (B : ℤ)) :
    ‖x‖ ^ 2 ≤ (ceilingSum W E H : ℝ) / (W * (D : ℝ) ^ 2) +
      ((B : ℝ) / D) ^ 2 / (H + 1) := by
  let g (k : ℕ) : ℝ := ((E k : ℝ) / D) ^ 2
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hb (k : ℕ) : |g k| ≤ ((B : ℝ) / D) ^ 2 := by
    have h : |(E k : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB k
    change |((E k : ℝ) / D) ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs ((E k : ℝ) / D), abs_div, abs_of_pos hD']
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h hD'.le) _
  have hsum : ‖x‖ ^ 2 = ∑' k, positiveWeight k * g k := by
    rw [hilbert_norm_weighted_sq]
    apply tsum_congr
    intro k
    by_cases hk : k = 0
    · simp [hk, positiveWeight]
    · rw [hE k (Nat.pos_of_ne_zero hk)]
  have hp (m : ℕ) : ∑ k ∈ Finset.range (m + 1), positiveWeight k * g k ≤
      (ceilingSum W E m : ℝ) / (W * (D : ℝ) ^ 2) := by
    induction m with
    | zero => simp [ceilingSum, positiveWeight]
    | succ m ih =>
      rw [Finset.sum_range_succ, ceilingSum, Nat.cast_add, add_div]
      exact add_le_add ih (weighted_term_le W D (m + 1) E hW hD (by omega))
  have ht := (abs_le.mp (paretoInnerTail_abs_le H hb (G := fun _ => (1:ℝ))
    (D := 1) (by intro k; norm_num))).2
  simp only [paretoInnerTail, mul_one] at ht
  rw [hsum, ← (weighted_summable_of_bounded hb).sum_add_tsum_nat_add (H + 1)]
  exact add_le_add (hp H) ht

noncomputable def trial (D : ℕ) (a : List ℤ) : ThresholdHilbert :=
  (D : ℝ)⁻¹ • rawVector 0 a

def errorNumerator (D : ℕ) (a : List ℤ) (k : ℕ) : ℤ := (D : ℤ) - rawValue 0 a k

theorem errorNumerator_succ (D : ℕ) (a : List ℤ) (k : ℕ) :
    errorNumerator D a (k + 1) = errorNumerator D a k - a.sum + resetSum 0 a (k + 1) := by
  simp only [errorNumerator, rawValue_succ]
  ring

/-- A pair of integer endpoint checks supplies a global tail allowance. -/
theorem errorNumerator_abs_le (D B : ℕ) (a : List ℤ)
    (hlo : (D : ℤ) - (endpoints 0 a).1 ≤ B)
    (hhi : (endpoints 0 a).2 - D ≤ B) (k : ℕ) : |errorNumerator D a k| ≤ (B : ℤ) := by
  obtain ⟨hl, hu⟩ := rawValue_bounds 0 a k
  rw [abs_le]
  unfold errorNumerator
  constructor <;> omega

/-- All rational residue trials are represented by clearing a common denominator. -/
theorem trial_error_le_ceiling (D W H B : ℕ) (a : List ℤ) (hD : 0 < D)
    (hW : 0 < W) (hB : ∀ k, |errorNumerator D a k| ≤ (B : ℤ)) :
    ‖hilbertOne - trial D a‖ ^ 2 ≤ (ceilingSum W (errorNumerator D a) H : ℝ) /
      (W * (D : ℝ) ^ 2) + ((B : ℝ) / D) ^ 2 / (H + 1) := by
  apply norm_sq_le_ceiling _ _ _ _ _ _ hD hW _ hB
  intro k hk
  rw [← anchoredEvaluationCLM_apply, map_sub]
  simp only [trial, map_smul, smul_eq_mul, anchoredEvaluationCLM_apply, rawVector_apply,
    hilbertOne_sequence, zeroAnchor, hk.ne', if_false, errorNumerator, Int.cast_sub,
    Int.cast_natCast]
  have hd' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp [hd']

end RiemannResearch.RH.Pareto.ResidueCeiling
