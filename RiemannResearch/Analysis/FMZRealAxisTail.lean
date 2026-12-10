import RiemannResearch.Analysis.FMZCriticalSignedRate

/-!
# Critical tails for general real frequency vectors

A single nonconstant coordinate supplies a translated line. Its nonzero
frequencies are bounded away from zero even when the full vector has
arbitrarily small nonzero integer combinations.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

theorem angularHom_axis {d : ℕ} (α : Fin d → ℝ) (i : Fin d) (b : ℤ) :
    angularHom α (axisLine i b) = (b : ℝ) * (2 * Real.pi * α i) := by
  classical
  change (2 * Real.pi) * (∑ j, ((if j = i then b else 0 : ℤ) : ℝ) * α j) = _
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem real_axis_tail {d h : ℕ} (hh : 1 ≤ h) (v : Mode d →+ ℝ) (i : Fin d)
    {T V : ℝ} (hT : 0 < T) (hV : 0 ≤ V)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ 3)
    (hbias : 1 / (Real.pi * Real.exp 1) ≤ V * h)
    (haxis : ∀ j ∈ lineSegment (axisLine i) (4 * h), j ≠ 0 → ‖rawMode T (v j)‖ ≤ V * h)
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, 2 * (h : ℝ) < ‖k‖) :
    (∑ k ∈ s, ‖signedMode T (v k)‖ ^ 2 / weight k) ≤
      (4 * (5 : ℝ) ^ d * (2 ^ (d + 2) * 20 + 1)) * V ^ 2 := by
  classical
  let r := (h : ℝ)
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr0 := zero_le_one.trans hr
  let C := lineSegment (axisLine i) h
  let D := lineSegment (axisLine i) (4 * h)
  have hc : C.Nonempty := ⟨0, mem_lineSegment.mpr ⟨0, by omega, by omega, map_zero _⟩⟩
  have hz : (0 : Mode d) ∈ D := mem_lineSegment.mpr ⟨0, by omega, by omega, map_zero _⟩
  have hrow (j : Mode d) (hj : j ∈ D) :
      ‖rawMode T (v j)‖ ^ 2 ≤ (if j = 0 then ‖rawMode T 0‖ ^ 2 else 0) + (V * r) ^ 2 := by
    by_cases hj0 : j = 0
    · simp [hj0, sq_nonneg]
    · rw [if_neg hj0, zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (haxis j hj hj0) 2
  have hblock (q : Mode d) : (∑ j ∈ C, ‖rawMode T (v (q + j))‖ ^ 2) ≤
      20 * V ^ 2 * r ^ 2 * C.card := by
    refine (actual_translated_line_bound hT v (axisLine i) (axisLine_injective i) h q).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', hz, if_true, Finset.sum_const, nsmul_eq_mul, C, D,
      card_lineSegment _ (axisLine_injective i), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    change 2 * (‖rawMode T 0‖ ^ 2 + (2 * (4 * r) + 1) * (V * r) ^ 2) ≤ 20 * V ^ 2 * r ^ 2 * (2 * r + 1)
    change ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * r ^ 3 at hcount
    nlinarith only [hcount, mul_nonneg (sq_nonneg V) (sq_nonneg r),
      mul_nonneg (sq_nonneg V) (pow_nonneg hr0 3)]
  apply finite_signed_block_tail hh C hc (fun _ hk => norm_mem_axisLine i hk) T v hblock _ s hs
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (Real.pi * Real.exp 1)) hbias 2

/-- A summable pointwise envelope can be retained exactly on the central
cube while the translated-line estimate bounds the exterior. -/
theorem signedError_le_envelope_tail {d : ℕ} {T : ℝ} (hT : 0 < T) (v : Mode d → ℝ)
    (a : Mode d → ℂ) (ha : Summable (energy a)) (q : Mode d → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hqs : Summable fun k => ‖a k‖ * q k)
    {r E D : ℝ} (hr : 0 ≤ r) (hE : 0 ≤ E)
    (hhead : ∀ k, ‖k‖ ≤ r → ‖signedMode T (v k)‖ ≤ q k + E * (1 + ‖k‖) ^ 2)
    (htail : ∀ s : Finset (Mode d), (∀ k ∈ s, r < ‖k‖) →
      ∑ k ∈ s, ‖signedMode T (v k)‖ ^ 2 / weight k ≤ D) :
    ‖signedError T v a‖ ≤ (∑' k, ‖a k‖ * q k) +
      energyNorm a * (2 * (1 + 32 * r) * latticeConstant d * E + Real.sqrt D) := by
  classical
  let z := fun k => signedMode T (v k)
  have ha' := summable_norm_of_energy ha
  have hab := summable_norm_mul_of_weighted_energy a z weight weight_pos ha
    (summable_signed_dual hT v weight weight_pos (inverse_summable d))
  rw [signedError_eq_tsum hT v a ha']
  refine (tsum_of_norm_bounded hab.hasSum (fun k => (norm_mul (a k) (z k)).le)).trans ?_
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro s
  let P := fun k : Mode d => ‖k‖ ≤ r
  let low := s.filter P
  let high := s.filter (fun k => ¬P k)
  have hlo k (hk : k ∈ low) : ‖k‖ ≤ r := (Finset.mem_filter.mp hk).2
  have hhi k (hk : k ∈ high) : r < ‖k‖ := lt_of_not_ge (Finset.mem_filter.mp hk).2
  have h1 : (∑ k ∈ low, ‖a k‖ * ‖z k‖) ≤ (∑' k, ‖a k‖ * q k) +
      E * (2 * (1 + 32 * r) * latticeConstant d * energyNorm a) := by
    calc
      _ ≤ ∑ k ∈ low, (‖a k‖ * q k + E * (‖a k‖ * (1 + ‖k‖) ^ 2)) := Finset.sum_le_sum
        (fun k hk => (mul_le_mul_of_nonneg_left (hhead k (hlo k hk)) (norm_nonneg (a k))).trans_eq (by ring))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (hqs.sum_le_tsum low (fun k _ => mul_nonneg (norm_nonneg _) (hq k)))
          (mul_le_mul_of_nonneg_left (finite_quadratic_head ha _ hr hlo) hE)
  have h2 := weighted_finset_bound high (fun k => ‖a k‖) (fun k => ‖z k‖)
    weight weight_pos (fun _ _ => by positivity)
  have hhigh : (∑ k ∈ high, ‖a k‖ * ‖z k‖) ≤ energyNorm a * Real.sqrt D := by
    refine h2.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt (htail high hhi))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact ha.sum_le_tsum high (fun k _ => mul_nonneg (sq_nonneg _) (weight_pos k).le)
  rw [← Finset.sum_filter_add_sum_filter_not s P]
  exact (add_le_add h1 hhigh).trans_eq (by ring)

/-- The central envelope and the line-amplified error are additive in the
resulting estimate for the complete signed linear statistic. -/
theorem real_signed_with_envelope {d h : ℕ} (hh : 1 ≤ h) (v : Mode d →+ ℝ) (i : Fin d)
    {T E V b : ℝ} (hT : 0 < T) (hE : 0 ≤ E) (hV : 0 ≤ V) (hb : 0 ≤ b)
    (hbias : 1 / (Real.pi * Real.exp 1) ≤ b)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ 3)
    (hcenter : b + E * (1 + 4 * (h : ℝ)) ^ 2 ≤ V * h)
    (haxis : ∀ j ∈ lineSegment (axisLine i) (4 * h), j ≠ 0 → ‖rawMode T (v j)‖ ≤ V * h)
    (a : Mode d → ℂ) (ha : Summable (energy a)) (q : Mode d → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hqs : Summable fun k => ‖a k‖ * q k)
    (hhead : ∀ k, ‖k‖ ≤ 2 * (h : ℝ) → ‖signedMode T (v k)‖ ≤ q k + E * (1 + ‖k‖) ^ 2) :
    ‖signedError T v a‖ ≤ (∑' k, ‖a k‖ * q k) + axisConstant d * V * energyNorm a := by
  let r := (h : ℝ)
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hEscale : E * r ≤ V := by
    apply (mul_le_mul_iff_left₀ hr0).mp
    have hsmall : E * r ^ 2 ≤ E * (1 + 4 * r) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le (by linarith) 2) hE
    change b + E * (1 + 4 * r) ^ 2 ≤ V * r at hcenter
    nlinarith only [hsmall, hcenter, hb]
  have htail := real_axis_tail hh v i hT hV hcount
    (hbias.trans ((le_add_of_nonneg_right (mul_nonneg hE (sq_nonneg _))).trans hcenter)) haxis
  have hfinal := signedError_le_envelope_tail hT v a ha q hq hqs (by positivity : 0 ≤ 2 * r) hE hhead htail
  refine hfinal.trans ?_
  let G := latticeConstant d
  let D := 4 * (5 : ℝ) ^ d * (2 ^ (d + 2) * 20 + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have he1 : E ≤ E * r := le_mul_of_one_le_right hE hr
  have hlow : 2 * (1 + 32 * (2 * r)) * E ≤ 130 * V := by linarith only [hEscale, he1]
  refine add_le_add le_rfl ?_
  change energyNorm a * (_ + Real.sqrt (D * V ^ 2)) ≤ (130 * G + Real.sqrt D) * V * energyNorm a
  rw [Real.sqrt_mul hD, Real.sqrt_sq hV]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow hG)
    (show 0 ≤ energyNorm a from Real.sqrt_nonneg _)]

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
