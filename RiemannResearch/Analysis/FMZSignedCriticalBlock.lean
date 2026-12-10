import RiemannResearch.Analysis.FMZPrimeAxisBlock
import RiemannResearch.Analysis.FourierWeightedDuality

/-!
# Critical signed amplification for finite integer bases

Averaging a positive row on one nonconstant coordinate saves one power of
the number of shifts in its squared tail. The finite-height estimates retain
the uncentered count at frequency zero and the bounded arithmetic bias.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

private abbrev biasBound : ℝ := 1 / (Real.pi * Real.exp 1)

private lemma bias_nonneg : 0 ≤ biasBound := by unfold biasBound; positivity

/-- Transfer a block estimate for the positive counting measure to the
weighted squared tail of the signed ordinate row. -/
theorem finite_signed_block_tail {d h : ℕ} (hh : 1 ≤ h) (C : Finset (Mode d)) (hC : C.Nonempty)
    (hrad : ∀ j ∈ C, ‖j‖ ≤ (h : ℝ)) (T : ℝ) (v : Mode d → ℝ) {B V : ℝ}
    (hblock : ∀ q, (∑ j ∈ C, ‖rawMode T (v (q + j))‖ ^ 2) ≤
      B * V ^ 2 * (h : ℝ) ^ 2 * C.card)
    (hbias : (1 / (Real.pi * Real.exp 1)) ^ 2 ≤ V ^ 2 * (h : ℝ) ^ 2)
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, 2 * (h : ℝ) < ‖k‖) :
    (∑ k ∈ s, ‖signedMode T (v k)‖ ^ 2 / weight k) ≤
      (4 * (5 : ℝ) ^ d * (2 ^ (d + 2) * B + 1)) * V ^ 2 := by
  let r := (h : ℝ)
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast (zero_lt_one.trans_le hh)
  have hcard : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hC
  have hraw := finite_lattice_block_tail hh C hrad
    (fun k => ‖rawMode T (v k)‖ ^ 2) (fun _ => sq_nonneg _) hblock s hs
  have hraw' : (∑ k ∈ s, ‖rawMode T (v k)‖ ^ 2 / weight k) ≤
      (2 : ℝ) ^ (d + 2) * B * V ^ 2 * (2 * 5 ^ d) := by
    apply (mul_le_mul_iff_right₀ hcard).mp
    refine hraw.trans_eq ?_
    change _ * (B * V ^ 2 * r ^ 2 * _ * (2 * 5 ^ d / r ^ 2)) = _
    field_simp [hr.ne'] <;> ring
  have hinv := inverse_weight_sum_le hh s (fun k hk => by
    have := hs k hk
    linarith [Nat.cast_nonneg (α := ℝ) h])
  change (∑ k ∈ s, (weight k)⁻¹) ≤ 2 * 5 ^ d / r ^ 2 at hinv
  have hconst : biasBound ^ 2 * (∑ k ∈ s, (weight k)⁻¹) ≤ V ^ 2 * (2 * 5 ^ d) := by
    calc
      _ ≤ (V ^ 2 * r ^ 2) * (2 * 5 ^ d / r ^ 2) :=
        mul_le_mul hbias hinv (Finset.sum_nonneg (fun k _ => (inv_nonneg.mpr (weight_pos k).le)))
          (by positivity)
      _ = _ := by field_simp [hr.ne']
  calc
    _ ≤ ∑ k ∈ s, 2 * (‖rawMode T (v k)‖ ^ 2 / weight k + biasBound ^ 2 * (weight k)⁻¹) := by
      apply Finset.sum_le_sum
      intro k hk
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_signedMode_le_raw T (v k)) 2
      have h2 : ‖signedMode T (v k)‖ ^ 2 ≤
          2 * (‖rawMode T (v k)‖ ^ 2 + biasBound ^ 2) := by
        nlinarith only [h1, sq_nonneg (‖rawMode T (v k)‖ - biasBound)]
      simpa only [div_eq_mul_inv, add_mul, mul_assoc] using
        div_le_div_of_nonneg_right h2 (weight_pos k).le
    _ = 2 * ((∑ k ∈ s, ‖rawMode T (v k)‖ ^ 2 / weight k) +
        biasBound ^ 2 * ∑ k ∈ s, (weight k)⁻¹) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith only [hraw', hconst]

/-- Combine a quadratic pointwise bound on the head with an independent
squared signed-row estimate in the strict tail. -/
theorem signedError_le_head_tail {d : ℕ} {T : ℝ} (hT : 0 < T) (v : Mode d → ℝ)
    (a : Mode d → ℂ) (ha : Summable (energy a)) {r E D : ℝ} (hr : 0 ≤ r) (hE : 0 ≤ E)
    (hhead : ∀ k, ‖k‖ ≤ r → ‖signedMode T (v k)‖ ≤ E * (1 + ‖k‖) ^ 2)
    (htail : ∀ s : Finset (Mode d), (∀ k ∈ s, r < ‖k‖) →
      ∑ k ∈ s, ‖signedMode T (v k)‖ ^ 2 / weight k ≤ D) :
    ‖signedError T v a‖ ≤ energyNorm a *
      (2 * (1 + 32 * r) * latticeConstant d * E + Real.sqrt D) := by
  classical
  let z := fun k => signedMode T (v k)
  have ha' := summable_norm_of_energy ha
  have hsz := summable_signed_dual hT v weight weight_pos (inverse_summable d)
  have hab := summable_norm_mul_of_weighted_energy a z weight weight_pos ha hsz
  rw [signedError_eq_tsum hT v a ha']
  refine (tsum_of_norm_bounded hab.hasSum (fun k => (norm_mul (a k) (z k)).le)).trans ?_
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro s
  let inside := fun k : Mode d => ‖k‖ ≤ r
  let low := s.filter inside
  let high := s.filter (fun k => ¬ inside k)
  have hlo (k : Mode d) (hk : k ∈ low) : ‖k‖ ≤ r := (Finset.mem_filter.mp hk).2
  have hhi (k : Mode d) (hk : k ∈ high) : r < ‖k‖ := lt_of_not_ge (Finset.mem_filter.mp hk).2
  have h1 : ∑ k ∈ low, ‖a k‖ * ‖z k‖ ≤
      E * (2 * (1 + 32 * r) * latticeConstant d * energyNorm a) := by
    calc
      _ ≤ ∑ k ∈ low, E * (‖a k‖ * (1 + ‖k‖) ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk
        simpa only [mul_left_comm] using
          mul_le_mul_of_nonneg_left (hhead k (hlo k hk)) (norm_nonneg (a k))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (finite_quadratic_head ha _ hr hlo) hE
  have h2 := weighted_finset_bound high (fun k => ‖a k‖) (fun k => ‖z k‖)
    weight weight_pos (fun _ _ => by positivity)
  have hhigh : ∑ k ∈ high, ‖a k‖ * ‖z k‖ ≤ energyNorm a * Real.sqrt D := by
    refine h2.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt (htail high hhi))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact ha.sum_le_tsum high (fun k _ => mul_nonneg (sq_nonneg _) (weight_pos k).le)
  rw [← Finset.sum_filter_add_sum_filter_not s inside]
  exact (add_le_add h1 hhigh).trans_eq (by ring)

def axisConstant (d : ℕ) : ℝ :=
  130 * latticeConstant d + Real.sqrt (4 * (5 : ℝ) ^ d * (2 ^ (d + 2) * 20 + 1))

theorem axisConstant_pos (d : ℕ) : 0 < axisConstant d := by
  unfold axisConstant latticeConstant
  positivity

/-- A single nonconstant coordinate suffices, even when other coordinates
coincide or satisfy exact multiplicative relations. -/
theorem signedError_le_axis_scale {d h : ℕ} (hh : 1 ≤ h) (p : Fin d → ℕ)
    (i : Fin d) (hi : 1 < p i) {T : ℝ} (hT : 0 < T) {E V : ℝ} (hE : 0 ≤ E) (hV : 0 ≤ V)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ E * (1 + ‖k‖) ^ 2)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ 3)
    (hcenter : 1 / (Real.pi * Real.exp 1) + E * (1 + 4 * (h : ℝ)) ^ 2 ≤ V * h)
    (a : Mode d → ℂ) (ha : Summable (energy a)) :
    ‖signedError T (primeHom p) a‖ ≤ axisConstant d * V * energyNorm a := by
  let r := (h : ℝ)
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let U := biasBound + E * (1 + 4 * r) ^ 2
  have hU0 : 0 ≤ U := add_nonneg bias_nonneg (mul_nonneg hE (sq_nonneg _))
  have hU : U ^ 2 ≤ V ^ 2 * r ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hU0 hcenter 2
  have hEscale : E * r ≤ V := by
    apply (mul_le_mul_iff_left₀ hr0).mp
    have hsmall : E * r ^ 2 ≤ E * (1 + 4 * r) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le (by linarith) 2) hE
    change biasBound + E * (1 + 4 * r) ^ 2 ≤ V * r at hcenter
    nlinarith only [hsmall, hcenter, bias_nonneg]
  let C := lineSegment (axisLine i) h
  have hc : C.Nonempty := ⟨0, mem_lineSegment.mpr ⟨0, by omega, by omega, map_zero _⟩⟩
  have hblock (q : Mode d) : (∑ j ∈ C, ‖rawMode T (primeHom p (q + j))‖ ^ 2) ≤
      20 * V ^ 2 * r ^ 2 * C.card := by
    have hcent := prime_axis_block_bound (h := h) p i hi hT (le_refl ‖rawMode T 0‖) hE herr q
    refine hcent.trans ?_
    change 2 * (‖rawMode T 0‖ ^ 2 + (8 * r + 1) * U ^ 2) ≤ _
    have hmid := mul_le_mul (show 8 * r + 1 ≤ 9 * r by linarith) hU (sq_nonneg _) (by positivity)
    have hcard : (C.card : ℝ) = 2 * r + 1 := by
      simp [C, card_lineSegment _ (axisLine_injective i), r]
    rw [hcard]
    change ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * r ^ 3 at hcount
    nlinarith only [hcount, hmid, mul_nonneg (sq_nonneg V) (sq_nonneg r),
      mul_nonneg (sq_nonneg V) (pow_nonneg hr0.le 3)]
  have hbU : biasBound ≤ U := le_add_of_nonneg_right (mul_nonneg hE (sq_nonneg _))
  have hbias := (pow_le_pow_left₀ bias_nonneg hbU 2).trans hU
  have ht := finite_signed_block_tail hh C hc (fun _ hk => norm_mem_axisLine i hk)
    T (primeHom p) hblock hbias
  have hfinal := signedError_le_head_tail hT (primeHom p) a ha (r := 2 * r)
    (by positivity) hE (fun k _ => herr k) ht
  refine hfinal.trans ?_
  let G := latticeConstant d
  let D := 4 * (5 : ℝ) ^ d * (2 ^ (d + 2) * 20 + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have he1 : E ≤ E * r := le_mul_of_one_le_right hE hr
  have hlow : 2 * (1 + 32 * (2 * r)) * E ≤ 130 * V := by linarith only [hEscale, he1]
  change energyNorm a * (_ + Real.sqrt (D * V ^ 2)) ≤ (130 * G + Real.sqrt D) * V * energyNorm a
  rw [Real.sqrt_mul hD, Real.sqrt_sq hV]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow hG)
    (show 0 ≤ energyNorm a from Real.sqrt_nonneg _)]

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
