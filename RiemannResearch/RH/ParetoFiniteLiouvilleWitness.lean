import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import RiemannResearch.RH.ParetoOrdinateResonanceMoments
import RiemannResearch.RH.ParetoFirstSiteGramCertificate
import RiemannResearch.RH.ParetoFirstSiteFourierGram
import RiemannResearch.RH.ParetoOrdinateVarianceBounds
import RiemannResearch.RH.RHFalseEnergyConsequences
import RiemannResearch.RH.IntegerDPPMellinObstruction
import RiemannResearch.RH.ParetoGibbsTailBasis
import RiemannResearch.RH.ParetoHilbertPhysical
import RiemannResearch.RH.ParetoWeights

/-! # Finite-rank Liouville witnesses for the first physical site

The parity split and the gain estimate formalize the argument in
`RiemannResearch/CENTERED_ORDINATE_RESONANCE_MOMENTS.md`, section
“What one finite rank excludes”. The signed test is evaluated at the physical
integer. The diagonal uses the actual projection onto the first `r` residues.

A right-hand zero would bound every Liouville gain by a constant determined
by its Mellin floor. Existence of gains above every threshold remains open.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization
private theorem row_abs_summable (v : ThresholdHilbert) :
    Summable (fun k => |rowCoefficient v k|) := by
  simpa only [rowCoefficient, abs_mul, abs_of_pos (paretoWeight_pos _)] using
    hilbertGibbsPhysical_abs_summable v

set_option maxHeartbeats 900000 in
/-- The odd physical coefficients beyond site one have total mass equal to minus
the finite projection error. Here physical site `2*j+3` has coordinate `2*(j+1)`. -/
theorem finiteResidual_odd_sum (r : ℕ) (hr : 0 < r) :
    (∑' j : ℕ, rowCoefficient (finiteSiteResidual r) (2 * (j + 1))) =
      -‖finiteSiteResidual r‖ ^ 2 := by
  let q := finiteSiteResidual r
  let b (k : ℕ) : ℝ := if (k + 1) % 2 = 1 then rowCoefficient q k else 0
  have hb : Summable b := (row_abs_summable q).of_norm_bounded (fun k => by
    dsimp only [b]
    split <;> simp [Real.norm_eq_abs])
  have hatom : residueAtom 0 ∈ finiteSpace r := Submodule.subset_span ⟨⟨0, hr⟩, rfl⟩
  have ho := ((finiteSpace r).mem_orthogonal q).mp
    ((finiteSpace r)ᗮ.starProjection_apply_mem (paretoPointHilbert 0)) (residueAtom 0) hatom
  rw [hilbertGibbs_inner_physical] at ho
  have hterm (k : ℕ) : paretoWeight k * (hilbertGibbsPhysical (residueAtom 0) k *
      hilbertGibbsPhysical q k) = b k * (1 / 2) := by
    rw [hilbertGibbsPhysical_eq, residueAtom, normalizedResidueHilbert_sequence]
    rcases (show (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 by omega) with hk | hk
    · simp [ArithmeticCumulative.residueFraction, b, hk]
    · simp [ArithmeticCumulative.residueFraction, b, rowCoefficient, hk]
      ring
  simp_rw [hterm] at ho
  rw [hb.tsum_mul_right] at ho
  have hbe (i : ℕ) : b (2 * i) = rowCoefficient q (2 * i) := by
    simp [b, show (2 * i + 1) % 2 = 1 by omega]
  have hbo (i : ℕ) : b (2 * i + 1) = 0 := by
    simp [b, show (2 * i + 1 + 1) % 2 = 0 by omega]
  have hev : Summable (fun i : ℕ => b (2 * i)) := hb.comp_injective (by
    intro i j h
    change 2 * i = 2 * j at h
    omega)
  have hod : Summable (fun i : ℕ => b (2 * i + 1)) := hb.comp_injective (by
    intro i j h
    change 2 * i + 1 = 2 * j + 1 at h
    omega)
  have he := tsum_even_add_odd hev hod
  simp only [hbe, hbo, tsum_zero, add_zero] at he
  have hs := hev.sum_add_tsum_nat_add 1
  simp only [hbe, Finset.sum_range_one, Nat.mul_zero] at hs
  have h0 : rowCoefficient q 0 = ‖q‖ ^ 2 := finiteResidual_first_coefficient r
  change (∑' j : ℕ, rowCoefficient q (2 * (j + 1))) = -‖q‖ ^ 2
  linarith only [hs, he, ho, h0]

/-- The norm in the nonconstant physical sites, with site one's energy removed exactly. -/
theorem finiteResidual_offsite_energy (r : ℕ) :
    (∑' k : ℕ, (finiteSiteResidual r (k + 1)) ^ 2) =
      ‖finiteSiteResidual r‖ ^ 2 - 2 * (‖finiteSiteResidual r‖ ^ 2) ^ 2 := by
  let q := finiteSiteResidual r
  have hs := (hilbert_coordinate_square_summable q).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, ← hilbert_norm_sq] at hs
  have h0 := rowCoefficient_sq q 0
  rw [show paretoWeight 0 = 1 / 2 by norm_num [paretoWeight],
    show rowCoefficient q 0 = ‖q‖ ^ 2 from finiteResidual_first_coefficient r] at h0
  change (∑' k : ℕ, (q (k + 1)) ^ 2) = ‖q‖ ^ 2 - 2 * (‖q‖ ^ 2) ^ 2
  linarith

private theorem rowCoefficient_sqrt (v : ThresholdHilbert) (k : ℕ) :
    rowCoefficient v k = Real.sqrt (paretoWeight k) * v k := by
  change paretoWeight k * (v k / Real.sqrt (paretoWeight k)) = _
  rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.mpr (paretoWeight_pos k)).ne']
  calc
    _ = (Real.sqrt (paretoWeight k)) ^ 2 * v k := by rw [Real.sq_sqrt (paretoWeight_pos k).le]
    _ = _ := by ring

private theorem signed_sum_sq_le (v : ThresholdHilbert) (s : Finset ℕ)
    (idx : ℕ → ℕ) (u : ℕ → ℝ) (hu : ∀ i, u i ^ 2 ≤ 1) :
    (∑ i ∈ s, rowCoefficient v (idx i) * u i) ^ 2 ≤
      (∑ i ∈ s, paretoWeight (idx i)) * ∑ i ∈ s, (v (idx i)) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (paretoWeight (idx i)))
    (fun i => v (idx i) * u i)
  simp only [mul_pow, Real.sq_sqrt (paretoWeight_pos _).le] at h
  simp only [rowCoefficient_sqrt, mul_assoc]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => (paretoWeight_pos _).le)
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hu i) (sq_nonneg _)).trans_eq
    (mul_one _)

private theorem weight_tail_sum (m : ℕ) :
    (∑' k : ℕ, paretoWeight (k + m)) = 1 / ((m : ℝ) + 1) := by
  have h := paretoWeight_hasSum.summable.sum_add_tsum_nat_add m
  rw [paretoWeight_partial_sum, paretoWeight_tsum] at h
  linarith

private theorem weight_odd_le (n : ℕ) :
    paretoWeight (2 * (n + 1)) ≤ paretoWeight n / 4 := by
  unfold paretoWeight
  push_cast
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem odd_range_mass (m L : ℕ) :
    (∑ i ∈ Finset.range L, paretoWeight (2 * ((i + m) + 1))) ≤ 1 / (4 * ((m : ℝ) + 1)) := by
  have hs := (summable_nat_add_iff m).mpr paretoWeight_hasSum.summable
  calc
    _ ≤ ∑ i ∈ Finset.range L, paretoWeight (i + m) / 4 :=
      Finset.sum_le_sum fun i _ => weight_odd_le (i + m)
    _ = (∑ i ∈ Finset.range L, paretoWeight (i + m)) / 4 := by rw [Finset.sum_div]
    _ ≤ (∑' i : ℕ, paretoWeight (i + m)) / 4 :=
      div_le_div_of_nonneg_right (hs.sum_le_tsum _ (fun i _ => (paretoWeight_pos _).le)) (by norm_num)
    _ = _ := by rw [weight_tail_sum, div_div, mul_comm ((m : ℝ) + 1) 4]

private theorem odd_tail_sq_le (r m : ℕ) :
    (∑' i : ℕ, rowCoefficient (finiteSiteResidual r) (2 * ((i + m) + 1))) ^ 2 ≤
      (‖finiteSiteResidual r‖ ^ 2 - 2 * (‖finiteSiteResidual r‖ ^ 2) ^ 2) / (4 * ((m : ℝ) + 1)) := by
  let q := finiteSiteResidual r
  let idx (i : ℕ) := 2 * ((i + m) + 1)
  let g (i : ℕ) := 2 * (i + m) + 1
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have hidx (i : ℕ) : idx i = g i + 1 := by dsimp [g, idx]; omega
  have hsum : Summable (fun i => rowCoefficient q (idx i)) :=
    (row_abs_summable q).of_abs.comp_injective (by intro i j h; dsimp [idx] at h; omega)
  have hlim := hsum.hasSum.tendsto_sum_nat.pow 2
  apply le_of_tendsto' hlim
  intro L
  have he := (summable_nat_add_iff 1).mpr (hilbert_coordinate_square_summable q)
  have hE : (∑ i ∈ Finset.range L, (q (idx i)) ^ 2) ≤ ‖q‖ ^ 2 - 2 * (‖q‖ ^ 2) ^ 2 := by
    calc
      _ = ∑ k ∈ (Finset.range L).image g, (q (k + 1)) ^ 2 := by
        rw [Finset.sum_image hg.injOn]
        simp only [hidx]
      _ ≤ ∑' k : ℕ, (q (k + 1)) ^ 2 := he.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      _ = _ := finiteResidual_offsite_energy r
  have hc := signed_sum_sq_le q (Finset.range L) idx (fun _ => 1) (by simp)
  simp only [mul_one] at hc
  exact hc.trans ((mul_le_mul (odd_range_mass m L) hE
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq (by ring))

/-- Signed coefficients at the odd physical sites from three through `2*m+1`. -/
def finiteOddHead (r m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, rowCoefficient (finiteSiteResidual r) (2 * (i + 1))

/-- Splitting the parity identity keeps the signed tail, for any physical cutoff. -/
theorem finiteResidual_odd_split (r m : ℕ) (hr : 0 < r) :
    finiteOddHead r m + (∑' i : ℕ, rowCoefficient (finiteSiteResidual r) (2 * ((i + m) + 1))) =
      -‖finiteSiteResidual r‖ ^ 2 := by
  have hs : Summable (fun i : ℕ => rowCoefficient (finiteSiteResidual r) (2 * (i + 1))) :=
    (row_abs_summable _).of_abs.comp_injective (by
      intro i j h
      change 2 * (i + 1) = 2 * (j + 1) at h
      omega)
  exact (hs.sum_add_tsum_nat_add m).trans (finiteResidual_odd_sum r hr)

/-- A finite signed odd head approximates minus the full projection error.
The remainder is controlled by the exact energy outside site one. -/
theorem finiteResidual_odd_head_error (r m : ℕ) (hr : 0 < r) :
    4 * ((m : ℝ) + 1) * (‖finiteSiteResidual r‖ ^ 2 + finiteOddHead r m) ^ 2 ≤
      ‖finiteSiteResidual r‖ ^ 2 - 2 * (‖finiteSiteResidual r‖ ^ 2) ^ 2 := by
  let R := ∑' i : ℕ, rowCoefficient (finiteSiteResidual r) (2 * ((i + m) + 1))
  have hsplit : finiteOddHead r m + R = -‖finiteSiteResidual r‖ ^ 2 :=
    finiteResidual_odd_split r m hr
  have hrel : ‖finiteSiteResidual r‖ ^ 2 + finiteOddHead r m = -R := by linarith only [hsplit]
  rw [hrel, neg_sq, mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (odd_tail_sq_le r m)

private theorem odd_head_sq_le (r m : ℕ) (hm : 2 * m ≤ r) :
    (∑ j ∈ Finset.range m, rowCoefficient (finiteSiteResidual r) (2 * (j + 1))) ^ 2 ≤
      (m : ℝ) * (2 * finiteGramDiagonal r r) := by
  let q := finiteSiteResidual r
  let g (i : ℕ) := 2 * i + 1
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have hidx (i : ℕ) : 2 * (i + 1) = g i + 1 := by dsimp [g]; omega
  have hsub : (Finset.range m).image g ⊆ Finset.range r := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    dsimp [g]
    have := Finset.mem_range.mp hi
    omega
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1 : ℝ))
    (fun j => rowCoefficient q (2 * (j + 1)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ = ∑ k ∈ (Finset.range m).image g, rowCoefficient q (k + 1) ^ 2 := by
      rw [Finset.sum_image hg.injOn]
      simp only [hidx]
    _ ≤ ∑ k ∈ Finset.range r, rowCoefficient q (k + 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = _ := by unfold finiteGramDiagonal; ring

/-- Signed value at physical sites two through `r+1`; the test uses physical integers. -/
def signedHeadValue (r : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range r, residualMarkCoefficient r i * u (i + 2)

/-- Squared signed value divided by the nonconstant Fourier diagonal. This is zero
when the diagonal vanishes, as is the signed value itself. -/
def signedHeadGain (r : ℕ) (u : ℕ → ℝ) : ℝ :=
  signedHeadValue r u ^ 2 / finiteGramDiagonal r r

/-- Gain of the completely multiplicative prime phase `z_p = -1`. -/
def liouvilleHeadGain (r : ℕ) : ℝ :=
  signedHeadGain r (fun n => (ArithmeticFunction.liouville n : ℝ))

private theorem diagonal_nonneg (r : ℕ) : 0 ≤ finiteGramDiagonal r r := by
  unfold finiteGramDiagonal
  positivity

private theorem twice_diagonal (r : ℕ) :
    2 * finiteGramDiagonal r r = ∑ i ∈ Finset.range r, residualMarkCoefficient r i ^ 2 := by
  unfold finiteGramDiagonal residualMarkCoefficient
  ring

private theorem head_value_cauchy (r : ℕ) (u : ℕ → ℝ) :
    signedHeadValue r u ^ 2 ≤
      (2 * finiteGramDiagonal r r) * ∑ i ∈ Finset.range r, u (i + 2) ^ 2 := by
  rw [twice_diagonal]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (residualMarkCoefficient r) (fun i => u (i + 2))

/-- The signed square is recovered exactly, including the zero-diagonal case. -/
theorem signedHeadGain_mul_diagonal (r : ℕ) (u : ℕ → ℝ) :
    signedHeadGain r u * finiteGramDiagonal r r = signedHeadValue r u ^ 2 := by
  by_cases hd : finiteGramDiagonal r r = 0
  · have hc := head_value_cauchy r u
    rw [hd, mul_zero, zero_mul] at hc
    rw [hd, mul_zero]
    exact (le_antisymm hc (sq_nonneg _)).symm
  exact div_mul_cancel₀ _ hd

theorem signedHeadGain_le_twice_rank (r : ℕ) (u : ℕ → ℝ) (hu : ∀ n, u n ^ 2 ≤ 1) :
    signedHeadGain r u ≤ 2 * (r : ℝ) := by
  rcases (diagonal_nonneg r).eq_or_lt with hz | hp
  · simp [signedHeadGain, ← hz]
  have hs : (∑ i ∈ Finset.range r, u (i + 2) ^ 2) ≤ (r : ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.range r) (fun i _ => hu (i + 2)))
  apply (div_le_iff₀ hp).mpr
  exact (head_value_cauchy r u).trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
    (by ring))

private theorem gain_times_energy_le (r : ℕ) (u : ℕ → ℝ) (hu : ∀ n, u n ^ 2 ≤ 1) :
    2 * (signedHeadGain r u * finiteGramDiagonal r r) ≤
      ‖finiteSiteResidual r‖ ^ 2 - 2 * (‖finiteSiteResidual r‖ ^ 2) ^ 2 := by
  let q := finiteSiteResidual r
  have hw := ((summable_nat_add_iff 1).mpr paretoWeight_hasSum.summable).sum_le_tsum
    (Finset.range r) (fun i _ => (paretoWeight_pos _).le)
  rw [weight_tail_sum] at hw
  norm_num at hw
  have he := ((summable_nat_add_iff 1).mpr (hilbert_coordinate_square_summable q)).sum_le_tsum
    (Finset.range r) (fun i _ => sq_nonneg _)
  have ht : (∑' i : ℕ, (q (i + 1)) ^ 2) = ‖q‖ ^ 2 - 2 * (‖q‖ ^ 2) ^ 2 :=
    finiteResidual_offsite_energy r
  rw [ht] at he
  have hc := signed_sum_sq_le q (Finset.range r) (fun i => i + 1) (fun i => u (i + 2))
    (fun i => hu (i + 2))
  have hh := hc.trans (mul_le_mul hw he (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by norm_num))
  rw [signedHeadGain_mul_diagonal]
  change 2 * (∑ i ∈ Finset.range r, rowCoefficient q (i + 1) * u (i + 2)) ^ 2 ≤ _
  linarith only [hh]

private theorem liouville_sq_le_one (n : ℕ) : (ArithmeticFunction.liouville n : ℝ) ^ 2 ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [ArithmeticFunction.liouville_apply hn]
  push_cast
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem vacancy_eq_twice_finiteResidual (r : ℕ) :
    IntegerDPP.vacancy r = 2 * ‖finiteSiteResidual r‖ ^ 2 := by
  rw [IntegerDPP.vacancy_eq_projection_residual, finiteSiteResidual,
    Submodule.starProjection_orthogonal_val]

/-- A single bounded real test controls the full squared projection error at the
same rank. The bound also covers rank zero and a vanishing diagonal. -/
theorem finiteResidual_sq_le_signedHeadGain (r : ℕ) (u : ℕ → ℝ) (hu : ∀ n, u n ^ 2 ≤ 1) :
    ‖finiteSiteResidual r‖ ^ 2 ≤ 2 / (4 + Real.sqrt (signedHeadGain r u)) := by
  let q := finiteSiteResidual r
  let δ := ‖q‖ ^ 2
  let D := finiteGramDiagonal r r
  let H := signedHeadGain r u
  let E := δ - 2 * δ ^ 2
  let X := Real.sqrt H
  change δ ≤ 2 / (4 + X)
  have hδ : 0 < δ := by
    have h := IntegerDPP.vacancy_pos r
    rw [vacancy_eq_twice_finiteResidual] at h
    change 0 < 2 * δ at h
    linarith
  have hD : 0 ≤ D := diagonal_nonneg r
  have hH : 0 ≤ H := div_nonneg (sq_nonneg _) hD
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hXX : X ^ 2 = H := Real.sq_sqrt hH
  have hRank : H ≤ 2 * (r : ℝ) := signedHeadGain_le_twice_rank r u hu
  rcases hH.eq_or_lt with heq | hpos
  · have h := IntegerDPP.vacancy_le_one r
    rw [vacancy_eq_twice_finiteResidual] at h
    change 2 * δ ≤ 1 at h
    dsimp only [X]
    rw [← heq, Real.sqrt_zero, add_zero]
    linarith
  have hr : 0 < r := by
    by_contra! h
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.cast_zero, mul_zero] at hRank
    exact hpos.not_ge hRank
  have hXr : X < (r : ℝ) + 1 := by
    by_contra! h
    have hs := pow_le_pow_left₀ (show 0 ≤ (r : ℝ) + 1 by positivity) h 2
    nlinarith only [hXX, hs, hRank, sq_nonneg (r : ℝ)]
  let m := ⌊X / 2⌋₊
  have hml : 2 * (m : ℝ) ≤ X := by
    have h : (m : ℝ) ≤ X / 2 := Nat.floor_le (by positivity)
    linarith
  have hmu : X ≤ 2 * ((m : ℝ) + 1) := by
    have h : X / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hmr : 2 * m ≤ r := by
    have h : (2 : ℝ) * (m : ℝ) < (r : ℝ) + 1 := hml.trans_lt hXr
    have h' : 2 * m < r + 1 := by exact_mod_cast h
    omega
  let B := finiteOddHead r m
  let R := ∑' i : ℕ, rowCoefficient q (2 * ((i + m) + 1))
  have hsplit : B + R = -δ := finiteResidual_odd_split r m hr
  have hB : B ^ 2 ≤ (m : ℝ) * (2 * D) := odd_head_sq_le r m hmr
  have hR : R ^ 2 * (4 * ((m : ℝ) + 1)) ≤ E :=
    (le_div_iff₀ (by positivity)).mp (odd_tail_sq_le r m)
  have hHD : 2 * (H * D) ≤ E := gain_times_energy_le r u hu
  have hBX : 2 * B ^ 2 * X ≤ E := by
    calc
      _ ≤ 2 * ((m : ℝ) * (2 * D)) * X := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB (by norm_num)) hX
      _ ≤ 2 * (X ^ 2 * D) := by
        nlinarith only [mul_le_mul_of_nonneg_right hml (mul_nonneg hD hX)]
      _ ≤ E := by rw [hXX]; exact hHD
  have hRX : 2 * R ^ 2 * X ≤ E := by
    nlinarith only [mul_le_mul_of_nonneg_right hmu (sq_nonneg R), hR]
  have hsq : δ ^ 2 = (B + R) ^ 2 := by rw [hsplit, neg_sq]
  have hcollect : δ ^ 2 * X ≤ 2 * E := by
    rw [hsq]
    nlinarith only [hBX, hRX, mul_nonneg (sq_nonneg (B - R)) hX]
  apply (le_div_iff₀ (show 0 < 4 + X by positivity)).mpr
  apply le_of_mul_le_mul_left (a := δ) _ hδ
  dsimp only [E] at hcollect
  nlinarith only [hcollect]

/-- The handoff's finite Liouville bound in physical normalization. -/
theorem finiteResidual_sq_le_liouvilleHeadGain (r : ℕ) :
    ‖finiteSiteResidual r‖ ^ 2 ≤ 2 / (4 + Real.sqrt (liouvilleHeadGain r)) :=
  finiteResidual_sq_le_signedHeadGain r _ liouville_sq_le_one

/-- One direct projection certificate excludes this candidate zero. The repository's
integer-DPP vacancy is twice the squared physical first-site error. -/
theorem zeta_ne_zero_of_finiteResidual_lt (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1)
    (r : ℕ) (hr : ‖finiteSiteResidual r‖ ^ 2 < IntegerDPP.mellinVacancyFloor s / 2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h := IntegerDPP.mellinVacancyFloor_le_vacancy s hs hs1 hz r
  rw [vacancy_eq_twice_finiteResidual] at h
  linarith only [h, hr]

/-- RH is equivalent to finding one direct projection witness for every point in
the open right half-strip. Under RH, norm convergence gives a witness at each point. -/
theorem rh_iff_finiteResidual_mellin_witness :
    RiemannHypothesis ↔ ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 →
      ∃ r : ℕ, ‖finiteSiteResidual r‖ ^ 2 < IntegerDPP.mellinVacancyFloor s / 2 := by
  constructor
  · intro h s hs _
    have ht : Tendsto (fun r => ‖finiteSiteResidual r‖ ^ 2) atTop (𝓝 0) := by
      simpa only [firstSiteResidual_zero_iff.mpr h, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (finiteSiteResidual_tendsto.norm.pow 2)
    exact (ht.eventually_lt_const (div_pos (IntegerDPP.mellinVacancyFloor_pos s hs)
      (by norm_num : (0 : ℝ) < 2))).exists
  · intro hw
    by_contra hn
    obtain ⟨s, hz, hs, hs1⟩ := RiemannResearch.RH.exists_right_zero_of_not_RH hn
    obtain ⟨r, hr⟩ := hw s hs hs1
    exact zeta_ne_zero_of_finiteResidual_lt s hs (by intro e; simp [e] at hs1) r hr hz

/-- The eleven-residue rational trial at rank 59 gives an explicit zero-free test. -/
theorem zeta_ne_zero_of_rank59_certificate (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1)
    (hw : 1 / 25 < IntegerDPP.mellinVacancyFloor s / 2) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_finiteResidual_lt s hs hs1 59
    ((FirstSiteTrials.residual_norm_bound (r := 59) (by decide)).trans_lt hw)

/-- A Liouville witness whose error bound is below the Mellin floor excludes the specified location. -/
theorem zeta_ne_zero_of_liouvilleHeadGain (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1)
    (r : ℕ) (hr : 2 / (4 + Real.sqrt (liouvilleHeadGain r)) < IntegerDPP.mellinVacancyFloor s / 2) :
    riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_finiteResidual_lt s hs hs1 r ((finiteResidual_sq_le_liouvilleHeadGain r).trans_lt hr)

/-- Exact squared-gain threshold for a physical error target up to one half. -/
theorem liouvilleHeadGain_witness_iff (r : ℕ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2) :
    2 / (4 + Real.sqrt (liouvilleHeadGain r)) < d ↔
      (2 / d - 4) ^ 2 < liouvilleHeadGain r := by
  have hx : 0 ≤ 2 / d - 4 := sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by linarith only [hd']))
  rw [← Real.lt_sqrt hx, div_lt_iff₀ (show 0 < 4 + Real.sqrt (liouvilleHeadGain r) by positivity)]
  constructor
  · intro h
    apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ hd).mpr
    nlinarith only [h]
  · intro h
    have h1 : 2 / d < Real.sqrt (liouvilleHeadGain r) + 4 := by linarith only [h]
    have h2 := (div_lt_iff₀ hd).mp h1
    nlinarith only [h2]

/-- A certified rank must itself exceed half of the squared-gain threshold. -/
theorem rank_lower_of_liouville_witness (r : ℕ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hw : 2 / (4 + Real.sqrt (liouvilleHeadGain r)) < d) :
    (2 / d - 4) ^ 2 < 2 * (r : ℝ) :=
  ((liouvilleHeadGain_witness_iff r hd hd').mp hw).trans_le
    (signedHeadGain_le_twice_rank r _ liouville_sq_le_one)

/-- A single right-hand zero would impose one explicit ceiling on the entire
sequence of Liouville gains. -/
theorem liouvilleHeadGain_le_of_right_zero (s : ℂ) (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s = 0) (r : ℕ) :
    liouvilleHeadGain r ≤ (2 / (IntegerDPP.mellinVacancyFloor s / 2) - 4) ^ 2 := by
  let d := IntegerDPP.mellinVacancyFloor s / 2
  have hd : 0 < d := div_pos (IntegerDPP.mellinVacancyFloor_pos s hs) (by norm_num)
  have hfloor := (IntegerDPP.mellinVacancyFloor_le_vacancy s hs hs1 hz 0).trans
    (IntegerDPP.vacancy_le_one 0)
  have hd' : d ≤ 1 / 2 := by dsimp only [d]; linarith only [hfloor]
  apply le_of_not_gt
  intro hg
  exact zeta_ne_zero_of_liouvilleHeadGain s hs hs1 r
    ((liouvilleHeadGain_witness_iff r hd hd').mpr hg) hz

/-- The rank witness can depend on the hypothetical right-hand zero. -/
theorem rh_of_liouvilleHeadGain_witness
    (hw : ∀ s : ℂ, riemannZeta s = 0 → (1 / 2 : ℝ) < s.re → s.re < 1 →
      ∃ r : ℕ, 2 / (4 + Real.sqrt (liouvilleHeadGain r)) < IntegerDPP.mellinVacancyFloor s / 2) :
    RiemannHypothesis := by
  by_contra hn
  obtain ⟨s, hz, hs, hs1⟩ := RiemannResearch.RH.exists_right_zero_of_not_RH hn
  obtain ⟨r, hr⟩ := hw s hz hs hs1
  exact zeta_ne_zero_of_liouvilleHeadGain s hs (by intro e; simp [e] at hs1) r hr hz

/-- Unboundedness of the actual Liouville gains supplies all candidate-dependent witnesses. -/
theorem rh_of_unbounded_liouvilleHeadGain
    (hu : ∀ C : ℝ, ∃ r : ℕ, C < liouvilleHeadGain r) : RiemannHypothesis := by
  by_contra hn
  obtain ⟨s, hz, hs, hs1⟩ := RiemannResearch.RH.exists_right_zero_of_not_RH hn
  obtain ⟨r, hr⟩ := hu ((2 / (IntegerDPP.mellinVacancyFloor s / 2) - 4) ^ 2)
  exact (liouvilleHeadGain_le_of_right_zero s hs (by intro e; simp [e] at hs1) hz r).not_gt hr

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.finiteResidual_sq_le_signedHeadGain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteResidual_sq_le_signedHeadGain

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_of_unbounded_liouvilleHeadGain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_unbounded_liouvilleHeadGain

end RiemannResearch.RH.Pareto.OrdinateCosine
