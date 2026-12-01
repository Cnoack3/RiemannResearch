/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparseMiddleDivisorEnergy
import RiemannResearch.Analysis.DyadicInversePointwise
import RiemannResearch.Analysis.MiddleBlockFourier
import RiemannResearch.Analysis.MiddleShiftMoment

/-!
# Sparse middle blocks of the actual tapered Dirichlet inverse
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.InghamInverse
open DirichletMeanSquare

private theorem tapered_divisor_fourth_budget {plateauExponent ε : ℝ}
    (hPlateau : 0 < plateauExponent) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ) (D d : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → 0 < d → ⌊S ^ plateauExponent⌋₊ ≤ D →
      (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w n = 1) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ k ∈ P, k ≠ 0 ∧ ((d * k : ℕ) : ℝ) ≤ S) →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      Real.sqrt (∫ t in 2*S/3..3*S, ‖riemannZeta ((1/2 : ℂ) + Complex.I * t) *
        tailPartial m (1/2) 0 D t‖ ^ 4) *
        (Real.sqrt 55 * ∑ k ∈ P, (k.divisors.card : ℝ) * ‖q (d*k)‖ ^ 2) ≤
        C * D * S ^ (1/2 + ε) * P.card := by
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Cq, hCq, hq⟩ := tapered_detector_inverse_subpower_of_pos plateauExponent δ hPlateau hδ
  obtain ⟨Cd, hCd, htau⟩ := divisor_count_subpower δ hδ
  obtain ⟨K, hK, hfourth⟩ := short_mollifier_fourth_sqrt_le
  let cL : ℝ := (3 : ℝ) ^ δ / δ
  have hcL : 0 < cL := by dsimp [cL]; positivity
  refine ⟨K * cL ^ 2 * Real.sqrt 55 * (Cd * Cq ^ 2), by positivity, ?_⟩
  intro S D d w hD hw1 P hS hd hXD hflat hw hP
  let m := taperedMobiusMollifier D w
  let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
  let W (t : ℝ) := riemannZeta ((1 / 2 : ℂ) + Complex.I * t) * tailPartial m (1 / 2) 0 D t
  have hs : 0 < S := by linarith
  have hsquare : (S ^ δ) ^ 2 = S ^ (2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    ring
  have hlog : Real.log (3 * S) ≤ cL * S ^ δ := by
    have h := Real.log_le_rpow_div (show 0 ≤ 3 * S by positivity) hδ
    rw [Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) hs.le] at h
    simpa only [cL, div_eq_mul_inv, mul_right_comm] using h
  have hlog2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 3 * S)) hlog 2
  rw [mul_pow, hsquare] at hlog2
  have each (k : ℕ) (hk : k ∈ P) :
      (k.divisors.card : ℝ) * ‖q (d * k)‖ ^ 2 ≤ (Cd * Cq ^ 2) * S ^ (3 * δ) := by
    have hdpos : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
    have hks : (k : ℝ) ≤ S :=
      (show (k : ℝ) ≤ ((d * k : ℕ) : ℝ) by
        push_cast
        nlinarith only [mul_nonneg (sub_nonneg.mpr hdpos) (Nat.cast_nonneg k)]).trans (hP k hk).2
    have ht : (k.divisors.card : ℝ) ≤ Cd * S ^ δ :=
      (htau k (hP k hk).1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hks hδ.le) hCd.le)
    have hv : ‖q (d * k)‖ ≤ Cq * S ^ δ :=
      (hq S D (d * k) w hD hw1 hS hXD hflat hw
        (Nat.mul_ne_zero hd.ne' (hP k hk).1) (hP k hk).2).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (hP k hk).2 hδ.le) hCq.le)
    calc
      _ ≤ (Cd * S ^ δ) * (Cq * S ^ δ) ^ 2 :=
        mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_pow, hsquare, mul_mul_mul_comm, ← Real.rpow_add hs]
        congr 2
        ring
  have henergy : (∑ k ∈ P, (k.divisors.card : ℝ) * ‖q (d * k)‖ ^ 2) ≤
      (P.card : ℝ) * ((Cd * Cq ^ 2) * S ^ (3 * δ)) := by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ each
  have hroot := hfourth S D m hS (fun n _ _ => taper_norm_le_one D hw n)
  have hroot' : Real.sqrt (∫ t in 2 * S / 3..3 * S, ‖W t‖ ^ 4) ≤
      K * D * Real.sqrt S * (cL ^ 2 * S ^ (2 * δ)) :=
    hroot.trans (mul_le_mul_of_nonneg_left hlog2 (by positivity))
  have hpows : Real.sqrt S * S ^ (2 * δ) * S ^ (3 * δ) = S ^ (1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    dsimp [δ]
    ring
  calc
    _ ≤ (K * D * Real.sqrt S * (cL ^ 2 * S ^ (2 * δ))) *
        (Real.sqrt 55 * ((P.card : ℝ) * ((Cd * Cq ^ 2) * S ^ (3 * δ)))) := by
      exact mul_le_mul hroot' (mul_le_mul_of_nonneg_left henergy (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg D)) (Real.sqrt_nonneg _))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.le _)))
    _ = _ := by rw [← hpows]; ring

/-- A normalized flat taper at a fixed positive exponent gives a uniform sparse
estimate on original indices `d*k`. When the divided indices are at least
`sqrt S`, extracting the common Dirichlet monomial saves the factor `1/d`. -/
theorem actual_tapered_dilated_middle_second {plateauExponent ε : ℝ}
    (hPlateau : 0 < plateauExponent) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ) (D d : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → 0 < d → ⌊S ^ plateauExponent⌋₊ ≤ D →
      (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w n = 1) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ k ∈ P, Real.sqrt S ≤ (k : ℝ) ∧ ((d * k : ℕ) : ℝ) ≤ S) →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t * selectedCriticalPolynomial (P.image (d * ·)) q t‖ ^ 2) ≤
        C * D * S ^ (1 / 2 + ε) * P.card / d := by
  obtain ⟨C, hC, budget⟩ := tapered_divisor_fourth_budget hPlateau hε
  refine ⟨C, hC, ?_⟩
  intro S D d w hD hw1 P hS hd hXD hflat hw hP
  let m := taperedMobiusMollifier D w
  let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
  let W (t : ℝ) := riemannZeta ((1 / 2 : ℂ) + Complex.I * t) * tailPartial m (1 / 2) 0 D t
  have hW : Continuous W :=
    InghamMollifier.continuous_critical_zeta.mul (continuous_tailPartial _ _ _ _)
  have hs : 0 < S := by linarith
  have hp (k : ℕ) (hk : k ∈ P) : k ≠ 0 := by
    have : 0 < (k : ℝ) := (Real.sqrt_pos.mpr hs).trans_le (hP k hk).1
    exact_mod_cast this.ne'
  have hprod (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) : S ≤ (i : ℝ) * (j : ℝ) := by
    calc
      S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hs.le).symm
      _ ≤ _ := mul_le_mul (hP i hi).1 (hP j hj).1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have H := budget S D d w hD hw1 P hS hd hXD hflat hw (fun k hk => ⟨hp k hk, (hP k hk).2⟩)
  calc
    _ ≤ (d : ℝ)⁻¹ * (Real.sqrt (∫ t in 2*S/3..3*S, ‖W t‖ ^ 4) *
        (Real.sqrt 55 * ∑ k ∈ P, (k.divisors.card : ℝ) * ‖q (d*k)‖ ^ 2)) :=
      dilated_middle_second_of_fourth W hW P q hs hd hp hprod
    _ ≤ (d : ℝ)⁻¹ * (C * D * S ^ (1/2 + ε) * P.card) :=
      mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (Nat.cast_nonneg d))
    _ = _ := by ring

/-- All terms of the actual mixed second moment on a residue class. The effective
spacing `g` is at most the modulus and all products of selected indices are at least
`S*g`. The bound is uniform in the residue, modulus, and choice of subset. -/
theorem actual_tapered_residue_middle_second {plateauExponent ε : ℝ}
    (hPlateau : 0 < plateauExponent) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S g : ℝ) (D h r : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → 0 < g → g ≤ h → ⌊S ^ plateauExponent⌋₊ ≤ D →
      (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w n = 1) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ n ∈ P, (n : ℝ) ≤ S ∧ n ≡ r [MOD h]) →
      (∀ i ∈ P, ∀ j ∈ P, S*g ≤ (i : ℝ)*(j : ℝ)) →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      (∫ t in 2*S/3..3*S, ‖riemannZeta ((1/2 : ℂ) + Complex.I * t) *
        tailPartial m (1/2) 0 D t * selectedCriticalPolynomial P q t‖ ^ 2) ≤
        C * D * S ^ (1/2 + ε) / Real.sqrt g * P.card := by
  obtain ⟨C, hC, budget⟩ := tapered_divisor_fourth_budget hPlateau hε
  refine ⟨C, hC, ?_⟩
  intro S g D h r w hD hw1 P hS hg hgh hXD hflat hw hP hprod
  let m := taperedMobiusMollifier D w
  let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
  let W (t : ℝ) := riemannZeta ((1/2 : ℂ) + Complex.I * t) * tailPartial m (1/2) 0 D t
  let Q := selectedCriticalPolynomial P q
  let E := ∑ n ∈ P, (n.divisors.card : ℝ) * ‖q n‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun n _ => by positivity
  have hW : Continuous W :=
    InghamMollifier.continuous_critical_zeta.mul (continuous_tailPartial _ _ _ _)
  have hQ : Continuous Q := selectedCriticalPolynomial_continuous _ _
  have hfour := selected_fourth_of_residue_class P q hS hg hgh (fun n hn => (hP n hn).2) hprod
  have hroot : Real.sqrt (∫ t in 2*S/3..3*S, ‖Q t‖ ^ 4) ≤ Real.sqrt 55 / Real.sqrt g * E := by
    simpa only [Real.sqrt_mul (show 0 ≤ 55/g by positivity),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 55),
      Real.sqrt_sq hE, E, Q] using Real.sqrt_le_sqrt hfour
  have hp (n : ℕ) (hn : n ∈ P) : n ≠ 0 := by
    intro he
    have H := hprod n hn n hn
    rw [he, Nat.cast_zero, zero_mul] at H
    exact (mul_pos (by linarith : 0 < S) hg).not_ge H
  have H := budget S D 1 w hD hw1 P hS (by decide) hXD hflat hw
    (fun n hn => ⟨hp n hn, by simpa using (hP n hn).1⟩)
  simp only [one_mul] at H
  have hcs := intervalIntegral.integral_norm_mul_le_sqrt (hW.pow 2) (hQ.pow 2)
    (show 2*S/3 ≤ 3*S by linarith)
  have four (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  change (∫ t in 2*S/3..3*S, ‖W t ^ 2‖ * ‖Q t ^ 2‖) ≤
    Real.sqrt (∫ t in 2*S/3..3*S, ‖W t ^ 2‖ ^ 2) *
    Real.sqrt (∫ t in 2*S/3..3*S, ‖Q t ^ 2‖ ^ 2) at hcs
  simp only [norm_pow, four] at hcs
  change (∫ t in 2*S/3..3*S, ‖W t * Q t‖ ^ 2) ≤ _
  simp only [norm_mul, mul_pow]
  calc
    _ ≤ _ := hcs.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))
    _ = (Real.sqrt (∫ t in 2*S/3..3*S, ‖W t‖ ^ 4) * (Real.sqrt 55 * E)) / Real.sqrt g := by ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right H (Real.sqrt_nonneg _)

/-- The same residue-class saving holds for the signed sum between distinct
packets, uniformly over every partition of the selected original indices. -/
theorem actual_tapered_residue_cross_packets {plateauExponent ε : ℝ}
    (hPlateau : 0 < plateauExponent) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S g : ℝ) (D h r : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ) (label : ℕ → ℕ),
      1 ≤ S → 0 < g → g ≤ h → ⌊S ^ plateauExponent⌋₊ ≤ D →
      (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w n = 1) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ n ∈ P, (n : ℝ) ≤ S ∧ n ≡ r [MOD h]) →
      (∀ i ∈ P, ∀ j ∈ P, S*g ≤ (i : ℝ)*(j : ℝ)) →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      |MiddleInverse.maskedPairSum P (fun i j => !(decide (label i = label j)))
        (MiddleInverse.pairEntry (criticalMollifierWeight m D) (tailTerm q (1/2)) (2*S/3) (3*S))| ≤
        C * D * S ^ (1/2 + ε) / Real.sqrt g * P.card := by
  obtain ⟨C, hC, moment⟩ := actual_tapered_residue_middle_second hPlateau hε
  refine ⟨C, hC, ?_⟩
  intro S g D h r w hD hw1 P label hS hg hgh hXD hflat hw hP hprod
  let m := taperedMobiusMollifier D w
  let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
  let W := criticalMollifierWeight m D
  let term := tailTerm q (1/2)
  have ht (i : ℕ) : Continuous (term i) := by unfold term tailTerm ZeroOrdinate.phase; fun_prop
  apply MiddleInverse.abs_cross_packet_sum_le_of_subset_budget
  intro b hb
  rw [← MiddleInverse.integral_square_eq_pair_sum b W term _ _
    (continuous_criticalMollifierWeight _ _) ht]
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall (by linarith)
      (fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · have H := moment S g D h r w hD hw1 b hS hg hgh hXD hflat hw (fun n hn => hP n (hb hn))
        (fun i hi j hj => hprod i (hb hi) j (hb hj))
    simpa only [m, q, W, criticalMollifierWeight, term, selectedCriticalPolynomial,
      norm_mul, mul_pow, mul_assoc] using H

/-- At the detector's numerical scales, one residue class can carry up to
`S^0.528` selected middle coefficients with a sublinear joint moment. -/
theorem actual_tapered_middle_residue_power_saving {plateauExponent : ℝ}
    (hPlateau : 0 < plateauExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ) (D h r : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → (D : ℝ) ≤ S ^ (1/1000 : ℝ) → S ^ (6/100 : ℝ) ≤ h →
      ⌊S ^ plateauExponent⌋₊ ≤ D →
      (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w n = 1) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ n ∈ P, S ^ (53/100 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ S ∧ n ≡ r [MOD h]) →
      (P.card : ℝ) ≤ S ^ (528/1000 : ℝ) →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      (∫ t in 2*S/3..3*S, ‖riemannZeta ((1/2 : ℂ) + Complex.I * t) *
        tailPartial m (1/2) 0 D t * selectedCriticalPolynomial P q t‖ ^ 2) ≤
        C * S ^ (9994/10000 : ℝ) := by
  obtain ⟨C, hC, moment⟩ :=
    actual_tapered_residue_middle_second hPlateau (ε := 4/10000) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro S D h r w hD hw1 P hS hDS hgh hXD hflat hw hP hc
  have hs : 0 < S := by linarith
  have hprod (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) :
      S * S ^ (6/100 : ℝ) ≤ (i : ℝ) * (j : ℝ) := by
    calc
      S * S ^ (6/100 : ℝ) = S ^ (53/100 : ℝ) * S ^ (53/100 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one S]
        rw [← Real.rpow_add hs, ← Real.rpow_add hs]
        norm_num
      _ ≤ _ := mul_le_mul (hP i hi).1 (hP j hj).1 (by positivity) (Nat.cast_nonneg _)
  have H := moment S (S ^ (6/100 : ℝ)) D h r w hD hw1 P hS (by positivity) hgh hXD hflat hw
    (fun i hi => (hP i hi).2) hprod
  refine H.trans ?_
  calc
    _ ≤ C * S ^ (1/1000 : ℝ) * S ^ (1/2 + 4/10000 : ℝ) / Real.sqrt (S ^ (6/100 : ℝ)) *
        S ^ (528/1000 : ℝ) := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      simp only [mul_assoc, ← Real.rpow_add hs]
      norm_num

/-- A power saving for any S^κ selected middle coefficients with κ<0.4984 of the actual
short tapered detector inverse, for each fixed positive taper plateau exponent. -/
theorem actual_tapered_sparse_middle_second {plateauExponent κ : ℝ} (hPlateau : 0 < plateauExponent) (hκ : κ < 4984 / 10000) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℝ) (D : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → (D : ℝ) ≤ S ^ (1 / 1000 : ℝ) →
      ⌊S ^ plateauExponent⌋₊ ≤ D → (∀ n ≤ ⌊S ^ plateauExponent⌋₊, w n = 1) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ n ∈ P, ⌊S ^ (53 / 100 : ℝ)⌋₊ < n ∧ (n : ℝ) ≤ S) →
      (P.card : ℝ) ≤ S ^ κ →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t * selectedCriticalPolynomial P q t‖ ^ 2) ≤
        K * S ^ (9994 / 10000 : ℝ) := by
  let ε : ℝ := 4984 / 10000 - κ
  have hε : 0 < ε := sub_pos.mpr hκ
  obtain ⟨C, hC, bound⟩ := actual_tapered_dilated_middle_second hPlateau hε
  refine ⟨C, hC.le, ?_⟩
  intro S D w hD hw1 P hS hDS hXD hflat hw hP hcard
  have hs : 0 < S := by linarith
  have hdiv (k : ℕ) (hk : k ∈ P) : Real.sqrt S ≤ (k : ℝ) ∧ ((1 * k : ℕ) : ℝ) ≤ S := by
    refine ⟨?_, by simpa using (hP k hk).2⟩
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hS (by norm_num : (1 : ℝ) / 2 ≤ 53 / 100)).trans
      ((Nat.floor_lt (Real.rpow_nonneg hs.le _)).mp (hP k hk).1).le
  have hb := bound S D 1 w hD hw1 P hS (by decide) hXD hflat hw hdiv
  simp only [one_mul, Finset.image_id', Nat.cast_one, div_one] at hb
  apply hb.trans
  calc
    _ ≤ C * S ^ (1 / 1000 : ℝ) * S ^ (1 / 2 + ε) * S ^ κ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDS hC.le) (by positivity))
        hcard (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc (C * _), ← Real.rpow_add hs, mul_assoc, ← Real.rpow_add hs]
      congr 2
      dsimp [ε]
      ring

/-- Arbitrarily positioned prime subsets satisfy the bound at the endpoint cardinality S^0.4982,
using exact prime coefficients of the actual finite inverse. No plateau is needed. -/
theorem actual_tapered_sparse_prime_middle_second :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℝ) (D : ℕ) (w : ℕ → ℂ)
      (hD : 1 ≤ D) (hw1 : w 1 = 1) (P : Finset ℕ),
      1 ≤ S → (D : ℝ) ≤ S ^ (1 / 1000 : ℝ) → (∀ n, ‖w n‖ ≤ 1) →
      (∀ n ∈ P, n.Prime) → (∀ n ∈ P, ⌊S ^ (53 / 100 : ℝ)⌋₊ < n) →
      (P.card : ℝ) ≤ S ^ (4982 / 10000 : ℝ) →
      let m := taperedMobiusMollifier D w
      let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
      (∫ t in 2 * S / 3..3 * S, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * t) *
        tailPartial m (1 / 2) 0 D t * selectedCriticalPolynomial P q t‖ ^ 2) ≤
        K * S ^ (9994 / 10000 : ℝ) := by
  obtain ⟨K, hK, hb⟩ := sparse_prime_middle_mixed_second 1 (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro S D w hD hw1 P hS hDS hw hp hlo hc
  let m := taperedMobiusMollifier D w
  let q := detectorInverse m (taperedMobiusMollifier_one hD hw1)
  apply hb S hS D hDS m q P (fun n _ _ => taper_norm_le_one D hw n) hp hlo _ hc
  intro n hn
  have hpow : S ^ (1 / 1000 : ℝ) ≤ S ^ (53 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
  have hs : 0 < S := by linarith
  have hcut : 0 < S ^ (53 / 100 : ℝ) := by positivity
  have hDn : D < n := by exact_mod_cast hDS.trans_lt (hpow.trans_lt ((Nat.floor_lt hcut.le).mp (hlo n hn)))
  have he : q n = -1 := detectorInverse_apply_large_prime m (taperedMobiusMollifier_one hD hw1)
    (fun d hd => taperedMobiusMollifier_support D w hd) (hp _ hn) hDn
  rw [he]; norm_num

end RiemannResearch.Analysis.InghamInverse
