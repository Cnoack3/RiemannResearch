import RiemannResearch.Analysis.FMZPrimeVectorArithmetic
import RiemannResearch.Analysis.FMZSignedCriticalBlock

/-!
# Signed block estimates for distinct prime bases in every dimension

The tensor amplifier acts on every coordinate. Its arithmetic main term is
supported on the coordinate axes, including after shifting the sampling box.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

/-- The translated counting-measure box costs at most 2^d times the central
sum out to radius 4h. -/
theorem actual_translated_cube_bound {d : ℕ} {T : ℝ} (hT : 0 < T) (v : Mode d →+ ℝ)
    (h : ℕ) (m : Mode d) :
    ∑ k ∈ latticeCube d h, ‖rawMode T (v (m + k))‖ ^ 2 ≤
      2 ^ d * ∑ k ∈ latticeCube d (4 * h), ‖rawMode T (v k)‖ ^ 2 := by
  let f := fun k => ‖rawMode T (v k)‖ ^ 2
  have H := fourier_box_of_difference_shift f (fun _ => sq_nonneg _)
    (latticeCube d (2 * h)) (latticeCube d h) (latticeCube d h) (latticeCube d (4 * h)) m
    (by
      intro k hk
      apply mem_latticeCube
      have h1 := norm_le_of_mem_latticeCube hk
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) h])
    (by
      intro k hk b hb
      apply mem_latticeCube
      push_cast
      linarith [norm_add_le k b, norm_le_of_mem_latticeCube hk, norm_le_of_mem_latticeCube hb])
    (by
      intro j hj l hl
      apply mem_latticeCube
      have h1 := norm_le_of_mem_latticeCube hj
      have h2 := norm_le_of_mem_latticeCube hl
      push_cast at h1 h2 ⊢
      linarith [norm_sub_le j l])
    (actual_difference_shift_le hT v _ m)
  simp only [latticeCube_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at H
  have hc : (2 * (2 * (h : ℝ)) + 1) ^ d ≤ 2 ^ d * (2 * (h : ℝ) + 1) ^ d := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hsum : 0 ≤ ∑ k ∈ latticeCube d (4 * h), f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (mul_le_mul_iff_right₀ (show 0 < (2 * (h : ℝ) + 1) ^ d by positivity)).mp
  refine H.trans ((mul_le_mul_of_nonneg_right hc hsum).trans_eq ?_)
  ring

private def centralConstant (d : ℕ) : ℝ := 1 + 18 * (d : ℝ) + 1250 * 9 ^ d
def cubeBlockConstant (d : ℕ) : ℝ := 2 * 2 ^ d * centralConstant d + 6 * (d : ℝ)

theorem cubeBlockConstant_nonneg (d : ℕ) : 0 ≤ cubeBlockConstant d := by
  unfold cubeBlockConstant centralConstant
  positivity

private lemma norm_signed_sq_le_sum (T u : ℝ) :
    ‖signedMode T u‖ ^ 2 ≤ 2 * (‖rawMode T u‖ ^ 2 + ‖mainMode u‖ ^ 2) := by
  have hu : ‖ordinateMode T u‖ ≤ ‖rawMode T u‖ := by
    by_cases hz : u = 0
    · simp [hz, ordinateMode, orient]
    · simp [rawMode, ordinateMode_eq, hz]
  have hm := (norm_sub_le (ordinateMode T u) (mainMode u)).trans (add_le_add hu (le_refl ‖mainMode u‖))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hm 2
  change ‖ordinateMode T u - mainMode u‖ ^ 2 ≤ _
  nlinarith only [hs, sq_nonneg (‖rawMode T u‖ - ‖mainMode u‖)]

/-- A block of the complete signed row is controlled uniformly in its
center. E is the quadratic comparison coefficient at the given height. -/
theorem prime_signed_cube_block_local {d h : ℕ} (hh : 1 ≤ h) (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {T E V : ℝ} (hT : 0 < T) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (herr : ∀ k, ‖k‖ ≤ 4 * (h : ℝ) → ‖signedMode T (primeHom p k)‖ ≤ E * (1 + ‖k‖) ^ 2)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ (d + 2))
    (hbias : (1 / (Real.pi * Real.exp 1)) ^ 2 ≤ V ^ 2 * (h : ℝ) ^ d)
    (hscale : E * h ≤ V) (q : Mode d) :
    (∑ k ∈ latticeCube d h, ‖signedMode T (primeHom p (q + k))‖ ^ 2) ≤
      cubeBlockConstant d * V ^ 2 * (h : ℝ) ^ 2 * (latticeCube d h).card := by
  classical
  let r := (h : ℝ)
  let b := 1 / (Real.pi * Real.exp 1)
  let P := V ^ 2 * r ^ (d + 2)
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hB : (8 * r + 1) * b ^ 2 ≤ 9 * P := by
    have hb' := mul_le_mul (show 8 * r + 1 ≤ 9 * r ^ 2 by nlinarith [sq_nonneg (r - 1)])
      hbias (sq_nonneg b) (by positivity)
    dsimp only [P]
    rw [pow_add]
    nlinarith only [hb']
  have hBsmall : (2 * r + 1) * b ^ 2 ≤ 3 * P := by
    have hb' := mul_le_mul (show 2 * r + 1 ≤ 3 * r ^ 2 by nlinarith [sq_nonneg (r - 1)])
      hbias (sq_nonneg b) (by positivity)
    dsimp only [P]
    rw [pow_add]
    nlinarith only [hb']
  let U := E * (1 + 4 * r) ^ 2
  have hU : U ≤ 25 * V * r := by
    have hq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 4 * r) (show 1 + 4 * r ≤ 5 * r by linarith) 2) hE
    nlinarith only [hq, mul_le_mul_of_nonneg_right hscale hr0]
  have hfreq : (8 * r + 1) ^ d * U ^ 2 ≤ (625 * 9 ^ d) * P := by
    have hu0 : 0 ≤ U := mul_nonneg hE (sq_nonneg _)
    have hn := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (show 8 * r + 1 ≤ 9 * r by linarith) d)
      (pow_le_pow_left₀ hu0 hU 2) (sq_nonneg U) (pow_nonneg (by positivity) d)
    refine hn.trans_eq ?_
    dsimp only [P]
    rw [pow_add, mul_pow, mul_pow]
    ring
  let D := latticeCube d (4 * h)
  have hz : (0 : Mode d) ∈ D := mem_latticeCube _ (by simp)
  have hcent (k : Mode d) (hk : k ∈ D) :
      ‖rawMode T (primeHom p k)‖ ^ 2 ≤ (if k = 0 then ‖rawMode T 0‖ ^ 2 else 0) +
        2 * ‖mainMode (primeHom p k)‖ ^ 2 + 2 * U ^ 2 := by
    by_cases hk0 : k = 0
    · subst k
      simp only [if_true, map_zero]
      linarith [sq_nonneg ‖mainMode 0‖, sq_nonneg U]
    · rw [if_neg hk0, zero_add, rawMode_eq_of_ne (mt (primeHom_eq_zero_iff p hp hinj k).1 hk0)]
      have hrad : ‖k‖ ≤ 4 * r := by simpa [r] using norm_le_of_mem_latticeCube hk
      have hem : ‖signedMode T (primeHom p k)‖ ≤ U := (herr k hrad).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hE)
      have hs := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le _ _).trans (add_le_add hem (le_refl ‖mainMode (primeHom p k)‖))) 2
      nlinarith only [hs, sq_nonneg (U - ‖mainMode (primeHom p k)‖)]
  have harith := prime_bias_cube_mass p hp hinj 0 (4 * h) 2 (by decide)
  simp only [zero_add, Nat.cast_mul, Nat.cast_ofNat] at harith
  have hcentSum : (∑ k ∈ D, ‖rawMode T (primeHom p k)‖ ^ 2) ≤ centralConstant d * P := by
    refine (Finset.sum_le_sum hcent).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hz, if_true, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    have hc : (D.card : ℝ) = (8 * r + 1) ^ d := by
      dsimp [D]; rw [latticeCube_card]; push_cast; ring
    rw [hc]
    have hb1 : (∑ k ∈ D, ‖mainMode (primeHom p k)‖ ^ 2) ≤ d * (9 * P) := by
      refine harith.trans ?_
      change (d : ℝ) * (2 * (4 * r) + 1) * b ^ 2 ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) d)]
    change ‖rawMode T 0‖ ^ 2 ≤ P at hcount
    dsimp only [centralConstant]
    nlinarith only [hcount, hb1, hfreq]
  have hraw := (actual_translated_cube_bound hT (primeHom p) h q).trans
    (mul_le_mul_of_nonneg_left hcentSum (by positivity))
  have hbiasq := prime_bias_cube_mass p hp hinj q h 2 (by decide)
  have hbq : (∑ k ∈ latticeCube d h, ‖mainMode (primeHom p (q + k))‖ ^ 2) ≤ (d : ℝ) * (3 * P) := by
    refine hbiasq.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hBsmall (Nat.cast_nonneg (α := ℝ) d)]
  have hs : (∑ k ∈ latticeCube d h, ‖signedMode T (primeHom p (q + k))‖ ^ 2) ≤
      cubeBlockConstant d * P := by
    refine (Finset.sum_le_sum (fun k _ => norm_signed_sq_le_sum T (primeHom p (q + k)))).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    dsimp only [cubeBlockConstant]
    nlinarith only [hraw, hbq]
  refine hs.trans ?_
  have hc : r ^ d ≤ ((latticeCube d h).card : ℝ) := by
    rw [latticeCube_card]
    push_cast
    exact pow_le_pow_left₀ hr0 (by change r ≤ 2 * r + 1; linarith) d
  have hBpos : 0 ≤ cubeBlockConstant d := by unfold cubeBlockConstant centralConstant; positivity
  dsimp only [P]
  rw [pow_add]
  nlinarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg hBpos (sq_nonneg V)) (sq_nonneg r))]

/-- Specialization to a global quadratic remainder. -/
theorem prime_signed_cube_block {d h : ℕ} (hh : 1 ≤ h) (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {T E V : ℝ} (hT : 0 < T) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (herr : ∀ k, ‖signedMode T (primeHom p k)‖ ≤ E * (1 + ‖k‖) ^ 2)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ (d + 2))
    (hbias : (1 / (Real.pi * Real.exp 1)) ^ 2 ≤ V ^ 2 * (h : ℝ) ^ d)
    (hscale : E * h ≤ V) (q : Mode d) :
    (∑ k ∈ latticeCube d h, ‖signedMode T (primeHom p (q + k))‖ ^ 2) ≤
      cubeBlockConstant d * V ^ 2 * (h : ℝ) ^ 2 * (latticeCube d h).card :=
  prime_signed_cube_block_local hh p hp hinj hT hE hV (fun k _ => herr k) hcount hbias hscale q

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
