import RiemannResearch.Analysis.FMZReflectedPrimeBlock

/-!
# Squared FMZ remainders on the small prime-frequency cubes

The reflected term is bounded by a marked Bessel estimate. Multiplication
by (log T)² isolates three powers of the radius for dyadic summation.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate ActualMontgomeryExceptionalPairs FMZCriticalSobolev

private theorem square_sub_bound (x y : ℂ) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖)]

/-- The effective logarithmic height U and the loss factor multiply to log T.
The same finite cube argument applies to a fixed or a decreasing tilt. -/
theorem prime_reflected_cube_mass_of_scale {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (U loss : ℝ → ℝ)
    (hU : Tendsto U atTop atTop)
    (hscale : ∀ᶠ T : ℝ in atTop, 1 ≤ loss T ∧ loss T * U T = Real.log T)
    (hmode : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ k,
      ‖signedMode T (primeHom p k)‖ ≤ (loss T * (K / U T)) * (1 + ‖k‖) ^ 2)
    (hexp : ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, Real.exp ((U T / 8) * copyDisplacement T i)) ≤ D * T * Real.log T) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℕ, 1 ≤ h →
      c * h ≤ U T →
      (∑ k ∈ latticeCube d h, (U T / loss T) ^ 2 * ‖signedMode T (primeHom p k)‖ ^ 2) ≤
        K * ((h : ℝ) ^ d + (h : ℝ) ^ 4 + (h : ℝ) ^ (d + 6) / (U T) ^ 2) := by
  classical
  let M := 1 + ∑ i, Real.log (p i : ℝ)
  have hs : 0 ≤ ∑ i, Real.log (p i : ℝ) :=
    Finset.sum_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hp i).one_le)
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  have hMh : (∑ i, Real.log (p i : ℝ)) ≤ M := by dsimp only [M]; linarith
  obtain ⟨A, hA, hcnt⟩ := exists_normalized_ordinate_bound
  obtain ⟨K, hK, hmode⟩ := hmode
  obtain ⟨D, hD0, hexp⟩ := hexp
  obtain ⟨G, hG, hland⟩ := eventually_prime_landau_band p (fun i => (hp i).pos)
  let b := 1 / (Real.pi * Real.exp 1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let J := A + 3 * d * b + 9 * 3 ^ d * K
  let F := 4 * (16 * M) ^ 4 * J * D
  let C := 2 * ((3 : ℝ) ^ d * G ^ 2 + F) + 1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨32 * M, C, by linarith, hC, ?_⟩
  filter_upwards [hmode, hexp, hland, eventually_ge_atTop (9 : ℝ),
    hU.eventually_ge_atTop 1, hscale] with T herr hmass hcont hT hL1 hfac h hh hband
  let r := (h : ℝ)
  let L := U T
  let g := loss T
  have hg : 1 ≤ g := hfac.1
  have hg0 := zero_lt_one.trans_le hg
  have hprod : Real.log T = g * L := hfac.2.symm
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  let S := latticeCube d h
  let v := primeHom p
  have hT0 : 0 < T := by linarith
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hrL : r ≤ L := by
    change 32 * M * r ≤ L at hband
    nlinarith only [hband, mul_le_mul_of_nonneg_right hM hr0, hr0]
  have hSmall : M * r ≤ L / 32 := by change 32 * M * r ≤ L at hband; linarith
  let B := g * (J * (L + r ^ (d + 2) / L))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcard : (S.card : ℝ) ≤ (3 : ℝ) ^ d * r ^ d := by
    dsimp only [S]; rw [latticeCube_card]; push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by change 2 * r + 1 ≤ 3 * r; linarith) d
  have hrow (i : S) : (∑ j : S, ‖rawMode T (v i - v j)‖) ≤ B := by
    simp only [← map_sub]
    rw [Finset.sum_coe_sort S (fun j : Mode d => ‖rawMode T (v (i.val - j))‖)]
    refine (prime_fourier_gram_row p hp hinj (E := g * (K / L)) (by positivity) herr i.property).trans ?_
    have hlow : (d : ℝ) * (2 * r + 1) * b ≤ (3 * d * b) * L := by
      nlinarith only [mul_le_mul_of_nonneg_left (show 2 * r + 1 ≤ 3 * L by linarith)
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hb)]
    have h2 : (1 + 2 * r) ^ 2 ≤ 9 * r ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 2 * r) (show 1 + 2 * r ≤ 3 * r by linarith) 2
      nlinarith only [h]
    have hhi : (S.card : ℝ) * ((K / L) * (1 + 2 * r) ^ 2) ≤ (9 * 3 ^ d * K) * (r ^ (d + 2) / L) := by
      refine (mul_le_mul hcard (mul_le_mul_of_nonneg_left h2 (by positivity))
        (by positivity) (by positivity)).trans_eq ?_
      rw [pow_add]; ring
    have hcount' : ‖rawMode T 0‖ ≤ g * (A * L) := by
      have hc' := hcnt T 0 hT
      rw [hprod] at hc'
      exact hc'.trans_eq (by ring)
    have hlow' := hlow.trans (le_mul_of_one_le_left
      (by positivity : 0 ≤ 3 * (d : ℝ) * b * L) hg)
    have hhi' := mul_le_mul_of_nonneg_left hhi hg0.le
    have hcore : A * L + (3 * d * b) * L +
        (9 * 3 ^ d * K) * (r ^ (d + 2) / L) ≤ J * (L + r ^ (d + 2) / L) := by
      dsimp only [J]
      nlinarith only [mul_nonneg (add_nonneg hA.le
        (show 0 ≤ 3 * (d : ℝ) * b by positivity)) (div_nonneg (pow_nonneg hr0 (d + 2)) hL.le),
        mul_nonneg (show 0 ≤ 9 * (3 : ℝ) ^ d * K by positivity) hL.le]
    change _ + (d : ℝ) * (2 * r + 1) * b +
      (S.card : ℝ) * (g * (K / L) * (1 + 2 * r) ^ 2) ≤ g * _
    nlinarith only [hcount', hlow', hhi', mul_le_mul_of_nonneg_left hcore hg0.le]
  let a := L / 16
  let q := (16 * M) * r / L
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 / 2 := (div_le_iff₀ hL).2 (by linarith only [hSmall])
  have hqeq : q * a = M * r := by dsimp [q, a]; field_simp <;> ring
  have hu (i : S) : |v i| ≤ q * a := by
    rw [hqeq]
    exact (prime_frequency_bound p (fun i => (hp i).pos) hMh i).trans
      (mul_le_mul_of_nonneg_left (norm_le_of_mem_latticeCube i.property) (by linarith))
  have hm : (∑ c : Copies T, Real.exp (2 * a * copyDisplacement T c)) ≤ (D * (g * L)) * T := by
    have h0 (c : Copies T) : 2 * a * copyDisplacement T c = (U T / 8) * copyDisplacement T c := by
      dsimp [a, L]; ring
    simp only [h0]
    rw [hprod] at hmass
    exact hmass.trans_eq (by ring)
  have hcorr := actual_reflected_block hT0 (by dsimp [a]; positivity) hq hq' (fun i : S => v i)
    hu hB (by positivity : 0 ≤ D * (g * L)) hrow hm
  let w := fun k : Mode d => (landauSum T (v k) - ordinateSum T (v k)) / (T : ℂ)
  have hZ : (L / g) ^ 2 * (∑ k ∈ S, ‖w k‖ ^ 2) ≤ F * (r ^ 4 + r ^ (d + 6) / L ^ 2) := by
    change (∑ k : S, ‖w k‖ ^ 2) ≤ _ at hcorr
    rw [Finset.sum_coe_sort S (fun k : Mode d => ‖w k‖ ^ 2)] at hcorr
    refine (mul_le_mul_of_nonneg_left hcorr (sq_nonneg (L / g))).trans_eq ?_
    dsimp only [B, q, F]
    rw [pow_add, pow_add]
    field_simp <;> ring
  have hsum : (∑ k ∈ S, (L / g) ^ 2 * ‖signedMode T (v k)‖ ^ 2) ≤
      2 * (3 ^ d * G ^ 2 * r ^ d + F * (r ^ 4 + r ^ (d + 6) / L ^ 2)) := by
    have he (k : Mode d) (hk : k ∈ S) :
        ‖signedMode T (v k)‖ ^ 2 ≤ 2 * ((g * (G / L)) ^ 2 + ‖w k‖ ^ 2) := by
      have hkr := norm_le_of_mem_latticeCube hk
      have hrad : (∑ i, Real.log (p i : ℝ)) * ‖k‖ ≤ L / 8 := (mul_le_mul hMh hkr (norm_nonneg _) (by linarith)).trans
        (hSmall.trans (by linarith only [hL]))
      have hLg : L ≤ Real.log T := by rw [hprod]; exact le_mul_of_one_le_left hL.le hg
      have he0 := hcont k (hrad.trans (div_le_div_of_nonneg_right hLg (by norm_num)))
      have he : ‖centeredLandauMode T (primeHom p k) - mainMode (primeHom p k)‖ ≤ g * (G / L) :=
        (he0.trans (div_le_div_of_nonneg_left hG.le hL hLg)).trans
          (le_mul_of_one_le_left (by positivity) hg)
      rw [signedMode_eq_landau_sub]
      exact (square_sub_bound _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) he 2) (le_refl _)) (by norm_num))
    rw [← Finset.mul_sum]
    have hz := Finset.sum_le_sum he
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hz
    have hscaled := mul_le_mul_of_nonneg_left hz (sq_nonneg (L / g))
    have hcardG : (L / g) ^ 2 * ((S.card : ℝ) * (g * (G / L)) ^ 2) ≤ 3 ^ d * G ^ 2 * r ^ d := by
      calc
        _ = (S.card : ℝ) * ((L / g) * (g * (G / L))) ^ 2 := by ring
        _ = (S.card : ℝ) * G ^ 2 := by
          rw [show (L / g) * (g * (G / L)) = G by
            rw [← mul_assoc, div_mul_cancel₀ _ hg0.ne', mul_div_cancel₀ _ hL.ne']]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (sq_nonneg G)).trans_eq (by ring)
    nlinarith only [hscaled, hcardG, hZ]
  refine hsum.trans ?_
  dsimp only [C]
  nlinarith only [mul_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ d * G ^ 2)
    (show 0 ≤ r ^ 4 + r ^ (d + 6) / L ^ 2 by positivity), mul_nonneg hF (pow_nonneg hr0 d),
    show 0 ≤ r ^ d + r ^ 4 + r ^ (d + 6) / L ^ 2 by positivity]

/-- The constants, band and threshold are simultaneous in every integer
radius. The effective height is log T divided by a slope-dependent constant. -/
theorem eventually_prime_reflected_cube_mass {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {slope : ℝ}
    (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℕ, 1 ≤ h →
      c * h ≤ Real.log T →
      (∑ k ∈ latticeCube d h, (Real.log T) ^ 2 * ‖signedMode T (primeHom p k)‖ ^ 2) ≤
        K * ((h : ℝ) ^ d + (h : ℝ) ^ 4 + (h : ℝ) ^ (d + 6) / (Real.log T) ^ 2) := by
  let g := max 1 slope⁻¹
  have hg1 : 1 ≤ g := le_max_left _ _
  have hg := zero_lt_one.trans_le hg1
  have htilt : 1 / (8 * g) < slope := by
    have hi : 1 ≤ slope * g := by
      simpa only [mul_inv_cancel₀ hslope.ne'] using
        mul_le_mul_of_nonneg_left (show slope⁻¹ ≤ g from le_max_right _ _) hslope.le
    apply (div_lt_iff₀ (by positivity : 0 < 8 * g)).mpr
    linarith only [hi]
  let U := fun T : ℝ => Real.log T / g
  have hlim : Tendsto U atTop atTop := Real.tendsto_log_atTop.atTop_div_const hg
  have hscale : ∀ᶠ T : ℝ in atTop, 1 ≤ g ∧ g * U T = Real.log T :=
    Eventually.of_forall fun T => ⟨hg1, mul_div_cancel₀ _ hg.ne'⟩
  have hm : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ k,
      ‖signedMode T (primeHom p k)‖ ≤ (g * (K / U T)) * (1 + ‖k‖) ^ 2 := by
    obtain ⟨K, hK, he⟩ := eventually_prime_mode_inv_log p (fun i => (hp i).pos) hslope hD
    refine ⟨K / g ^ 2, by positivity, ?_⟩
    filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T hT hT1 k
    have hL := Real.log_pos hT1
    rw [show g * (K / g ^ 2 / U T) = K / Real.log T by dsimp [U]; field_simp]
    exact hT k
  have hx : ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, Real.exp ((U T / 8) * copyDisplacement T i)) ≤ D * T * Real.log T := by
    obtain ⟨D, hD0, he⟩ := eventually_reflected_exp_mass (by positivity) htilt hD
    refine ⟨D, hD0, ?_⟩
    filter_upwards [he] with T hT
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hT
    intro i _
    congr 1
    unfold U mark
    ring
  obtain ⟨c, K, hc, hK, hmass⟩ := prime_reflected_cube_mass_of_scale p hp hinj U
    (fun _ => g) hlim hscale hm hx
  refine ⟨c * g, g ^ 4 * K * g ^ 2, one_le_mul_of_one_le_of_one_le hc hg1, by positivity, ?_⟩
  filter_upwards [hmass, eventually_gt_atTop (1 : ℝ)] with T ht hT h hh hband
  have hl := Real.log_pos hT
  have hc' : c * h ≤ U T := (le_div_iff₀ hg).mpr (by linarith only [hband])
  calc
    _ = g ^ 4 * ∑ k ∈ latticeCube d h,
        (U T / g) ^ 2 * ‖signedMode T (primeHom p k)‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [U]
      field_simp
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (ht h hh hc') (by positivity : 0 ≤ g ^ 4)).trans
      have hscale' : (h : ℝ) ^ (d + 6) / U T ^ 2 =
          g ^ 2 * ((h : ℝ) ^ (d + 6) / (Real.log T) ^ 2) := by
        dsimp [U]
        field_simp
      rw [hscale']
      have hpay := le_mul_of_one_le_left
        (show 0 ≤ g ^ 4 * K * ((h : ℝ) ^ d + (h : ℝ) ^ 4) by positivity) (show 1 ≤ g ^ 2 from one_le_pow₀ hg1)
      linarith only [hpay]

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
