import RiemannResearch.Analysis.FMZPrimeCubeRate
import RiemannResearch.Analysis.FMZPrimeLandauBand
import RiemannResearch.Analysis.FMZWeightedRow

/-!
# Signed FMZ rates forced by the Riemann hypothesis

Under RH the reflected correction vanishes. The rational contour then
controls an entire frequency cube of radius proportional to log T to
arbitrary inverse-logarithmic order. Positivity controls its translates.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate FMZCriticalSobolev

/-- Reflection correction on a given cutoff, conditional only on all zeros
in that finite cutoff having real part one half. -/
theorem landau_eq_ordinate_of_cutoff (T u : ℝ) (hline : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) :
    landauSum T u = ordinateSum T u := by
  have he := ordinate_landau_error T u
  rw [(horizontalEnergy_eq_zero_iff T).2 hline, mul_zero] at he
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp he)).symm

theorem eventually_prime_mode_rh_band_pow {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (hRH : RiemannHypothesis) (q : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ T : ℝ in atTop, ∀ k : Mode d,
      (∑ i, Real.log (p i : ℝ)) * ‖k‖ ≤ Real.log T / 8 →
      ‖signedMode T (primeHom p k)‖ ≤ G / (Real.log T) ^ q := by
  obtain ⟨G, hG, he⟩ := eventually_prime_landau_band_pow q p hp
  refine ⟨G, hG, ?_⟩
  filter_upwards [he] with T hT k hk
  rw [signedMode_eq_landau_sub, landau_eq_ordinate_of_cutoff T _ (fun ρ hρ =>
    Zeta23.RH_implies_on_line hRH (mem_cutoff.mp hρ).1), sub_self, zero_div, sub_zero]
  exact hT k hk

/-- With m additional derivatives, the squared signed dual norm under RH is
O((log T)^(-d-2m)). This includes the bare ball at m=0. -/
theorem eventually_prime_rh_sobolev_dual {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hRH : RiemannHypothesis) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      rowMass T (primeHom p) (powerWeight (m : ℝ)) ≤ K / (Real.log T) ^ (d + 2 * m) := by
  classical
  let M := 1 + ∑ i, Real.log (p i : ℝ)
  let c := 32 * M
  let N := d + m + 2
  let e := d + 2 * m
  let b := 1 / (Real.pi * Real.exp 1)
  have hs : 0 ≤ ∑ i, Real.log (p i : ℝ) :=
    Finset.sum_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hp i).one_le)
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  have hc : 1 ≤ c := by dsimp only [c]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨A, hA, hcnt⟩ := exists_normalized_ordinate_bound
  obtain ⟨G, hG, hmode⟩ := eventually_prime_mode_rh_band_pow p (fun i => (hp i).pos) hRH N
  let B := 2 * c * A + b + G
  let D := (2 : ℝ) ^ (d + 2) * cubeBlockConstant d * (2 * 5 ^ d)
  let K := ((3 : ℝ) ^ d + 2 * 5 ^ d) * G ^ 2 + D * B ^ 2 * (2 * c) ^ e
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; have := cubeBlockConstant_nonneg d; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hmode, eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop c]
    with T hmode hT hL
  let L := Real.log T
  have hT0 : 0<T := by linarith
  have hL1 : 1 ≤ L := hc.trans hL
  have hL0 := zero_lt_one.trans_le hL1
  have hc0 := zero_lt_one.trans_le hc
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hc0).2 hL) (by norm_num : (1 : ℝ)<2)
  let h := 2 ^ j
  let r := (h : ℝ)
  have hrj : r = (2 : ℝ) ^ j := by simp [r, h]
  have hh : 1 ≤ h := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr0 := zero_lt_one.trans_le hr
  have hlow : c * r ≤ L := by rw [hrj, mul_comm]; exact (le_div_iff₀ hc0).1 hj
  have hup : L ≤ (2 * c) * r := by
    have hu := (div_lt_iff₀ hc0).1 hj'
    rw [pow_succ] at hu
    rw [hrj]; linarith only [hu]
  have hrL : r ≤ L := (le_mul_of_one_le_left hr0.le hc).trans hlow
  let V := B / Real.sqrt (r ^ d)
  let E := G / L ^ N
  have hV : 0 < V := div_pos hB (Real.sqrt_pos.2 (pow_pos hr0 _))
  have hE : 0 ≤ E := div_nonneg hG.le (pow_nonneg hL0.le N)
  have hVeq : V ^ 2 * r ^ d = B ^ 2 := by
    dsimp only [V]
    rw [div_pow, Real.sq_sqrt (pow_nonneg hr0.le _), div_mul_cancel₀ _ (pow_ne_zero _ hr0.ne')]
  have hB1 : 2 * c * A ≤ B := by dsimp only [B]; linarith
  have hB2 : b ≤ B := by dsimp only [B]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * c) hA.le]
  have hB3 : G ≤ B := by dsimp only [B]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * c) hA.le]
  have hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * r ^ (d + 2) := by
    have hc' : ‖rawMode T 0‖ ≤ B * r := (hcnt T 0 hT).trans
      ((mul_le_mul_of_nonneg_left hup hA.le).trans ((by
        simpa only [mul_comm, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_right hB1 hr0.le)))
    rw [pow_add, ← mul_assoc, hVeq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hc' 2
  have hbias : b ^ 2 ≤ V ^ 2 * r ^ d := by rw [hVeq]; exact pow_le_pow_left₀ hb.le hB2 2
  have hscale : E * r ≤ V := by
    apply (sq_le_sq₀ (mul_nonneg hE hr0.le) hV.le).mp
    apply (mul_le_mul_iff_left₀ (pow_pos hr0 d)).mp
    rw [hVeq]
    have hp : r ^ (d + 2) ≤ (L ^ N) ^ 2 := by
      rw [← pow_mul]
      exact (pow_le_pow_left₀ hr0.le hrL _).trans (pow_le_pow_right₀ hL1 (by dsimp [N]; omega))
    calc
      _ = G ^ 2 * r ^ (d + 2) / (L ^ N) ^ 2 := by dsimp [E]; rw [pow_add]; ring
      _ ≤ G ^ 2 := (div_le_iff₀ (pow_pos (pow_pos hL0 _) _)).2
        (mul_le_mul_of_nonneg_left hp (sq_nonneg G))
      _ ≤ _ := pow_le_pow_left₀ hG.le hB3 2
  have hband (k : Mode d) (hk : ‖k‖ ≤ 4 * r) : ‖signedMode T (primeHom p k)‖ ≤ E := by
    apply hmode
    have hM' : (∑ i, Real.log (p i : ℝ)) ≤ M := by dsimp [M]; linarith
    have hf := mul_le_mul hM' hk (norm_nonneg _) (zero_le_one.trans hM)
    dsimp only [c] at hlow
    linarith only [hlow, hf]
  have hlocal (k : Mode d) (hk : ‖k‖ ≤ 4 * r) :
      ‖signedMode T (primeHom p k)‖ ≤ E * (1 + ‖k‖) ^ 2 := (hband k hk).trans
    (le_mul_of_one_le_right hE (one_le_pow₀ (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖)))
  have htail := signed_cube_tail_local hh p hp hinj hT0 hE hV.le hlocal hcount hbias hscale
  have hw (k : Mode d) : powerWeight (m : ℝ) k = weight k * (1 + ‖k‖) ^ (2 * m) := by
    dsimp only [powerWeight]
    have hh : 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    rw [hh, Real.rpow_natCast]
  apply Real.tsum_le_of_sum_le (fun k => div_nonneg (sq_nonneg _)
    (by rw [hw]; exact mul_nonneg (weight_pos k).le (by positivity)))
  intro t
  let P := fun k : Mode d => ‖k‖ ≤ 2 * r
  let low := t.filter P
  let high := t.filter (fun k => ¬P k)
  let z := fun k : Mode d => ‖signedMode T (primeHom p k)‖ ^ 2
  have hhead : (∑ k ∈ low, z k / powerWeight (m : ℝ) k) ≤ ((3 : ℝ) ^ d + 2 * 5 ^ d) * G ^ 2 / L ^ e := by
    have h1 (k : Mode d) (hk : k ∈ low) : z k / powerWeight (m : ℝ) k ≤ E ^ 2 * (weight k)⁻¹ := by
      have hrad : ‖k‖ ≤ 2 * r := (Finset.mem_filter.mp hk).2
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (hband k (by linarith)) 2
      have hw1 : weight k ≤ powerWeight (m : ℝ) k := by
        rw [hw]; exact le_mul_of_one_le_right (weight_pos k).le
          (one_le_pow₀ (by linarith [norm_nonneg k] : 1 ≤ 1 + ‖k‖))
      exact ((div_le_div_of_nonneg_left (sq_nonneg _) (weight_pos k) hw1).trans
        (div_le_div_of_nonneg_right h0 (weight_pos k).le)).trans_eq (div_eq_mul_inv ..)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (inverse_weight_all low) (sq_nonneg E)).trans ?_
    have heN : L ^ e ≤ (L ^ N) ^ 2 := by
      rw [← pow_mul]; apply pow_le_pow_right₀ hL1; dsimp [N, e]; omega
    calc
      _ = ((3 : ℝ) ^ d + 2 * 5 ^ d) * G ^ 2 / (L ^ N) ^ 2 := by dsimp [E]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _) heN
  have hf (k : Mode d) (hk : k ∈ high) : r ≤ 1 + ‖k‖ := by
    have h := lt_of_not_ge (show ¬‖k‖ ≤ 2 * r from (Finset.mem_filter.mp hk).2)
    linarith
  have hhi : (∑ k ∈ high, z k / powerWeight (m : ℝ) k) ≤ D * B ^ 2 * (2 * c) ^ e / L ^ e := by
    have h1 (k : Mode d) (hk : k ∈ high) : z k / powerWeight (m : ℝ) k ≤
        (z k / weight k) / r ^ (2 * m) := by
      rw [hw, div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (weight_pos k) (pow_pos hr0 _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le (hf k hk) _) (weight_pos k).le)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_div]
    have hhi' := htail high (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
    refine (div_le_div_of_nonneg_right hhi' (pow_nonneg hr0.le _)).trans ?_
    calc
      D * V ^ 2 / r ^ (2 * m) = D * B ^ 2 / r ^ e := by
        dsimp only [e]
        rw [← hVeq, pow_add]
        field_simp
      _ ≤ _ := by
        apply (div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hL0 _)).2
        have hp := pow_le_pow_left₀ hL0.le hup e
        rw [mul_pow] at hp
        exact (mul_le_mul_of_nonneg_left hp (mul_nonneg hD (sq_nonneg B))).trans_eq (by ring)
  change (∑ k ∈ t, z k / powerWeight (m : ℝ) k) ≤ K / L ^ e
  rw [← Finset.sum_filter_add_sum_filter_not t P]
  exact (add_le_add hhead hhi).trans_eq (by dsimp only [K]; ring)

/-- A uniform FMZ norm of larger order than the RH comparison would detect
an off-line zero. This statement supplies the implication, with the lower
bound still an explicit premise. -/
theorem rh_scaled_signed_norm_tendsto_zero {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hRH : RiemannHypothesis)
    (m : ℕ) {σ : ℝ} (hσ : 2 * σ < (d : ℝ) + 2 * m) :
    Tendsto (fun T : ℝ => (Real.log T) ^ σ *
      Real.sqrt (rowMass T (primeHom p) (powerWeight (m : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨K, hK, he⟩ := eventually_prime_rh_sobolev_dual p hp hinj hRH m
  let e := ((d : ℝ) + 2 * m) / 2
  have heσ : 0 < e - σ := by dsimp [e]; linarith
  have ht := (tendsto_rpow_neg_atTop heσ).comp Real.tendsto_log_atTop
  have ht' : Tendsto (fun T : ℝ => Real.sqrt K * (Real.log T) ^ (-(e - σ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ht.const_mul (Real.sqrt K)
  refine squeeze_zero' ?_ ?_ ht'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact mul_nonneg (Real.rpow_nonneg (Real.log_pos hT).le _) (Real.sqrt_nonneg _)
  · filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T he hT
    let L := Real.log T
    have hL : 0 < L := Real.log_pos hT
    have hh : Real.sqrt (L ^ (d + 2 * m)) = L ^ e := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L (d + 2 * m), ← Real.rpow_mul hL.le]
      congr 1; dsimp only [e]; push_cast; ring
    have hb := Real.sqrt_le_sqrt he
    change _ ≤ Real.sqrt (K / L ^ (d + 2 * m)) at hb
    rw [Real.sqrt_div hK.le, hh] at hb
    refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hL.le σ)).trans_eq ?_
    calc
      L ^ σ * (Real.sqrt K / L ^ e) = Real.sqrt K * (L ^ σ / L ^ e) := by ring
      _ = _ := by rw [← Real.rpow_sub hL]; congr 2; ring

theorem not_RH_of_frequently_large_signed_norm {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (m : ℕ)
    {σ ε : ℝ} (hσ : 2 * σ < (d : ℝ) + 2 * m) (hε : 0 < ε)
    (hlarge : ∃ᶠ T : ℝ in atTop, ε ≤ (Real.log T) ^ σ *
      Real.sqrt (rowMass T (primeHom p) (powerWeight (m : ℝ)))) : ¬ RiemannHypothesis := by
  intro hRH
  exact hlarge (by simpa only [not_le] using
    (rh_scaled_signed_norm_tendsto_zero p hp hinj hRH m hσ).eventually_lt_const hε)

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
