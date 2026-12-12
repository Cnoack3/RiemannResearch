import RiemannResearch.Analysis.FMZPrimeWeightedRates

/-!
# Logarithmically weighted signed FMZ rate

For every nonnegative log weight, the signed power saving retains the
logarithmic improvement in full.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ ActualZeroOrdinate

theorem log_row_split {d : ℕ} {T H q : ℝ} (hT : 0 < T) (hH : 1 ≤ H) (hq : 0 ≤ q)
    (v : Mode d → ℝ) :
    rowMass T v (logWeight q) ≤ ((1 + Real.log H) ^ (2 * q))⁻¹ * rowMass T v weight +
      H ^ 2 * rowMass T v derivativeWeight := by
  have hc : 0 < 1 + Real.log H := by linarith [Real.log_nonneg hH]
  apply rowMass_split hT v _ (by positivity) (sq_nonneg H)
  intro k
  let x := 1 + ‖k‖
  have hx : 1 ≤ x := by dsimp [x]; linarith [norm_nonneg k]
  have hw := weight_pos k
  refine ⟨(weight_pos k).trans_le (log_dominates hq k), ?_⟩
  by_cases hh : H ≤ x
  · refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (sq_nonneg H) (derivativeWeight_pos k).le))
    have hl : 1 + Real.log H ≤ 1 + Real.log x := by linarith [Real.log_le_log (zero_lt_one.trans_le hH) hh]
    have hp := Real.rpow_le_rpow hc.le hl (by linarith : 0 ≤ 2 * q)
    refine (one_div_le_one_div_of_le (mul_pos hw (Real.rpow_pos_of_pos hc _))
      (mul_le_mul_of_nonneg_left hp hw.le)).trans_eq ?_
    ring
  · refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg (by positivity) hw.le))
    refine (one_div_le_one_div_of_le hw (log_dominates hq k)).trans ?_
    rw [derivativeWeight_eq]
    apply (div_le_div_iff₀ hw (mul_pos hw (pow_pos (zero_lt_one.trans_le hx) _))).2
    have hh2 := pow_le_pow_left₀ (zero_le_one.trans hx) (le_of_not_ge hh) 2
    nlinarith only [mul_le_mul_of_nonneg_left hh2 hw.le]

theorem eventually_log_power_le_rpow {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, (1 + Real.log L) ^ s ≤ L ^ r := by
  have hh := (isLittleO_log_rpow_rpow_atTop s hr).bound (by positivity : 0 < ((2 : ℝ) ^ s)⁻¹)
  filter_upwards [hh, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)]
    with L h hl hL
  have ha := Real.rpow_nonneg (zero_le_one.trans hl) s
  have hb := Real.rpow_nonneg (zero_lt_one.trans hL).le r
  change ‖(Real.log L) ^ s‖ ≤ ((2 : ℝ) ^ s)⁻¹ * ‖L ^ r‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at h
  calc
    _ ≤ (2 * Real.log L) ^ s := Real.rpow_le_rpow (by linarith) (by linarith) hs
    _ = (2 : ℝ) ^ s * (Real.log L) ^ s := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)

/-- An endpoint comparison at any positive scale. The logarithmic cutoff
absorbs the fixed power q in the low-frequency contribution. -/
theorem signed_log_of_budgets {d : ℕ} {T L P Q δ q : ℝ} (hT : 0 < T) (hL1 : 1 ≤ L)
    (hP : 0 < P) (hQ : 0 < Q) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hq : 0 ≤ q)
    (hg : (1 + Real.log L) ^ (2 * q) ≤ L ^ (1 - δ)) (v : Mode d → ℝ)
    (hb : rowMass T v weight ≤ P * L ^ (-(2 * δ))) (he : rowMass T v derivativeWeight ≤ Q / L ^ 2)
    (a : Mode d → ℂ) (ha : Summable fun k => ‖a k‖ ^ 2 * logWeight q k) :
    ‖signedError T v a‖ ≤ Real.sqrt (P / ((1 - δ) / 2) ^ (2 * q) + Q) * weightedNorm (logWeight q) a /
      (L ^ δ * (1 + Real.log L) ^ q) := by
  let θ := (1 - δ) / 2
  let K := P / θ ^ (2 * q) + Q
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  let H := L ^ θ
  let l := 1 + Real.log L
  let S := L ^ δ * l ^ q
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hH : 1 ≤ H := Real.one_le_rpow hL1 hθ.le
  have hl : 0 < l := by dsimp [l]; linarith [Real.log_nonneg hL1]
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hl _)
  have hlog : θ * l ≤ 1 + Real.log H := by
    rw [show Real.log H=θ * Real.log L by dsimp only [H]; rw [Real.log_rpow hL]]
    dsimp only [l]; nlinarith only [hθ1]
  have hp := Real.rpow_le_rpow (mul_nonneg hθ.le hl.le) hlog (by positivity : 0 ≤ 2 * q)
  rw [Real.mul_rpow hθ.le hl.le] at hp
  have hh0 : 0 < (1 + Real.log H) ^ (2 * q) :=
    Real.rpow_pos_of_pos (by linarith [Real.log_nonneg hH]) _
  have hbare' : ((1 + Real.log H) ^ (2 * q))⁻¹ * rowMass T v weight ≤
      (P / θ ^ (2 * q)) / S ^ 2 := by
    have hcmp := mul_le_mul (inv_anti₀
      (mul_pos (Real.rpow_pos_of_pos hθ _) (Real.rpow_pos_of_pos hl _)) hp)
      hb (tsum_nonneg (fun k => div_nonneg (sq_nonneg _) (weight_pos k).le)) (by positivity)
    refine hcmp.trans_eq ?_
    dsimp only [S]
    rw [Real.rpow_neg (by positivity), mul_pow]
    have h1 : L ^ (2 * δ) = (L ^ δ) ^ 2 := by
      rw [← Real.rpow_natCast (L ^ δ) 2, ← Real.rpow_mul hL.le]
      congr 1; push_cast; ring
    have h2 : l ^ (2 * q) = (l ^ q) ^ 2 := by
      rw [← Real.rpow_natCast (l ^ q) 2, ← Real.rpow_mul hl.le]; congr 1; push_cast; ring
    rw [h1, h2]
    ring
  have hder' : H ^ 2 * rowMass T v derivativeWeight ≤ Q / S ^ 2 := by
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg H)).trans ?_
    apply (le_div_iff₀ (pow_pos hS _)).2
    have hbase : H ^ 2 * (L ^ δ) ^ 2 / L ^ 2 = (L ^ (1 - δ))⁻¹ := by
      dsimp only [H]
      rw [← Real.rpow_natCast (L ^ θ) 2, ← Real.rpow_natCast (L ^ δ) 2,
        ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le, ← Real.rpow_add hL, ← Real.rpow_two L,
        ← Real.rpow_sub hL, ← Real.rpow_neg hL.le]
      congr 1; dsimp only [θ]; push_cast; ring
    have hlq : (l ^ q) ^ 2 = l ^ (2 * q) := by
      rw [← Real.rpow_natCast (l ^ q) 2, ← Real.rpow_mul hl.le]; congr 1; push_cast; ring
    change l ^ (2 * q) ≤ L ^ (1 - δ) at hg
    have hratio := (div_le_one (Real.rpow_pos_of_pos hL (1 - δ))).2 hg
    calc
      _ = Q * (H ^ 2 * (L ^ δ) ^ 2 / L ^ 2) * (l ^ q) ^ 2 := by dsimp only [S]; ring
      _ = Q * (l ^ (2 * q) / L ^ (1 - δ)) := by rw [hbase, hlq]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hratio hQ.le).trans_eq (mul_one Q)
  have hrow := (log_row_split hT hH hq v).trans
    ((add_le_add hbare' hder').trans_eq (by change _ = K / S ^ 2; rw [← add_div]))
  have hroot := Real.sqrt_le_sqrt hrow
  rw [Real.sqrt_div hK.le, Real.sqrt_sq hS.le] at hroot
  exact (signedError_le_weightedNorm hT _ _ (log_dominates hq) a ha).trans
    ((mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)).trans_eq (by dsimp only [S, l, K, θ, weightedNorm]; ring))

theorem eventually_prime_log_weight_signed_rate {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * logWeight q k) →
      ‖signedError T (primeHom p) a‖ ≤ C * weightedNorm (logWeight q) a /
        ((Real.log T) ^ cubeExponent d * (1 + Real.log (Real.log T)) ^ q) := by
  let δ := cubeExponent d
  let θ := (1 - δ) / 2
  have hδ : δ < 1 := cubeExponent_lt_one d
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ, δ]; linarith [cubeExponent_nonneg d]
  obtain ⟨P, hP, hbare⟩ := eventually_distinct_prime_bare_dual p hp hinj hslope hD
  obtain ⟨Q, hQ, hder⟩ := eventually_prime_derivative_dual hd p hp hinj hslope hD
  let K := P / θ ^ (2 * q) + Q
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  have hg := Real.tendsto_log_atTop.eventually
    (eventually_log_power_le_rpow (by positivity : 0 ≤ 2 * q) (by linarith : 0 < 1 - δ))
  filter_upwards [hbare, hder, hg, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with T hb he hg hL1 hT a ha
  exact signed_log_of_budgets (zero_lt_one.trans hT) hL1 hP hQ (cubeExponent_nonneg d)
    hδ hq hg (primeHom p) hb he a ha

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
