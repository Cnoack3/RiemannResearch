import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Nth
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualPrimeTorusFMZ
import RiemannResearch.Analysis.ActualPrimeTorusFMZSeries
import RiemannResearch.Analysis.PrimeTorusMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-occurrence prime cosine moments

Ford–Zaharescu, §3, https://ford126.web.illinois.edu/wwwpapers/fz.pdf.
We use the repository's unconditional rational FMZ remainder, including the
horizontal correction. The estimate is uniform in the numerator and denominator.
See RH/PrimeOrbitHermitianEdge.md for the method-of-moments argument.
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem rationalLandauMain_le_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    rationalLandauMain n m ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hn : 0 < n := by omega
  have hx : 0 < (n:ℝ)/m := by positivity
  have hs := Real.sqrt_pos.mpr hx
  rw [rationalLandauMain_eq_vonMangoldt_div_sqrt hm hmn]
  split_ifs with hd
  · apply (div_le_one (mul_pos (by positivity) hs)).2
    have hq : ((n/m : ℕ) : ℝ) = (n:ℝ)/m := Nat.cast_div hd hm0.ne'
    have h := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hx.le] at h
    calc
      _ ≤ Real.log ((n/m : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ _ := by rw [hq]; nlinarith [Real.pi_gt_three, mul_pos (sub_pos.mpr Real.pi_gt_three) hs]
  · norm_num

theorem rationalFMZMain_norm_le_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ‖rationalFMZMain n m‖ ≤ 1 := by
  unfold rationalFMZMain
  split_ifs with h h'
  · simpa [abs_of_nonneg (rationalLandauMain_nonneg n m)] using rationalLandauMain_le_one hm h
  · simpa [abs_of_nonneg (rationalLandauMain_nonneg m n)] using rationalLandauMain_le_one hn h'
  · simp

/-- The cutoff-dependent character bound includes rational frequencies close to zero
and the exact subtraction for constant characters. No density hypothesis is supplied. -/
theorem eventually_normalized_rational_character_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      horizontalLogRate T * rationalModeWeight n m ^ 2 ≤ 1 →
      ‖centeredRationalOrdinate T n m / (Ncount 0 T : ℂ)‖ ≤ C / Real.log T := by
  obtain ⟨B,hB,hbound⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  refine ⟨(B+1)*(16*Real.pi), by positivity, ?_⟩
  filter_upwards [hbound, eventually_count_ge_log, eventually_gt_atTop (1:ℝ)]
    with T hmode hcount hT n m hn hm hw
  have hTp : 0 < T := by linarith
  have hL := Real.log_pos hT
  have hπ := Real.pi_pos
  have hN : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  have h1 := norm_sub_le (centeredRationalOrdinate T n m / (T:ℂ) - rationalFMZMain n m)
    (-rationalFMZMain n m)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
  have hr := hmode n m hn hm
  have hmain := rationalFMZMain_norm_le_one hn hm
  have ht : ‖centeredRationalOrdinate T n m / (T:ℂ)‖ ≤ B+1 := by
    nlinarith [mul_le_mul_of_nonneg_left hw hB.le]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp, div_le_iff₀ hTp] at ht
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hN hL]
  have hcount' : T * Real.log T ≤ (16*Real.pi) * (Ncount 0 T : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hcount (show 0 ≤ 16*Real.pi by positivity)
    field_simp at h
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right ht hL.le,
    mul_le_mul_of_nonneg_left hcount' (by linarith : 0 ≤ B+1)]

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimeOrbitCosine
open MeasureTheory ProbabilityTheory PrimeTorusHaar ActualZeroOrdinate ActualPrimeTorusFMZ

/-- Two signed Fourier characters per prime. On the physical orbit each pair is
twice the cosine, so this normalization is sqrt(2/K) times the sum of cosines. -/
def signedMode {ι : Type*} [DecidableEq ι] (i : ι × Bool) : ι → ℤ :=
  Pi.single i.1 (if i.2 then 1 else -1)

def cosinePolynomial (ι : Type*) [Fintype ι] [DecidableEq ι] : C(Torus ι, ℂ) :=
  ∑ i : ι × Bool, (((Real.sqrt (2*Fintype.card ι))⁻¹ : ℝ) : ℂ) • character (signedMode i)

/-- Evaluation on a physical ordinate gives the real cosine sum with the exact
normalizing constant. In particular the r-th power models the ordinary r-th moment. -/
theorem cosinePolynomial_at_ordinate (P : Finset ℕ) (t : ℝ) :
    cosinePolynomial P (primeOrbit P t) =
      ((2 / Real.sqrt (2*P.card) * ∑ p : P, Real.cos (t * Real.log (p:ℕ)) : ℝ) : ℂ) := by
  classical
  have hsingle (p : P) (b : Bool) :
      character (signedMode (p,b)) (primeOrbit P t) =
        Complex.exp (Complex.I *
          ((((if b then 1 else -1 : ℤ) : ℝ) * Real.log (p:ℕ) * t : ℝ) : ℂ)) := by
    rw [character_apply, Finset.prod_eq_single p]
    · simpa only [signedMode, Pi.single_eq_same, primeOrbit] using
        PrimePhaseTorus.fourier_primePhase (p:ℕ) (if b then 1 else -1) t
    · intro q _ hq
      simp [signedMode, hq]
    · simp
  have hpair (p : P) :
      (∑ b : Bool, character (signedMode (p,b)) (primeOrbit P t)) =
        2 * (Real.cos (t * Real.log (p:ℕ)) : ℂ) := by
    simp only [Fintype.sum_bool, hsingle]
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    simp only [one_mul, neg_mul, mul_neg]
    ring_nf
  simp only [cosinePolynomial, Fintype.sum_prod_type, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Fintype.card_coe, ← Finset.mul_sum, hpair,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_ofNat]
  push_cast
  ring

/-- The exact signed difference of the two r-th moments, expanded over all words. -/
theorem cosine_moment_difference (P : Finset ℕ) (T : ℝ) (r : ℕ) :
    let Δ := (Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)
    Δ (cosinePolynomial P ^ r) =
      ∑ w : Fin r → P × Bool,
        ((((Real.sqrt (2*P.card))⁻¹ : ℝ) : ℂ)^r) •
          Δ (character (∑ j, signedMode (w j))) := by
  classical
  dsimp only
  unfold cosinePolynomial
  rw [polynomial_power_expansion, map_sum]
  simp [map_smul]

/-- A uniform signed-word discrepancy epsilon costs exactly the absolute coefficient
mass (sqrt(2K))^r, even for repeated primes and opposite signs. -/
theorem cosine_moment_error_le (P : Finset ℕ) (hP : 0 < P.card) (T : ℝ) (r : ℕ)
    (ε : ℝ) (hw : ∀ w : Fin r → P × Bool,
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
        (character (∑ j, signedMode (w j)))‖ ≤ ε) :
    ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
      (cosinePolynomial P ^ r)‖ ≤ (Real.sqrt (2*P.card))^r * ε := by
  classical
  rw [cosine_moment_difference]
  apply (_root_.norm_sum_le _ _).trans
  let s := Real.sqrt (2*P.card)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s*s = 2*P.card := by
    simpa [s, pow_two] using (Real.sq_sqrt (show (0:ℝ) ≤ 2*P.card by positivity))
  calc
    _ ≤ ∑ _w : Fin r → P × Bool, s⁻¹^r * ε := by
      apply Finset.sum_le_sum
      intro w _
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs)]
      exact mul_le_mul_of_nonneg_left (hw w) (by positivity)
    _ = s^r * ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      rw [← mul_assoc, ← mul_pow]
      congr 2
      field_simp
      linarith

/-- The arithmetic estimate applies to the whole signed word expansion at once.
Here M bounds log p for the primes in P. The cost grows with the word length,
independently of the ambient number of Fourier coordinates. -/
theorem eventually_cosine_moment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (r : ℕ) (M : ℝ),
      0 < P.card → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Real.log p ≤ M) →
      horizontalLogRate T * (1+r*M)^2 ≤ 1 →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P))
        (cosinePolynomial P ^ r)‖ ≤ (Real.sqrt (2*P.card))^r * (C/Real.log T) := by
  classical
  obtain ⟨C,hC,h⟩ := eventually_normalized_rational_character_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_count_ge_log, eventually_gt_atTop (1:ℝ)]
    with T hbound hcount hT P r M hcard hp hM hbudget
  apply cosine_moment_error_le P hcard
  intro w
  let k : ℕ → ℤ := fun p => if h : p ∈ P then ∑ j, signedMode (w j) ⟨p,h⟩ else 0
  have hk (p : P) : k p = (∑ j, signedMode (w j)) p := by simp [k,p.property]
  have hmode : (fun p : P => k p) = ∑ j, signedMode (w j) := funext hk
  let a := PrimePhaseTorus.primeNumerator P k
  let b := PrimePhaseTorus.primeDenominator P k
  have ha : 1 ≤ a := PrimePhaseTorus.primeProduct_pos P _ hp
  have hb : 1 ≤ b := PrimePhaseTorus.primeProduct_pos P _ hp
  have hweight : rationalModeWeight a b ≤ 1+r*M := by
    change primeModeWeight P k ≤ _
    rw [primeModeWeight_eq P k hp]
    apply add_le_add_right
    rw [← Finset.sum_attach]
    calc
      _ ≤ ∑ p : P, ∑ j, |(signedMode (w j) p : ℝ)| * Real.log (p:ℕ) := by
        apply Finset.sum_le_sum
        intro p _
        rw [hk, Finset.sum_apply, Int.cast_sum, ← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        exact Real.log_nonneg (by exact_mod_cast (hp p p.property).one_le)
      _ = ∑ j, Real.log ((w j).1 : ℕ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp [signedMode, Pi.single_apply, apply_ite, ite_mul]
      _ ≤ ∑ _j : Fin r, M := Finset.sum_le_sum (fun j _ => hM _ (w j).1.property)
      _ = _ := by simp
  have hrate : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) (Real.log_pos hT).le
  have hw0 : 0 ≤ rationalModeWeight a b := by unfold rationalModeWeight; positivity
  have hword := hbound a b ha hb ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw0 hweight 2) hrate).trans hbudget)
  have hn : (Ncount 0 T : ℂ) ≠ 0 := by
    have ht : 0 < T := by linarith
    have hl := Real.log_pos hT
    have hn' : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
    exact_mod_cast hn'.ne'
  have he := centered_character_eq_rational P k hp T
  rw [hmode] at he
  change ‖centeredRationalOrdinate T (PrimePhaseTorus.primeNumerator P k)
    (PrimePhaseTorus.primeDenominator P k) / (Ncount 0 T : ℂ)‖ ≤ _ at hword
  rw [← he, sub_div, mul_div_cancel_left₀ _ hn] at hword
  simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul] using hword

/-- The first K primes, indexed from 2. -/
def firstPrimes (K : ℕ) : Finset ℕ := (Finset.range K).image (Nat.nth Nat.Prime)

private theorem nth_prime_le_two_pow (j : ℕ) : Nat.nth Nat.Prime j ≤ 2^(j+1) := by
  induction j with
  | zero =>
    apply (Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime 0).2
    norm_num
  | succ j ih =>
    have hprime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
    obtain ⟨p,hp,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hprime.ne_zero
    apply le_trans ((Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime (j+1)).2
      (show p.Prime ∧ _ from ⟨hp, fun i hi => lt_of_le_of_lt
        (Nat.nth_monotone Nat.infinite_setOfPred_prime (show i ≤ j by omega)) hlt⟩))
    change p ≤ 2 * Nat.nth Nat.Prime j at hle
    exact hle.trans (by simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using
      Nat.mul_le_mul_left 2 ih)

/-- Bertrand's bound gives a uniform logarithmic size bound for the first K primes. -/
theorem firstPrimes_spec (K : ℕ) :
    (firstPrimes K).card = K ∧
    ∀ p ∈ firstPrimes K, p.Prime ∧ Real.log p ≤ (K:ℝ) := by
  refine ⟨by simp [firstPrimes, Finset.card_image_of_injective _ (Nat.nth_injective
    Nat.infinite_setOfPred_prime)], ?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
  have h := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  refine ⟨h, ?_⟩
  have hub : (Nat.nth Nat.Prime j : ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast nth_prime_le_two_pow j
  have hl := Real.log_le_log (Nat.cast_pos.mpr h.pos) hub
  rw [Real.log_pow] at hl
  have hj' : ((j+1:ℕ):ℝ) ≤ (K:ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  nlinarith [mul_nonneg (show 0 ≤ ((j+1:ℕ):ℝ) by positivity) (show 0 ≤ 1-Real.log 2 by linarith)]

private theorem cutoff_power_over_log (K : ℝ → ℕ)
    (hK : Tendsto K atTop atTop)
    (hs : (fun T : ℝ => Real.log (K T : ℝ)) =o[atTop] (fun T => Real.log (Real.log T)))
    (r : ℕ) (d : ℝ) (hd : 0 < d) :
    Tendsto (fun T : ℝ => (K T : ℝ)^r / (Real.log T)^d) atTop (𝓝 0) := by
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hb := hs.bound (show 0 < d/(2*(r+1:ℝ)) by positivity)
  have hneg : Tendsto (fun T : ℝ => -(d/2 * Real.log (Real.log T))) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (hll.const_mul_atTop (by positivity : 0 < d/2))
  apply squeeze_zero' _ _ (Real.tendsto_exp_atBot.comp hneg)
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hL
    exact div_nonneg (by positivity) (Real.rpow_nonneg hL.le _)
  filter_upwards [hb,hK.eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with T h hk hl
  have hk' : 1 ≤ (K T : ℝ) := by exact_mod_cast hk
  have hk0 : (0:ℝ) < K T := lt_of_lt_of_le zero_lt_one hk'
  have hl0 := Real.log_pos hl
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hk'), abs_of_pos hl0] at h
  have h' : Real.log (K T : ℝ) * (2*((r:ℝ)+1)) ≤ d * Real.log (Real.log T) := by
    rw [div_mul_eq_mul_div] at h
    exact (le_div_iff₀ (by positivity)).mp h
  rw [← Real.rpow_natCast (K T : ℝ), Real.rpow_def_of_pos hk0,
    Real.rpow_def_of_pos (zero_lt_one.trans hl), ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.log_nonneg hk']

/-- For log K = o(log log T), every fixed actual cosine moment agrees with its
product-Haar moment up to a term tending to zero. -/
theorem first_primes_moment_transfer (K : ℝ → ℕ) (hK : Tendsto K atTop atTop)
    (hs : (fun T : ℝ => Real.log (K T : ℝ)) =o[atTop] (fun T => Real.log (Real.log T)))
    (r : ℕ) :
    Tendsto (fun T : ℝ => ((Ncount 0 T : ℂ)⁻¹ • sampleFunctional (firstPrimes (K T)) T -
      haarIntegral (ι := firstPrimes (K T))) (cosinePolynomial (firstPrimes (K T)) ^ r))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := eventually_cosine_moment_bound
  have hsmall := cutoff_power_over_log K hK hs r 1 zero_lt_one
  simp only [Real.rpow_one] at hsmall
  have hD := cutoff_power_over_log K hK hs 2 (1/2) (by norm_num)
  have hlog : Tendsto (fun T : ℝ => (Real.log (Real.log T))^2 / (Real.log T)^(1/2:ℝ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_two] using
      ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop)
  have hbudget := ((hlog.mul hD).const_mul ((1+(r:ℝ))^2)).eventually_le_const
    (show ((1+(r:ℝ))^2)*((0:ℝ)*0) < 1 by simp)
  have hz := hsmall.const_mul (2^r*C)
  simp only [mul_zero] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [h,hbudget,hK.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)]
    with T hT hb hk ht
  have hL := Real.log_pos ht
  have hk' : (1:ℝ) ≤ K T := by exact_mod_cast hk
  obtain ⟨hcard,hp⟩ := firstPrimes_spec (K T)
  have hsq : (Real.log T)^(1/2:ℝ) * (Real.log T)^(1/2:ℝ) = Real.log T := by
    rw [← Real.rpow_add hL]; norm_num
  have hmajor : horizontalLogRate T * (1+r*(K T:ℝ))^2 ≤ 1 := by
    have hw : (1+r*(K T:ℝ))^2 ≤ ((1+r)*(K T:ℝ))^2 := by
      apply pow_le_pow_left₀ (by positivity); nlinarith
    calc
      _ ≤ horizontalLogRate T * (((1+r)*(K T:ℝ))^2) :=
        mul_le_mul_of_nonneg_left hw (div_nonneg (sq_nonneg _) hL.le)
      _ = (1+(r:ℝ))^2 * ((Real.log (Real.log T))^2 / (Real.log T)^(1/2:ℝ) *
          ((K T:ℝ)^2 / (Real.log T)^(1/2:ℝ))) := by
        unfold horizontalLogRate
        rw [div_mul_div_comm, hsq]; ring
      _ ≤ 1 := hb
  have hc := hT (firstPrimes (K T)) r (K T) (by omega) (fun p h => (hp p h).1)
    (fun p h => (hp p h).2) hmajor
  rw [hcard] at hc
  apply hc.trans
  have hroot : Real.sqrt (2*(K T:ℝ)) ≤ 2*(K T:ℝ) := by
    apply (Real.sqrt_le_iff).2; constructor <;> nlinarith [sq_nonneg ((K T:ℝ)-1)]
  calc
    _ ≤ (2*(K T:ℝ))^r * (C/Real.log T) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The real-valued observable of one ordinate, with the first K prime phases. -/
def physicalCosine (K : ℕ) (t : ℝ) : ℝ :=
  2 / Real.sqrt (2*K) * ∑ p : firstPrimes K, Real.cos (t * Real.log (p:ℕ))

open scoped Classical in
private def physicalPMF (T : ℝ) (K : ℕ) : PMF ℝ :=
  if _h : Nonempty (Copies T) then
    (PMF.uniformOfFintype (Copies T)).map (fun i => physicalCosine K (copyOrdinate T i))
  else PMF.pure 0

/-- The empirical law gives each occurrence the same mass, including repeated zeros. -/
def physicalLaw (T : ℝ) (K : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(physicalPMF T K).toMeasure, inferInstance⟩

private theorem physical_moment (T : ℝ) (K r : ℕ) (hN : 0 < Ncount 0 T) :
    Integrable (fun x : ℝ => x^r) (physicalLaw T K) ∧
      ((∫ x : ℝ, x^r ∂(physicalLaw T K) : ℝ) : ℂ) = (Ncount 0 T : ℂ)⁻¹ *
        sampleFunctional (firstPrimes K) T (cosinePolynomial (firstPrimes K) ^ r) := by
  classical
  let : MeasurableSpace (Copies T) := ⊤
  have : DiscreteMeasurableSpace (Copies T) := ⟨fun _ => trivial⟩
  have hne : Nonempty (Copies T) := Fintype.card_pos_iff.mp ((card_copies T).symm ▸ hN)
  let := hne
  let p := PMF.uniformOfFintype (Copies T)
  let f := fun i : Copies T => physicalCosine K (copyOrdinate T i)
  have hf : Measurable f := Measurable.of_discrete
  have he : (physicalLaw T K : Measure ℝ) = p.toMeasure.map f := by
    change (physicalPMF T K).toMeasure = _
    unfold physicalPMF
    rw [dif_pos hne]
    exact (PMF.toMeasure_map f p hf).symm
  rw [he]
  constructor
  · exact (integrable_map_measure (by fun_prop) hf.aemeasurable).2 (.of_finite)
  · rw [integral_map hf.aemeasurable (by fun_prop), PMF.integral_eq_sum]
    simp only [p, PMF.uniformOfFintype_apply, card_copies, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow,
      sampleFunctional_apply, sum_eq_copies, ContinuousMap.pow_apply, cosinePolynomial_at_ordinate]
    simp [f, physicalCosine, (firstPrimes_spec K).1, copyOrdinate]

/-- The moment comparison for the physical empirical probability measure itself.
Every zero occurrence has weight 1/N, including copies at a repeated ordinate. -/
theorem first_primes_empirical_moment_transfer (K : ℝ → ℕ) (hK : Tendsto K atTop atTop)
    (hs : (fun T : ℝ => Real.log (K T : ℝ)) =o[atTop] (fun T => Real.log (Real.log T)))
    (r : ℕ) :
    (∀ᶠ T : ℝ in atTop, Integrable (fun x : ℝ => x^r) (physicalLaw T (K T))) ∧
      Tendsto (fun T : ℝ => ((∫ x : ℝ, x^r ∂(physicalLaw T (K T)) : ℝ) : ℂ) -
        haarIntegral (cosinePolynomial (firstPrimes (K T)) ^ r)) atTop (𝓝 0) := by
  have hm := eventually_count_pos.mono (fun T h => physical_moment T (K T) r h)
  refine ⟨hm.mono (fun _ h => h.1), (first_primes_moment_transfer K hK hs r).congr' ?_⟩
  filter_upwards [hm] with T h
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h.2]

/-- Gaussian weak convergence for the actual sample, from Gaussian Haar moments
and the real method of moments (Billingsley, Probability and Measure, 3rd ed.,
Theorem 30.2). The latter is a premise about probability laws on the real line. -/
theorem first_primes_gaussian_of_moment_method
    (K : ℝ → ℕ) (hK : Tendsto K atTop atTop)
    (hs : (fun T : ℝ => Real.log (K T : ℝ)) =o[atTop] (fun T => Real.log (Real.log T)))
    (hHaar : ∀ r : ℕ, Tendsto (fun T : ℝ =>
      haarIntegral (cosinePolynomial (firstPrimes (K T)) ^ r)) atTop
        (𝓝 ((∫ x : ℝ, x^r ∂gaussianReal 0 1 : ℝ) : ℂ)))
    (hmethod : ∀ law : ℝ → ProbabilityMeasure ℝ,
      (∀ r : ℕ, (∀ᶠ T : ℝ in atTop, Integrable (fun x : ℝ => x^r) (law T)) ∧
        Tendsto (fun T : ℝ => ((∫ x : ℝ, x^r ∂(law T) : ℝ) : ℂ)) atTop
          (𝓝 ((∫ x : ℝ, x^r ∂gaussianReal 0 1 : ℝ) : ℂ))) →
      Tendsto law atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) :
    Tendsto (fun T => physicalLaw T (K T)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply hmethod
  intro r
  obtain ⟨hi, he⟩ := first_primes_empirical_moment_transfer K hK hs r
  exact ⟨hi, by simpa only [sub_add_cancel, zero_add] using he.add (hHaar r)⟩

end RiemannResearch.Analysis.PrimeOrbitCosine
