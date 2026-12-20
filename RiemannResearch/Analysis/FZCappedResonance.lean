import RiemannResearch.Analysis.FMZRealLandauProof
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.Analysis.TentFourierInversion
import Mathlib.Tactic

/-!
# A positive resonance majorant for the actual ordinate spectrum

Use the repository proof of the real-base Landau formula of
Ford, Meng and Zaharescu, Lemma 1 (https://arxiv.org/abs/1511.06814).
RH identifies the complex zero sum with the ordinate sum, with every
copy retained. Freezing the exponential factor at the nearest prime
power costs a bounded kernel error even at exact resonance.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology ArithmeticFunction ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate GeneralFrequencyFMZ MontgomeryPrimeTrace
open MontgomeryPositiveGap MarkedFourierTail TentFourierInversion

theorem landau_ordinate_RH (hRH : RiemannHypothesis) (T u : ℝ) :
    landauSum T u = ordinateSum T u := by
  rw [landauSum_eq_cosh,ordinateSum, sum_eq_copies, sum_eq_copies]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RH_implies_on_line hRH (mem_cutoff.mp i.1.property).1]
  simp

theorem fold_power (T x : ℝ) :
    foldedZeroPower T x = 2 * ‖ordinateSum T (x * Real.log T)‖^2 / flatBandMass T := by
  have hs (u : ℝ) : ordinateSum T (-u) = conj (ordinateSum T u) := by
    rw [ordinateSum,ordinateSum,sum_eq_copies,sum_eq_copies,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ZeroOrdinate.phase,← Complex.exp_conj]
  simp only [foldedZeroPower,projectedZeroPower,bandContour_amplitude_eq_ordinateSum,
    neg_mul,hs,Complex.norm_conj,flatBandMass,two_mul]

theorem folded_continuous (T : ℝ) : Continuous (foldedZeroPower T) := by
  simp_rw [funext (fold_power T)]
  exact (continuous_const.mul ((flatProjected_continuous T).norm.pow 2)).div_const _

def resonance (T x : ℝ) (n : ℕ) :=
  (Λ n : ℝ) / (2*Real.pi) *
    ‖finitePhaseKernel 0 T (x*Real.log T - Real.log n)‖ * Real.exp (-(Real.log n / 2))

theorem resonance_square {T : ℝ} (ht : 1 < T) (x : ℝ) {n : ℕ} (hn : 0 < n) :
    resonance T x n ^ 2 = (Λ n : ℝ)^2 / ((n:ℝ) * Real.log T ^ 2) *
      tentTransform (flatBandMass T) (x - Real.log n / Real.log T) := by
  have hl := Real.log_pos ht
  have hπ := Real.pi_pos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : flatBandAmplitude T (x - Real.log n / Real.log T) =
      finitePhaseKernel 0 T (x * Real.log T - Real.log n) * (unfoldingScale T : ℂ) := by
    rw [flatBandAmplitude,intervalIntegral.integral_mul_const,← integral_phase_eq_finitePhaseKernel,
      sub_mul,div_mul_cancel₀ _ hl.ne']
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    unfold ZeroOrdinate.phase
    congr 1
    push_cast
    ring
  have he : Real.exp (-(Real.log n / 2)) ^ 2 = (n:ℝ)⁻¹ := by
    rw [sq,← Real.exp_add,show -(Real.log n / 2) + -(Real.log n / 2) = -Real.log n by ring,
      Real.exp_neg,Real.exp_log hn']
  rw [← flatBandAmplitude_norm_sq ht,hf,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    resonance,mul_pow,he,mul_pow _ |(unfoldingScale T)|,sq_abs,unfoldingScale]
  field_simp

def resonantSet (T l r : ℝ) := Finset.Ioc ⌊T^l⌋₊ ⌊T^r⌋₊

def packetPower (T l r x : ℝ) := ∑ n ∈ resonantSet T l r, resonance T x n ^ 2

theorem packetPower_nonneg (T l r x : ℝ) : 0 ≤ packetPower T l r x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem kernel_freeze (T u v w : ℝ) (hu : 0 ≤ u) (hw : |w| = |u-v|) :
    ‖finitePhaseKernel 0 T w‖ * Real.exp (-(u/2)) ≤
      ‖finitePhaseKernel 0 T w‖ * Real.exp (-(v/2)) + 1 := by
  have hh := Real.add_one_le_exp ((u-v)/2)
  have h := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(u/2))).le
  rw [← Real.exp_add, show (u-v)/2 + -(u/2) = -(v/2) by ring] at h
  have he := Real.exp_le_one_iff.mpr (show -(u/2) ≤ 0 by linarith)
  have hf : Real.exp (-(u/2)) ≤ Real.exp (-(v/2)) + |u-v|/2 := by
    linarith only [h,mul_le_mul_of_nonneg_right (neg_le_abs (u-v))
      (Real.exp_pos (-(u/2))).le, mul_le_mul_of_nonneg_left he (abs_nonneg (u-v))]
  have hk : ‖finitePhaseKernel 0 T w‖ * |u-v| ≤ 2 := by
    rw [← hw]
    by_cases hz : w = 0
    · simp [hz]
    exact (le_div_iff₀ (abs_pos.mpr hz)).mp (norm_finitePhaseKernel_le hz _ _)
  linarith only [mul_le_mul_of_nonneg_left hf (norm_nonneg (finitePhaseKernel 0 T w)),hk]

private theorem fmz_cost {u L b : ℝ} (hL : 1 ≤ L) (hu : 0 < u) (hu₀ : 1 ≤ u * L)
    (hu₁ : u ≤ b * L) (hb : b ≤ 1) :
    (Real.exp u * (Real.log 2 + u + L)^2 + (Real.log 2 + L)/u) * Real.exp (-(u/2)) ≤
      11 * (Real.exp (b*L/2)*L^2) := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : (Real.log 2 + u + L)^2 ≤ (3*L)^2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)])
      (by linarith [mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ L)]) _
  have h₂ : (Real.log 2 + L)/u ≤ 2*L^2 := by
    rw [div_le_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left hu₀ (show 0 ≤ L by linarith),h2,hL]
  have h₃ : Real.exp (-(u/2)) ≤ Real.exp (b*L/2) := Real.exp_le_exp.mpr (by linarith)
  rw [add_mul,mul_right_comm (Real.exp u),← Real.exp_add, show u + -(u/2) = u/2 by ring]
  have hs := mul_le_mul (Real.exp_le_exp.mpr (show u/2 ≤ b*L/2 by linarith)) h₁
    (sq_nonneg _) (Real.exp_pos _).le
  linarith only [hs,mul_le_mul h₂ h₃ (Real.exp_pos _).le (by positivity)]

def landauCost (C T b : ℝ) := C * (Real.exp (b*Real.log T/2)*Real.log T^2)

private theorem packet_nearest {T a b η x : ℝ} {n : ℕ} (ht : 1 < T) (hL : 1 ≤ Real.log T)
    (he : 4 ≤ η * Real.log T) (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Icc a b)
    (hn : PrimePowerIndex n) (hn' : (n : ℝ) ≤ 4 * Real.exp (x * Real.log T)) :
    let u := x*Real.log T
    let m := (Λ n : ℝ)/(2*Real.pi) * ‖finitePhaseKernel 0 T (u-Real.log n)‖ * Real.exp (-(u/2))
    ∃ y : ℝ, y^2 ≤ packetPower T (max 0 (a-η)) (b+η) x ∧
      m ≤ y + 4*(Real.exp (b*Real.log T/2)*Real.log T^2) := by
  intro u m
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hu : 0 ≤ u := mul_nonneg (ha.trans hx.1) hl.le
  have hub : u ≤ b*Real.log T := mul_le_mul_of_nonneg_right hx.2 hl.le
  have hb' := mul_le_mul_of_nonneg_right hb hl.le
  have hn1 : (1:ℝ) < n := by
    obtain ⟨p,k,hp,hk,rfl⟩ := hn
    exact_mod_cast (one_lt_pow₀ hp.one_lt hk.ne')
  have hn0 : (0:ℝ) < n := zero_lt_one.trans hn1
  have hupp : Real.log n ≤ 4 + u := by
    have h := Real.log_le_log hn0 hn'
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at h
    linarith only [h, Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  let c := (Λ n:ℝ)/(2*Real.pi)
  have hc : 0 ≤ c := by unfold c; positivity
  have hcl : c ≤ Real.log T := by
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    have hπ := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hl.le
    linarith only [ArithmeticFunction.vonMangoldt_le_log (n := n), hupp, hub, hb', hL, hπ]
  have hsize : c ≤ Real.exp (b*Real.log T/2)*Real.log T^2 :=
    hcl.trans ((le_self_pow₀ hL (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))))
  by_cases h : u-Real.log n < 1
  · have hm : n ∈ resonantSet T (max 0 (a-η)) (b+η) := by
      rw [resonantSet,Finset.mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity)]
      rw [Real.rpow_def_of_pos ht0,Real.rpow_def_of_pos ht0]
      constructor
      · apply (Real.lt_log_iff_exp_lt hn0).mp
        rw [mul_max_of_nonneg _ _ hl.le]
        apply max_lt
        · simpa using Real.log_pos hn1
        · linarith only [h, he, mul_le_mul_of_nonneg_right hx.1 hl.le]
      · exact (Real.log_le_iff_le_exp hn0).mp (by linarith)
    refine ⟨resonance T x n, Finset.single_le_sum (f := fun j => resonance T x j ^ 2)
      (fun _ _ => sq_nonneg _) hm,?_⟩
    have hf := mul_le_mul_of_nonneg_left
      (kernel_freeze T u (Real.log n) (u-Real.log n) hu rfl) hc
    change c * ‖finitePhaseKernel 0 T (u-Real.log n)‖ * Real.exp (-(u/2)) ≤
      c * ‖finitePhaseKernel 0 T (u-Real.log n)‖ * Real.exp (-(Real.log n / 2)) + _
    linarith only [hf,hsize,hc]
  · refine ⟨0, by simpa using packetPower_nonneg T (max 0 (a-η)) (b+η) x,?_⟩
    have hw : 1 ≤ |u-Real.log n| := (not_lt.mp h).trans (le_abs_self _)
    have hK := (norm_finitePhaseKernel_le (show u-Real.log n ≠ 0 by linarith) 0 T).trans
      (div_le_self (by norm_num) hw)
    have hy := mul_le_mul (mul_le_mul_of_nonneg_left hK hc)
      (Real.exp_le_one_iff.mpr (show -(u/2) ≤ 0 by linarith)) (Real.exp_pos _).le (by positivity)
    change c * ‖finitePhaseKernel 0 T (u-Real.log n)‖ * Real.exp (-(u/2)) ≤ _
    linarith only [hy,hsize,hc]

theorem square_error {X Y E P η : ℝ} (he : 0 < η) (hx : 0 ≤ X)
    (ha : X ≤ Y + E) (hy : Y ^ 2 ≤ P) :
    X^2 ≤ (1+η)*P + (1+1/η)*E^2 := by
  refine (pow_le_pow_left₀ hx ha 2).trans ?_
  apply (mul_le_mul_iff_right₀ he).mp
  field_simp
  nlinarith only [sq_nonneg (η*Y-E),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ η*(1+η) by positivity)]

def centerRadius (T : ℝ) := 1 / Real.log T^2

theorem power_packet_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a b η x : ℝ}, 1 < T → 1 ≤ Real.log T → 0 < η →
      4 ≤ η * Real.log T → 0 ≤ a → b ≤ 1 → x ∈ Icc a b → centerRadius T ≤ x →
      foldedZeroPower T x ≤ 2 * ((1+η)*packetPower T (max 0 (a-η)) (b+η) x +
        (1+1/η) * landauCost C T b ^ 2) / flatBandMass T := by
  obtain ⟨n,hs,C,hC,hh⟩ := fmzRealLandauFormula_unconditional
  refine ⟨11*C+4,by positivity,?_⟩
  intro T a b η x ht hL he heL ha hb hx hx0
  let u := x * Real.log T
  have hl := Real.log_pos ht
  have hu : 0 < u := mul_pos (lt_of_lt_of_le (by unfold centerRadius; positivity) hx0) hl
  have hu₀ : 1 ≤ u * Real.log T := by
    rw [centerRadius,div_le_iff₀ (by positivity)] at hx0
    simpa only [u,sq,mul_assoc] using hx0
  have hu₁ : u ≤ b * Real.log T := mul_le_mul_of_nonneg_right hx.2 hl.le
  have hk := hh T ht u hu
  rw [landau_ordinate_RH hRH] at hk
  have hn : (n u:ℝ) ≤ 4 * Real.exp u := by
    have h := (hs u hu).2 2 ⟨2,1,by decide,by decide,by norm_num⟩
    norm_num only [Nat.cast_ofNat] at h
    have h' := neg_abs_le (Real.exp u - (n u:ℝ))
    have htwo : |Real.exp u - 2| ≤ Real.exp u + 2 :=
      abs_le.mpr ⟨by linarith [Real.exp_pos u],by linarith⟩
    linarith [Real.one_le_exp_iff.mpr hu.le]
  obtain ⟨y,hy,hmain⟩ := packet_nearest ht hL heL ha hb hx (hs u hu).1 hn
  rw [fold_power]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (square_error he (norm_nonneg _) ?_ hy) (by norm_num)) (flatBandMass_pos ht).le
  let z := (((Λ (n u):ℝ)/(2*Real.pi):ℝ):ℂ) * finitePhaseKernel 0 T (u-Real.log (n u))
  have hnz : ‖z‖ = (Λ (n u):ℝ)/(2*Real.pi) * ‖finitePhaseKernel 0 T (u-Real.log (n u))‖ := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
  have ht₁ : Real.exp (u/2) * ‖ordinateSum T u‖ ≤
      C * (Real.exp u * (Real.log 2+u+Real.log T)^2 + (Real.log 2+Real.log T)/u) + ‖z‖ := by
    have h := norm_sub_le ((Real.exp (u/2):ℂ)*ordinateSum T u + z) z
    rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h
    exact h.trans (add_le_add hk le_rfl)
  have hmul := mul_le_mul_of_nonneg_right ht₁ (Real.exp_pos (-(u/2))).le
  rw [mul_right_comm (Real.exp (u/2)),← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,
    add_mul,mul_assoc C, hnz] at hmul
  have hh' := mul_le_mul_of_nonneg_left (fmz_cost hL hu hu₀ hu₁ hb) hC
  unfold landauCost
  change ‖ordinateSum T u‖ ≤ _
  linarith only [hmul, hh', hmain]

/-- Reverse the Landau comparison on a half-unit neighbourhood of any
integer. When the coefficient is nonzero that integer is the selected
prime power. This does not require a gap estimate between primes. -/
theorem resonance_reverse (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T r x : ℝ} {k : ℕ}, 1 < T → 1 ≤ Real.log T →
      x ∈ Icc (centerRadius T) r → r ≤ 1 → 1 < k → Real.log k ≤ r * Real.log T →
      |Real.exp (x*Real.log T) - (k:ℝ)| < 1/2 →
      resonance T x k ≤ ‖ordinateSum T (x*Real.log T)‖ + landauCost C T r := by
  obtain ⟨n,hs,C,hC,hh⟩ := fmzRealLandauFormula_unconditional
  refine ⟨11*C+1,by positivity,?_⟩
  intro T r x k ht hL hx hr hk hkr hnear
  let u := x * Real.log T
  have hl := Real.log_pos ht
  have hu : 0 < u := mul_pos (lt_of_lt_of_le (by unfold centerRadius; positivity) hx.1) hl
  have hu₀ : 1 ≤ u * Real.log T := by
    have h := hx.1
    rw [centerRadius,div_le_iff₀ (by positivity)] at h
    simpa only [u,sq,mul_assoc] using h
  have hu₁ : u ≤ r * Real.log T := mul_le_mul_of_nonneg_right hx.2 hl.le
  by_cases hn : (Λ k:ℝ) = 0
  · rw [resonance,hn,zero_div,zero_mul,zero_mul]
    unfold landauCost
    positivity
  obtain ⟨p,j,hp,hj,hpj⟩ := (isPrimePow_nat_iff k).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn)
  have hsel := (hs u hu).2 k ⟨p,j,hp,hj,hpj.symm⟩
  have heq : n u = k := by
    change |Real.exp u - (k:ℝ)| < 1/2 at hnear
    have h₁ : (n u:ℝ) < k + 1 := by linarith [(abs_le.mp hsel).1,(abs_lt.mp hnear).2]
    have h₂ : (k:ℝ) < n u + 1 := by linarith [(abs_le.mp hsel).2,(abs_lt.mp hnear).1]
    have h₃ : n u < k + 1 := by exact_mod_cast h₁
    have h₄ : k < n u + 1 := by exact_mod_cast h₂
    omega
  let c := (Λ k:ℝ)/(2*Real.pi)
  let K := finitePhaseKernel 0 T (u-Real.log k)
  have hc : 0 ≤ c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hc' : c ≤ Real.log T := by
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    linarith only [ArithmeticFunction.vonMangoldt_le_log (n:=k), hkr,
      mul_le_mul_of_nonneg_right hr hl.le,mul_le_mul_of_nonneg_left Real.pi_gt_three.le hl.le, hl]
  have hsize : c ≤ Real.exp (r*Real.log T/2)*Real.log T^2 :=
    hc'.trans ((le_self_pow₀ hL (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))))
  have hb := hh T ht u hu
  rw [landau_ordinate_RH hRH,heq] at hb
  have hnorm := norm_sub_le ((Real.exp (u/2):ℂ)*ordinateSum T u + (c:ℂ)*K)
    ((Real.exp (u/2):ℂ)*ordinateSum T u)
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
    norm_mul (Real.exp (u/2):ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    at hnorm
  have hm := mul_le_mul_of_nonneg_right (hnorm.trans (add_le_add hb le_rfl))
    (Real.exp_pos (-(u/2))).le
  rw [add_mul,mul_right_comm (Real.exp (u/2)),← Real.exp_add,add_neg_cancel,
    Real.exp_zero,one_mul,mul_assoc C] at hm
  have hf := mul_le_mul_of_nonneg_left (kernel_freeze T (Real.log k) u (u-Real.log k)
    (Real.log_nonneg (by exact_mod_cast hk.le)) (abs_sub_comm _ _)) hc
  have he := mul_le_mul_of_nonneg_left (fmz_cost hL hu hu₀ hu₁ hr) hC
  change c * ‖K‖ * Real.exp (-(Real.log k/2)) ≤ ‖ordinateSum T u‖ + landauCost (11*C+1) T r
  unfold landauCost
  dsimp only [K] at hm ⊢
  linarith only [hm,hf,he,hsize]

theorem landauCost_vanish (C : ℝ) {b : ℝ} (hb : b < 1) :
    Tendsto (fun T => landauCost C T b ^ 2 / flatBandMass T) atTop (𝓝 0) := by
  have hb' : 0 < 1-b := by linarith
  have ht := Real.tendsto_log_atTop.const_mul_atTop hb'
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp ht).const_mul
    (2 * Real.pi * C^2 / (1-b)^3)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hl := Real.log_pos hT
  have hpos := zero_lt_one.trans hT
  simp only [Function.comp_apply,landauCost,flatBandMass]
  rw [show -((1-b)*Real.log T) = b*Real.log T/2 + b*Real.log T/2 + -Real.log T by ring,
    Real.exp_add,Real.exp_add,Real.exp_neg,Real.exp_log hpos]
  field_simp

/-- info: 'RiemannResearch.Analysis.AnnularPairs.power_packet_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms power_packet_bound

/-- info: 'RiemannResearch.Analysis.AnnularPairs.landauCost_vanish' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms landauCost_vanish

end RiemannResearch.Analysis.AnnularPairs
