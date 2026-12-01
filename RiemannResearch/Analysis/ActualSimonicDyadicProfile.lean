import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroLogExcessIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Explicit dyadic near-line profiles for actual zeta zeros.

A. Simonič, *Explicit zero density estimate for the Riemann zeta-function
near the critical line*, J. Math. Anal. Appl. 491 (2020), 124303, equation (5)
and the count convention on page 1, https://arxiv.org/pdf/1910.08274#page=2.
The source bound is an explicit premise; the strict-to-inclusive transfer,
optimal numerical absorption of its additive error, and integration to
physical log excess are proved here. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Upper dyadic window, using the strict abscissa of Simonič's N(σ,T). -/
def simonicStrictWindow (S σ : ℝ) : ℝ :=
  realSum (2*S) (fun ρ => if S < ρ.im ∧ σ < ρ.re then 1 else 0)

def simonicAbscissa : ℝ := 569/1000
def simonicHeight : ℝ := 10^(50:ℕ)
def simonicExponent (σ : ℝ) : ℝ := 1-(σ-1/2)/4

/-- The source uses the bottom height, strict abscissa, and one explicit range. -/
def SimonicDyadicSource : Prop :=
  ∀ S : ℝ, simonicHeight ≤ S → ∀ σ ∈ Icc (1/2 : ℝ) simonicAbscissa,
    simonicStrictWindow S σ ≤ (5357/1000)*S^(simonicExponent σ)*Real.log S +
      (111/100)*(Real.log S)^2

private theorem lower_height : 1 < simonicHeight := by norm_num [simonicHeight]

private theorem window_le_strict {S t σ : ℝ} (ht : t < σ) :
    rightInclusiveWindow S (2*S) σ ≤ simonicStrictWindow S t := by
  apply realSum_mono
  intro ρ _
  by_cases h : S < ρ.im ∧ σ ≤ ρ.re
  · have he : S < ρ.im ∧ t < ρ.re := ⟨h.1,ht.trans_le h.2⟩
    simp [h,he]
  · simp only [if_neg h]
    split_ifs <;> norm_num

/-- Passing to a threshold from the left restores all occurrences on that
threshold. The endpoint 1/2 of the strict source has its own convention. -/
theorem simonic_inclusiveWindow {S σ : ℝ} (h : SimonicDyadicSource)
    (hS : simonicHeight ≤ S) (hσ : σ ∈ Ioc (1/2 : ℝ) simonicAbscissa) :
    rightInclusiveWindow S (2*S) σ ≤ (5357/1000)*S^(simonicExponent σ)*Real.log S +
      (111/100)*(Real.log S)^2 := by
  have hs : 0 < S := zero_lt_one.trans (lower_height.trans_le hS)
  let g (t:ℝ) := (5357/1000)*Real.exp (Real.log S*simonicExponent t)*Real.log S +
    (111/100)*(Real.log S)^2
  have hg : Continuous g := by unfold g simonicExponent; fun_prop
  rw [Real.rpow_def_of_pos hs]
  change _ ≤ g σ
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds (f := 𝓝[<] σ)) (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlo : ∀ᶠ t in 𝓝[<] σ, 1/2 < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hσ.1)
  filter_upwards [hlo,self_mem_nhdsWithin] with t ht hu
  have hh := h S hS t ⟨ht.le,(show t < σ from hu).le.trans hσ.2⟩
  rw [Real.rpow_def_of_pos hs] at hh
  exact (window_le_strict hu).trans hh

/-- Least leading coefficient which absorbs both terms of equation (5) over
the entire stated range (as a comparison of the explicit numerical profiles). -/
def simonicDyadicCoefficient : ℝ :=
  5357/1000 + (111/100)*Real.log simonicHeight / simonicHeight^(simonicExponent simonicAbscissa)

private theorem profile_comparison {S σ : ℝ} (hS : simonicHeight ≤ S)
    (hσ : σ ≤ simonicAbscissa) :
    (5357/1000)*S^(simonicExponent σ)*Real.log S + (111/100)*(Real.log S)^2 ≤
      simonicDyadicCoefficient * S^(simonicExponent σ)*Real.log S := by
  let X := simonicHeight
  let q := simonicExponent simonicAbscissa
  have hX : 1 < X := lower_height
  have hXp : 0 < X := zero_lt_one.trans hX
  have hs : 0 < S := hXp.trans_le hS
  have hls := Real.log_nonneg (hX.le.trans hS)
  have hlogs : Real.log X ≤ Real.log S := Real.log_le_log hXp hS
  have hLX : Real.log X = 50 * Real.log 10 := by simp [X,simonicHeight,Real.log_pow]
  have h10 := Real.one_sub_inv_le_log_of_pos (show 0<(10:ℝ) by norm_num)
  have hanchor : 1 ≤ q*Real.log X := by
    rw [hLX]
    dsimp [q,simonicExponent,simonicAbscissa]
    norm_num at h10 ⊢
    linarith
  have hxlog := Real.log_pos hX
  have hrel : Real.log S ≤ Real.log X * Real.exp ((Real.log S-Real.log X)*q) := by
    have hexp := Real.add_one_le_exp ((Real.log S-Real.log X)*q)
    nlinarith only [mul_le_mul_of_nonneg_left hexp hxlog.le,
      mul_nonneg (sub_nonneg.mpr hlogs) (sub_nonneg.mpr hanchor)]
  have hpow : X^q * Real.exp ((Real.log S-Real.log X)*q) = S^q := by
    rw [Real.rpow_def_of_pos hXp, Real.rpow_def_of_pos hs, ← Real.exp_add]
    congr 1; ring
  have hqσ : q ≤ simonicExponent σ := by dsimp [q,simonicExponent]; linarith
  have hratio : Real.log S ≤ (Real.log X / X^q)*S^(simonicExponent σ) := calc
    _ ≤ _ := hrel
    _ = (Real.log X / X^q)*S^q := by rw [← hpow]; field_simp [(Real.rpow_pos_of_pos hXp q).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hX.le.trans hS) hqσ)
      (div_nonneg hxlog.le (Real.rpow_nonneg hXp.le _))
  have hh := mul_le_mul_of_nonneg_right hratio hls
  change _ ≤ (5357/1000+(111/100)*Real.log X/X^q)*S^(simonicExponent σ)*Real.log S
  rw [show (111/100:ℝ)*Real.log X/X^q = (111/100)*(Real.log X/X^q) by ring]
  linarith only [hh]

theorem simonic_profile_le_iff {C : ℝ} :
    (∀ S : ℝ, simonicHeight ≤ S → ∀ σ ∈ Icc (1/2:ℝ) simonicAbscissa,
      (5357/1000)*S^(simonicExponent σ)*Real.log S + (111/100)*(Real.log S)^2 ≤
        C*S^(simonicExponent σ)*Real.log S) ↔ simonicDyadicCoefficient ≤ C := by
  constructor
  · intro h
    have he := h _ le_rfl _ ⟨by norm_num [simonicAbscissa],le_rfl⟩
    have hL := Real.log_pos lower_height
    have hP := Real.rpow_pos_of_pos (zero_lt_one.trans lower_height) (simonicExponent simonicAbscissa)
    apply le_of_mul_le_mul_right (a := (simonicHeight^(simonicExponent simonicAbscissa))*Real.log simonicHeight)
      _ (mul_pos hP hL)
    calc
      _ = (5357/1000)*simonicHeight^(simonicExponent simonicAbscissa)*Real.log simonicHeight + (111/100)*(Real.log simonicHeight)^2 := by unfold simonicDyadicCoefficient; field_simp [hP.ne'] <;> ring
      _ ≤ C*simonicHeight^(simonicExponent simonicAbscissa)*Real.log simonicHeight := he
      _ = _ := by ring
  · intro h S hS σ hσ
    exact (profile_comparison hS hσ.2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (zero_lt_one.trans (lower_height.trans_le hS)).le _))
      (Real.log_nonneg (lower_height.le.trans hS)))

/-- A rational rounding of the sharp numerical allowance. The original
5.357 is retained through 46 additional decimal places. -/
theorem simonicDyadicCoefficient_lt :
    simonicDyadicCoefficient < 5357/1000 + 1/(10:ℝ)^(47:ℕ) := by
  have h10 : Real.log 10 = Real.log (5/4) + 3*Real.log 2 := by
    rw [show (10:ℝ) = (5/4)*2^(3:ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have hlo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4)
  have hhi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)
  have hLlo : 11/5 ≤ Real.log 10 := by
    linarith only [h10,hlo,Real.log_two_gt_d9]
  have hLhi : Real.log 10 ≤ 7/3 := by
    linarith only [h10,hhi,Real.log_two_lt_d9]
  have hLX : Real.log simonicHeight = 50 * Real.log 10 := by simp [simonicHeight,Real.log_pow]
  have hp : (10:ℝ)^(49:ℕ) = Real.exp (49*Real.log 10) := by
    calc
      _ = Real.exp (Real.log ((10:ℝ)^(49:ℕ))) := (Real.exp_log (by positivity)).symm
      _ = _ := by simp [Real.log_pow]
  have hD : simonicHeight^(simonicExponent simonicAbscissa) =
      (10:ℝ)^(49:ℕ)*Real.exp ((11/80)*Real.log 10) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans lower_height),hLX,hp,← Real.exp_add]
    congr 1
    dsimp [simonicExponent,simonicAbscissa]
    ring
  have hscale : 521/400 ≤ Real.exp ((11/80)*Real.log 10) := by
    linarith only [Real.add_one_le_exp ((11/80)*Real.log 10), hLlo]
  have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans lower_height) (simonicExponent simonicAbscissa)
  unfold simonicDyadicCoefficient
  suffices h : (111/100)*Real.log simonicHeight / simonicHeight^(simonicExponent simonicAbscissa) < 1/(10:ℝ)^(47:ℕ) by linarith only [h]
  apply (div_lt_iff₀ hpos).2
  rw [hD,hLX]
  calc
    _ ≤ (111/100:ℝ)*(50*(7/3)) := by linarith only [hLhi]
    _ < 1/(10:ℝ)^47*(10^49*(521/400)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hscale (by positivity)) (by positivity)

theorem simonic_inclusiveWindow_oneLog {S σ : ℝ} (h : SimonicDyadicSource)
    (hS : simonicHeight ≤ S) (hσ : σ ∈ Ioc (1/2 : ℝ) simonicAbscissa) :
    rightInclusiveWindow S (2*S) σ ≤ simonicDyadicCoefficient*S^(simonicExponent σ)*Real.log S :=
  (simonic_inclusiveWindow h hS hσ).trans (profile_comparison hS hσ.2)

/-- Exact integration of the original two-term bound up to b=0.569. Beyond
b monotonicity bounds the real-part excess. A zero on the critical line has
zero excess at α=1/2, so that endpoint is included. -/
theorem simonic_dyadic_logExcess {S α : ℝ} (h : SimonicDyadicSource)
    (hS : simonicHeight ≤ S) (hα : α ∈ Icc (1/2 : ℝ) simonicAbscissa) :
    rightLogExcessWindow S (2*S) α ≤ (5357/1000)*
      (4*(S^(simonicExponent α) - S^(simonicExponent simonicAbscissa)) +
        (1-simonicAbscissa)*Real.log S*S^(simonicExponent simonicAbscissa)) +
      (111/100)*(1-α)*(Real.log S)^2 := by
  let b := simonicAbscissa
  let L := Real.log S
  let P (x:ℝ) := Real.exp (L*simonicExponent x)
  let g (x:ℝ) := (5357/1000)*P x*L+(111/100)*L^2
  let F (x:ℝ) := -4*(5357/1000)*P x+(111/100)*L^2*x
  have hs := zero_lt_one.trans (lower_height.trans_le hS)
  have hb : b ≤ 1 := by norm_num [b,simonicAbscissa]
  have hbp : 1/2 < b := by norm_num [b,simonicAbscissa]
  have hg : Continuous g := by dsimp [g,P,simonicExponent]; fun_prop
  have hd (x:ℝ) : HasDerivAt F (g x) x := by
    have he : HasDerivAt (fun t:ℝ => L*simonicExponent t) (L*(-(1/4))) x := by
      unfold simonicExponent
      have hh := ((hasDerivAt_const x (1:ℝ)).sub
        (((hasDerivAt_id x).sub_const (1/2)).div_const 4)).const_mul L
      convert hh using 1 <;> first | rfl | (funext t; rfl) | (simp [id, Pi.sub_def, Pi.mul_def] <;> ring)
    have hp := (Real.hasDerivAt_exp _).comp x he
    have hh := (hp.const_mul (-4*(5357/1000))).add
      ((hasDerivAt_id x).const_mul ((111/100)*L^2))
    convert hh using 1 <;> first | rfl | (funext t; rfl) |
      (simp [P,F,g,Function.comp_def,id,Pi.add_def,Pi.mul_def,simonicExponent] <;> ring)
  have hleft : (∫ t in α..b, rightInclusiveWindow S (2*S) t) ≤ F b-F α := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg.intervalIntegrable α b)]
    rw [intervalIntegral.integral_of_le hα.2,intervalIntegral.integral_of_le hα.2]
    apply integral_mono_ae (intervalIntegrable_rightInclusiveWindow S (2*S) α b).1 (hg.intervalIntegrable α b).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [g,P,L,Real.rpow_def_of_pos hs] using simonic_inclusiveWindow h hS
      (show t ∈ Ioc (1/2:ℝ) simonicAbscissa from ⟨hα.1.trans_lt ht.1,ht.2⟩)
  have hedge : rightInclusiveWindow S (2*S) b ≤ g b := by
    simpa only [g,P,L,Real.rpow_def_of_pos hs] using simonic_inclusiveWindow h hS
      (show b ∈ Ioc (1/2:ℝ) simonicAbscissa from ⟨hbp,le_rfl⟩)
  have hright : (∫ t in b..(1:ℝ), rightInclusiveWindow S (2*S) t) ≤ (1-b)*g b := by
    have hh := intervalIntegral.integral_mono_on hb (intervalIntegrable_rightInclusiveWindow S (2*S) b 1)
      (continuous_const.intervalIntegrable b 1 (μ:=volume)) (g := fun _ => g b) (fun t ht => by
        apply le_trans _ hedge
        apply realSum_mono
        intro ρ _
        split_ifs with h₁ h₂ h₂
        · norm_num
        · exact False.elim (h₂ ⟨h₁.1,ht.1.trans h₁.2⟩)
        all_goals norm_num)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  rw [rightLogExcessWindow_eq_integral_rightInclusiveWindow S (2*S) α (hα.2.trans hb),
    ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_rightInclusiveWindow S (2*S) α b)
      (intervalIntegrable_rightInclusiveWindow S (2*S) b 1)]
  apply (add_le_add hleft hright).trans_eq
  simp only [F,P,g,L,b,Real.rpow_def_of_pos hs]
  ring

#print axioms simonic_profile_le_iff
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.simonic_dyadic_logExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simonic_dyadic_logExcess

end RiemannResearch.Analysis.ActualZeroOrdinate
