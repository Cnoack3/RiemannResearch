import RiemannResearch.Analysis.PlanarPoleMajorant
import RiemannResearch.Analysis.LocalLandauPoles
import RiemannResearch.Analysis.AveragedLandauRectangle
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualInghamDensityBound
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed-strip input for the averaged Landau top
No near-line density conjecture is needed here.
-/
noncomputable section
open MeasureTheory Set Filter Zeta23 Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

theorem three_quarter_linear :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, rightInclusiveCount X (3 / 4) ≤ B * X := by
  obtain ⟨C,H,hC,hH,h⟩ := inghamDensityBound
  refine ⟨C * (25/2:ℝ)^5 + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop H] with X hX
  have h1 := hH.trans_le hX
  have hp : 0 < X := by linarith
  have hl := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<2/25)
  have hl5 := pow_le_pow_left₀ (Real.log_nonneg h1.le) hl 5
  have he := h X hX (3/4) ⟨by norm_num,by norm_num⟩
  apply he.trans
  apply (mul_le_mul_of_nonneg_left hl5 (by positivity)).trans
  rw [div_pow, ← Real.rpow_mul_natCast hp.le]
  rw [← mul_div_assoc,mul_assoc,← Real.rpow_add hp]
  rw [show 3*(1-3/4:ℝ)/(2-3/4)+(2/25:ℝ)*(5:ℕ) = 1 by norm_num, Real.rpow_one]
  norm_num
  linarith

def polePrice (L : ℝ) (ρ : ℂ) : ℝ :=
  4/L + Real.exp 1 * (if 3/4 ≤ ρ.re then 1 else 0)

theorem polePrice_nonneg {L : ℝ} (h : 0 < L) (ρ : ℂ) : 0 ≤ polePrice L ρ := by
  unfold polePrice
  split <;> positivity

theorem polePrice_budget
    (hDensity : ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      rightInclusiveCount X (3 / 4) ≤ B * X) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, realSum (3*T) (polePrice (Real.log T)) ≤ D*T := by
  obtain ⟨A,hA,hN⟩ := exists_count_le_height_log
  obtain ⟨B,hB,hb⟩ := hDensity
  obtain ⟨H,hH⟩ := eventually_atTop.1 hb
  refine ⟨24*A+3*Real.exp 1*B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (9:ℝ),eventually_ge_atTop H] with T hT h
  have hp : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  have hm : Real.log (3*T) ≤ 2*Real.log T := by
    rw [two_mul, ← Real.log_mul hp.ne' hp.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hx : realSum (3*T) (polePrice (Real.log T)) =
      (Ncount 0 (3*T) : ℝ)*(4/Real.log T) + rightInclusiveCount (3*T) (3/4) * Real.exp 1 := by
    rw [← realSum_one,rightInclusiveCount,← realSum_mul_const,← realSum_mul_const,← realSum_add]
    congr 1
    funext ρ
    unfold polePrice
    ring
  rw [hx]
  have hn := (hN (3*T) (by linarith)).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  apply (add_le_add (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 4/Real.log T))
    (mul_le_mul_of_nonneg_right (hH (3*T) (by linarith)) (Real.exp_pos 1).le)).trans_eq
  field_simp
  ring

private theorem one_pole_bound {L u : ℝ} {s ρ : ℂ} (hl : 0 < L) (hu : L / 2 ≤ u)
    (hs : -1 ≤ s.re) (hc : s.re ≤ 1 + 1 / u) (hc' : s.re ≤ 2)
    (hr : IsNontrivialZero ρ) (hd : |ρ.im - s.im| ≤ 2)
    (hx : s.re ≠ ρ.re) (hy : s.im ≠ ρ.im) :
    Real.exp (u*(s.re-1/2)) * (1/‖s-ρ‖) ≤ 8*Real.exp (u*(s.re-1/2)) +
      Real.exp (u/2)*(4*polePrice L ρ)*poleRoot ρ.im s.im*poleRoot ρ.re s.re := by
  have hp : 0 < u := by linarith
  have hm := simple_pole_majorant hx hy
    (abs_lt.mpr ⟨by linarith [hr.2.2],by linarith [hr.2.1]⟩)
    (by rw [abs_sub_comm]; linarith)
  have hn := polePrice_nonneg hl ρ
  have hi := poleRoot_nonneg ρ.im s.im
  have hj := poleRoot_nonneg ρ.re s.re
  by_cases hfar : 7/8 ≤ s.re ∧ ρ.re < 3/4
  · have hdist : 1/8 ≤ ‖s-ρ‖ := by
      have h := Complex.abs_re_le_norm (s-ρ)
      rw [Complex.sub_re] at h
      linarith [le_abs_self (s.re-ρ.re),hfar.1,hfar.2]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1/8) hdist).trans (by norm_num)) (by positivity)
  have he : Real.exp (u*(s.re-1/2)) ≤ Real.exp (u/2)*(4*polePrice L ρ) := by
    by_cases hβ : 3/4 ≤ ρ.re
    · have hh : u*(s.re-1/2) ≤ u/2 + 1 := by
        have h := mul_le_mul_of_nonneg_left hc hp.le
        rw [mul_add, mul_one, mul_one_div_cancel hp.ne'] at h
        linarith
      apply (Real.exp_le_exp.mpr hh).trans
      rw [Real.exp_add,polePrice,if_pos hβ,mul_one]
      exact mul_le_mul_of_nonneg_left
        (by linarith [show 0 ≤ 4/L by positivity, Real.exp_pos 1]) (by positivity)
    have hs' : s.re < 7/8 := lt_of_not_ge (fun h => hfar ⟨h,lt_of_not_ge hβ⟩)
    have hh : u*(s.re-1/2) ≤ u/2-L/16 := by nlinarith
    apply (Real.exp_le_exp.mpr hh).trans
    rw [Real.exp_sub,polePrice,if_neg hβ,mul_zero,add_zero,← mul_one_div (Real.exp (u/2))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (one_div_le_one_div_of_le (by positivity : 0 < L/16)
      (by linarith [Real.add_one_le_exp (L/16)])).trans_eq (by field_simp; norm_num)
  apply le_add_of_nonneg_of_le (by positivity)
  exact (mul_le_mul he hm (by positivity) (by positivity)).trans_eq (by ring)

private theorem sum_poleRoot {a b : ℝ} (hab : a ≤ b) (S : Finset ℂ) (v p : ℂ → ℝ)
    (hv : ∀ ρ, 0 ≤ v ρ) :
    IntervalIntegrable (fun x => ∑ ρ ∈ S, v ρ * poleRoot (p ρ) x) volume a b ∧
    (∫ x in a..b, ∑ ρ ∈ S, v ρ * poleRoot (p ρ) x) ≤ (∑ ρ ∈ S, v ρ) * 8 := by
  let f := fun (ρ : ℂ) (x : ℝ) => v ρ * poleRoot (p ρ) x
  have hi (ρ) (_ : ρ ∈ S) : IntervalIntegrable (f ρ) volume a b :=
    (poleRoot_interval (p ρ) hab).1.const_mul _
  constructor
  · have he : (fun x => ∑ ρ ∈ S, v ρ * poleRoot (p ρ) x) = ∑ ρ ∈ S, f ρ := by
      funext x
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum _ hi
  · rw [intervalIntegral.integral_finsetSum hi,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ρ _
    dsimp [f]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (poleRoot_interval _ hab).2 (hv ρ)

/-- Bound the horizontal integral first, leaving an integrable function of
height. The displayed right side retains every local singularity. -/
theorem centeredTop_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 9 ≤ T → Real.log T/2 ≤ u →
      ∀ᵐ t : ℝ, t ∈ Ioc T (2*T) → ‖centeredTop u t‖ ≤
        C * Real.exp (u/2) +
          (∑ ρ ∈ cutoff (3*T), ((zeroMult ρ : ℝ) * (Real.exp (u/2)*(4*polePrice (Real.log T) ρ))) *
            poleRoot ρ.im t) * 8 := by
  obtain ⟨C,hC,hc⟩ := local_landau_majorant
  refine ⟨18*C*Real.exp 1,by positivity,?_⟩
  intro T u hT hu
  have hl := Real.log_pos (by linarith : 1 < T)
  have hu1 : 1 ≤ u := by
    have hh : 2 ≤ Real.log T := by
      rw [← Real.log_exp 2,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      exact Real.log_le_log (by positivity) (by nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1])
    linarith
  have hp : 0 < u := by linarith
  let c := 1+1/u
  have hcc : -1 ≤ c := by dsimp [c]; linarith [one_div_pos.mpr hp]
  have hcc' : c ≤ 2 := by
    dsimp [c]; linarith [(div_le_one hp).mpr hu1]
  filter_upwards [ae_good_top T] with t ht ht'
  have ht0 : 0 < t := by linarith [ht'.1]
  let v := fun ρ : ℂ => ((zeroMult ρ : ℝ) * (Real.exp (u/2)*(4*polePrice (Real.log T) ρ))) *
            poleRoot ρ.im t
  have hv (ρ) : 0 ≤ v ρ := by
    have hpr := polePrice_nonneg hl ρ
    have hrt := poleRoot_nonneg ρ.im t
    dsimp [v]; positivity
  obtain ⟨hI,hB⟩ := sum_poleRoot hcc (cutoff (3*T)) v Complex.re hv
  let E := fun σ : ℝ => Real.exp (u*(σ-1/2))
  have hE : IntervalIntegrable (fun σ => 9*C*Real.log T * E σ) volume (-1) c :=
    (show Continuous (fun σ => 9*C*Real.log T * E σ) by dsimp [E]; fun_prop).intervalIntegrable _ _
  have hmain : (∫ σ in (-1:ℝ)..c, 9*C*Real.log T * E σ) ≤ 18*C*Real.exp 1*Real.exp (u/2) := by
    rw [intervalIntegral.integral_const_mul]
    dsimp [E]
    simp_rw [mul_sub u]
    rw [intervalIntegral.integral_comp_mul_sub Real.exp hp.ne',integral_exp,smul_eq_mul]
    rw [show u*c-u*(1/2) = 1+u/2 by dsimp [c];field_simp;ring,Real.exp_add]
    rw [← mul_assoc, ← div_eq_mul_inv]
    apply (mul_le_mul ((div_le_iff₀ hp).mpr
      (show 9*C*Real.log T ≤ 18*C*u from by
        linarith only [mul_le_mul_of_nonneg_left hu hC.le]))
      (sub_le_self _ (Real.exp_pos _).le)
      _ (by positivity)).trans_eq
    · ring
    · rw [← Real.exp_add]
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  rw [centeredTop,norm_mul]
  apply (mul_le_mul_of_nonneg_right norm_landau_horizontal_normalizer_le_one (norm_nonneg _)).trans
  rw [one_mul]
  apply le_trans _ (add_le_add hmain hB)
  rw [← intervalIntegral.integral_add hE hI]
  apply intervalIntegral.norm_integral_le_of_norm_le hcc _ (hE.add hI)
  have hnull := ((cutoff (3*T)).finite_toSet.image Complex.re).measure_zero (volume : Measure ℝ)
  have hae : ∀ᵐ σ : ℝ, σ ∉ Complex.re '' (↑(cutoff (3*T)) : Set ℂ) := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hnull
  filter_upwards [hae] with σ hσ hs
  let s := (σ:ℂ)+t*I
  have sre : s.re = σ := by simp [s]
  have sim : s.im = t := by simp [s]
  have hσ1 : -1 ≤ s.re := by rw [sre]; exact hs.1.le
  have hσ2 : s.re ≤ 2 := by rw [sre];exact hs.2.trans hcc'
  have hζ : riemannZeta s ≠ 0 :=
    fun hz => ht ht' ht0 s (positive_zero_in_strip hz (sim.symm ▸ ht0)) sim
  obtain ⟨S,hS,hw,hm,hz⟩ := hc T hT s (by rw [sim];exact ⟨ht'.1.le,ht'.2⟩) hσ1 hσ2 hζ
  rw [norm_mul,Complex.norm_exp]
  have hreal : ((u : ℂ) * (s - 1/2)).re = u*(σ-1/2) := by simp [s]
  change Real.exp (((u:ℂ)*(s-1/2)).re) * ‖logDeriv riemannZeta s‖ ≤ _
  rw [hreal]
  apply (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans
  change E σ * (C*Real.log T + _) ≤ _
  rw [mul_add,Finset.mul_sum]
  have hsum : (∑ ρ ∈ S, E σ * ((zeroMult ρ : ℝ) / ‖s-ρ‖)) ≤
      (∑ ρ ∈ S, (zeroMult ρ : ℝ))*(8*E σ) + ∑ ρ ∈ S, v ρ*poleRoot ρ.re σ := by
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ρ hρ
    have hnt := (mem_cutoff.mp (hS hρ)).1
    have h₁ : s.re ≠ ρ.re := by
      rw [sre]; exact fun he => hσ ⟨ρ,hS hρ,he.symm⟩
    have h₂ : s.im ≠ ρ.im := by rw [sim];exact (ht ht' ht0 ρ hnt).symm
    have h := one_pole_bound hl hu hσ1 (sre.symm ▸ hs.2) hσ2 hnt (hw ρ hρ) h₁ h₂
    rw [sre,sim] at h
    dsimp [E,v]
    convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (zeroMult ρ)) using 1 <;> ring
  have hsub : (∑ ρ ∈ S, v ρ*poleRoot ρ.re σ) ≤
      ∑ ρ ∈ cutoff (3*T), v ρ*poleRoot ρ.re σ :=
    Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun ρ _ _ => mul_nonneg (hv ρ) (poleRoot_nonneg _ _))
  have hx := mul_le_mul_of_nonneg_right hm (show 0 ≤ 8*E σ by dsimp [E]; positivity)
  change E σ * _ + _ ≤ 9*C*Real.log T*E σ + _
  linarith only [hsum,hsub,hx]

theorem averaged_left_top {M A : ℝ} (hM : 0 < M) (hA : 8 ≤ A)
    (hDensity : ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      rightInclusiveCount X (3 / 4) ≤ B * X) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.log T/2 ≤ u →
      ∀ g : ℝ → ℝ, (∀ t ∈ Icc T (2 * T), |g t| ≤ M / T) →
        ‖heightAverage T g (fun t => leftLandauLine A t u + centeredTop u t)‖ ≤
          B * Real.exp (u/2) := by
  obtain ⟨C,hC,hc⟩ := centeredTop_majorant
  obtain ⟨D,hD,hd⟩ := polePrice_budget hDensity
  let J := 9+2*∑' k, mangoldtSquareCoeff k
  have hJ : 0 < J := by
    have h : 0 ≤ ∑' k, mangoldtSquareCoeff k := tsum_nonneg mangoldtSquareCoeff_nonneg
    dsimp [J]; positivity
  refine ⟨M*(16*J+C+256*D),by positivity,?_⟩
  filter_upwards [hd,eventually_ge_atTop A,eventually_ge_atTop (9:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with T hdt ha ht hl
  intro u hu g hg
  have hp : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have hl0 : 0 < Real.log T := by linarith
  have ht2 : T ≤ 2*T := by linarith
  let Q := Real.exp (u/2)
  have hQ : 0 < Q := Real.exp_pos _
  have hLQ : Real.log T ≤ 4*Q := by
    unfold Q
    linarith [Real.add_one_le_exp (u/2)]
  let v := fun ρ : ℂ => (zeroMult ρ : ℝ) * (Q*(4*polePrice (Real.log T) ρ))
  have hv (ρ) : 0 ≤ v ρ := by
    have h := polePrice_nonneg hl0 ρ
    dsimp [v]; positivity
  obtain ⟨hi,he⟩ := sum_poleRoot ht2 (cutoff (3*T)) v Complex.im hv
  have hsum : (∑ ρ ∈ cutoff (3*T), v ρ) ≤ (4*Q)*(D*T) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hdt (by positivity : 0 ≤ 4*Q))
    rw [realSum,Finset.mul_sum]
    exact Finset.sum_le_sum fun ρ _ => by dsimp [v,Q]; exact le_of_eq (by ring)
  let H := fun t : ℝ => ∑ ρ ∈ cutoff (3*T), v ρ * poleRoot ρ.im t
  let E := (16*J+C)*Q
  have hI : IntervalIntegrable (fun t => E + H t * 8) volume T (2*T) :=
    intervalIntegrable_const.add (hi.mul_const _)
  unfold heightAverage
  apply (intervalIntegral.norm_integral_le_of_norm_le ht2 _ (hI.const_mul (M/T))).trans
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      intervalIntegrable_const (hi.mul_const 8),intervalIntegral.integral_const,
      smul_eq_mul,intervalIntegral.integral_mul_const]
    have hbb := he.trans (mul_le_mul_of_nonneg_right hsum (by norm_num))
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hbb (by norm_num : (0:ℝ) ≤ 8)))
        (by positivity : 0 ≤ M / T)).trans_eq
    dsimp [E,Q]; field_simp; ring
  · filter_upwards [hc T u ht hu] with t htop ht'
    have hlog : Real.log t ≤ 2*Real.log T := by
      rw [two_mul,← Real.log_mul hp.ne' hp.ne']
      exact Real.log_le_log (hp.trans ht'.1) (by nlinarith [ht'.2])
    have hleft : ‖leftLandauLine A t u‖ ≤ 16*J*Q := by
      apply (norm_leftLandauLine_le_log_budget A t u _ hA (ha.trans ht'.1.le)
        hu0 (by linarith) hlog).trans
      have h1 : 1 + 1/u ≤ 2 := by linarith [(div_le_one hu0).mpr (by linarith : (1:ℝ) ≤ u)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 hJ.le)
        (mul_le_mul_of_nonneg_left hLQ (by norm_num : (0:ℝ) ≤ 2))
        (by positivity) (by positivity)).trans_eq (by ring)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul (hg t ⟨ht'.1.le,ht'.2⟩) _ (norm_nonneg _) (by positivity)
    apply ((norm_add_le _ _).trans (add_le_add hleft (htop ht'))).trans_eq
    dsimp [E,H,v,Q]
    ring

end RiemannResearch.Analysis.ActualZeroOrdinate
