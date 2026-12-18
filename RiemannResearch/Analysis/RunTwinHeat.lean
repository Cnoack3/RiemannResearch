/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Tactic.Push
import RiemannResearch.Analysis.RunTriangleWindows
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.HeatPrimeInversion
import RiemannResearch.Analysis.RunOddSupport
import RiemannResearch.Analysis.RunOddLimit
import RiemannResearch.Analysis.RunGaussianRemainder
import RiemannResearch.Analysis.RunOddSummable
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A lag-two test for Gaussian prime sums

Source: user-proposed application of band saturation to twin primes.
The shift is on integer prime sites, while the jump test in RunPrimeBandSaving
shifts the index of a Gaussian observation. The two operations differ.

The upper endpoint is included. At the lower site keep residue 2 modulo 3,
which excludes every square and loses only the pair (3,5) among twins.
The upper site uses von Mangoldt with all squares removed.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest PrimeWordSampling

namespace TwinHeat

def sites (h : ℝ) := Finset.Icc 2 ⌊Real.exp (2*h)⌋₊

def atom (j : ℕ) (h : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then Real.log n * heatWeight h (h / j) (Real.log n) else 0

def upper (j : ℕ) (h : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsSquare n then 0 else (Λ n : ℝ) * heatWeight h (h / j) (Real.log n)

def lower (j : ℕ) (h : ℝ) (n : ℕ) : ℝ :=
  if n % 3 = 2 then (Λ n : ℝ) * heatWeight h (h / j) (Real.log n) else 0

def prior (j : ℕ) (h : ℝ) (n : ℕ) : ℝ :=
  if n % 3 = 2 then atom j h n else 0

def overlap (j : ℕ) (h : ℝ) : ℝ :=
  ∑ n ∈ sites h, min (atom j h n) (prior j h (n-2))

def variation (j : ℕ) (h : ℝ) : ℝ :=
  ∑ n ∈ sites h, max (upper j h n - lower j h (n-2)) 0

def variationReading (j : ℕ) (h : ℝ) : ℝ :=
  (runMain j h - variation j h) / runScale j h

theorem atom_nonneg (j : ℕ) (h : ℝ) (n : ℕ) : 0 ≤ atom j h n := by
  unfold atom
  split
  · rename_i hp
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (heatWeight_nonneg _ _ _)
  · exact le_rfl

theorem prior_nonneg (j : ℕ) (h : ℝ) (n : ℕ) : 0 ≤ prior j h n := by
  unfold prior
  split
  · exact atom_nonneg _ _ _
  · exact le_rfl

theorem overlap_nonneg (j : ℕ) (h : ℝ) : 0 ≤ overlap j h :=
  Finset.sum_nonneg fun _ _ => le_min (atom_nonneg _ _ _) (prior_nonneg _ _ _)

theorem prime_mass (j : ℕ) (h : ℝ) :
    runPrimeSum j h = ∑ n ∈ sites h, atom j h n := by
  unfold runPrimeSum heatPrimes
  rw [Finset.sum_filter]
  rfl

theorem upper_eq (j : ℕ) (h : ℝ) (n : ℕ) :
    upper j h n = atom j h n + oddWeight h (h / j) n := by
  classical
  by_cases hp : n.Prime
  · have hns : ¬ IsSquare n := by
      rintro ⟨r,hr⟩
      have hd : r ∣ n := by rw [hr]; exact dvd_mul_right _ _
      rcases (Nat.dvd_prime hp).mp hd with he | he
      · rw [he,one_mul] at hr
        exact hp.ne_one hr
      · rw [he] at hr
        nlinarith [hp.two_le]
    simp [upper,atom,hp,hns,oddWeight,oddSupport,ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hs : IsSquare n <;> simp [upper,atom,hp,hs,oddWeight,oddSupport]

theorem lower_eq (j : ℕ) (h : ℝ) (n : ℕ) :
    lower j h n = prior j h n + if n % 3 = 2 then oddWeight h (h / j) n else 0 := by
  by_cases hr : n % 3 = 2
  · have hs : ¬ IsSquare n := by
      rintro ⟨q,rfl⟩
      rw [Nat.mul_mod] at hr
      have hq : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hq with hq | hq | hq <;> rw [hq] at hr <;> norm_num at hr
    rw [lower,prior,if_pos hr,if_pos hr,if_pos hr,← upper_eq,upper,if_neg hs]
  · simp [lower,prior,hr]

/-- Signed change in the one-sided difference, retaining both power errors. -/
def correction (j : ℕ) (h : ℝ) (n : ℕ) : ℝ :=
  max (upper j h n - lower j h (n-2)) 0 -
    max (atom j h n - prior j h (n-2)) 0

theorem balance (j : ℕ) (h : ℝ) :
    variation j h + overlap j h =
      runPrimeSum j h + ∑ n ∈ sites h, correction j h n := by
  rw [prime_mass,variation,overlap,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold correction
  rcases le_total (atom j h n) (prior j h (n-2)) with hn | hn
  · rw [min_eq_left hn,max_eq_right (sub_nonpos.mpr hn)]
    ring
  · rw [min_eq_right hn,max_eq_left (sub_nonneg.mpr hn)]
    ring

theorem correction_bounds (j : ℕ) (h : ℝ) (n : ℕ) :
    -oddWeight h (h / j) (n-2) ≤ correction j h n ∧
      correction j h n ≤ oddWeight h (h / j) n := by
  rw [correction,upper_eq,lower_eq]
  have hu := oddWeight_nonneg h (h / j) n
  have hl := oddWeight_nonneg h (h / j) (n-2)
  have aux (a b c d e : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : d ≤ e) :
      -e ≤ max (a+c-(b+d)) 0 - max (a-b) 0 ∧
      max (a+c-(b+d)) 0 - max (a-b) 0 ≤ c := by
    rcases le_total (a-b) 0 with h₁ | h₁ <;>
      rcases le_total (a+c-(b+d)) 0 with h₂ | h₂ <;>
      (first | rw [max_eq_left h₂] | rw [max_eq_right h₂]) <;>
      (first | rw [max_eq_left h₁] | rw [max_eq_right h₁]) <;>
      constructor <;> linarith
  split
  · exact aux _ _ _ _ _ hu hl le_rfl
  · exact aux _ _ _ _ _ hu le_rfl hl

/-- Each side costs just one copy of the odd-power sum. -/
theorem correction_bound {j : ℕ} (hj : 4 ≤ j) {h : ℝ} (hh : 0 < h) :
    |(∑ n ∈ sites h, correction j h n) / runScale j h| ≤ runPowerError j h := by
  have hp : 0 < j := by omega
  have hs := summable_oddWeight h (by positivity : 0 < h / (j : ℝ))
  rw [runPowerError_eq hj hh,abs_div,abs_of_pos (runScale_pos _ _)]
  apply div_le_div_of_nonneg_right _ (runScale_pos _ _).le
  apply abs_le.mpr
  constructor
  · have hi : Set.InjOn (fun n : ℕ => n-2) (↑(sites h) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_Icc.mp (show a ∈ sites h from ha)).1
      have hb' := (Finset.mem_Icc.mp (show b ∈ sites h from hb)).1
      dsimp at hab
      omega
    have hu := hs.sum_le_tsum ((sites h).image (fun n => n-2))
      (fun n _ => oddWeight_nonneg _ _ _)
    rw [Finset.sum_image hi] at hu
    apply (neg_le_neg hu).trans
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ => (correction_bounds j h n).1
  · exact (Finset.sum_le_sum fun n _ => (correction_bounds j h n).2).trans
      (hs.sum_le_tsum _ (fun n _ => oddWeight_nonneg _ _ _))

theorem variation_identity (j : ℕ) (h : ℝ) :
    variationReading j h - overlap j h / runScale j h =
      runReading j h - (∑ n ∈ sites h, correction j h n) / runScale j h := by
  have he := balance j h
  change (runMain j h - variation j h) / runScale j h - _ =
    (runMain j h - runPrimeSum j h) / runScale j h - _
  rw [← sub_div,← sub_div]
  congr 1
  linarith only [he]

theorem variation_exponential {j : ℕ} (hj : 4 ≤ j) {h : ℝ} (hw : 4 ≤ h / (j : ℝ)) :
    |variationReading j h - overlap j h / runScale j h - runReading j h| ≤
      (∑' n : ℕ, oddCost n) * Real.exp (-h/10 - 9*(h/j)/400) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hh : 0 < h := by linarith [(le_div_iff₀ hp).mp hw]
  rw [variation_identity,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact (correction_bound hj hh).trans (runPowerError_exponential hj hw).2

/-- RH supplies the one-site term. The entire unsolved contribution
is isolated in the additive overlap. -/
theorem variation_limit (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) :
    Tendsto (fun h => variationReading j h - overlap j h / runScale j h)
      atTop (𝓝 (1 / 2)) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ht : Tendsto (fun h : ℝ => runPowerError j h) atTop (𝓝 0) := by
    apply runPowerError_vanishes (j := fun _ => j) (h := id)
      (Eventually.of_forall fun _ => hj) (eventually_gt_atTop 0)
    simp only [div_eq_mul_inv]
    exact tendsto_id.atTop_mul_const (inv_pos.mpr hp)
  have he : Tendsto (fun h => (∑ n ∈ sites h, correction j h n) / runScale j h)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show
        Tendsto (fun h => -runPowerError j h) atTop (𝓝 0) by simpa using ht.neg) ht
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
      exact (abs_le.mp (correction_bound hj hh)).1
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
      exact (abs_le.mp (correction_bound hj hh)).2
  have h := (prime_limit_of_RH hr hj).sub he
  rw [sub_zero] at h
  exact h.congr (fun x => (variation_identity j x).symm)

private theorem prior_support (j : ℕ) (h : ℝ) (n : ℕ)
    (hn : 2 ≤ n) (hpos : 0 < min (atom j h n) (prior j h (n - 2))) :
    (n-2).Prime ∧ (n-2+2).Prime := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hpos
  have hp : n.Prime := by
    by_contra he
    simp [atom,he] at ha
  rw [Nat.sub_add_cancel hn]
  refine ⟨?_,hp⟩
  by_contra he
  simp [prior,atom,he] at hb

/-- Under finiteness, old twins contribute at most a constant divided by
the square root of the bandwidth, including all cutoff edges. -/
theorem overlap_bound_of_finite (ht : ¬ Twins) (j : ℕ) :
    ∃ C : ℝ, ∀ h : ℝ, 0 ≤ h →
      overlap j h ≤ C / Real.sqrt (Real.pi * (h / j)) := by
  unfold Twins at ht
  push Not at ht
  obtain ⟨N,hN⟩ := ht
  let R := Finset.Icc 2 (N+2)
  refine ⟨∑ n ∈ R, Real.log n,fun h hh => ?_⟩
  let f := fun n => min (atom j h n) (prior j h (n-2))
  have hf (n : ℕ) : 0 ≤ f n := le_min (atom_nonneg _ _ _) (prior_nonneg _ _ _)
  have hs : overlap j h = ∑ n ∈ sites h ∩ R, f n := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn ho
    have hl := (Finset.mem_Icc.mp (show n ∈ sites h from hn)).1
    by_contra he
    obtain ⟨hp,hq⟩ := prior_support j h n hl (lt_of_le_of_ne (hf n) (Ne.symm he))
    have ha : N ≤ n-2 := by
      by_contra ha
      exact ho (Finset.mem_inter.mpr ⟨hn,Finset.mem_Icc.mpr ⟨hl,by omega⟩⟩)
    exact hN _ ha hp hq
  rw [hs,Finset.sum_div]
  apply (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ =>
    hf i)).trans
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (Finset.mem_Icc.mp hn).1
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  apply (min_le_left _ _).trans
  unfold atom
  split
  · unfold heatWeight
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_of_le_one_right hl (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  · exact div_nonneg hl (Real.sqrt_nonneg _)

theorem overlap_vanishes (ht : ¬ Twins) {j : ℕ} (hj : 4 ≤ j) :
    Tendsto (overlap j) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := overlap_bound_of_finite ht j
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ha : Tendsto (fun h : ℝ => h / (j:ℝ)) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_id.atTop_mul_const (inv_pos.mpr hp)
  have hs := Real.tendsto_sqrt_atTop.comp (ha.const_mul_atTop Real.pi_pos)
  exact squeeze_zero' (Eventually.of_forall (overlap_nonneg j))
    ((eventually_ge_atTop 0).mono hc) ((tendsto_const_nhds (x := C)).div_atTop hs)

theorem variation_of_finite (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j)
    (ht : ¬ Twins) : Tendsto (variationReading j) atTop (𝓝 (1 / 2)) := by
  have ho : Tendsto (fun h => overlap j h / runScale j h) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (overlap_vanishes ht hj)
    · exact Eventually.of_forall fun h => div_nonneg (overlap_nonneg j h) (runScale_pos _ _).le
    filter_upwards [eventually_ge_atTop (0:ℝ)] with h hh
    exact div_le_self (overlap_nonneg j h) (Real.one_le_exp (by positivity))
  simpa using (variation_limit hr hj).add ho

/-- A sufficient inequality involving only the one-sided variation of
two von Mangoldt weights. No twin count or Hardy--Littlewood asymptotic
occurs in the premise. The strict margin is fixed on an unbounded set. -/
theorem twins_of_variation (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j)
    {δ : ℝ} (hd : 0 < δ)
    (h : ∃ᶠ x : ℝ in atTop,
      variation j x ≤ runMain j x - (1 / 2 + δ) * runScale j x) : Twins := by
  by_contra ht
  have hb := (variation_of_finite hr hj ht).eventually_lt_const
    (show (1:ℝ)/2 < 1/2 + δ by linarith)
  obtain ⟨x,hx,hu⟩ := (h.and_eventually hb).exists
  rw [variationReading,div_lt_iff₀ (runScale_pos _ _)] at hu
  linarith only [hx,hu]

/-- A clipped logarithmic weight. The floor at 0 rejects every higher
prime power, without a primality predicate in the definition. -/
def clipped (j : ℕ) (h : ℝ) (n : ℕ) : ℝ :=
  if 1 < n then max (2 * (Λ n : ℝ) - Real.log n) 0 * heatWeight h (h / j) (Real.log n)
  else 0

def clippedDrop (j : ℕ) (h : ℝ) : ℝ :=
  ∑ n ∈ sites h, max (clipped j h n -
    (if (n-2) % 3 = 2 then clipped j h (n-2) else 0)) 0

theorem clipped_eq (j : ℕ) (h : ℝ) (n : ℕ) : clipped j h n = atom j h n := by
  by_cases hp : n.Prime
  · have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hp.one_lt.le)
    rw [clipped,atom,if_pos hp.one_lt,if_pos hp,ArithmeticFunction.vonMangoldt_apply_prime hp,
      show 2 * Real.log n - Real.log n = Real.log n by ring,max_eq_left hl]
  rw [atom,if_neg hp,clipped]
  split
  · rename_i hn
    rw [max_eq_right (sub_nonpos.mpr (nonprime_half hn hp)),zero_mul]
  · rfl

theorem clipped_balance (j : ℕ) (h : ℝ) :
    runPrimeSum j h - clippedDrop j h = overlap j h := by
  rw [prime_mass,clippedDrop,overlap,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [clipped_eq,prior]
  generalize atom j h n = x
  generalize (if (n-2) % 3 = 2 then atom j h (n-2) else 0) = y
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right (sub_nonpos.mpr hxy),min_eq_left hxy,sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr hxy),min_eq_right hxy,sub_sub_cancel]

/-- Every fixed progression of Gaussian centers comes within bounded
distance above the upper prime's logarithm. -/
private theorem near_center (v p : ℕ) (hp : 3 < p) :
    ∃ r : ℕ, Real.log (p+2 : ℕ) ≤ runCenter (runIndex v r) ∧
      runCenter (runIndex v r) ≤ Real.log p + (2 + 2 * stride v) := by
  have hs := stride_pos v
  have h1 : (3:ℝ) < p := by exact_mod_cast hp
  have h2 : (1:ℝ) ≤ ((p+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p+2 by omega)
  let y := Real.log (p+2 : ℕ) / stride v
  have hy : 0 ≤ y := div_nonneg (Real.log_nonneg h2) hs.le
  have ha := (div_le_iff₀ hs).mp (Nat.le_ceil y)
  have hb := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hy) hs
  have hh : y * stride v = Real.log (p+2 : ℕ) := div_mul_cancel₀ _ hs.ne'
  have hd : Real.log (p+2 : ℕ) ≤ Real.log p + 2 := by
    calc
      _ ≤ Real.log ((p:ℝ)*3) := Real.log_le_log (by linarith) (by push_cast; linarith)
      _ ≤ _ := by
        rw [Real.log_mul (by linarith) (by norm_num)]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  refine ⟨⌈y⌉₊,?_⟩
  rw [runCenter_on]
  constructor <;> linarith only [ha,hb,hh,hs,hd]

/-- Minimum contribution of one prime at log-distance at most B below h. -/
def pulse (j : ℕ) (B h : ℝ) : ℝ :=
  (h - B) * Real.exp (-(B^2) / (h / j)) / Real.sqrt (Real.pi * (h / j))

private theorem atom_floor {j p : ℕ} (hj : 4 ≤ j) (hp : p.Prime)
    {h B : ℝ} (hb : 0 < B) (hh : B ≤ h)
    (hl : Real.log p ≤ h) (hu : h ≤ Real.log p + B) :
    pulse j B h ≤ atom j h p := by
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h0 : 0 < h := hb.trans_le hh
  have hsq : (Real.log p - h)^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ B - (h - Real.log p) by linarith)
      (show 0 ≤ B + (h - Real.log p) by linarith)]
  rw [pulse,atom,if_pos hp,heatWeight,← mul_div_assoc (Real.log p)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hlog : h - B ≤ Real.log p := by linarith
  apply mul_le_mul hlog _ (Real.exp_pos _).le (by linarith)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))

private theorem peak_limit {j : ℕ} (hj : 4 ≤ j) :
    Tendsto (fun h : ℝ => (h / 2) * Real.exp (-1) /
      Real.sqrt (Real.pi * (h / j))) atTop atTop := by
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  let B := Real.pi / (j:ℝ)
  have hb : 0 < B := by unfold B; positivity
  have ht := Real.tendsto_sqrt_atTop.atTop_mul_const
    (show 0 < Real.exp (-1) / (2 * Real.sqrt B) by positivity)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  rw [show Real.pi * (h / j) = h * B by unfold B; ring,Real.sqrt_mul hh.le]
  field_simp
  ring_nf
  all_goals rw [Real.sq_sqrt hh.le]

theorem pulse_limit {j : ℕ} (hj : 4 ≤ j) (B : ℝ) : Tendsto (pulse j B) atTop atTop := by
  have hp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  rw [tendsto_atTop]
  intro C
  filter_upwards [(peak_limit hj).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*B),
    eventually_ge_atTop ((j:ℝ)*B^2)] with h hk hh hB hw
  refine le_trans hk ?_
  have hs : B^2 ≤ h / j := (le_div_iff₀' hp).mpr hw
  unfold pulse
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul (by linarith : h / 2 ≤ h - B) _ (Real.exp_pos _).le (by linarith)
  exact Real.exp_le_exp.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))

theorem frequent_pulse (ht : Twins) {j : ℕ} (hj : 4 ≤ j) (v : ℕ) :
    ∃ᶠ r : ℕ in atTop,
      let h := runCenter (runIndex v r)
      pulse j (2 + 2 * stride v) h ≤ overlap j h := by
  let B := 2 + 2 * stride v
  have hb : 0 < B := by unfold B; linarith [stride_pos v]
  rw [frequently_atTop]
  intro R
  have htlog : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (htlog.eventually (eventually_ge_atTop
    (max (runCenter (runIndex v R)) B)))
  obtain ⟨p,hp,hpr,hqr⟩ := ht (max N 4)
  have hp3 : 3 < p := by omega
  obtain ⟨r,hl,hu⟩ := near_center v p hp3
  let h := runCenter (runIndex v r)
  have hl' : Real.log p ≤ Real.log (p+2 : ℕ) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have hlow := (hN p (by omega)).trans (hl'.trans hl)
  obtain ⟨hR,hb'⟩ := max_le_iff.mp hlow
  have hr : R ≤ r := by
    rw [runCenter_on,runCenter_on] at hR
    exact Nat.cast_le.mp (le_of_add_le_add_right (le_of_mul_le_mul_left hR (stride_pos v)))
  have hp2 : p+2 ∈ sites h := by
    have hh : 0 < h := by linarith
    rw [sites,Finset.mem_Icc,Nat.le_floor_iff (Real.exp_pos _).le,← Real.log_le_iff_le_exp
      (by positivity : (0:ℝ) < ((p+2 : ℕ):ℝ))]
    exact ⟨by omega,hl.trans (by change h ≤ 2*h; linarith)⟩
  have hpmod : p % 3 = 2 := by
    have h₃ : ¬ 3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hpr).mp hd with he | he <;> omega
    have hq₃ : ¬ 3 ∣ p+2 := by
      intro hd
      rcases (Nat.dvd_prime hqr).mp hd with he | he <;> omega
    omega
  refine ⟨r,hr,?_⟩
  change pulse j B h ≤ overlap j h
  unfold overlap
  apply le_trans _ (Finset.single_le_sum (f := fun n =>
    min (atom j h n) (prior j h (n-2))) (fun n _ =>
      le_min (atom_nonneg _ _ _) (prior_nonneg _ _ _)) hp2)
  rw [Nat.add_sub_cancel,prior,if_pos hpmod]
  exact le_min (atom_floor hj hqr hb hb' hl (hu.trans (add_le_add_left hl' _)))
    (atom_floor hj hpr hb hb' (hl'.trans hl) hu)

theorem frequent_overlap (ht : Twins) {j : ℕ} (hj : 4 ≤ j) (v : ℕ) (C : ℝ) :
    ∃ᶠ r : ℕ in atTop, C < overlap j (runCenter (runIndex v r)) := by
  have hh := (pulse_limit hj (2 + 2 * stride v)).comp
    (runCenter_tendsto.comp (runIndex_tendsto v))
  apply ((frequent_pulse ht hj v).and_eventually (hh.eventually (eventually_gt_atTop C))).mono
  exact fun _ h => lt_of_lt_of_le h.2 h.1

/-- The criterion works with any one fixed arithmetic progression of
centers and any fixed positive threshold. Arbitrarily sparse twins suffice. -/
theorem twins_iff_clipped {j : ℕ} (hj : 4 ≤ j) (v : ℕ) {C : ℝ} (hc : 0 < C) :
    Twins ↔ ∃ᶠ r : ℕ in atTop,
      let h := runCenter (runIndex v r)
      C < runPrimeSum j h - clippedDrop j h := by
  simp only [clipped_balance]
  refine ⟨fun ht => frequent_overlap ht hj v C,?_⟩
  intro h
  by_contra ht
  have hv := (overlap_vanishes ht hj).comp
    (runCenter_tendsto.comp (runIndex_tendsto v))
  obtain ⟨r,hr,he⟩ := (h.and_eventually (hv.eventually_lt_const hc)).exists
  exact hr.not_ge he.le

/-- A threshold asymptotic to the peak weight of a single prime. -/
theorem twins_iff_pulse {j : ℕ} (hj : 4 ≤ j) (v : ℕ) :
    Twins ↔ ∃ᶠ r : ℕ in atTop,
      let h := runCenter (runIndex v r)
      pulse j (2 + 2 * stride v) h ≤ runPrimeSum j h - clippedDrop j h := by
  constructor
  · simp only [clipped_balance]
    exact fun ht => frequent_pulse ht hj v
  intro h
  apply (twins_iff_clipped hj v zero_lt_one).mpr
  have hh := (pulse_limit hj (2 + 2 * stride v)).comp
    (runCenter_tendsto.comp (runIndex_tendsto v))
  apply (h.and_eventually (hh.eventually (eventually_gt_atTop 1))).mono
  exact fun _ he => lt_of_lt_of_le he.2 he.1

#print axioms twins_iff_pulse
#print axioms balance
#print axioms variation_exponential
#print axioms variation_limit
#print axioms twins_of_variation
#print axioms twins_iff_clipped

end TwinHeat

end RiemannResearch.Analysis.PrimeRuns
