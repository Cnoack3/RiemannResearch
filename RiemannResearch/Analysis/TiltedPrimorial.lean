/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.PrimeTupleCountLaws
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The moving primorial in the tilted shift-two comparison

Source: THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md, section 5.
Equation (3) is the explicit sieve input. Its consequences do not
assume a sign or cancellation for the fixed-shift residual.
-/
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology

namespace RiemannResearch.Analysis.TiltedPrimorial
open TiltedPrimeOrdinate PrimeTupleCountLaws CalibratedTwins

def M (X : ℕ) : ℝ := Real.sqrt (Real.log X * Real.log (Real.log X))
def y (X : ℕ) : ℝ := Real.exp (M X / 2)
def W (X : ℕ) : ℕ := ∏ p ∈ (Icc 2 ⌊y X⌋₊).filter Nat.Prime, p
def V (X : ℕ) : ℝ := (W X : ℝ) / Nat.totient (W X)
def a (X : ℕ) (t : ℝ) : ℝ := Real.log X / Real.log t
def g (X m : ℕ) : ℝ :=
  if 1 < m ∧ Nat.Coprime m (W X) then a X m * V X else 0

def J (X : ℕ) : ℝ :=
  (∫ t in (X:ℝ)..2 * X, a X t * a X (t + 2)) / X

def mainTerm (X : ℕ) := J X * tupleSingularSeries twin
def residual (X : ℕ) :=
  corr X (primeWeight X - g X) (primeWeight X - g X)

theorem M_top : Tendsto M atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun X : ℕ => Real.log X * Real.log (Real.log X)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop b),
      hl.eventually (eventually_ge_atTop 0),
      (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1)] with X hb h₀ h₁
    exact le_trans (show b ≤ Real.log X from hb)
      (le_mul_of_one_le_right (show 0 ≤ Real.log X from h₀)
        (show 1 ≤ Real.log (Real.log X) from h₁))
  exact Real.tendsto_sqrt_atTop.comp ht

theorem decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X => Real.exp (-c * M X)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).mpr M_top)

private theorem a_bounds {X : ℕ} (hx : 1 < (X : ℝ)) {t : ℝ} (h₁ : X ≤ t)
    (h₂ : t ≤ 4 * X) :
    1 - Real.log 4 / Real.log X ≤ a X t ∧ a X t ≤ 1 := by
  have hl := Real.log_pos hx
  have hu := Real.log_pos (hx.trans_le h₁)
  have hd := Real.log_le_log (by linarith : 0 < (X:ℝ)) h₁
  have ht := Real.log_le_log (by linarith : 0 < t) h₂
  rw [Real.log_mul (by norm_num) (by linarith : (X:ℝ) ≠ 0)] at ht
  have hf := Real.log_pos (by norm_num : (1:ℝ) < 4)
  unfold a
  refine ⟨?_, (div_le_one hu).mpr hd⟩
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ht hl.le, mul_le_mul_of_nonneg_left hd hf.le]

theorem J_bounds {X : ℕ} (hx : 1 < X) :
    1 - 2 * Real.log 4 / Real.log X ≤ J X ∧ J X ≤ 1 := by
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have h₀ : (0:ℝ) < X := by linarith
  have hab : (X:ℝ) ≤ 2 * X := by linarith
  let f := fun t : ℝ => a X t * a X (t+2)
  have hint : IntervalIntegrable f volume (X:ℝ) (2 * X) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have h₁ : 1 < t := hx'.trans_le ht.1
    have h₂ : 1 < t + 2 := by linarith
    have hAdd : ContinuousAt (fun u : ℝ => u + 2) t := continuousAt_id.add continuousAt_const
    have h₃ : ContinuousAt (fun u : ℝ => Real.log (u+2)) t :=
      hAdd.log (by linarith)
    have hC : ContinuousAt (fun _ : ℝ => Real.log X) t := continuousAt_const
    have h₄ : ContinuousAt Real.log t := Real.continuousAt_log (by linarith)
    exact ((hC.div h₄ (Real.log_pos h₁).ne').mul
      (hC.div h₃ (Real.log_pos h₂).ne')).continuousWithinAt
  have hp (t : ℝ) (ht : t ∈ Set.Icc (X:ℝ) (2 * X)) :
      1 - 2 * Real.log 4 / Real.log X ≤ f t ∧ f t ≤ 1 := by
    obtain ⟨h,h'⟩ := ht
    obtain ⟨hl,hu⟩ := a_bounds hx' h (by linarith)
    obtain ⟨hl',hu'⟩ := a_bounds hx' (by linarith : (X:ℝ) ≤ t + 2) (by linarith)
    unfold f
    constructor
    · rw [mul_div_assoc]
      nlinarith only [hl,hl',mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')]
    · exact (mul_le_of_le_one_right
        (div_nonneg (Real.log_pos hx').le (Real.log_pos (hx'.trans_le h)).le) hu').trans hu
  have lo := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := 1 - 2 * Real.log 4 / Real.log X)) hint
    (fun t ht => (hp t ht).1)
  have hi := intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (c := (1:ℝ)))
    (fun t ht => (hp t ht).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, show 2*(X:ℝ)-X = X by ring] at lo hi
  change _ ≤ (∫ t in (X:ℝ)..2 * X, f t) / X ∧ (∫ t in (X:ℝ)..2 * X, f t) / X ≤ _
  constructor
  · rw [le_div_iff₀ h₀, mul_comm]
    exact lo
  · rw [div_le_iff₀ h₀, mul_comm (1:ℝ)]
    exact hi

theorem J_limit : Tendsto J atTop (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (fun X : ℕ => 2 * Real.log 4 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hb := hd.const_sub 1
  rw [sub_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
    ((eventually_gt_atTop (1:ℕ)).mono fun _ h => (J_bounds h).1)
    ((eventually_gt_atTop (1:ℕ)).mono fun _ h => (J_bounds h).2)

/-- Equality of the normalized local densities for integer and prime starts.
For the twin pattern use v=1 at p=2 and v=2 at all larger primes. -/
theorem local_factor {p : ℝ} (hp : 1 < p) (v : ℝ) :
    (p / (p - 1))^2 * (1 - v / p) =
      (p / (p - 1)) * (1 - (v - 1) / (p - 1)) := by
  have h₀ : 0 < p := by linarith
  have h₁ : 0 < p - 1 := by linarith
  field_simp
  <;> ring

theorem local_product (P : Finset ℕ) (hP : ∀ p ∈ P, 1 < p) (v : ℕ → ℝ) :
    (∏ p ∈ P, ((p:ℝ) / ((p:ℝ) - 1))) ^ 2 * (∏ p ∈ P, (1 - v p / p)) =
    (∏ p ∈ P, ((p:ℝ) / ((p:ℝ) - 1))) * (∏ p ∈ P, (1 - (v p - 1) / ((p:ℝ) - 1))) := by
  rw [← Finset.prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp => local_factor (by exact_mod_cast hP p hp) _

/-- Equation (3), expressed with a single common constant for the three errors. -/
def Comparison (c : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    |corr X (primeWeight X) (g X) - mainTerm X| ≤ K * Real.exp (-c * M X) ∧
    |corr X (g X) (primeWeight X) - mainTerm X| ≤ K * Real.exp (-c * M X) ∧
    |corr X (g X) (g X) - mainTerm X| ≤ K * Real.exp (-c * M X)

theorem exact_signed (X : ℕ) :
    rate twin X - (mainTerm X + residual X) =
      (corr X (primeWeight X) (g X) - mainTerm X) +
      (corr X (g X) (primeWeight X) - mainTerm X) -
      (corr X (g X) (g X) - mainTerm X) := by
  rw [residual, residual_exact]
  ring

/-- Equation (4) with explicit loss 3 in the comparison constant. -/
theorem expansion {c : ℝ} (h : Comparison c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      |rate twin X - (mainTerm X + residual X)| ≤ K * Real.exp (-c * M X) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [h] with X hX
  obtain ⟨h₁,h₂,h₃⟩ := hX
  rw [exact_signed, abs_le]
  rw [abs_le] at h₁ h₂ h₃
  constructor <;> linarith

private theorem comparison_limit {c K : ℝ} (hc : 0 < c) (f : ℕ → ℝ)
    (h : ∀ᶠ X : ℕ in atTop, |f X - mainTerm X| ≤ K * Real.exp (-c * M X)) :
    Tendsto f atTop (𝓝 (tupleSingularSeries twin)) := by
  have hm : Tendsto mainTerm atTop (𝓝 (tupleSingularSeries twin)) := by
    unfold mainTerm
    simpa only [one_mul] using J_limit.mul_const (tupleSingularSeries twin)
  have hd := (decay hc).const_mul K
  rw [mul_zero] at hd
  have hz : Tendsto (fun X => f X - mainTerm X) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hd
    exact h.mono fun X hX => by rw [Real.norm_eq_abs]; exact hX
  simpa only [sub_add_cancel, zero_add] using hz.add hm

theorem comparison_limits {c : ℝ} (hc : 0 < c) (h : Comparison c) :
    Tendsto (fun X => corr X (primeWeight X) (g X)) atTop (𝓝 (tupleSingularSeries twin)) ∧
    Tendsto (fun X => corr X (g X) (primeWeight X)) atTop (𝓝 (tupleSingularSeries twin)) ∧
    Tendsto (fun X => corr X (g X) (g X)) atTop (𝓝 (tupleSingularSeries twin)) := by
  obtain ⟨K,_,h⟩ := h
  exact ⟨comparison_limit (K := K) hc _ (h.mono fun _ he => he.1),
    comparison_limit (K := K) hc _ (h.mono fun _ he => he.2.1),
    comparison_limit (K := K) hc _ (h.mono fun _ he => he.2.2)⟩

theorem hl_iff {c : ℝ} (hc : 0 < c) (h : Comparison c) :
    HardyLittlewood twin ↔ Tendsto residual atTop (𝓝 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := comparison_limits hc h
  exact hl_iff_residual g h₁ h₂ h₃

/-- A one-sided bound on the arithmetic residual suffices for infinitude.
No cancellation for a single fixed shift is supplied by the comparison. -/
theorem twins_of_margin {c δ : ℝ} (hc : 0 < c) (h : Comparison c) (hd : 0 < δ)
    (hr : ∃ᶠ X : ℕ in atTop, δ ≤ mainTerm X + residual X) : Twins := by
  obtain ⟨K,_,he⟩ := expansion h
  have ht := (decay hc).const_mul K
  rw [mul_zero] at ht
  intro N
  obtain ⟨X,hX,h₁,h₂,h₃⟩ :=
    (hr.and_eventually (he.and ((ht.eventually (gt_mem_nhds hd)).and
      (eventually_ge_atTop N)))).exists
  have hp : 0 < rate twin X := by
    have hq := (abs_lt.mp (lt_of_le_of_lt h₁ h₂)).1
    linarith
  rw [twin_rate] at hp
  have hn : 0 < ((Ioc X (2 * X)).filter fun n => n.Prime ∧ (n+2).Prime).card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hp
  obtain ⟨n,hn⟩ := card_pos.mp hn
  obtain ⟨hn,hp',hq'⟩ := mem_filter.mp hn
  exact ⟨n,h₃.trans_lt (mem_Ioc.mp hn).1,hp',hq'⟩

end RiemannResearch.Analysis.TiltedPrimorial
