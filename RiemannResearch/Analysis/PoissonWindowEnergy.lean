import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson energies on a compact interval

Source: user-provided integrated boundary-energy argument. The finite interval
proof uses a primitive for the diagonal and a positive majorant off it.
-/

noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology
namespace RiemannResearch.Analysis.AllConductorPrimorial.BoundaryEnergy

def kernel (e a t : ℝ) := e / (e ^ 2 + (t - a)^2)

def wave (Z : Finset ℝ) (m : ℝ → ℝ) (e t : ℝ) := ∑ a ∈ Z, m a * kernel e a t

def Regular (l u : ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ), ContinuousOn (r e) (Set.Icc l u) ∧
    ∀ t ∈ Set.Icc l u, |r e t| ≤ B

def energy (l u e : ℝ) (f g : ℝ → ℝ) := (2 * e / π) * ∫ t in l..u, f t * g t

variable {e a b l u : ℝ}

theorem kernel_continuous (he : 0 < e) (a : ℝ) : Continuous (kernel e a) :=
  continuous_const.div (by fun_prop) fun _ => by positivity

private theorem atan_deriv (he : 0 < e) (a t : ℝ) :
    HasDerivAt (fun x => arctan ((x-a)/e)) (kernel e a t) t := by
  convert (((hasDerivAt_id' t).sub_const a).div_const e).arctan using 1
  unfold kernel
  field_simp

def primitive (e a t : ℝ) :=
  arctan ((t-a)/e) + e * (t-a) / (e^2 + (t-a)^2)

private theorem primitive_deriv (he : 0 < e) (a t : ℝ) :
    HasDerivAt (primitive e a) (2 * e * (kernel e a t * kernel e a t)) t := by
  have d := (hasDerivAt_id' t).sub_const a
  have hd : e^2 + (t-a)^2 ≠ 0 := by positivity
  convert (atan_deriv he a t).add ((d.const_mul e).div
    ((d.pow 2).const_add (e^2)) hd) using 1 <;> try rfl
  simp only [kernel, Pi.pow_apply]
  field_simp
  ring

theorem kernel_mass (he : 0 < e) (l u a : ℝ) :
    (∫ t in l..u, kernel e a t) = arctan ((u-a)/e) - arctan ((l-a)/e) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => atan_deriv he a t)
    ((kernel_continuous he a).intervalIntegrable _ _)

theorem kernel_le (he : 0 < e) (l u a : ℝ) :
    (∫ t in l..u, kernel e a t) ≤ π := by
  rw [kernel_mass he]
  linarith [arctan_lt_pi_div_two ((u-a)/e), neg_pi_div_two_lt_arctan ((l-a)/e)]

theorem diagonal_exact (he : 0 < e) (l u a : ℝ) :
    energy l u e (kernel e a) (kernel e a) = (primitive e a u - primitive e a l) / π := by
  have hk := kernel_continuous he a
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := u)
    (fun t _ => primitive_deriv he a t)
    ((continuous_const.mul (hk.mul hk)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  rw [energy, ← hi]
  ring

private theorem rational_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun e : ℝ => e*x / (e^2+x^2)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun e : ℝ => e*x / (e^2+x^2)) 0 :=
    (by fun_prop : ContinuousAt (fun e : ℝ => e*x) 0).div
      (by fun_prop) (by simpa using pow_ne_zero 2 hx)
  simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))


theorem diagonal_limit (ha : a ∈ Set.Ioo l u) :
    Tendsto (fun e => energy l u e (kernel e a) (kernel e a)) (𝓝[>] 0) (𝓝 1) := by
  have h₁ : Tendsto (fun e : ℝ => (u-a)/e) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr ha.2)
  have h₂ : Tendsto (fun e : ℝ => (a-l)/e) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr ha.1)
  have hi : Tendsto (fun e => primitive e a u) (𝓝[>] 0) (𝓝 (π/2)) := by
    simpa only [Function.comp_def, add_zero, primitive] using
      ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h₁).add
        (rational_limit (sub_ne_zero.mpr ha.2.ne'))
  have hj : Tendsto (fun e => primitive e a l) (𝓝[>] 0) (𝓝 (-(π/2))) := by
    have h₃ := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h₂).neg
    simp only [Function.comp_def, ← arctan_neg, ← neg_div, neg_sub] at h₃
    simpa only [add_zero, primitive, neg_div] using
      h₃.add (rational_limit (sub_ne_zero.mpr ha.1.ne))
  have ht := (hi.sub hj).div_const π
  rw [show (π/2 - -(π/2)) / π = 1 by field_simp; ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (diagonal_exact he l u a).symm

theorem off_bound (he : 0 < e) (h : l ≤ u) (hab : a ≠ b) :
    0 ≤ energy l u e (kernel e a) (kernel e b) ∧
    energy l u e (kernel e a) (kernel e b) ≤ 8 * e^2 / (a-b)^2 := by
  have hd : 0 < (a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have hc := kernel_continuous he a
  have hd' := kernel_continuous he b
  have hg : ∀ t, kernel e a t * kernel e b t ≤
      (2*e/(a-b)^2) * (kernel e a t + kernel e b t) := by
    intro t
    have h₁ : 0 < e^2 + (t-a)^2 := by positivity
    have h₂ : 0 < e^2 + (t-b)^2 := by positivity
    unfold kernel
    field_simp
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (2*t-a-b), sq_nonneg e]
  constructor
  · apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg h (fun t _ => by unfold kernel; positivity)
  · have hi : (∫ t in l..u, kernel e a t * kernel e b t) ≤
        ∫ t in l..u, (2*e/(a-b)^2) * (kernel e a t + kernel e b t) :=
      intervalIntegral.integral_mono_on h ((hc.mul hd').intervalIntegrable _ _)
        ((continuous_const.mul (hc.add hd')).intervalIntegrable _ _) (fun t _ => hg t)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hc.intervalIntegrable _ _) (hd'.intervalIntegrable _ _)] at hi
    refine (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left
      (add_le_add (kernel_le he l u a) (kernel_le he l u b)) (by positivity)))
      (show 0 ≤ 2 * e / π by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring

theorem pair_limit (ha : a ∈ Set.Ioo l u) (b : ℝ) :
    Tendsto (fun e => energy l u e (kernel e a) (kernel e b)) (𝓝[>] 0)
      (𝓝 (if a = b then 1 else 0)) := by
  split
  · next h => subst b; exact diagonal_limit ha
  · next h =>
      have hi : Tendsto (fun e : ℝ => 8 * e^2 / (a-b)^2) (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using ((ht.pow 2).const_mul 8).div_const ((a-b)^2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
        (by filter_upwards [self_mem_nhdsWithin] with e he
            exact (off_bound he (ha.1.trans ha.2).le h).1)
        (by filter_upwards [self_mem_nhdsWithin] with e he
            exact (off_bound he (ha.1.trans ha.2).le h).2)

variable {f g r s : ℝ → ℝ}

theorem energy_comm (l u e : ℝ) (f g : ℝ → ℝ) :
    energy l u e f g = energy l u e g f := by simp only [energy, mul_comm]

private theorem add_left (h : l ≤ u) (hf : ContinuousOn f (Set.Icc l u))
    (hg : ContinuousOn g (Set.Icc l u)) (hr : ContinuousOn r (Set.Icc l u)) :
    energy l u e (fun t => f t + g t) r = energy l u e f r + energy l u e g r := by
  unfold energy
  simp only [add_mul]
  rw [intervalIntegral.integral_add (f := fun t => f t * r t) (g := fun t => g t * r t)
    ((hf.mul hr).intervalIntegrable_of_Icc h)
    ((hg.mul hr).intervalIntegrable_of_Icc h), mul_add]

theorem wave_continuous (he : 0 < e) (Z : Finset ℝ) (m : ℝ → ℝ) :
    Continuous (wave Z m e) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (kernel_continuous he a)

theorem wave_left (h : l ≤ u) (he : 0 < e) (Z : Finset ℝ) (m : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc l u)) :
    energy l u e (wave Z m e) f = ∑ a ∈ Z, m a * energy l u e (kernel e a) f := by
  unfold energy wave
  simp only [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_left_comm]
  · intro a _
    exact (continuousOn_const.mul ((kernel_continuous he a).continuousOn.mul
      hf)).intervalIntegrable_of_Icc h

theorem wave_limit {Z : Finset ℝ} (h : l ≤ u) (hZ : ∀ a ∈ Z, a ∈ Set.Ioo l u)
    (m n : ℝ → ℝ) :
    Tendsto (fun e => energy l u e (wave Z m e) (wave Z n e)) (𝓝[>] 0)
      (𝓝 (∑ a ∈ Z, m a * n a)) := by
  have hi (a : ℝ) (ha : a ∈ Z) :
      Tendsto (fun e => ∑ b ∈ Z, n b * energy l u e (kernel e a) (kernel e b))
        (𝓝[>] 0) (𝓝 (n a)) := by
    have ht := tendsto_finsetSum Z (fun b _ => (pair_limit (hZ a ha) b).const_mul (n b))
    simpa [mul_ite, ha] using ht
  refine (tendsto_finsetSum Z fun a ha => (hi a ha).const_mul (m a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have hp : 0 < e := he
  rw [wave_left h hp Z m (wave_continuous hp Z n).continuousOn]
  refine sum_congr rfl fun a _ => ?_
  rw [energy_comm, wave_left h hp Z n (kernel_continuous hp a).continuousOn]
  exact congrArg (m a * ·) (sum_congr rfl fun b _ => by rw [energy_comm])

theorem kernel_regular_bound (h : l ≤ u) (he : 0 < e) (a : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ContinuousOn f (Set.Icc l u)) (hb : ∀ t ∈ Set.Icc l u, |f t| ≤ B) :
    |energy l u e (kernel e a) f| ≤ 2 * e * B := by
  have hk := kernel_continuous he a
  have hi : (∫ t in l..u, |kernel e a t * f t|) ≤ ∫ t in l..u, B * kernel e a t := by
    refine intervalIntegral.integral_mono_on h
      ((hk.continuousOn.mul hf).abs.intervalIntegrable_of_Icc h)
      ((continuous_const.mul hk).intervalIntegrable _ _) ?_
    intro t ht
    have hp : 0 ≤ kernel e a t := by unfold kernel; positivity
    rw [abs_mul, abs_of_nonneg hp, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb t ht) hp
  rw [intervalIntegral.integral_const_mul] at hi
  rw [energy, abs_mul, abs_of_nonneg (show 0 ≤ 2*e/π by positivity)]
  refine (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs h).trans
    (hi.trans (mul_le_mul_of_nonneg_left (kernel_le he l u a) hB)))
    (show 0 ≤ 2*e/π by positivity)).trans ?_
  exact le_of_eq (by field_simp)

private theorem small {F : ℝ → ℝ} {C : ℝ}
    (h : ∀ᶠ e in 𝓝[>] (0 : ℝ), |F e| ≤ 2 * e * C) :
    Tendsto F (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun e : ℝ => 2 * e * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul 2).mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hc.neg) hc
    (h.mono fun _ he => (abs_le.mp he).1) (h.mono fun _ he => (abs_le.mp he).2)

variable {R S : ℝ → ℝ → ℝ}

theorem wave_regular_limit (h : l ≤ u) (Z : Finset ℝ) (m : ℝ → ℝ) (hr : Regular l u R) :
    Tendsto (fun e => energy l u e (wave Z m e) (R e)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,hr⟩ := hr
  have hi (a : ℝ) :
      Tendsto (fun e => energy l u e (kernel e a) (R e)) (𝓝[>] 0) (𝓝 0) := by
    apply small (C := B)
    filter_upwards [hr, self_mem_nhdsWithin] with e he hp
    exact kernel_regular_bound h hp a hB he.1 he.2
  have ht := tendsto_finsetSum Z fun a _ => (hi a).const_mul (m a)
  simp only [mul_zero, sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hr, self_mem_nhdsWithin] with e he hp
  exact (wave_left h hp Z m he.1).symm

theorem regular_bound (h : l ≤ u) (he : 0 < e) {B C : ℝ}
    (hf : ContinuousOn f (Set.Icc l u)) (hb : ∀ t ∈ Set.Icc l u, |f t| ≤ B)
    (hg : ContinuousOn g (Set.Icc l u)) (hc : ∀ t ∈ Set.Icc l u, |g t| ≤ C) :
    |energy l u e f g| ≤ 2 * e * ((u-l) * (B*C) / π) := by
  have hi : (∫ t in l..u, |f t * g t|) ≤ ∫ _t in l..u, B*C := by
    refine intervalIntegral.integral_mono_on h
      ((hf.mul hg).abs.intervalIntegrable_of_Icc h)
      (continuous_const.intervalIntegrable _ _) ?_
    intro t ht
    rw [abs_mul]
    exact mul_le_mul (hb t ht) (hc t ht) (abs_nonneg _) ((abs_nonneg _).trans (hb t ht))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [energy, abs_mul, abs_of_nonneg (show 0 ≤ 2*e/π by positivity)]
  refine (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs h).trans hi)
    (show 0 ≤ 2*e/π by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- Exact four-term expansion before taking limits. -/
theorem expand (h : l ≤ u) (hf : ContinuousOn f (Set.Icc l u))
    (hg : ContinuousOn g (Set.Icc l u)) (hr : ContinuousOn r (Set.Icc l u))
    (hs : ContinuousOn s (Set.Icc l u)) :
    energy l u e (fun t => f t + r t) (fun t => g t + s t) =
      energy l u e f g + energy l u e f s + (energy l u e g r + energy l u e r s) := by
  rw [add_left (r := fun t => g t + s t) h hf hr (hg.add hs), energy_comm _ _ _ f,
    add_left h hg hs hf,
    energy_comm _ _ _ r, add_left h hg hs hr, energy_comm _ _ _ g f,
    energy_comm _ _ _ s f, energy_comm _ _ _ s r]

theorem boundary_limit {Z : Finset ℝ} (h : l ≤ u) (hZ : ∀ a ∈ Z, a ∈ Set.Ioo l u)
    (m n : ℝ → ℝ) (hr : Regular l u R) (hs : Regular l u S) :
    Tendsto (fun e => energy l u e (fun t => wave Z m e t + R e t)
      (fun t => wave Z n e t + S e t)) (𝓝[>] 0) (𝓝 (∑ a ∈ Z, m a * n a)) := by
  have ht := (wave_limit h hZ m n).add (wave_regular_limit h Z m hs)
  have hu := wave_regular_limit h Z n hr
  obtain ⟨B,_,hr⟩ := hr
  obtain ⟨C,_,hs⟩ := hs
  have hv : Tendsto (fun e => energy l u e (R e) (S e)) (𝓝[>] 0) (𝓝 0) := by
    apply small (C := (u-l) * (B*C) / π)
    filter_upwards [hr, hs, self_mem_nhdsWithin] with e er es he
    exact regular_bound h he er.1 er.2 es.1 es.2
  have hw := ht.add (hu.add hv)
  simp only [add_zero] at hw
  refine hw.congr' ?_
  filter_upwards [hr, hs, self_mem_nhdsWithin] with e er es he
  exact (expand h (wave_continuous he Z m).continuousOn
    (wave_continuous he Z n).continuousOn er.1 es.1).symm

end RiemannResearch.Analysis.AllConductorPrimorial.BoundaryEnergy
