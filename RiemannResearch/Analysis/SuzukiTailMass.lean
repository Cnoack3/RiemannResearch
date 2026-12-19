/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A finite interval estimate for one persistent collision

Source for the analytic inputs and notation: M. Suzuki,
https://arxiv.org/abs/2612.17242v1, (1.14), (1.15), Theorem 4.4 and §7.2.
Normalize both components by ξ(1/2) and take w = 1/γ. Instead of a
resolvent norm estimate, integrate the d equation and keep the endpoint
and the variation of c. The analytic realization and a lower bound on
the reciprocal Hamiltonian mass remain separate obligations.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Zeta23
namespace RiemannResearch.Analysis.SuzukiTailMass
open ActualZeroOrdinate

/-- A finite subproduct of (1.15) at iY under RH. -/
def repeatedProduct (H Y : ℝ) : ℝ :=
  ∏ ρ ∈ cutoff H, (1 + Y^2 / ρ.im^2) ^ (zeroMult ρ - 1)

theorem repeated_floor {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H)
    (hm : 2 ≤ zeroMult ρ) (Y : ℝ) :
    1 + Y^2 / ρ.im^2 ≤ repeatedProduct H Y := by
  classical
  let f := fun z : ℂ => (1 + Y^2 / z.im^2) ^ (zeroMult z - 1)
  have hone (z : ℂ) : 1 ≤ 1 + Y^2 / z.im^2 := le_add_of_nonneg_right (by positivity)
  change _ ≤ ∏ z ∈ cutoff H, f z
  rw [← Finset.prod_erase_mul _ f hρ]
  have hp : 1 ≤ ∏ z ∈ (cutoff H).erase ρ, f z :=
    Finset.one_le_prod fun z _ => one_le_pow₀ (hone z)
  have hz : 1 + Y^2 / ρ.im^2 ≤ f ρ := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (hone ρ) (show 1 ≤ zeroMult ρ - 1 by omega)
  exact hz.trans (le_mul_of_one_le_left (by unfold f; positivity) hp)

/-- Data at one Y and one finite interval. No lower mass estimate is
part of the system. The decay field uses a bound at the left endpoint. -/
structure Segment (Y a b : ℝ) (c d w : ℝ → ℝ) : Prop where
  pos : 0 < Y
  left : 0 ≤ a
  ordered : a ≤ b
  mono : AntitoneOn c (Set.Ici a)
  cpos : 0 ≤ c b
  dpos : 0 ≤ d b
  weight : ∀ t ∈ Set.Ioc a b, 0 ≤ w t
  finite : IntegrableOn w (Set.Ioc a b)
  weighted : IntegrableOn (fun t => w t * c t) (Set.Ioc a b)
  balance : d a - d b = Y * ∫ t in Set.Ioc a b, w t * c t
  decay : c a * d a ≤ c 0 * d 0 * Real.exp (-2 * a * Y)

variable {Y a b : ℝ} {c d w : ℝ → ℝ}

/-- Exact identity before discarding the two nonnegative remainders. -/
theorem Segment.split (s : Segment Y a b c d w) :
    c a * d a =
      Y * (c b)^2 * (∫ t in Set.Ioc a b, w t) + c a * d b +
      Y * ∫ t in Set.Ioc a b, (w t * c t * c a - w t * (c b)^2) := by
  rw [integral_sub (Integrable.mul_const s.weighted _) (Integrable.mul_const s.finite _),
    integral_mul_const, integral_mul_const]
  rw [show d a = d b + Y * (∫ t in Set.Ioc a b, w t * c t) by linarith [s.balance]]
  ring

/-- No loss of a factor 1 + Y²‖X‖² in the finite mass estimate. -/
theorem Segment.mass_bound (s : Segment Y a b c d w) :
    Y * (c b)^2 * (∫ t in Set.Ioc a b, w t) ≤
      c 0 * d 0 * Real.exp (-2 * a * Y) := by
  have hab := s.ordered
  have hba : c b ≤ c a := s.mono (Set.mem_Ici.mpr (le_refl a)) hab hab
  have ca := s.cpos.trans hba
  have hi : 0 ≤ ∫ t in Set.Ioc a b, (w t * c t * c a - w t * (c b)^2) := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro t ht
    have htbound : c b ≤ c t := s.mono ht.1.le hab ht.2
    rw [mul_assoc, sq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul htbound hba s.cpos (s.cpos.trans htbound)) (s.weight t ht))
  refine le_trans ?_ s.decay
  rw [s.split]
  exact (le_add_of_nonneg_right (mul_nonneg ca s.dpos)).trans
    (le_add_of_nonneg_right (mul_nonneg s.pos.le hi))

/-- One fixed multiplicity at least two bounds the scaled mass uniformly
in the test parameter and in both endpoints. -/
theorem Segment.collision_cap (s : Segment Y a b c d w)
    {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (link : repeatedProduct H Y ≤ c b) :
    Y^5 * (∫ t in Set.Ioc a b, w t) ≤
      ρ.im^4 * (c 0 * d 0 * Real.exp (-2 * a * Y)) := by
  have hpos := (mem_cutoff.mp hρ).2.1
  have hy := s.pos
  have hf := (repeated_floor hρ hm Y).trans link
  have hsq : Y^2 ≤ c b * ρ.im^2 :=
    (div_le_iff₀ (by positivity : 0 < ρ.im^2)).mp (by linarith)
  have hmass : 0 ≤ ∫ t in Set.Ioc a b, w t :=
    setIntegral_nonneg measurableSet_Ioc s.weight
  calc
    _ = Y * (Y^2)^2 * (∫ t in Set.Ioc a b, w t) := by ring
    _ ≤ Y * (c b * ρ.im^2)^2 * (∫ t in Set.Ioc a b, w t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hsq 2) hy.le) hmass
    _ = ρ.im^4 * (Y * (c b)^2 * (∫ t in Set.Ioc a b, w t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s.mass_bound (by positivity)

/-- Exact tangent remainder for the reciprocal Hamiltonian. Here f is
log γ. The test level L need not equal the interval mean. -/
theorem Segment.log_split (s : Segment Y a b c d w)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioc a b)) (L : ℝ) :
    Real.exp L * (∫ t in Set.Ioc a b, w t) =
      (b-a) * (L+1) - (∫ t in Set.Ioc a b, f t) +
        ∫ t in Set.Ioc a b, (Real.exp L * w t + f t - (L+1)) := by
  have hk : IntegrableOn (fun _ : ℝ => L+1) (Set.Ioc a b) :=
    (continuousOn_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hw := Integrable.const_mul s.finite (Real.exp L)
  have hsum : IntegrableOn (fun t => Real.exp L * w t + f t) (Set.Ioc a b) := hw.add hf
  rw [integral_sub hsum hk, integral_add hw hf, integral_const_mul,
    setIntegral_const, Real.volume_real_Ioc_of_le s.ordered, smul_eq_mul]
  ring

/-- The tangent gap controls the full squared deviation of the square
root of the normalized reciprocal weight. Compare Suzuki §7.2, (7.6). -/
theorem Segment.log_gain (s : Segment Y a b c d w)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioc a b))
    (hw : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), w t = Real.exp (-f t)) (L : ℝ) :
    (b-a) * (L+1) - (∫ t in Set.Ioc a b, f t) +
      (∫ t in Set.Ioc a b, (Real.exp ((L - f t)/2) - 1)^2) ≤
        Real.exp L * (∫ t in Set.Ioc a b, w t) := by
  rw [s.log_split f hf L]
  refine add_le_add le_rfl ?_
  have hk : IntegrableOn (fun _ : ℝ => L+1) (Set.Ioc a b) :=
    (continuousOn_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
    (((Integrable.const_mul s.finite (Real.exp L)).add hf).sub hk)
  filter_upwards [hw] with t ht
  change (Real.exp ((L - f t)/2) - 1)^2 ≤ Real.exp L * w t + f t - (L+1)
  have he : Real.exp L * w t = (Real.exp ((L - f t)/2))^2 := by
    rw [ht, ← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith only [Real.add_one_le_exp ((L - f t)/2)]

/-- A single repeated zero forces an upper bound on the gain even
when the mean of log γ is large. No smoothness of γ is assumed. -/
theorem Segment.collision_log_cap (s : Segment Y a b c d w)
    {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (link : repeatedProduct H Y ≤ c b)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioc a b))
    (hw : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), w t = Real.exp (-f t)) (L : ℝ) :
    Y^5 * ((b-a) * (L+1) - (∫ t in Set.Ioc a b, f t) +
      (∫ t in Set.Ioc a b, (Real.exp ((L - f t)/2) - 1)^2)) ≤
        Real.exp L * (ρ.im^4 * (c 0 * d 0 * Real.exp (-2 * a * Y))) := by
  refine (mul_le_mul_of_nonneg_left (s.log_gain f hf hw L) (pow_nonneg s.pos.le 5)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.collision_cap hρ hm link) (Real.exp_pos _).le

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.Segment.collision_log_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Segment.collision_log_cap

/-- Unbounded relative mass would exclude even a single double zero.
The last hypothesis is an independent analytic target, with no zero
counts in its statement. No Montgomery or pair law is invoked. -/
theorem simple_of_mass (rh : RiemannHypothesis) (C D : ℝ → ℝ → ℝ) (w : ℝ → ℝ)
    (system : ∀ Y a b : ℝ, 0 < Y → 0 ≤ a → a ≤ b → Segment Y a b (C Y) (D Y) w)
    (link : ∀ H Y b : ℝ, 0 < Y → 0 ≤ b → repeatedProduct H Y ≤ C Y b)
    (mass : ∀ K : ℝ, 0 < K → ∃ Y a b : ℝ, 0 < Y ∧ 0 ≤ a ∧ a ≤ b ∧
      K * (C Y 0 * D Y 0 * Real.exp (-2 * a * Y)) <
        Y^5 * (∫ t in Set.Ioc a b, w t)) :
    ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  suffices ∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 from
    (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp this).2
  intro H ρ hρ
  obtain ⟨hz,hpos,_⟩ := mem_cutoff.mp hρ
  refine ⟨RH_implies_on_line rh hz, ?_⟩
  by_contra h
  have hmul := multiplicity_pos hρ
  obtain ⟨Y,a,b,hy,ha,hab,hgt⟩ := mass (ρ.im^4) (by positivity)
  exact (not_lt_of_ge ((system Y a b hy ha hab).collision_cap hρ
    (by omega) (link H Y b hy (ha.trans hab)))) hgt

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.simple_of_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_mass

end RiemannResearch.Analysis.SuzukiTailMass
