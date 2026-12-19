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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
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

/-- Endpoint version, before any bound on the preceding interval. -/
theorem Segment.mass_local (s : Segment Y a b c d w) :
    Y * (c b)^2 * (∫ t in Set.Ioc a b, w t) ≤
      c a * d a := by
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
  rw [s.split]
  exact (le_add_of_nonneg_right (mul_nonneg ca s.dpos)).trans
    (le_add_of_nonneg_right (mul_nonneg s.pos.le hi))

/-- No loss of a factor 1 + Y²‖X‖² in the finite mass estimate. -/
theorem Segment.mass_bound (s : Segment Y a b c d w) :
    Y * (c b)^2 * (∫ t in Set.Ioc a b, w t) ≤
      c 0 * d 0 * Real.exp (-2 * a * Y) :=
  s.mass_local.trans s.decay

/-- Use the actual repeated factor before applying any decay bound. -/
theorem Segment.collision_local (s : Segment Y a b c d w)
    {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (link : repeatedProduct H Y ≤ c b) :
    Y^5 * (∫ t in Set.Ioc a b, w t) ≤
      ρ.im^4 * (c a * d a) := by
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
    _ ≤ _ := mul_le_mul_of_nonneg_left s.mass_local (by positivity)

/-- One fixed multiplicity at least two bounds the scaled mass uniformly
in the test parameter and in both endpoints. -/
theorem Segment.collision_cap (s : Segment Y a b c d w)
    {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (link : repeatedProduct H Y ≤ c b) :
    Y^5 * (∫ t in Set.Ioc a b, w t) ≤
      ρ.im^4 * (c 0 * d 0 * Real.exp (-2 * a * Y)) :=
  (s.collision_local hρ hm link).trans (mul_le_mul_of_nonneg_left s.decay (by positivity))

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

/-- Integrated logarithmic equations on the preceding interval. In
Suzuki (1.14), §7.2, u = Y γ d/c and v = Y c/(γ d). Their product
is Y² a.e. The log balances require positive absolutely continuous
components in that application. No bound on the product c(a)d(a)
or assumption on multiplicities is included here. -/
structure LogFlow (Y a : ℝ) (c d u v : ℝ → ℝ) : Prop where
  left : 0 ≤ a
  c₀ : 0 < c 0
  d₀ : 0 < d 0
  ca : 0 < c a
  da : 0 < d a
  iu : IntegrableOn u (Set.Ioc 0 a)
  iv : IntegrableOn v (Set.Ioc 0 a)
  rates : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 a), 0 < u t ∧ u t * v t = Y^2
  first : Real.log (c 0) - Real.log (c a) = ∫ t in Set.Ioc 0 a, u t
  second : Real.log (d 0) - Real.log (d a) = ∫ t in Set.Ioc 0 a, v t

variable {u v : ℝ → ℝ}

/-- Keep both the endpoint term and the integrated weighted square. -/
theorem LogFlow.drop_identity (h : LogFlow Y a c d u v) (r : ℝ) :
    Real.log (c 0 * d 0) - Real.log (c a * d a) =
      2 * r * a * Y - (r^2 - 1) * Real.log (c 0) +
        (r^2 - 1) * Real.log (c a) +
        ∫ t in Set.Ioc 0 a, (r * u t - Y)^2 / u t := by
  have hk : IntegrableOn (fun _ : ℝ => 2*r*Y) (Set.Ioc 0 a) :=
    (continuousOn_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hu := Integrable.const_mul h.iu (r^2)
  have hs : IntegrableOn (fun t => r^2 * u t + v t) (Set.Ioc 0 a) := hu.add h.iv
  have he : (∫ t in Set.Ioc 0 a, (r * u t - Y)^2 / u t) =
      ∫ t in Set.Ioc 0 a, (r^2 * u t + v t - 2*r*Y) := by
    apply integral_congr_ae
    filter_upwards [h.rates] with t ht
    apply (div_eq_iff ht.1.ne').mpr
    linear_combination -ht.2
  rw [Real.log_mul h.c₀.ne' h.d₀.ne', Real.log_mul h.ca.ne' h.da.ne',
    he, integral_sub hs hk, integral_add hu h.iv, integral_const_mul, ← h.first, ← h.second,
    setIntegral_const, Real.volume_real_Ioc_of_le h.left, sub_zero, smul_eq_mul]
  ring

/-- The choice r = aY/log(c(0)) maximizes the quadratic lower bound
for the logarithmic drop after discarding the endpoint term. -/
theorem LogFlow.optimized_decay (h : LogFlow Y a c d u v)
    (hc : 1 ≤ c a) (hl : 0 < Real.log (c 0)) (ha : Real.log (c 0) ≤ a*Y) :
    c a * d a ≤ c 0 * d 0 * Real.exp
      (-2*a*Y - (a*Y - Real.log (c 0))^2 / Real.log (c 0)) := by
  let r := a*Y / Real.log (c 0)
  have hr : 1 ≤ r := (one_le_div hl).mpr ha
  have hp : 0 ≤ (r^2-1) * Real.log (c a) :=
    mul_nonneg (by nlinarith) (Real.log_nonneg hc)
  have hi : 0 ≤ ∫ t in Set.Ioc 0 a, (r * u t - Y)^2 / u t := by
    apply integral_nonneg_of_ae
    filter_upwards [h.rates] with t ht
    exact div_nonneg (sq_nonneg _) ht.1.le
  have he : 2*r*a*Y - (r^2-1)*Real.log (c 0) =
      2*a*Y + (a*Y - Real.log (c 0))^2 / Real.log (c 0) := by
    unfold r
    field_simp
    <;> ring
  have hd := h.drop_identity r
  rw [he] at hd
  apply (Real.log_le_log_iff (mul_pos h.ca h.da)
    (mul_pos (mul_pos h.c₀ h.d₀) (Real.exp_pos _))).mp
  rw [Real.log_mul (mul_pos h.c₀ h.d₀).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [hd, hp, hi]

/-- Upper bound for the square of the terminal component times local
mass, with the extra decay already present without a collision. -/
theorem Segment.optimized_mass (s : Segment Y a b c d w) (h : LogFlow Y a c d u v)
    (hc : 1 ≤ c a) (hl : 0 < Real.log (c 0)) (ha : Real.log (c 0) ≤ a*Y) :
    Y * (c b)^2 * (∫ t in Set.Ioc a b, w t) ≤ c 0 * d 0 * Real.exp
      (-2*a*Y - (a*Y - Real.log (c 0))^2 / Real.log (c 0)) :=
  s.mass_local.trans (h.optimized_decay hc hl ha)

/-- Even without a repeated zero, the mean of log γ has to pay
the additional logarithmic cost. F is any upper bound for the mean. -/
theorem Segment.log_mean_floor (s : Segment Y a b c d w)
    (h : LogFlow Y a c d u v)
    (hc : 1 ≤ c b) (hl : 0 < Real.log (c 0)) (ha : Real.log (c 0) ≤ a*Y)
    (hab : a < b) (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioc a b))
    (hw : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), w t = Real.exp (-f t))
    (F : ℝ) (hF : (∫ t in Set.Ioc a b, f t) ≤ (b-a)*F) :
    Real.log (Y*(b-a)) - Real.log (c 0 * d 0) + 2*a*Y +
      (a*Y - Real.log (c 0))^2 / Real.log (c 0) ≤ F := by
  have hi : 0 ≤ ∫ t in Set.Ioc a b, (Real.exp ((F - f t)/2) - 1)^2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hg : b-a ≤ Real.exp F * (∫ t in Set.Ioc a b, w t) := by
    refine le_trans ?_ (s.log_gain f hf hw F)
    linarith only [hi, hF]
  have hc' := hc.trans (s.mono (Set.mem_Ici.mpr (le_refl a)) s.ordered s.ordered)
  have hM : 0 ≤ ∫ t in Set.Ioc a b, w t :=
    setIntegral_nonneg measurableSet_Ioc s.weight
  have hm := s.optimized_mass h hc' hl ha
  have hy : Y * (∫ t in Set.Ioc a b, w t) ≤
      Y * (c b)^2 * (∫ t in Set.Ioc a b, w t) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right s.pos.le (by nlinarith)) hM
  have hb := mul_le_mul_of_nonneg_left hg s.pos.le
  rw [mul_left_comm] at hb
  have hp := mul_pos h.c₀ h.d₀
  have he := Real.log_le_log (mul_pos s.pos (sub_pos.mpr hab))
    (hb.trans (mul_le_mul_of_nonneg_left (hy.trans hm) (Real.exp_pos F).le))
  rw [Real.log_mul (Real.exp_pos F).ne' (mul_pos hp (Real.exp_pos _)).ne',
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at he
  linarith only [he]

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.Segment.log_mean_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Segment.log_mean_floor

/-- Optimized obstruction from a single repeated zero. -/
theorem Segment.optimized_collision (s : Segment Y a b c d w)
    (h : LogFlow Y a c d u v)
    (hl : 0 < Real.log (c 0)) (ha : Real.log (c 0) ≤ a*Y)
    {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (link : repeatedProduct H Y ≤ c b) :
    Y^5 * (∫ t in Set.Ioc a b, w t) ≤ ρ.im^4 * (c 0 * d 0 * Real.exp
      (-2*a*Y - (a*Y - Real.log (c 0))^2 / Real.log (c 0))) := by
  have hb : 1 ≤ c b := (le_add_of_nonneg_right (by positivity : 0 ≤ Y^2 / ρ.im^2)).trans
    ((repeated_floor hρ hm Y).trans link)
  have hc := hb.trans (s.mono (Set.mem_Ici.mpr (le_refl a)) s.ordered s.ordered)
  exact (s.collision_local hρ hm link).trans
    (mul_le_mul_of_nonneg_left (h.optimized_decay hc hl ha) (by positivity))

/-- It suffices to win against the smaller, optimized envelope.
The witnesses may depend on the requested constant. -/
theorem simple_of_optimized_mass (rh : RiemannHypothesis) (C D : ℝ → ℝ → ℝ) (w : ℝ → ℝ)
    (system : ∀ Y a b : ℝ, 0 < Y → 0 ≤ a → a ≤ b → Segment Y a b (C Y) (D Y) w)
    (link : ∀ H Y b : ℝ, 0 < Y → 0 ≤ b → repeatedProduct H Y ≤ C Y b)
    (mass : ∀ K : ℝ, 0 < K → ∃ Y a b : ℝ, 0 < Y ∧ 0 ≤ a ∧ a ≤ b ∧
      (∃ u v, LogFlow Y a (C Y) (D Y) u v) ∧
      0 < Real.log (C Y 0) ∧ Real.log (C Y 0) ≤ a*Y ∧
      K * (C Y 0 * D Y 0 * Real.exp
        (-2*a*Y - (a*Y - Real.log (C Y 0))^2 / Real.log (C Y 0))) <
        Y^5 * (∫ t in Set.Ioc a b, w t)) :
    ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  suffices ∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 from
    (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp this).2
  intro H ρ hρ
  obtain ⟨hz,hpos,_⟩ := mem_cutoff.mp hρ
  refine ⟨RH_implies_on_line rh hz, ?_⟩
  by_contra hne
  have hmul := multiplicity_pos hρ
  obtain ⟨Y,a,b,hy,ha,hab,⟨u,v,h⟩,hl,hb,hgt⟩ := mass (ρ.im^4) (by positivity)
  exact (not_lt_of_ge ((system Y a b hy ha hab).optimized_collision h hl hb hρ
    (by omega) (link H Y b hy (ha.trans hab)))) hgt

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.simple_of_optimized_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_optimized_mass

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
