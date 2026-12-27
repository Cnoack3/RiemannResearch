/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMellinScale
import RiemannResearch.Analysis.ParetoCharacterTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Conductor labels in the ordered Mellin trace

Source: Mixed TP-02, papers 3011 and 3049. Take z = 1 + r and r² = 0
in ZMod h. The arithmetic specialization is r = h/d with d² dividing h.
The two labels enter by their product since both projections are linear.
-/

noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimitiveLabelTrace
open ParetoCharacterTrace ParetoJointPhase ParetoMellinScale

theorem transport {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (w v : ι → ℂ) (c : ℂ) (hv : ∀ i, v (e i) = v i)
    (hw : ∀ i, c * w (e i) = v i * w i) (F : ℂ → ℂ) :
    F c * (∑ i, w i) = ∑ i, F (v i) * w i := by
  let D := fun t : ℂ => (F t - F c) / (t - c)
  have hd (t : ℂ) : D t * (t - c) = F t - F c := by
    by_cases ht : t = c
    · simp [ht]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ht)
  have he := Equiv.sum_comp e (fun i => D (v i) * (c * w i))
  simp only [hv, hw] at he
  rw [mul_sum]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, (D (v i) * (c * w i) - D (v i) * (v i * w i)) := by
      refine sum_congr rfl fun i _ => ?_
      linear_combination w i * hd (v i)
    _ = 0 := by rw [sum_sub_distrib, he, sub_self]

variable {h : ℕ} [NeZero h]

def timesUnit (z : (ZMod h)ˣ) : Equiv.Perm (ZMod h) where
  toFun x := z.val * x
  invFun x := z.inv * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

theorem gauss_label (a z : (ZMod h)ˣ) (r : ZMod h)
    (hz : z.val = 1 + r) (hr : r * r = 0) (χ : Char h) (F : ℂ → ℂ) :
    F (χ z) * (χ a * tau χ) =
      ∑ n : ZMod h, F (ZMod.stdAddChar (r * (a.val * n))) *
        (χ⁻¹ n * ZMod.stdAddChar (a.val * n)) := by
  have hg : χ a * tau χ =
      ∑ n : ZMod h, χ⁻¹ n * ZMod.stdAddChar (a.val * n) := by
    simpa [gaussSum, tau, AddChar.mulShift_apply, mul_comm] using
      (gaussSum_mulShift_eq χ⁻¹ ZMod.stdAddChar a).symm
  rw [hg]
  refine transport (timesUnit z) (fun n => χ⁻¹ n * ZMod.stdAddChar (a.val*n))
    (fun n => ZMod.stdAddChar (r*(a.val*n))) (χ z) ?_ ?_ F
  · intro n
    change ZMod.stdAddChar (r * (a.val * (z.val*n))) = _
    rw [show r * (a.val * (z.val*n)) = (r*z.val)*(a.val*n) by ring,
      hz, mul_add, mul_one, hr, add_zero]
  · intro n
    have hu : χ z * χ⁻¹ z = 1 := by
      rw [inv_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp
    change χ z * (χ⁻¹ (z.val*n) * ZMod.stdAddChar (a.val*(z.val*n))) = _
    rw [map_mul, show a.val*(z.val*n) = a.val*n + r*(a.val*n) by rw [hz]; ring,
      AddChar.map_add_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, hu, one_mul]
    ring

theorem invert_label (a z : (ZMod h)ˣ) (r : ZMod h)
    (hz : z.val = 1 + r) (hr : r * r = 0) (F : ℂ → ℂ)
    (b : ZMod h) (hb : IsUnit b) :
    (∑ χ : Char h, F (χ z) * (χ a * tau χ * χ b)) =
      F (ZMod.stdAddChar (r * (a.val * b))) *
        ((h.totient : ℂ) * ZMod.stdAddChar (a.val * b)) := by
  simp_rw [← mul_assoc (F _) (_ * tau _) _, gauss_label a z r hz hr, sum_mul]
  rw [sum_comm]
  have hi (n : ZMod h) :
      ∑ χ : Char h, χ⁻¹ n * χ b = if n = b then (h.totient:ℂ) else 0 := by
    by_cases hn : IsUnit n
    · exact orth hn b
    · have hne : n ≠ b := fun he => hn (he.symm ▸ hb)
      simp [MulChar.map_nonunit, hn, hne]
  calc
    _ = ∑ n : ZMod h, F (ZMod.stdAddChar (r * (a.val*n))) *
        ((∑ χ : Char h, χ⁻¹ n * χ b) * ZMod.stdAddChar (a.val*n)) := by
      refine sum_congr rfl fun n _ => ?_
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun χ _ => by ring
    _ = _ := by simp [hi, ite_mul, mul_ite]

theorem invert_pair (a z : (ZMod h)ˣ) (r : ZMod h)
    (hz : z.val = 1 + r) (hr : r * r = 0) (F : ℂ → ℂ → ℂ)
    (b c : ZMod h) (hb : IsUnit b) (hc : IsUnit c) :
    (∑ χ : Char h, ∑ η : Char h,
      F (χ z) (η z) * (χ a * tau χ * χ b) * (η a * tau η * η c)) =
      F (ZMod.stdAddChar (r*(a.val*b))) (ZMod.stdAddChar (r*(a.val*c))) *
        ((h.totient : ℂ)^2 * ZMod.stdAddChar (a.val*(b+c))) := by
  let E := fun n => ZMod.stdAddChar (r*(a.val*n))
  let P := fun n => (h.totient:ℂ) * ZMod.stdAddChar (a.val*n)
  calc
    _ = (∑ χ : Char h, F (χ z) (E c) * (χ a * tau χ * χ b)) * P c := by
      rw [sum_mul]
      refine sum_congr rfl fun χ _ => ?_
      simp_rw [mul_right_comm (F _ _) (_ * tau χ * _) _, ← sum_mul]
      rw [invert_label a z r hz hr (F (χ z)) c hc]
    _ = _ := by
      unfold E P
      rw [invert_label a z r hz hr (fun x => F x (ZMod.stdAddChar (r*(a.val*c)))) b hb,
        mul_add, AddChar.map_add_eq_mul]
      ring

def twist (χ η : Char h) (a : (ZMod h)ˣ) :=
  χ a * η a * ZMod.stdAddChar (2*a.val)

def phase (z : (ZMod h)ˣ) (r : ZMod h) (χ η : Char h) (a : (ZMod h)ˣ) :=
  χ z * η z * ZMod.stdAddChar (2 * r*a.val)

/-- Exact restriction inside the unit average for each ordered pair of
characters. Primitivity may be imposed independently on the outer sum. -/
theorem restrict_twist (z : (ZMod h)ˣ) (r : ZMod h)
    (hz : z.val = 1 + r) (hr : r * r = 0) (χ η : Char h) :
    (∑ a, twist χ η a) =
      ∑ a, if phase z r χ η a = 1 then twist χ η a else 0 := by
  classical
  have hv (a : (ZMod h)ˣ) : phase z r χ η (z*a) = phase z r χ η a := by
    unfold phase
    rw [Units.val_mul, hz,
      show 2 * r*((1+r)*a.val) = 2 * r*a.val + 2*(r*r)*a.val by ring, hr]
    simp
  have hw (a : (ZMod h)ˣ) : (1:ℂ) * twist χ η (z*a) =
      phase z r χ η a * twist χ η a := by
    unfold twist phase
    rw [Units.val_mul, map_mul, map_mul,
      show 2*(z.val*a.val) = 2 * r*a.val + 2*a.val by rw [hz]; ring,
      AddChar.map_add_eq_mul]
    ring
  simpa only [if_true, ite_mul, one_mul, zero_mul] using
    transport (Equiv.mulLeft z) (twist χ η) (phase z r χ η) 1 hv hw
      (fun u => if u = 1 then 1 else 0)

/-- Contragredient pairs cancel even if the two zero heights agree. -/
theorem inverse_vanish (z : (ZMod h)ˣ) (r : ZMod h)
    (hz : z.val = 1 + r) (hr : r * r = 0) (hne : 2 * r ≠ 0) (χ : Char h) :
    ∑ a, twist χ χ⁻¹ a = 0 := by
  classical
  rw [restrict_twist z r hz hr]
  refine sum_eq_zero fun a _ => if_neg ?_
  have hu : χ z * χ⁻¹ z = 1 := by
    rw [inv_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp
  intro he
  rw [phase, hu, one_mul] at he
  have ht : 2 * r*a.val = 0 := ZMod.injective_stdAddChar (by simpa using he)
  exact hne (a.isUnit.mul_right_cancel (by simpa using ht : 2 * r*a.val = 0*a.val))


theorem label_unit (z : (ZMod h)ˣ) (r : ZMod h)
    (hz : z.val = 1 + r) (hr : r * r = 0) (χ : Char h) (ht : tau χ ≠ 0) :
    ∃ b : (ZMod h)ˣ, χ z = ZMod.stdAddChar (r*b.val) := by
  classical
  by_contra! hn
  have he := gauss_label 1 z r hz hr χ (fun x => if χ z = x then 1 else 0)
  simp only [Units.val_one, map_one, if_true, one_mul] at he
  apply ht
  rw [he]
  refine sum_eq_zero fun n _ => ?_
  by_cases hu : IsUnit n
  · obtain ⟨b,rfl⟩ := hu
    rw [if_neg (hn b), zero_mul]
  · rw [MulChar.map_nonunit _ hu, zero_mul, mul_zero]

/-- Joint support of the two Gauss sums and the shift multiplier.
All three residue representatives are units. -/
theorem joint_support (z : (ZMod h)ˣ) (r : ZMod h)
    (hz : z.val = 1 + r) (hr : r * r = 0) (χ η : Char h)
    (hχ : tau χ ≠ 0) (hη : tau η ≠ 0) (ht : (∑ a, twist χ η a) ≠ 0) :
    ∃ a b c : (ZMod h)ˣ, χ z = ZMod.stdAddChar (r*b.val) ∧
      η z = ZMod.stdAddChar (r*c.val) ∧ r * (b.val+c.val+2*a.val) = 0 := by
  classical
  obtain ⟨b,hb⟩ := label_unit z r hz hr χ hχ
  obtain ⟨c,hc⟩ := label_unit z r hz hr η hη
  have ha : ∃ a, phase z r χ η a = 1 := by
    by_contra! hn
    apply ht
    rw [restrict_twist z r hz hr]
    simp [hn]
  obtain ⟨a,ha⟩ := ha
  refine ⟨a,b,c,hb,hc,?_⟩
  rw [phase, hb, hc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul] at ha
  rw [show r*(b.val+c.val+2*a.val) = r*b.val+r*c.val+2*r*a.val by ring]
  exact ZMod.injective_stdAddChar (by simpa using ha)

/-- Unnormalized ordered contribution before the modulus average. The
height weights are analytic orders of actual Dirichlet L-functions. -/
def contribution {M : ℝ} (W : Window h M) (G K : ℝ → ℂ) (L : ℝ)
    (v : Char h → ℂ) (χ η : Char h) :=
  (∑ a, twist χ η a) *
    ∑ x ∈ W.ords χ, ∑ y ∈ W.ords η,
      atom G L v χ x * atom G L v η y * K (x-y) * multiplier (x+y)

theorem cancel_packet {M : ℝ} (W : Window h M) (G K : ℝ → ℂ) (L : ℝ)
    (v : Char h → ℂ) (χ η : Char h) (z : (ZMod h)ˣ) (r : ZMod h)
    (hz : z.val = 1 + r) (hr : r * r = 0)
    (hoff : ∀ a, phase z r χ η a ≠ 1) :
    contribution W G K L v χ η = 0 := by
  classical
  rw [contribution, restrict_twist z r hz hr]
  simp [hoff]

/-- Once the two labels are written as (v*u, -v*(u+2)), the true
diagonal has a coefficient depending on u and the progression main
terms have coefficients depending on v. This identity keeps both. -/
theorem centered {V U : Type*} (I : Finset V) (J : Finset U) (F : V → U → ℂ)
    (hr : ∀ v ∈ I, ∑ u ∈ J, F v u = 0)
    (hc : ∀ u ∈ J, ∑ v ∈ I, F v u = 0)
    (A : V → ℂ) (B : U → ℂ) :
    ∑ v ∈ I, ∑ u ∈ J, F v u * (A v + B u) = 0 := by
  simp only [mul_add, sum_add_distrib]
  have h1 : ∑ v ∈ I, ∑ u ∈ J, F v u * A v = 0 := by
    refine sum_eq_zero fun v hv => ?_
    rw [← sum_mul, hr v hv, zero_mul]
  rw [h1, zero_add, sum_comm]
  refine sum_eq_zero fun u hu => ?_
  rw [← sum_mul, hc u hu, zero_mul]

def mass (w : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑' p : ℕ, if p.Prime ∧ (p+2).Prime then w n p else 0


/-- Masking a bilinear orbit costs no factor equal to the orbit size.
In the application e sends λ to -2a - λ in the local character group. -/
theorem orbit_budget {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (x y m : ι → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1) :
    ‖∑ i, m i * x i * y (e i)‖ ^ 2 ≤
       (∑ i, ‖x i‖^2) * ∑ i, ‖y i‖^2 := by
  calc
    _ ≤ (∑ i, ‖x i‖ * ‖y (e i)‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (hm i)) (norm_nonneg _)
    _ ≤ _ := by
      have ht := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y (e i)‖)
      rw [show (∑ i, ‖y (e i)‖^2) = ∑ i, ‖y i‖^2 from Equiv.sum_comp e (fun i => ‖y i‖^2)] at ht
      exact ht

/-- A three-valued residue mask with two equal weights annihilates the
uniform background and tests the third class against the other two. -/
theorem three_class (x y z a : ℝ) :
    (z - a) - ((x - a) + (y - a))/2 = z - (x+y)/2 := by ring

/-- After any real rescaling, either sign of a surviving discrepancy
suffices. The bounded-height application takes scale n = n^3. -/
theorem cofinal_of_absolute (w : ℕ → ℕ → ℝ) (score err scale : ℕ → ℝ)
    (hw : ∀ p, Tendsto (fun n => scale n * w n p) atTop (𝓝 0))
    (he : Tendsto (fun n => scale n * err n) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, score n = mass w n + err n)
    {δ : ℝ} (hd : 0 < δ) (hs : ∃ᶠ n in atTop, δ ≤ |scale n * score n|) :
    ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ (p+2).Prime := by
  intro B
  by_contra hbad
  let W := fun n p => scale n * w n p
  have hcut (n : ℕ) :
      scale n * mass w n = ∑ p ∈ range B,
        if p.Prime ∧ (p+2).Prime then W n p else 0 := by
    have hu : mass w n = ∑ p ∈ range B, if p.Prime ∧ (p+2).Prime then w n p else 0 := by
      refine tsum_eq_sum fun p hp => ?_
      exact if_neg fun ht => hbad ⟨p, le_of_not_gt (mt mem_range.mpr hp), ht⟩
    rw [hu, mul_sum]
    exact sum_congr rfl fun p _ => by simp [W, mul_ite]
  have ht : Tendsto (fun n => scale n * mass w n) atTop (𝓝 0) := by
    have each (p : ℕ) (_ : p ∈ range B) :
        Tendsto (fun n => if p.Prime ∧ (p+2).Prime then W n p else 0)
          atTop (𝓝 (0:ℝ)) := by
      by_cases h : p.Prime ∧ (p+2).Prime
      · simpa [h, W] using hw p
      · simp [h]
    simp_rw [hcut]
    simpa using tendsto_finsetSum (range B) each
  have hz : Tendsto (fun n => scale n * score n) atTop (𝓝 0) := by
    have h := ht.add he
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hc] with n hn
    rw [hn, mul_add]
  apply hs
  filter_upwards [Metric.tendsto_nhds.mp hz δ hd] with n hn
  rw [Real.dist_eq, sub_zero] at hn
  exact not_le.mpr hn

/-- info: 'RiemannResearch.Analysis.PrimitiveLabelTrace.invert_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invert_pair

/-- info: 'RiemannResearch.Analysis.PrimitiveLabelTrace.restrict_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restrict_twist

/-- info: 'RiemannResearch.Analysis.PrimitiveLabelTrace.inverse_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inverse_vanish

/-- info: 'RiemannResearch.Analysis.PrimitiveLabelTrace.cancel_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cancel_packet

/-- info: 'RiemannResearch.Analysis.PrimitiveLabelTrace.centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered

/-- info: 'RiemannResearch.Analysis.PrimitiveLabelTrace.joint_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_support

/-- info: 'RiemannResearch.Analysis.PrimitiveLabelTrace.orbit_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbit_budget

/-- info: 'RiemannResearch.Analysis.PrimitiveLabelTrace.cofinal_of_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_of_absolute

end RiemannResearch.Analysis.PrimitiveLabelTrace
end
