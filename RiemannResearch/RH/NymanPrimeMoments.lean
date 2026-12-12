import RiemannResearch.RH.NymanPeriodReflection
import RiemannResearch.RH.NymanFiniteTrialResidual
import RiemannResearch.RH.NymanPrimeDenominatorTrials
import RiemannResearch.RH.NymanPrimeTrialApproximation

/-! # Prescribing the two affine coefficient moments on distinct prime grids -/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- A prime trial together with its coefficient sum and its parameter-weighted sum. -/
inductive MomentTrial (P : Set ℕ) : ℕ → Hilbert → ℂ → ℂ → Prop
  | zero (B : ℕ) : MomentTrial P B 0 0 0
  | cons {B p b : ℕ} (hpB : B < p) (hp : p ∈ P) (hprime : p.Prime)
      (hb : 0 < b) (hbp : b < p) (c : ℂ) {x : Hilbert} {s t : ℂ}
      (hx : MomentTrial P p x s t) :
      MomentTrial P B (c • generator ((b : ℝ) / p) + x)
        (c+s) (((b : ℂ) / p)*c + t)

private theorem moment_forget {P B x s t} (hx : MomentTrial P B x s t) :
    PrimeTrial P B x := by
  induction hx with
  | zero B => exact .zero B
  | cons h₁ h₂ h₃ h₄ h₅ c hx ih => exact .cons h₁ h₂ h₃ h₄ h₅ c ih

private theorem prime_lift {P B x} (hx : PrimeTrial P B x) :
    ∃ s t, MomentTrial P B x s t := by
  induction hx with
  | zero B => exact ⟨0, 0, .zero B⟩
  | cons h₁ h₂ h₃ h₄ h₅ c hx ih =>
    obtain ⟨s,t,h⟩ := ih
    exact ⟨_, _, .cons h₁ h₂ h₃ h₄ h₅ c h⟩

private theorem moment_append {P B x s t} (hx : MomentTrial P B x s t) :
    ∃ M : ℕ, ∀ y v w, MomentTrial P M y v w → MomentTrial P B (x+y) (s+v) (t+w) := by
  induction hx with
  | zero B => exact ⟨B, fun _ _ _ h => by simpa using h⟩
  | cons h₁ h₂ h₃ h₄ h₅ c hx ih =>
    obtain ⟨M,hM⟩ := ih
    exact ⟨M, fun y v w hy => by
      simpa only [add_assoc] using MomentTrial.cons h₁ h₂ h₃ h₄ h₅ c (hM y v w hy)⟩

private theorem generator_endpoint (a : ℝ) (ha : a = 0 ∨ a = 1) : generator a = 0 := by
  apply Lp.ext
  filter_upwards [generator_ae a, (Lp.coeFn_zero ℂ 2 intervalMeasure)] with t ht hz
  rw [hz]
  rcases ha with rfl | rfl <;> simpa [generatorFunction, realGenerator] using ht

/-- Two separated parameters interpolate arbitrary complex affine moments.
The bound is uniform up to the two endpoints. -/
theorem affineMoment_interpolation {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 4))
    (hb : b ∈ Icc (3 / 4 : ℝ) 1) (s t : ℂ) :
    ∃ u v : ℂ, u+v = s ∧ (a : ℂ)*u + (b : ℂ)*v = t ∧
      ‖u‖ + ‖v‖ ≤ 4*(‖s‖ + ‖t‖) := by
  let u := ((b : ℂ)*s-t)/((b-a : ℝ) : ℂ)
  let v := (t-(a : ℂ)*s)/((b-a : ℝ) : ℂ)
  have hd : (1/2 : ℝ) ≤ b-a := by linarith [ha.2,hb.1]
  have hd0 : 0 < b-a := by linarith
  have hn : (b : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have na : ‖(a : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, abs_of_nonneg ha.1] using ha.2.trans (by norm_num : (1 / 4:ℝ) ≤ 1)
  have nb : ‖(b : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, abs_of_nonneg hb0] using hb.2
  have hmul {z : ℂ} (h : ‖z‖ ≤ 1) : ‖z*s‖ ≤ ‖s‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  refine ⟨u,v,?_,?_,?_⟩
  · dsimp [u,v]
    push_cast
    field_simp
    ring
  · dsimp [u,v]
    push_cast
    field_simp
    ring
  · dsimp [u,v]
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0, ← add_div]
    apply (div_le_iff₀ hd0).mpr
    have h₁ := norm_sub_le ((b:ℂ)*s) t
    have h₂ := norm_sub_le t ((a:ℂ)*s)
    nlinarith [hmul na, hmul nb, mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4*(‖s‖+‖t‖))]

/-- Two fresh prime denominators supply the required moments at norm cost
at most 4 times the moment budget divided by k. -/
theorem twoPrime_moment_repair {P : Set ℕ} (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    (B : ℕ) (s t : ℂ) {k : ℝ} (hk : 1 ≤ k) :
    ∃ y : Hilbert, MomentTrial P B y s t ∧ ‖y‖ ≤ 4*(‖s‖+‖t‖)/k := by
  obtain ⟨N,hN⟩ := exists_nat_gt (effectiveDenominatorCutoff k / 2)
  obtain ⟨p,hp,hpr,hpB⟩ := hP (max 3 (max B N))
  obtain ⟨q,hq,hqr,hqp⟩ := hP p
  have hpN : N < p := (le_max_right B N).trans_lt ((le_max_right 3 _).trans_lt hpB)
  have hp4 : 4 ≤ p := by have := (le_max_left 3 (max B N)).trans_lt hpB; omega
  have hp4r : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hqr' : (p : ℝ) < q := by exact_mod_cast hqp
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  let a := (1 : ℝ)/p
  let b := ((q-1 : ℕ) : ℝ)/q
  have he : b = 1-1/(q : ℝ) := by
    dsimp [b]
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    field_simp
  have ha : a ∈ Icc (0 : ℝ) (1 / 4) := ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hp4r⟩
  have hb : b ∈ Icc (3 / 4 : ℝ) 1 := by
    rw [he]
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) (hp4r.trans hqr'.le)
    constructor <;> linarith [one_div_pos.mpr hq0]
  have hcut : effectiveDenominatorCutoff k / 2 ≤ p := hN.le.trans (by exact_mod_cast hpN.le)
  have hg₁ : ‖generator a‖ ≤ 1/k := by
    have h := generator_rounding_norm_le_sharper (a := a) (b := 0) (p := p)
      le_rfl ha.1 (ha.2.trans (by norm_num)) (by linarith) (by simp [a])
    rw [generator_endpoint 0 (Or.inl rfl), zero_sub, norm_neg] at h
    exact h.trans (denominator_error_le_effective_sharper hk hcut)
  have hg₂ : ‖generator b‖ ≤ 1/k := by
    have h := generator_rounding_norm_le_sharper (a := 1) (b := b) (p := q)
      (by linarith [hb.1]) hb.2 le_rfl (by linarith) (by rw [he]; ring_nf; exact le_rfl)
    rw [generator_endpoint 1 (Or.inr rfl), sub_zero] at h
    exact h.trans (denominator_error_le_effective_sharper hk (hcut.trans hqr'.le))
  obtain ⟨u,v,hs,ht,hn⟩ := affineMoment_interpolation ha hb s t
  refine ⟨u • generator a + v • generator b, ?_, ?_⟩
  · have m := MomentTrial.cons (P := P) hqp hq hqr (show 0 < q-1 by omega)
      (show q-1 < q by omega) v (MomentTrial.zero q)
    have m' := MomentTrial.cons (b := 1) ((le_max_left B N).trans_lt ((le_max_right 3 _).trans_lt hpB))
      hp hpr (by decide) (by omega) u m
    have ht' := ht
    simp only [a,b,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast] at ht'
    simpa only [a,b,Nat.cast_one,add_zero,hs,ht'] using m'
  · calc
      _ ≤ ‖u • generator a‖ + ‖v • generator b‖ := norm_add_le _ _
      _ ≤ (‖u‖+‖v‖) * (1/k) := by
        rw [norm_smul, norm_smul, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hg₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hg₂ (norm_nonneg _))
      _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (zero_le_one.trans hk))

/-- Inside each existing prime trial, both target moments can be imposed
at arbitrarily small distance by appending fresh denominators. -/
theorem primeTrial_prescribe_moments {P : Set ℕ} (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    {B : ℕ} {x : Hilbert} (hx : PrimeTrial P B x) (s t : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, MomentTrial P B y s t ∧ dist x y < ε := by
  obtain ⟨s₀,t₀,h₀⟩ := prime_lift hx
  obtain ⟨M,hM⟩ := moment_append h₀
  let A := 4*(‖s-s₀‖ + ‖t-t₀‖)
  let k := max 1 (A/ε + 1)
  have hk : 1 ≤ k := le_max_left _ _
  have hsmall : A/k < ε := by
    apply (div_lt_iff₀ (zero_lt_one.trans_le hk)).mpr
    have hv : A/ε < k := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hv
  obtain ⟨v,hv,hn⟩ := twoPrime_moment_repair hP M (s-s₀) (t-t₀) hk
  refine ⟨x+v, ?_, ?_⟩
  · simpa only [add_sub_cancel] using hM v (s-s₀) (t-t₀) hv
  · rw [dist_eq_norm, show x-(x+v) = -v by abel, norm_neg]
    exact hn.trans_lt hsmall

/-- Even the exact affine slice of the prime-trial set has the full Nyman closure. -/
theorem prescribedMoment_closure {P : Set ℕ} (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    (B : ℕ) (s t : ℂ) :
    closure {x | MomentTrial P B x s t} = (closedSpace : Set Hilbert) := by
  rw [← primeTrial_closure_eq_closedSpace hP B]
  apply le_antisymm (closure_mono fun _ hx => moment_forget hx)
  apply closure_minimal _ isClosed_closure
  intro x hx
  exact Metric.mem_closure_iff.mpr fun ε hε => primeTrial_prescribe_moments hP hx s t hε

open RiemannResearch.RH.Pareto.PrimePowerSchur in
theorem prescribedMoment_infDist_sq {P : Set ℕ} (hP : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N < p)
    (B : ℕ) (s t : ℂ) :
    Metric.infDist unitVector {x | MomentTrial P B x s t} ^ 2 =
      1 - ⨆ K, normalizedLegalTailMeanCapacity K := by
  rw [← Metric.infDist_closure, prescribedMoment_closure hP B s t,
    ← primeTrial_closure_eq_closedSpace hP B, Metric.infDist_closure,
    primeTrial_infDist_sq hP B]

open RiemannResearch.RH.Pareto.PrimePowerSchur in
/-- With moments (2,0), the corrected certificate contains only signed floor counts. -/
theorem capacity_deficit_le_floor_half {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)
    (Q : ℕ) (hQ : 3 ≤ Q) (ha : ∀ i ∈ S, a i ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z)
    (hs : ∑ i ∈ S, c i = 2) (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0) :
    1 - (⨆ K, normalizedLegalTailMeanCapacity K) ≤
      4 * (∫ u in (1 : ℝ)..(Q : ℝ)/2,
        ‖1 + ∑ i ∈ S, c i * (⌊a i*u⌋ : ℂ)‖^2 / u^2) + 4 / ((Q : ℝ)^2-1) := by
  have hz : reflectionSum S a c = 0 := by
    simp only [reflectionSum, mul_sub, mul_one, Finset.sum_sub_distrib, hs, ht, sub_zero, sub_self]
  have hr (u : ℝ) : reciprocalResidual S a c u = 1 + ∑ i ∈ S, c i * (⌊a i*u⌋ : ℂ) := by
    simp only [reciprocalResidual, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
      mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, zero_mul, zero_sub,
      sub_neg_eq_add]
  have h := capacity_deficit_le_corrected_half S a c Q hQ ha hp
  simpa only [correctedHalfLoss, hz, zero_mul, zero_div, sub_zero, hr] using h

/-- Exact interval contribution forced by the largest parameter in the zero
first-moment gauge. -/
theorem zeroMoment_endpoint_loss {ι : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (ha : ∀ i ∈ S, a i ∈ Icc 0 b)
    (ht : ∑ i ∈ S, c i * (a i : ℂ) = 0) :
    ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖^2 =
      (∫ t in Ioc (0 : ℝ) b, ‖trialResidualFunction S c a t‖^2) + (1-b) := by
  have ha' (i) (hi : i ∈ S) : a i ∈ Icc (0 : ℝ) 1 := ⟨(ha i hi).1, (ha i hi).2.trans hb.2⟩
  have he (t : ℝ) (h : t ∈ Ioc b 1) : ‖trialResidualFunction S c a t‖^2 = 1 := by
    have h0 := hb.1.trans_lt h.1
    have hf (i) (hi : i ∈ S) : ⌊a i/t⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg (ha i hi).1 h0.le,
        (div_lt_one h0).mpr ((ha i hi).2.trans_lt h.1)⟩
    have row (i) (hi : i ∈ S) : c i * generatorFunction (a i) t =
        (c i*(a i : ℂ))*(⌊1/t⌋ : ℂ) := by
      simp [generatorFunction, realGenerator_eq_floor_difference, hf i hi, mul_assoc]
    simp only [trialResidualFunction, Finset.sum_congr rfl row, ← Finset.sum_mul, ht,
      zero_mul, sub_zero, norm_one, one_pow]
  rw [finiteTrialResidual_norm_sq_eq_integral]
  change (∫ t in Ioc (0 : ℝ) 1, ‖trialResidualFunction S c a t‖^2) = _
  have split := setIntegral_union (f := fun t => ‖trialResidualFunction S c a t‖^2)
    (Ioc_disjoint_Ioc_of_le (le_refl b)) measurableSet_Ioc
    (trialResidualFunction_sq_norm_integrableOn S c a ha' 0 b)
    (trialResidualFunction_sq_norm_integrableOn S c a ha' b 1)
  rw [Ioc_union_Ioc_eq_Ioc hb.1 hb.2] at split
  rw [split, setIntegral_congr_fun measurableSet_Ioc he, setIntegral_const,
    Real.volume_real_Ioc_of_le hb.2, smul_eq_mul, mul_one]

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.affineMoment_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms affineMoment_interpolation

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.twoPrime_moment_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoPrime_moment_repair

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.primeTrial_prescribe_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeTrial_prescribe_moments

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.prescribedMoment_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prescribedMoment_closure

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.prescribedMoment_infDist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prescribedMoment_infDist_sq

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.capacity_deficit_le_floor_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capacity_deficit_le_floor_half

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.zeroMoment_endpoint_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeroMoment_endpoint_loss

end RiemannResearch.RH.Burnol.ContinuousNyman
