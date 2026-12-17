import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.RH.ParetoHorizontalZeroBridge
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunPhaseSigns
import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.RunWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A strict unit margin for a negative leading wave

Weight by (4 cos(ω t) - 3)² at the largest leading frequency ω. The
constant, first and second coefficients are 17, -24 and 8. Correlation at
ω extracts at least one unit of multiplicity and at 2ω it extracts zero.
Thus even after adding 4 / 3 the weighted wave has strictly negative mean.
Only five possible resonances per leading frequency and two for the
weight itself need to be removed, independently of all frequency gaps.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

/-- The sum over any consecutive block is bounded independently of both
its length and its start. The bound may depend on the valuation. -/
private def BlockBound (v : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ a L : ℕ,
    |∑ k ∈ Finset.range L, f (runCenter (runIndex v (a+k)))| ≤ C

variable {v : ℕ} {f g : ℝ → ℝ}

private theorem BlockBound.add (hf : BlockBound v f) (hg : BlockBound v g) :
    BlockBound v (fun t => f t + g t) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D, fun a L => ?_⟩
  rw [Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (hC a L) (hD a L))

private theorem BlockBound.mul (hf : BlockBound v f) (c : ℝ) :
    BlockBound v (fun t => c * f t) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨|c| * C, fun a L => ?_⟩
  rw [← Finset.mul_sum, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC a L) (abs_nonneg _)

private theorem bound_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, BlockBound v (F i)) :
    BlockBound v (fun t => ∑ i ∈ S, F i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem bound_cos {x : ℝ} (h : phaseStep v x ≠ 1) :
    BlockBound v (fun t => Real.cos (t*x)) := by
  let z := fun _ : Unit => phaseStep v x
  let c := fun _ : Unit => phaseStep v (x/2)
  have hz (i : Unit) : ‖z i‖ = 1 := by
    dsimp only [z,phaseStep]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have he (r : ℕ) : (phaseSum z c r).re = Real.cos (runCenter (runIndex v r) * x) := by
    simp only [phaseSum, z, c, Fintype.sum_unique, phaseStep_half_shift]
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
  refine ⟨phaseCost z c, fun a L => ?_⟩
  simp_rw [← he]
  rw [← Complex.re_sum]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [z, if_neg h, Finset.sum_const_zero, mul_zero, sub_zero]
    using phaseProjection z c hz a L

/-- Subtract the constant term of a cosine product, including a diagonal. -/
private theorem bound_product {x y : ℝ} (hp : phaseStep v (x + y) ≠ 1)
    (hm : x - y ≠ 0 → phaseStep v (x - y) ≠ 1) :
    BlockBound v (fun t => Real.cos (t*x) * Real.cos (t*y) -
      (if x = y then (1:ℝ)/2 else 0)) := by
  have hdiff : BlockBound v (fun t => Real.cos (t*(x - y)) - (if x = y then (1:ℝ) else 0)) := by
    by_cases he : x = y
    · subst y
      exact ⟨0, by simp⟩
    · simpa only [if_neg he,sub_zero] using bound_cos (hm (sub_ne_zero.mpr he))
  have h := ((bound_cos hp).add hdiff).mul (1/2)
  convert h using 1
  funext t
  rw [mul_add t x y, mul_sub t x y, Real.cos_add, Real.cos_sub]
  split <;> ring

private def harmonics (ω x : ℝ) : Finset ℝ :=
  {x, x + ω, x - ω, x + 2 * ω, x - 2 * ω}

private def tests (j : ℕ) (d ω : ℝ) : Finset ℝ :=
  insert ω (insert (2 * ω) ((leaders j d).biUnion (fun z => harmonics ω (freq j z))))

private theorem tests_card (j : ℕ) (d ω : ℝ) :
    (tests j d ω).card ≤ 5 * (leaders j d).card + 2 := by
  have hf (z : ℂ) : (harmonics ω (freq j z)).card ≤ 5 := by
    unfold harmonics
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    simp
  have hu := (Finset.card_biUnion_le (s := leaders j d)
    (t := fun z => harmonics ω (freq j z))).trans
      (Finset.sum_le_sum (fun z _ => hf z))
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at hu
  unfold tests
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hu)))

private theorem avoid_tests (S : Finset ℝ) :
    ∃ B : Finset ℕ, B.card ≤ S.card ∧
      ∀ v ∉ B, ∀ x ∈ S, x ≠ 0 → phaseStep v x ≠ 1 := by
  classical
  have h (x : ℝ) : ∃ w : ℕ, ∀ v : ℕ, x ≠ 0 → phaseStep v x = 1 → v = w := by
    by_cases he : ∃ w, phaseStep w x = 1
    · obtain ⟨w,hw⟩ := he
      exact ⟨w,fun _ hx hv => phaseStep_one_unique hx hv hw⟩
    · exact ⟨0,fun v _ hv => False.elim (he ⟨v,hv⟩)⟩
  choose w hw using h
  exact ⟨S.image w, Finset.card_image_le, fun v hv x hx hne he =>
    hv (Finset.mem_image.mpr ⟨x,hx,(hw x v hne he).symm⟩)⟩

private def weight (ω t : ℝ) : ℝ := (4 * Real.cos (t*ω) - 3)^2

private theorem weight_eq (ω t : ℝ) :
    weight ω t = 17 - 24 * Real.cos (t*ω) + 8 * Real.cos (t*(2 * ω)) := by
  rw [weight, show t*(2 * ω) = 2*(t*ω) by ring, Real.cos_two_mul]
  ring

private theorem bound_weight {ω : ℝ} (h₁ : phaseStep v ω ≠ 1) (h₂ : phaseStep v (2 * ω) ≠ 1) :
    BlockBound v (fun t => weight ω t - 17) := by
  convert ((bound_cos h₁).mul (-24)).add ((bound_cos h₂).mul 8) using 1
  funext t
  rw [weight_eq]
  ring

private theorem bound_term {x ω : ℝ} (hx : 0 < x) (hle : x ≤ ω)
    (h : ∀ y ∈ harmonics ω x, y ≠ 0 → phaseStep v y ≠ 1) :
    BlockBound v (fun t => Real.cos (t*x) * weight ω t + (if x = ω then (12:ℝ) else 0)) := by
  have hω := hx.trans_le hle
  have h₀ := bound_cos (h x (by simp [harmonics]) hx.ne')
  have h₁ := bound_product (x := x) (y := ω)
    (h _ (by simp [harmonics]) (add_pos hx hω).ne') (h _ (by simp [harmonics]))
  have h₂ := bound_product (x := x) (y := 2 * ω)
    (h _ (by simp [harmonics]) (by linarith)) (h _ (by simp [harmonics]))
  have hne : x ≠ 2 * ω := by linarith
  convert ((h₀.mul 17).add (h₁.mul (-24))).add (h₂.mul 8) using 1
  funext t
  rw [weight_eq, if_neg hne]
  split <;> ring

private theorem trough_of_weight {ω c : ℝ} (hc : 0 < c)
    (h : BlockBound v (fun t => (f t + 4 / 3) * weight ω t + c)) :
    BoundedGaps (fun r => f (runCenter (runIndex v r)) < -(4 / 3)) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨L,hL⟩ := exists_nat_gt (C/c)
  refine ⟨L,fun a => ?_⟩
  by_contra! hn
  have hs : (∑ _k ∈ Finset.range L, c) ≤
      ∑ k ∈ Finset.range L, ((f (runCenter (runIndex v (a+k))) + 4 / 3) *
        weight ω (runCenter (runIndex v (a+k))) + c) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hh := hn (a+k) (by omega) (by omega)
    exact le_add_of_nonneg_left (mul_nonneg (by linarith only [hh]) (sq_nonneg _))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  exact ((div_lt_iff₀ hc).mp hL).not_ge (hs.trans ((le_abs_self _).trans (hC a L)))

/-- Quantitative troughs, including at zero growth. A leader of multiplicity
one suffices. No simplicity or rational independence assumption is used. -/
theorem leading_troughs {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hne : (leaders j d).Nonempty) :
    ∃ B : Finset ℕ, B.card ≤ 5 * (leaders j d).card + 2 ∧ ∀ v ∉ B,
      BoundedGaps (fun r => leadingWave j d (runCenter (runIndex v r)) < -(4 / 3)) := by
  classical
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image (leaders j d) (freq j) hne
  let ω := freq j u
  have hω : 0 < ω := freq_pos hj (Finset.mem_filter.mp hu).1
  obtain ⟨B,hB,ha⟩ := avoid_tests (tests j d ω)
  refine ⟨B, hB.trans (tests_card j d ω), fun v hv => ?_⟩
  let m := fun z : ℂ => (2 * (zeroMult z : ℝ)) * (if freq j z = ω then (12:ℝ) else 0)
  have hm₀ (z : ℂ) (_ : z ∈ leaders j d) : 0 ≤ m z := by
    dsimp only [m]
    split <;> positivity
  have hm₁ : 24 ≤ ∑ z ∈ leaders j d, m z := by
    apply le_trans _ (Finset.single_le_sum hm₀ hu)
    have hp : (1:ℝ) ≤ zeroMult u := by
      exact_mod_cast (show 1 ≤ zeroMult u from multiplicity_pos (Finset.mem_filter.mp hu).1)
    rw [show m u = (2 * (zeroMult u:ℝ)) * 12 by simp [m,ω]]
    linarith only [hp]
  have ht (z : ℂ) (hz : z ∈ leaders j d) :
      BlockBound v (fun t => wave j t z * weight ω t + m z) := by
    have hh := bound_term (freq_pos hj (Finset.mem_filter.mp hz).1) (hm z hz)
      (v := v) (fun x hx => ha v hv x (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z,hz,hx⟩))))
    convert hh.mul (2 * (zeroMult z:ℝ)) using 1
    funext t
    unfold wave m
    ring
  have hs := bound_sum (leaders j d) (fun z t => wave j t z * weight ω t + m z) ht
  have hw := bound_weight (ha v hv ω (by simp [tests]) hω.ne')
    (ha v hv (2 * ω) (by simp [tests]) (by positivity))
  apply trough_of_weight (ω := ω) (c := (∑ z ∈ leaders j d, m z) - (4 / 3)*17)
    (by linarith only [hm₁])
  convert hs.add (hw.mul (4 / 3)) using 1
  funext t
  rw [leadingWave, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

open ActualZeroHorizontalEnergy ActualZeroReciprocalConstant
open RiemannResearch.RH.ParetoHorizontalZeroBridge

private theorem leader_count_estimate {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hd : 0 ≤ d) :
    ((leaders j d).card : ℝ) < (2 * (j : ℝ) + 7 / 4) * (231 / 5000) := by
  classical
  let e : ↥(leaders j d) ↪ ActualZero :=
    ⟨fun i => ⟨i.1,(mem_cutoff.mp (Finset.mem_filter.mp i.2).1).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : ActualZero => (z : ℂ)) h)⟩
  let P := (Finset.univ : Finset ↥(leaders j d)).map e
  have hs := (ordinateInverseSquareTerm_summable.sum_le_tsum P
    (fun y _ => ordinateInverseSquareTerm_nonneg y)).trans ordinateInverseSquareSum_le_constant
  unfold P at hs
  rw [Finset.sum_map] at hs
  have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
  have hterm (i : ↥(leaders j d)) :
      (1:ℝ) ≤ (2 * (j : ℝ) + 7 / 4) * ordinateInverseSquareTerm (e i) := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp i.2
    obtain ⟨⟨_,hl,hu⟩,_,_⟩ := mem_cutoff.mp hm
    have hr : 0 ≤ rate j i.1 := hd.trans_eq he.symm
    unfold rate at hr
    have hp : 0 < 4 * (j : ℝ) := by linarith
    rw [← sub_le_iff_le_add', le_div_iff₀ hp] at hr
    have hsq : 1 + i.1.im^2 < 2 * (j : ℝ) + 7 / 4 := by
      nlinarith only [hr, mul_pos (sub_pos.mpr hu) (show 0 < 4*(j : ℝ)+i.1.re+1 by positivity)]
    have hmult : (1:ℝ) ≤ zeroMult i.1 := by
      exact_mod_cast (show 1 ≤ zeroMult i.1 from multiplicity_pos hm)
    change 1 ≤ _ * ((zeroMult i.1:ℝ) / (1 + i.1.im^2))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + i.1.im^2), one_mul]
    exact hsq.le.trans (le_mul_of_one_le_right (by positivity) hmult)
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum] at hc
  have hu := hc.trans_lt (mul_lt_mul_of_pos_left
    (hs.trans_lt reciprocalConstant_lt_231_div_5000) (by positivity))
  exact hu

/-- Nonnegative leaders have squared height below 2j + 3/4. Charge each
distinct one against the all-sign reciprocal sum. -/
theorem leading_test_budget {j : ℕ} (hj : 4 ≤ j) {d : ℝ} (hd : 0 ≤ d) :
    5 * (leaders j d).card + 2 ≤ j := by
  have hu := leader_count_estimate hj hd
  by_cases h5 : 5 ≤ j
  · have hj5 : (5:ℝ) ≤ j := by exact_mod_cast h5
    have h : 5 * ((leaders j d).card : ℝ) + 2 ≤ j := by linarith only [hu,hj5]
    exact_mod_cast h
  · have hj4 : (j : ℝ) = 4 := by exact_mod_cast (show j = 4 by omega)
    have h : ((leaders j d).card:ℝ) < 1 := by linarith only [hu,hj4]
    have h0 : (leaders j d).card < 1 := by exact_mod_cast h
    omega

private theorem trough_cost {j : ℕ} {M c ω : ℝ} (hM : 1 ≤ M) (hc : M ≤ c)
    (hl : ∀ t, -((j:ℝ) * M / 5) ≤ f t)
    (hw : BlockBound v (fun t => f t * (1 - Real.cos (t*ω)) + c))
    (g : ℕ → ℝ) (hg : ∀ r, 0 ≤ g r)
    (hpay : ∀ᶠ r : ℕ in atTop, f (runCenter (runIndex v r)) < -(1/20:ℝ) → 1/2 ≤ g r) :
    ∃ A K : ℕ, ∀ a N : ℕ, A ≤ a → K ≤ N →
      (N:ℝ) ≤ (j:ℝ) * ∑ k ∈ Finset.range N, g (a+k) := by
  obtain ⟨C,hC⟩ := hw
  obtain ⟨A,hA⟩ := eventually_atTop.mp hpay
  obtain ⟨K,hK⟩ := exists_nat_gt (10*C)
  refine ⟨A,K,fun a N ha hn => ?_⟩
  let W := fun t => f t * (1 - Real.cos (t*ω)) + c
  have hM' : 0 < M := by linarith
  have hS : (∑ _k ∈ Finset.range N, 9/10*M) ≤
      ∑ k ∈ Finset.range N, (W (runCenter (runIndex v (a+k))) +
        (4/5 * ((j:ℝ)*M)) * g (a+k)) := by
    apply Finset.sum_le_sum
    intro k _
    let t := runCenter (runIndex v (a+k))
    change 9/10*M ≤ W t + _
    unfold W
    have hw₀ : 0 ≤ 1 - Real.cos (t*ω) := sub_nonneg.mpr (Real.cos_le_one _)
    have hw₂ : 1 - Real.cos (t*ω) ≤ 2 := by linarith only [Real.neg_one_le_cos (t*ω)]
    by_cases hf : f t < -(1/20:ℝ)
    · have hp := hA (a+k) (by omega) hf
      have h₁ := mul_le_mul_of_nonneg_right (hl t) hw₀
      have h₂ := mul_le_mul_of_nonneg_left hw₂ (show 0 ≤ (j:ℝ)*M by positivity)
      have h₃ := mul_le_mul_of_nonneg_left hp (show 0 ≤ (j:ℝ)*M by positivity)
      linarith only [h₁,h₂,h₃,hc,hM]
    · have h₁ := mul_le_mul_of_nonneg_right (le_of_not_gt hf) hw₀
      have h₂ := mul_nonneg (show 0 ≤ 4/5 * ((j:ℝ)*M) by positivity) (hg (a+k))
      linarith only [h₁,h₂,hw₂,hc,hM]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hS
  have hW : (∑ k ∈ Finset.range N, W (runCenter (runIndex v (a+k)))) ≤ C :=
    (le_abs_self _).trans (hC a N)
  have hN : 10*C < (N:ℝ) := hK.trans_le (Nat.cast_le.mpr hn)
  apply le_of_mul_le_mul_left _ hM'
  linarith only [hS,hW,hN,mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) N)]

theorem leading_card_tenth {j : ℕ} (hj : 11 ≤ j) {d : ℝ} (hd : 0 ≤ d) :
    10 * (leaders j d).card ≤ j := by
  have hj' : 4 ≤ j := by omega
  have h11 : (11:ℝ) ≤ j := by exact_mod_cast hj
  have h : 10 * ((leaders j d).card : ℝ) ≤ j := by
    linarith only [leader_count_estimate hj' hd,h11]
  exact_mod_cast h

/-- Weight by one minus the cosine at a frequency of maximal multiplicity.
The error in the weighted sum is uniform in the block start. The length
cutoff may depend on the valuation, but the lower mean bound does not. -/
theorem leading_trough_mass_sharp {j q : ℕ} (hj' : 4 ≤ j) {d : ℝ}
    (hnat : 10 * (leaders j d).card ≤ q)
    (hne : (leaders j d).Nonempty) :
    ∃ B : Finset ℕ, 10 * B.card + 20 ≤ 3 * q ∧ ∀ v ∉ B, ∀ g : ℕ → ℝ, (∀ r, 0 ≤ g r) →
      (∀ᶠ r : ℕ in atTop, leadingWave j d (runCenter (runIndex v r)) < -(1/20:ℝ) →
        1/2 ≤ g r) →
      ∃ A K : ℕ, ∀ a N : ℕ, A ≤ a → K ≤ N →
        (N:ℝ) ≤ (q:ℝ) * ∑ k ∈ Finset.range N, g (a+k) := by
  classical
  have hcard : 10 * ((leaders j d).card : ℝ) ≤ q := by exact_mod_cast hnat
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image (leaders j d) (fun z => (zeroMult z:ℝ)) hne
  let M : ℝ := zeroMult u
  let ω := freq j u
  have hM : 1 ≤ M := by
    change (1:ℝ) ≤ (zeroMult u:ℝ)
    exact_mod_cast (show 1 ≤ zeroMult u from multiplicity_pos (Finset.mem_filter.mp hu).1)
  have hω : 0 < ω := freq_pos hj' (Finset.mem_filter.mp hu).1
  let T : ℂ → Finset ℝ := fun z => {freq j z, freq j z + ω, freq j z - ω}
  have ht (z : ℂ) : (T z).card ≤ 3 := by
    unfold T
    apply le_trans (Finset.card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (Finset.card_insert_le _ _)
    simp
  -- At the chosen leader, avoiding twice its frequency also avoids
  -- its frequency. The difference with itself vanishes.
  let U := (leaders j d).erase u
  obtain ⟨B,hB,ha'⟩ := avoid_tests (insert (ω + ω) (U.biUnion T))
  refine ⟨B,?_,?_⟩
  · have h := (Finset.card_biUnion_le (s := U) (t := T)).trans
      (Finset.sum_le_sum (fun z _ => ht z))
    rw [Finset.sum_const,smul_eq_mul] at h
    have h₁ := hB.trans (Finset.card_insert_le _ _)
    have h₂ : U.card = (leaders j d).card - 1 := Finset.card_erase_of_mem hu
    have h₃ := Finset.card_pos.mpr hne
    omega
  intro v hv g hg hp
  have ha (x : ℝ) (hx : x ∈ (leaders j d).biUnion T) (h0 : x ≠ 0) :
      phaseStep v x ≠ 1 := by
    obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hx
    by_cases he : z = u
    · subst z
      have h₂ := ha' v hv (ω + ω) (Finset.mem_insert_self _ _) (add_pos hω hω).ne'
      change x ∈ ({ω, ω + ω, ω - ω} : Finset ℝ) at hxz
      simp only [Finset.mem_insert, Finset.mem_singleton, sub_self] at hxz
      rcases hxz with hx' | hx' | hzero
      · rw [hx']
        intro he'
        exact h₂ (by rw [phaseStep_add, he', one_mul])
      · rw [hx']
        exact h₂
      · exact (h0 hzero).elim
    exact ha' v hv x (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨z,Finset.mem_erase.mpr ⟨he,hz⟩,hxz⟩)) h0
  let m := fun z : ℂ => (zeroMult z : ℝ) * (if freq j z = ω then 1 else 0)
  have hc : M ≤ ∑ z ∈ leaders j d, m z := by
    have hnon (z : ℂ) (_ : z ∈ leaders j d) : 0 ≤ m z := by
      unfold m
      split <;> positivity
    apply le_trans _ (Finset.single_le_sum hnon hu)
    simp [m,M,ω]
  apply trough_cost (v := v) (f := leadingWave j d) (ω := ω) hM hc _ _ g hg hp
  · intro t
    have h := Finset.sum_le_sum (s := leaders j d) (f := fun _ => -(2*M))
      (g := wave j t) (fun z hz => by
        have hmz : (zeroMult z:ℝ) ≤ M := hm z hz
        unfold wave
        linarith only [hmz,mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (t * freq j z))
          (show 0 ≤ 2*(zeroMult z:ℝ) by positivity)])
    rw [Finset.sum_const,nsmul_eq_mul] at h
    unfold leadingWave
    linarith only [h,mul_le_mul_of_nonneg_right hcard (show 0 ≤ M by positivity)]
  · have hb (z : ℂ) (hz : z ∈ leaders j d) :
        BlockBound v (fun t => wave j t z * (1 - Real.cos (t*ω)) + m z) := by
      have hx := freq_pos hj' (Finset.mem_filter.mp hz).1
      have hh (x : ℝ) (h : x ∈ T z) := ha x (Finset.mem_biUnion.mpr ⟨z,hz,h⟩)
      have h₁ := bound_cos (hh (freq j z) (by simp [T]) hx.ne')
      have h₂ := bound_product (x := freq j z) (y := ω)
        (hh _ (by simp [T]) (add_pos hx hω).ne') (hh _ (by simp [T]))
      convert (h₁.add (h₂.mul (-1))).mul (2 * (zeroMult z:ℝ)) using 1
      funext t
      unfold wave m
      split <;> ring
    convert bound_sum (leaders j d)
      (fun z t => wave j t z * (1 - Real.cos (t*ω)) + m z) hb using 1
    funext t
    rw [leadingWave, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem leading_trough_mass_of_card {j q : ℕ} (hj' : 4 ≤ j) {d : ℝ}
    (hnat : 10 * (leaders j d).card ≤ q)
    (hne : (leaders j d).Nonempty) :
    ∃ B : Finset ℕ, 10 * B.card ≤ 3*q ∧ ∀ v ∉ B, ∀ g : ℕ → ℝ, (∀ r, 0 ≤ g r) →
      (∀ᶠ r : ℕ in atTop, leadingWave j d (runCenter (runIndex v r)) < -(1/20:ℝ) →
        1/2 ≤ g r) →
      ∃ A K : ℕ, ∀ a N : ℕ, A ≤ a → K ≤ N →
        (N:ℝ) ≤ (q:ℝ) * ∑ k ∈ Finset.range N, g (a+k) := by
  obtain ⟨B,hB,h⟩ := leading_trough_mass_sharp hj' hnat hne
  exact ⟨B,by omega,h⟩

#print axioms leading_trough_mass_sharp

theorem leading_trough_mass {j : ℕ} (hj : 11 ≤ j) {d : ℝ} (hd : 0 ≤ d)
    (hne : (leaders j d).Nonempty) :
    ∃ B : Finset ℕ, 10 * B.card ≤ 3*j ∧ ∀ v ∉ B, ∀ g : ℕ → ℝ, (∀ r, 0 ≤ g r) →
      (∀ᶠ r : ℕ in atTop, leadingWave j d (runCenter (runIndex v r)) < -(1/20:ℝ) →
        1/2 ≤ g r) →
      ∃ A K : ℕ, ∀ a N : ℕ, A ≤ a → K ≤ N →
        (N:ℝ) ≤ (j:ℝ) * ∑ k ∈ Finset.range N, g (a+k) := by
  exact leading_trough_mass_of_card (by omega) (leading_card_tenth hj hd) hne

#print axioms leading_card_tenth
#print axioms leading_trough_mass_of_card
#print axioms leading_trough_mass

#print axioms leading_test_budget

#print axioms leading_troughs

end RiemannResearch.Analysis.PrimeRuns
