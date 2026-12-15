import RiemannResearch.Analysis.RunRecurrentCube
import RiemannResearch.Analysis.RunRiseGenerating
import RiemannResearch.Analysis.RiseVisibility
import RiemannResearch.Analysis.RunResonance
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunTransfer
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Power collisions of leading modes on a fixed slope

For each rival of a marked signed leader, equality at any positive
power can happen on at most one valuation. This permits arbitrary
ties in the leading real exponent.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

private theorem step_pow (v d : ℕ) (x : ℝ) :
    phaseStep v x ^ d = phaseStep v (d*x) := by
  unfold phaseStep
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem collision_unique {v w d e : ℕ} {x y : ℝ} (hne : x ≠ y)
    (hd : 0 < d) (he : 0 < e)
    (hv : phaseStep v x ^ d = phaseStep v y ^ d)
    (hw : phaseStep w x ^ e = phaseStep w y ^ e) : v = w := by
  have lift_step (t n : ℕ) (h : phaseStep t x ^ n = phaseStep t y ^ n) :
      phaseStep t ((n : ℝ) * (x-y)) = 1 := by
    rw [mul_sub,phaseStep_sub,← step_pow,← step_pow,h]
    exact div_self (pow_ne_zero n (show phaseStep t y ≠ 0 from Complex.exp_ne_zero _))
  apply phaseStep_one_unique (x := (e : ℝ) * (d * (x-y)))
    (mul_ne_zero (by positivity) (mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)))
  · rw [← step_pow,lift_step v d hv,one_pow]
  · rw [mul_left_comm,← step_pow,lift_step w e hw,one_pow]

def signedLeaders (j : ℕ) : Finset (ℂ × Bool) :=
  leaders j (slopeRate j) ×ˢ Finset.univ

theorem signedLeaders_card (j : ℕ) :
    (signedLeaders j).card = (leaders j (slopeRate j)).card * 2 := by
  simp [signedLeaders]

private theorem leader_phase {j : ℕ} {i : ℂ × Bool} (hi : i ∈ signedLeaders j) (v : ℕ) :
    riseRatio j v (slopeRate j) i = phaseStep v (signedFrequency j i) := by
  have h := (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2
  unfold riseRatio riseExponent phaseStep signedFrequency
  rw [h,sub_self,Complex.ofReal_zero,zero_add]
  split <;> push_cast <;> ring_nf

/-- Only one valuation per signed rival can collide with a fixed leader,
even when each valuation can choose its own shift. -/
theorem leader_power_exceptions {j : ℕ} (hj : 4 ≤ j) {z : ℂ}
    (hz : z ∈ leaders j (slopeRate j)) :
    ∃ B : Finset ℕ, B.card < (signedLeaders j).card ∧
      ∀ v ∉ B, ∀ i ∈ signedLeaders j, i ≠ (z,true) → ∀ d : ℕ, 0 < d →
        riseRatio j v (slopeRate j) (z,true) ^ d ≠ riseRatio j v (slopeRate j) i ^ d := by
  classical
  let a := (z,true)
  have ha : a ∈ signedLeaders j := Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩
  let R := (signedLeaders j).erase a
  have hfreq (i : ℂ × Bool) (hi : i ∈ R) :
      signedFrequency j a ≠ signedFrequency j i := by
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have hw := (Finset.mem_product.mp hi).1
    rcases i with ⟨w,e⟩
    change w ∈ leaders j (slopeRate j) at hw
    cases e with
    | false =>
      change freq j z ≠ -freq j w
      linarith only [freq_pos hj (Finset.mem_filter.mp hz).1,
        freq_pos hj (Finset.mem_filter.mp hw).1]
    | true =>
      intro h
      have eq : (⟨z,hz⟩ : ↥(leaders j (slopeRate j))) = ⟨w,hw⟩ :=
        leading_injective j hj (slopeRate j) h
      exact hne (congrArg (fun t => (t,true)) (congrArg Subtype.val eq).symm)
  let coll := fun (i : ℂ × Bool) (v : ℕ) => ∃ d : ℕ, 0 < d ∧
    phaseStep v (signedFrequency j a) ^ d = phaseStep v (signedFrequency j i) ^ d
  have unique (i : ℂ × Bool) : ∃ w : ℕ, i ∈ R → ∀ v, coll i v → v = w := by
    by_cases h : ∃ w, coll i w
    · obtain ⟨w,e,he,hw⟩ := h
      refine ⟨w,fun hi v hv => ?_⟩
      obtain ⟨d,hd,hv⟩ := hv
      exact collision_unique (hfreq i hi) hd he hv hw
    exact ⟨0,fun _ v hv => (h ⟨v,hv⟩).elim⟩
  choose w hw using unique
  refine ⟨R.image w, Finset.card_image_le.trans_lt
    (Finset.card_lt_card (Finset.erase_ssubset ha)),?_⟩
  intro v hv i hi hne d hd he
  have hir : i ∈ R := Finset.mem_erase.mpr ⟨hne,hi⟩
  rw [leader_phase ha,leader_phase hi] at he
  exact hv (Finset.mem_image.mpr ⟨i,hir,(hw i hir v ⟨d,hd,he⟩).symm⟩)

private theorem leader_sum_small {j v : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j)
    {u : ℝ} (hu : 0 ≤ u) (hp : u < slopeRate j) {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (hl : ∀ r, jumpLog (runIndex v (a r)) ≤ u) :
    Tendsto (fun r => ∑ i ∈ signedLeaders j,
      riseAmplitude j v (slopeRate j) i * riseRatio j v (slopeRate j) i ^ a r)
      atTop (𝓝 0) := by
  classical
  let b := slopeRate j
  have hb : 0 < b := hu.trans_lt hp
  have ht := runCenter_tendsto.comp (runIndex_tendsto v)
  have he : Tendsto (riseError j v b) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.atTop_mul_const hb)).mul (rise_trace_limit hv hj)
    rw [zero_mul] at h
    have h' := (Complex.continuous_ofReal.tendsto _).comp h
    rw [Complex.ofReal_zero] at h'
    exact h'
  have hcoeff : Tendsto (fun r => riseCoeff v b (a r)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.atTop_mul_const (sub_pos.mpr hp))).comp ha).mul_const 2
    rw [zero_mul] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [ha.eventually (eventually_odd_difference hv),
      (ht.comp ha).eventually (eventually_gt_atTop (0 : ℝ))] with r hr hn
    let n := runIndex v (a r)
    change 0 < runCenter n at hn
    change |sampled runReading (n+1) - sampled runReading (n-1)| ≤ 1 at hr
    obtain ⟨h₁,h₂⟩ := incident_le_exp_of_jumpLog_le hn (hl r)
    have hbound : |riseAt v (a r)| ≤ Real.exp (runCenter n * u) * 2 := by
      change |sampled runReading (n+1) - sampled runReading n| ≤ _
      have h₀ := Real.one_le_exp_iff.mpr (mul_nonneg hn.le hu)
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hr).1],by linarith⟩
    rw [riseCoeff,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans_eq
    change Real.exp (-(runCenter n * b)) * (Real.exp (runCenter n * u) * 2) =
      Real.exp (-(runCenter n * (b-u))) * 2
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
  let term := fun (r : ℕ) i => riseAmplitude j v b i * riseRatio j v b i ^ r
  let R := (signedModes j).filter (fun i => ¬ rate j i.1 = b)
  have hr : Tendsto (fun r => ∑ i ∈ R, term r i) atTop (𝓝 0) := by
    have h (i) (hi : i ∈ R) : Tendsto (fun r => term r i) atTop (𝓝 0) := by
      obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hi
      have hq : ‖riseRatio j v b i‖ < 1 := by
        rw [riseRatio_norm,Real.exp_lt_one_iff]
        exact mul_neg_of_pos_of_neg (stride_pos v)
          (sub_neg.mpr (lt_of_le_of_ne (rate_le_slopeRate (Finset.mem_product.mp hi).1) hne))
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul (riseAmplitude j v b i)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum R h
  have hs : signedLeaders j = (signedModes j).filter (fun i => rate j i.1 = b) := by
    ext i
    simp [signedLeaders,signedModes,leaders,b]
  have h := (hcoeff.sub (he.comp ha)).sub (hr.comp ha)
  rw [sub_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with r
  have hs' := Finset.sum_filter_add_sum_filter_not (signedModes j)
    (fun i => rate j i.1 = b) (term (a r))
  rw [← hs] at hs'
  change riseCoeff v b (a r) - riseError j v b (a r) - (∑ i ∈ R, term (a r) i) =
    ∑ i ∈ signedLeaders j, term (a r) i
  rw [riseCoeff_eq j]
  change _ + (∑ i ∈ signedModes j, term (a r) i) - _ - _ = _
  rw [← hs']
  unfold R
  ring

/-- No slope is discarded, including ties. -/
theorem subcritical_cube_exceptions {j : ℕ} (hj : 4 ≤ j) (hp : 0 < slopeRate j) :
    ∃ B : Finset ℕ, B.card < (signedLeaders j).card ∧
      ∀ v ∉ B, 0 < v → 4 + (v + 1).factorization 2 = j →
        ∀ u : ℝ, 0 ≤ u → u < slopeRate j → ∀ n : ℕ, (signedLeaders j).card ≤ n+1 →
          ¬ recurrentCube (fun r => jumpLog (runIndex v r) ≤ u) n := by
  obtain ⟨z,hz⟩ := slopeRate_attained hp
  obtain ⟨B,hB,hs⟩ := leader_power_exceptions hj hz
  refine ⟨B,hB,?_⟩
  intro v hnot hv ht u hu hu' n hn hcube
  have hi : (z,true) ∈ signedLeaders j := Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩
  have hq : 1 ≤ ‖riseRatio j v (slopeRate j) (z,true)‖ := by
    rw [riseRatio_norm,Real.one_le_exp_iff]
    exact mul_nonneg (stride_pos v).le (sub_nonneg.mpr (Finset.mem_filter.mp hz).2.ge)
  have hc : riseAmplitude j v (slopeRate j) (z,true) ≠ 0 := by
    have h : 0 < zeroMult z := multiplicity_pos (Finset.mem_filter.mp hz).1
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast h.ne' : (zeroMult z : ℂ) ≠ 0))
      (Complex.exp_ne_zero _)
  exact isolate_recurrentCube _ _ _ hi hq hc (hs v hnot) hn hcube
    (fun _ ha hl => leader_sum_small hv ht hu hu' ha hl)

#print axioms leader_power_exceptions
#print axioms subcritical_cube_exceptions
end RiemannResearch.Analysis.PrimeRuns
