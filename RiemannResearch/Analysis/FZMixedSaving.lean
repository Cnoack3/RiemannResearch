import RiemannResearch.Analysis.FZMixedGain
import RiemannResearch.Analysis.FZMixedReflection
import RiemannResearch.Analysis.FZMixedCriterion
import RiemannResearch.Analysis.FZMixedLimit
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZShiftReflection
import Mathlib.Tactic

/-!
# Savings on high shifted tests and signed mixed prime-word tests

Place the reflected nodes at spacing 2r and retain the off-diagonal
credit. Cubic telescoping makes the gain explicit without a matrix
inverse. It tends to 1/5 at center one as the fixed radius decreases.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace

def reflectCount (r c : ℝ) := ⌊(separation r c + r)/(2*r)⌋₊

def reflectNode (r c : ℝ) (i : ℕ) := separation r c - 2*r*i

def reflectFamily (r c : ℝ) (i : Fin (reflectCount r c)) := reflectNode r c i.val

private theorem node_lower {r c : ℝ} (hr : 0 < r) (hd : r ≤ separation r c)
    (i : Fin (reflectCount r c)) : r ≤ reflectFamily r c i := by
  have hl : ((i.val : ℝ)+1) ≤ (reflectCount r c : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hu : (reflectCount r c : ℝ) ≤ (separation r c+r)/(2*r) :=
    Nat.floor_le (by have : 0 < separation r c := hr.trans_le hd; positivity)
  unfold reflectFamily reflectNode
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp (hl.trans hu)]

theorem reflectFamily_nodes {r c : ℝ} (hr : 0 < r) (hd : r ≤ separation r c) :
    ReflectedNodes r c (reflectFamily r c) := by
  refine ⟨node_lower hr hd,?_,?_⟩
  · intro i
    exact sub_le_self _ (by positivity : 0 ≤ 2*r*(i.val : ℝ))
  intro i j hij
  have aux (i j : Fin (reflectCount r c)) (h : i < j) :
      2*r ≤ reflectFamily r c i - reflectFamily r c j := by
    have h' : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp h)
    unfold reflectFamily reflectNode
    linarith only [mul_le_mul_of_nonneg_left h' hr.le]
  rcases lt_or_gt_of_ne hij with h|h
  · exact (aux i j h).trans (le_abs_self _)
  rw [abs_sub_comm]
  exact (aux j i h).trans (le_abs_self _)

theorem reflectFamily_mass {r c : ℝ} (hr : 0 < r) (hd : r ≤ separation r c) :
    (separation r c ^ 3 - r^3)/(6*r) ≤ reflectedMass (reflectFamily r c) := by
  let n := reflectCount r c
  let g := reflectNode r c
  have he : g n < r := by
    have hn : (separation r c+r)/(2*r) < (n : ℝ)+1 := Nat.lt_floor_add_one _
    unfold g reflectNode
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2*r)).mp hn]
  have he' : g n ^ 3 ≤ r^3 := by
    linarith only [mul_nonneg (sub_nonneg.mpr he.le) (add_nonneg (sq_nonneg (g n+r/2))
      (show 0 ≤ 3*r^2/4 by positivity))]
  have h (i : ℕ) (hi : i ∈ Finset.range n) :
      g i ^ 3 - g (i+1) ^ 3 ≤ 6*r*(g i)^2 := by
    have hh : r ≤ g i := node_lower hr hd ⟨i,Finset.mem_range.mp hi⟩
    rw [show g (i+1) = g i - 2*r by unfold g reflectNode; push_cast; ring]
    linarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ 3*g i-2*r by linarith)]
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_range_sub' (fun i => g i ^ 3),← Finset.mul_sum] at hs
  have h₀ : g 0 = separation r c := by simp [g,reflectNode]
  have hS : reflectedMass (reflectFamily r c) = ∑ i ∈ Finset.range n, (g i)^2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hS,div_le_iff₀ (by positivity)]
  rw [h₀] at hs
  linarith only [hs,he']

def netGain (r c : ℝ) :=
  let s := (separation r c ^ 3 - r^3)/(6*r)
  s/(1/r+r/3-s)

theorem netGain_formula {r : ℝ} (hr : 0 < r) (c : ℝ) :
    netGain r c = (separation r c ^ 3 - r^3) /
      (6+2*r^2-(separation r c ^ 3-r^3)) := by
  have hp : 6*r ≠ 0 := by positivity
  unfold netGain
  dsimp only
  rw [← mul_div_mul_left _ _ hp, mul_div_cancel₀ _ hp,mul_sub,mul_div_cancel₀ _ hp,
    show 6*r*(1/r+r/3) = 6+2*r^2 by field_simp; ring]

theorem netGain_one_limit : Tendsto (fun r => netGain r 1) (𝓝[>] 0) (𝓝 (1/5)) := by
  let g : ℝ → ℝ := fun r => (separation r 1 ^ 3 - r^3) /
    (6+2*r^2-(separation r 1 ^ 3-r^3))
  have h : ContinuousAt g 0 := by
    unfold g separation
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have he : g 0 = 1/5 := by norm_num [g,separation]
  rw [← he]
  refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (netGain_formula hr 1).symm

private theorem mixed_gain {r c ε w s : ℝ} (hRH : RiemannHypothesis)
    (hr : 0 < r) (hc : 1 ≤ c) (hd : r ≤ separation r c) (he : 0 < ε)
    (hw : 0 ≤ w) (hdw : w * separation r c ≤ 1)
    (hs : s ≤ reflectedMass (reflectFamily r c)) (hp : 0 < 1 / r + r / 3 - w * s) :
    ∀ᶠ T : ℝ in atTop, mixedTest T r c ≤ 1/r+r/3 - s/(1/r+r/3-w*s) + ε := by
  let U := 1/r+r/3
  let M := reflectedMass (reflectFamily r c)
  let t := 1/(U-w*s)
  have ht : 0 < t := one_div_pos.mpr hp
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : t*(U-w*M) ≤ 1 := calc
    _ ≤ t*(U-w*s) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hw) U) ht.le
    _ = 1 := one_div_mul_cancel hp.ne'
  have hg : t*s = s/(U-w*s) := by unfold t; ring
  have hn := reflectFamily_nodes hr hd
  have hb : ∀ i, w * reflectFamily r c i ≤ 1 := fun i =>
    (mul_le_mul_of_nonneg_left (hn.high i) hw).trans hdw
  have hu : r ≤ 1 := by unfold separation at hd; linarith
  have cost : reflMajor c t U (reflectFamily r c) (rampEntry r) ≤ U - s/(U-w*s) := by
    refine (ramp_major hr hc hn t w hb).trans ?_
    change U - 2*t*M + t^2*((U-w*M)*M) ≤ U - s/(U-w*s)
    linarith only [hg,mul_le_mul_of_nonneg_left hs ht.le,
      mul_le_mul_of_nonneg_left hh (mul_nonneg ht.le hM)]
  have h := reflMajor_limit hRH hr hu hc hn t
  filter_upwards [h.eventually_le_const (lt_add_of_pos_right _ (half_pos he)),
    mixed_close hRH hr hu (half_pos he),eventually_gt_atTop (1 : ℝ)] with T h₁ h₂ hT
  have hq := sineForm_nonneg hT r (reflectedWave c t (reflectFamily r c))
  rw [← reflMajor_exact] at hq
  unfold U at cost
  linarith only [cost,h₁,hq,(abs_le.mp (h₂ c (hu.trans hc))).1]

def jointGain (r c : ℝ) :=
  let M := reflectedMass (reflectFamily r c)
  M/(1/r+r/3-(1/separation r c)*M)

theorem mixed_joint_of_RH (hRH : RiemannHypothesis) {r c ε : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hd : r ≤ separation r c) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, mixedTest T r c ≤ 1/r+r/3 - jointGain r c + ε := by
  let w := 1/separation r c
  have ha : 0 < separation r c := hr.trans_le hd
  have hw : 0 ≤ w := (one_div_pos.mpr ha).le
  have hh : w * separation r c = 1 := one_div_mul_cancel ha.ne'
  apply mixed_gain hRH hr hc hd he hw hh.le (le_refl (reflectedMass (reflectFamily r c)))
  have hn := reflectFamily_nodes hr hd
  have hu : separation r c+r ≤ 1 := by unfold separation; linarith
  have h (i : Fin (reflectCount r c)) : w * (reflectFamily r c i)^2 ≤ 1 := by
    have hl : 0 ≤ reflectFamily r c i := hr.le.trans (hn.pos i)
    have hb : reflectFamily r c i ≤ separation r c := hn.high i
    rw [sq,← mul_assoc]
    exact (mul_le_of_le_one_left hl ((mul_le_mul_of_nonneg_left hb hw).trans hh.le)).trans
      (hb.trans (by linarith))
  have hs : w*reflectedMass (reflectFamily r c) ≤ (reflectCount r c : ℝ) := by
    rw [reflectedMass,Finset.mul_sum]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  have hf : (reflectCount r c : ℝ) ≤ (separation r c+r)/(2*r) :=
    Nat.floor_le (by positivity)
  have hx : (separation r c+r)/(2*r) ≤ 1/r := by
    rw [div_le_div_iff₀ (by positivity) hr]
    nlinarith
  exact sub_pos.mpr ((hs.trans (hf.trans hx)).trans_lt (lt_add_of_pos_right _ (by positivity)))

theorem shifted_full_gain_of_RH (hRH : RiemannHypothesis) {r c ε : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hd : r ≤ separation r c) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, shiftedPairs T r c ≤ 1/r+r/3 - jointGain r c + ε := by
  have hu : r ≤ 1 := by unfold separation at hd; linarith
  filter_upwards [mixed_joint_of_RH hRH hr hc hd (half_pos he),
    mixed_close hRH hr hu (half_pos he)] with T h h'
  linarith only [h,(abs_le.mp (h' c (hu.trans hc))).2]

theorem mixed_saving_of_RH (hRH : RiemannHypothesis) {r c ε : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hd : r ≤ separation r c) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, mixedTest T r c ≤ 1/r+r/3 - netGain r c + ε := by
  have ha : 0 < separation r c := hr.trans_le hd
  have hb : separation r c ≤ 1 := by unfold separation; linarith
  have h₃ := pow_le_pow_left₀ ha.le hb 3
  have hp : 0 < 1/r+r/3 - 1*((separation r c ^ 3-r^3)/(6*r)) := by
    rw [one_mul,sub_pos,div_lt_iff₀ (by positivity),add_mul,show 1/r*(6*r) = 6 by field_simp]
    linarith only [h₃,sq_nonneg r,show 0 ≤ r^3 by positivity]
  simpa only [one_mul,netGain] using
    mixed_gain hRH hr hc hd he zero_le_one (by simpa using hb) (reflectFamily_mass hr hd) hp

theorem shifted_joint_saving_of_RH (hRH : RiemannHypothesis) {r c ε : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hd : r ≤ separation r c) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, shiftedPairs T r c ≤ 1/r+r/3 - netGain r c + ε := by
  have hu : r ≤ 1 := by unfold separation at hd; linarith
  filter_upwards [mixed_saving_of_RH hRH hr hc hd (half_pos he),
    mixed_close hRH hr hu (half_pos he)] with T h h'
  linarith only [h,(abs_le.mp (h' c (hu.trans hc))).2]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.reflectFamily_mass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflectFamily_mass

/-- info: 'RiemannResearch.Analysis.AnnularPairs.netGain_one_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms netGain_one_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_saving_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_saving_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_joint_saving_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_joint_saving_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_joint_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_joint_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_full_gain_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_full_gain_of_RH

end RiemannResearch.Analysis.AnnularPairs
