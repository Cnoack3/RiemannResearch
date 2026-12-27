import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.MellinWindowRecovery
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Binomial majority for Mellin window responses

Source: user-provided binomial-majority proposal for the response in
commit 3487ccdc. We use a tilted binomial sum to strengthen its error.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow

/-- Strict majority among d trials. -/
def majority (d : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), if d < 2*j then
    r^j * (1-r)^(d-j) * (d.choose j : ℝ) else 0

private def trialRow (r : ℝ) (n j : ℕ) : ℝ :=
  r ^ j * (1-r) ^ (n-j) * (n.choose j : ℝ)

private theorem trialRow_succ (r : ℝ) (n j : ℕ) :
    trialRow r (n+1) (j+1) =
      (1-r)*trialRow r n (j+1) + r*trialRow r n j := by
  by_cases h : j < n
  · simp only [trialRow, Nat.choose_succ_succ, Nat.cast_add,
      show n+1-(j+1)=n-j by omega, show n-j=n-(j+1)+1 by omega, pow_succ]
    ring
  · have hz : n.choose (j+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [trialRow, Nat.choose_succ_succ, hz, add_zero, zero_add, Nat.cast_zero,
      mul_zero, show n+1-(j+1)=n-j by omega, pow_succ]
    ring

private def trialSum (r : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), trialRow r n j * f j

private theorem trialSum_step (r : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    trialSum r (n+1) f =
      trialSum r n (fun j => (1-r)*f j + r*f (j+1)) := by
  have hz : trialRow r n (n+1) = 0 := by
    simp [trialRow, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  have hleft : (∑ j ∈ Finset.range (n+1), (1-r)*trialRow r n (j+1)*f (j+1)) +
      (1-r)*trialRow r n 0*f 0 =
      ∑ j ∈ Finset.range (n+1), (1-r)*trialRow r n j*f j := by
    calc
      _ = ∑ j ∈ Finset.range (n+1+1), (1-r)*trialRow r n j*f j :=
        (Finset.sum_range_succ' _ _).symm
      _ = _ := by rw [Finset.sum_range_succ]; simp [hz]
  have hzero : trialRow r (n+1) 0 = (1-r)*trialRow r n 0 := by
    simp [trialRow, pow_succ, mul_comm]
  unfold trialSum
  rw [Finset.sum_range_succ' (fun j => trialRow r (n+1) j * f j)]
  simp_rw [trialRow_succ, add_mul, hzero]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have ha (j : ℕ) : trialRow r n j * ((1-r)*f j) = (1-r)*trialRow r n j*f j := by ring
  have hb (j : ℕ) : trialRow r n j * (r*f (j+1)) = r*trialRow r n j*f (j+1) := by ring
  simp_rw [ha, hb]
  linarith only [hleft]

private theorem majority_as_trialSum (k : ℕ) (r : ℝ) :
    majority (2*k+1) r = trialSum r (2*k+1) (fun j => if k+1 ≤ j then 1 else 0) := by
  unfold majority trialSum
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k+1 ≤ j
  · simp [h, show 2*k+1 < 2*j by omega, trialRow]
  · simp [h, show ¬ 2*k+1 < 2*j by omega]

/-- Exact change in strict majority on adding two trials, as a polynomial for all real r. -/
theorem majority_two_trial_increment (k : ℕ) (r : ℝ) :
    majority (2*k+3) r - majority (2*k+1) r =
      ((2*k+1).choose k : ℝ) * (2*r-1) * (r*(1-r))^(k+1) := by
  have hd : 2*k+3 = 2*(k+1)+1 := by omega
  rw [hd, majority_as_trialSum, majority_as_trialSum,
    show 2*(k+1)+1 = (2*k+1)+1+1 by omega, trialSum_step r ((2*k+1)+1),
    trialSum_step r (2*k+1)]
  unfold trialSum
  rw [← Finset.sum_sub_distrib]
  have hb (j : ℕ) : trialRow r (2*k+1) j *
      ((1-r)*((1-r)*(if k+1+1 ≤ j then 1 else 0)+r*(if k+1+1 ≤ j+1 then 1 else 0)) +
        r*((1-r)*(if k+1+1 ≤ j+1 then 1 else 0)+r*(if k+1+1 ≤ j+1+1 then 1 else 0))) -
      trialRow r (2*k+1) j * (if k+1 ≤ j then 1 else 0) =
      (if j=k then trialRow r (2*k+1) k*r^2 else 0) -
      (if j=k+1 then trialRow r (2*k+1) (k+1)*(1-r)^2 else 0) := by
    split_ifs <;> first | (exfalso; omega) | (subst_vars; ring)
  simp_rw [hb]
  rw [Finset.sum_sub_distrib]
  have hk : k ∈ Finset.range (2*k+1+1) := Finset.mem_range.mpr (by omega)
  have hk' : k+1 ∈ Finset.range (2*k+1+1) := Finset.mem_range.mpr (by omega)
  have hc : (2*k+1).choose (k+1) = (2*k+1).choose k := by
    simpa [show 2*k+1-k=k+1 by omega] using
      (Nat.choose_symm (show k ≤ 2*k+1 by omega))
  simp [hk, hk', trialRow, hc, show 2*k+1-k=k+1 by omega,
    show 2*k+1-(k+1)=k by omega, mul_pow, pow_succ] <;> ring

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.majority_two_trial_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms majority_two_trial_increment

theorem majority_complement {d : ℕ} (hd : Odd d) (r : ℝ) :
    majority d r + majority d (1-r) = 1 := by
  unfold majority
  rw [← Finset.sum_range_reflect (fun j => if d < 2*j then
    (1-r)^j * (1-(1-r))^(d-j) * (d.choose j : ℝ) else 0) (d+1),
    ← Finset.sum_add_distrib]
  have h := add_pow r (1-r) d
  rw [show r + (1-r) = 1 by ring, one_pow] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega : j ≤ d),
    Nat.choose_symm (by omega : j ≤ d), sub_sub_cancel]
  obtain ⟨m,hm⟩ := hd
  by_cases h' : d < 2*j
  · rw [if_pos h', if_neg (by omega), add_zero]
  · rw [if_neg h', if_pos (by omega), zero_add, mul_comm ((1-r)^(d-j))]

/-- Exponential tilting, using 4^j ≥ 2^d on the majority event. -/
theorem majority_tilt {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (d : ℕ) :
    0 ≤ majority d r ∧ majority d r ≤ ((1 + 3*r)/2)^d := by
  have hr1 := sub_nonneg.mpr hr'
  constructor
  · exact Finset.sum_nonneg (fun j _ => by split <;> positivity)
  rw [div_pow, le_div_iff₀ (by positivity : 0 < (2:ℝ)^d), mul_comm,
    show 1 + 3*r = 4*r + (1-r) by ring, add_pow]
  unfold majority
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i hj
    have h : (2:ℝ)^d ≤ 4^j := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hj.le
    simp only [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_right h
    positivity
  · rw [mul_zero]
    positivity

theorem majority_error {d : ℕ} (hd : Odd d) {r a δ : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : a = 0 ∨ a = 1) (h : |r - a| ≤ δ) :
    |majority d r - a| ≤ ((1+3*δ)/2)^d := by
  rcases ha with rfl|rfl
  · obtain ⟨hn,hb⟩ := majority_tilt hr hr' d
    rw [sub_zero, abs_of_nonneg hn]
    rw [sub_zero, abs_of_nonneg hr] at h
    exact hb.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
  · obtain ⟨hn,hb⟩ := majority_tilt (sub_nonneg.mpr hr') (by linarith : 1-r ≤ 1) d
    rw [show majority d r - 1 = -majority d (1-r) by linarith [majority_complement hd r],
      abs_neg, abs_of_nonneg hn]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr')] at h
    exact hb.trans (pow_le_pow_left₀ (by have := sub_nonneg.mpr hr'; positivity)
      (by linarith) d)

theorem majority_sixth {d : ℕ} (hd : Odd d) {r a : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : a = 0 ∨ a = 1) (h : |r - a| ≤ 1 / 6) :
    |majority d r - a| ≤ (2/3 : ℝ)^((d : ℝ)/2) := by
  refine (majority_error hd hr hr' ha h).trans ?_
  rw [div_eq_mul_one_div (d:ℝ), mul_comm (d:ℝ), Real.rpow_mul_natCast (by norm_num),
    ← Real.sqrt_eq_rpow]
  apply pow_le_pow_left₀ (by norm_num)
  apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
  norm_num

def majorityEnergy (P : Finset ℕ) (X : ℝ) (d : ℕ) :=
  ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q * majority d (pairValue X p q)

/-- Exact signed increment of the Mellin energy over every finite window. -/
theorem majorityEnergy_two_trial_increment (P : Finset ℕ) (X : ℝ) (k : ℕ) :
    majorityEnergy P X (2*k+3) - majorityEnergy P X (2*k+1) =
      ((2*k+1).choose k : ℝ) *
        ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q *
          (2*pairValue X p q-1) * (pairValue X p q*(1-pairValue X p q))^(k+1) := by
  unfold majorityEnergy
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_sub, majority_two_trial_increment]
  ring

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.majorityEnergy_two_trial_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms majorityEnergy_two_trial_increment

theorem majorityEnergy_error_identity (P : Finset ℕ) (X : ℝ) (d : ℕ) :
    majorityEnergy P X d - twinMass P =
      ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q *
        (majority d (pairValue X p q) - if q = p + 2 then 1 else 0) := by
  unfold majorityEnergy twinMass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split <;> ring

/-- No shrinking relative width is required. -/
theorem majorityEnergy_error {P : Finset ℕ} {X η : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hη : 0 ≤ η) (he : η ≤ 1 / 8) {d : ℕ} (hd : Odd d) :
    |majorityEnergy P X d - twinMass P| ≤ mass P ^ 2 * (85/128 : ℝ)^d := by
  have hx' : 0 < X := by linarith
  have hl (p : ℕ) (hp : p ∈ P) := Real.log_nonneg
    ((show 1 ≤ X by linarith).trans (hw p hp).2.1)
  have ho (p : ℕ) (hp : p ∈ P) : Odd p := by
    apply (hw p hp).1.odd_of_ne_two
    intro h
    have ha := (hw p hp).2.1
    rw [h,Nat.cast_ofNat] at ha
    linarith
  rw [majorityEnergy_error_identity]
  unfold mass
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hl p hp) (hl q hq))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hl p hp) (hl q hq))
  rw [show (85 / 128 : ℝ) = (1 + 3 * (7 / 64)) / 2 by norm_num]
  apply majority_error hd (response_nonneg _) (response_le_one _) (by split <;> simp)
  split
  · rename_i h
    subst q
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (response_le_one _))]
    have hs := twin_loss hw hx' hp hq
    unfold pairValue at hs
    nlinarith only [hs, pow_le_pow_left₀ hη he 2]
  · rename_i h
    rw [sub_zero, abs_of_nonneg (response_nonneg _)]
    have hq' := pair_le hx' hη (by linarith : η ≤ 1/4) (hw p hp).2.1 (hw p hp).2.2
      (hw q hq).2.1 (hw q hq).2.2 (ho p hp) (ho q hq) h
    unfold pairValue at hq'
    linarith only [hq',pow_le_pow_left₀ (by positivity : 0 ≤ 4*η)
      (by linarith : 4*η ≤ 1/2) 4]

/-- Quantitative inversion for the fourth-power mass bound. -/
theorem majority_budget {X b : ℝ} (hx : 0 < X) (hb : 1 < b) {d : ℕ}
    (h : (4 * Real.log (2 * X) + Real.log 3) / Real.log b ≤ d) :
    (2 * X)^4 * (1/b)^d ≤ 1/3 := by
  have hb' : 0 < b := by linarith
  have h' : (2 * X)^4 * 3 ≤ b^d := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul
      (by positivity) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    exact (div_le_iff₀ (Real.log_pos hb)).mp h
  rw [one_div b, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul]
  exact h'

/-- Rounding a real lower bound to a sufficient odd degree. -/
theorem odd_degree_exists {y : ℝ} (hy : 1 ≤ y) :
    ∃ d : ℕ, Odd d ∧ y ≤ d ∧ (d : ℝ) < y + 2 := by
  let m := ⌈(y - 1) / 2⌉₊
  refine ⟨2*m+1, ⟨m,rfl⟩, ?_, ?_⟩ <;> push_cast
  · linarith [show (y-1)/2 ≤ (m:ℝ) from Nat.le_ceil _]
  · linarith [show (m:ℝ) < (y-1)/2+1 from Nat.ceil_lt_add_one (by linarith)]

theorem majority_full_error {X : ℝ} (hx : 2 < X) {d : ℕ} (hd : Odd d)
    (h : (4 * Real.log (2 * X) + Real.log 3) / Real.log (128 / 85) ≤ d) :
    |majorityEnergy (fullWindow X (X/8)) X d - twinMass (fullWindow X (X/8))| ≤ 1/3 := by
  have hx' : 0 < X := by linarith
  have hw : PrimeWindow X (1/8) (fullWindow X (X/8)) := by
    intro p hp
    rw [show X * (1 + 1/8) = X + X/8 by ring]
    exact (mem_fullWindow (by positivity)).mp hp
  refine (majorityEnergy_error hw hx (by norm_num) le_rfl hd).trans ?_
  have hc : ((fullWindow X (X/8)).card : ℝ) ≤ 2 * X :=
    (fullWindow_card hx'.le (by positivity)).trans (by linarith)
  have hL (p : ℕ) (hp : p ∈ fullWindow X (X/8)) : Real.log p ≤ 2 * X := by
    have h := hw p hp
    have h' := Real.log_le_sub_one_of_pos (hx'.trans_le h.2.1)
    linarith [h.2.2]
  obtain ⟨hm,hm'⟩ := mass_bound hw hx hL
  have hu := hm'.trans (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * X))
  have hb : mass (fullWindow X (X/8)) ^ 2 ≤ (2 * X)^4 :=
    (pow_le_pow_left₀ hm hu 2).trans (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (85/128 : ℝ)^d)).trans ?_
  rw [show (85 / 128 : ℝ) = 1 / (128 / 85) by norm_num]
  exact majority_budget hx' (by norm_num) h

theorem majority_degree_comparison {X : ℝ} {d : ℕ}
    (h : (8 * Real.log (2 * X) + 2 * Real.log 3) / Real.log (3 / 2) ≤ d) :
    (4 * Real.log (2 * X) + Real.log 3) / Real.log (128 / 85) ≤ d := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 128 / 85))).mpr
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 3 / 2)
    (by norm_num : (3:ℝ)/2 ≤ (128 / 85)^2)
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hp := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3 / 2))).mp h
  linarith only [hp,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

theorem majority_detection {X : ℝ} (hx : 2 < X) (hl : 2 ≤ Real.log X)
    {d : ℕ} (hd : Odd d)
    (h : (4 * Real.log (2 * X) + Real.log 3) / Real.log (128 / 85) ≤ d) :
    1 < majorityEnergy (fullWindow X (X/8)) X d ↔
      ∃ p ∈ fullWindow X (X/8), p + 2 ∈ fullWindow X (X/8) := by
  let P := fullWindow X (X/8)
  have ha : |majorityEnergy P X d - twinMass P| ≤ 1/3 := majority_full_error hx hd h
  have hx' : 0 < X := by linarith
  have hw : PrimeWindow X (1/8) P := by
    intro p hp
    rw [show X * (1 + 1/8) = X + X/8 by ring]
    exact (mem_fullWindow (by positivity)).mp hp
  change 1 < majorityEnergy P X d ↔ ∃ p ∈ P, p + 2 ∈ P
  constructor
  · intro hs
    by_contra! hn
    have hz : twinMass P = 0 := by
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
      exact if_neg (by rintro rfl; exact hn p hp hq)
    linarith [(abs_le.mp ha).2]
  · rintro ⟨p,hp,hq⟩
    have hw' (r : ℕ) (hr : r ∈ P) : 2 ≤ Real.log r :=
      hl.trans (Real.log_le_log (by linarith) (hw r hr).2.1)
    have hn (a : ℕ) (ha : a ∈ P) (b : ℕ) (hb : b ∈ P) :
        (0:ℝ) ≤ if b = a + 2 then Real.log a * Real.log b else 0 := by
      split
      · exact mul_nonneg (by linarith [hw' a ha]) (by linarith [hw' b hb])
      · exact le_rfl
    have hm : 4 ≤ twinMass P := by
      refine le_trans ?_ ((Finset.single_le_sum (hn p hp) hq).trans (Finset.single_le_sum
        (fun a ha => Finset.sum_nonneg (hn a ha)) hp))
      rw [if_pos rfl]
      nlinarith [hw' p hp,hw' (p+2) hq]
    linarith [(abs_le.mp ha).1]

/-- Uncollected signed coefficients. Applied to a sequence of Fourier
integrals for the positive powers, this gives the majority integral. -/
def signedLift (d : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), if d < 2*j then
    ∑ k ∈ Finset.range (d-j+1),
      (-1:ℝ)^k * ((d-j).choose k : ℝ) * (d.choose j : ℝ) * f (j+k) else 0

theorem signedLift_powers (d : ℕ) (r : ℝ) :
    signedLift d (fun k => r^k) = majority d r := by
  unfold signedLift majority
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [show 1-r = -r + 1 by ring, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pow_add, neg_eq_neg_one_mul r, mul_pow, one_pow]
    ring
  · rfl

theorem signedLift_congr {d : ℕ} {f g : ℕ → ℝ}
    (h : ∀ k, d < 2 * k → k ≤ d → f k = g k) : signedLift d f = signedLift d g := by
  unfold signedLift
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  split
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [h (j+k) (by omega) (by omega)]
  · rfl

theorem signedLift_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    signedLift d (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, signedLift d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signedLift]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ← ih]
    unfold signedLift
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · simp only [mul_add, Finset.sum_add_distrib]
    · rw [add_zero]

theorem signedLift_mul (d : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    signedLift d (fun k => x * f k) = x * signedLift d f := by
  unfold signedLift
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [mul_zero]

/-- Only moments with d/2 < k ≤ d enter the signed representation. -/
theorem majority_synthesis (P : Finset ℕ) (X : ℝ) (d : ℕ) (F : ℕ → ℝ)
    (h : ∀ k, d < 2 * k → k ≤ d →
      F k = ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q * pairValue X p q ^ k) :
    signedLift d F = majorityEnergy P X d := by
  rw [signedLift_congr h]
  unfold majorityEnergy
  rw [signedLift_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [signedLift_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [signedLift_mul, signedLift_powers]

/-- Coefficient budget before cancellation in frequency space. -/
def liftMass (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), if d < 2*j then
    2^(d-j) * (d.choose j : ℝ) else 0

theorem liftMass_le (d : ℕ) : liftMass d ≤ 3^d := by
  rw [show (3:ℝ) = 1+2 by norm_num, add_pow]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [one_pow, one_mul]
  split
  · exact le_rfl
  · positivity

theorem signedLift_bound {d : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ k, d < 2 * k → k ≤ d → |f k| ≤ C) :
    |signedLift d f| ≤ liftMass d * C := by
  unfold signedLift liftMass
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  split
  · rw [show (2:ℝ) = 1+1 by norm_num, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h (j+k) (by omega) (by omega)) (by positivity)
  · simp

/-- Fourier integral for a sum of n independent uniform box coordinates.
Each integration variable x in [-1,1] represents frequency x/4. -/
def boxCos : ℕ → ℝ → ℝ → ℝ
  | 0, t, _ => Real.cos t
  | n+1, t, y => (∫ x in (-1 : ℝ)..1, boxCos n (t+y*x) y) / 2

theorem boxCos_eval (n : ℕ) (t y : ℝ) :
    boxCos n t y = Real.cos t * Real.sinc y ^ n := by
  induction n generalizing t with
  | zero => simp [boxCos]
  | succ n ih =>
    simp only [boxCos, ih]
    by_cases hy : y = 0
    · subst y
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hd (x : ℝ) : HasDerivAt (fun z => Real.sin (t+y*z) / y * Real.sinc y ^ n)
        (Real.cos (t+y*x) * Real.sinc y ^ n) x := by
      have ha : HasDerivAt (fun z => t+y*z) y x := by
        simpa using ((hasDerivAt_id' x).const_mul y).const_add t
      simpa [hy] using (ha.sin.div_const y).mul_const (Real.sinc y ^ n)
    have hc : Continuous (fun x : ℝ => Real.cos (t+y*x) * Real.sinc y ^ n) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _), mul_one, mul_neg_one, ← sub_eq_add_neg, Real.sin_add,
      Real.sin_sub, pow_succ, Real.sinc_of_ne_zero hy]
    ring

/-- A signed sum of Fourier integrals supported in bands k ≤ d.
The translation by two stays inside each cosine. -/
theorem majority_box_integral (P : Finset ℕ) (X : ℝ) (d : ℕ) :
    signedLift d (fun k => ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q *
      boxCos (4*k) 0 (Real.pi / 2 * (X * (Real.log q - Real.log p) - 2))) =
      majorityEnergy P X d := by
  apply majority_synthesis
  intro k _ _
  simp only [boxCos_eval, Real.cos_zero, one_mul, pow_mul, pairValue, response]

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.majority_full_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms majority_full_error

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.majority_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms majority_detection

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.majority_box_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms majority_box_integral

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.signedLift_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedLift_bound

/- Source: Mixed Research Program, paper-328. Consecutive exact deficits of the majority tail. -/
theorem odd_choose_step (k : ℕ) :
    ((k:ℝ)+2) * ((2*k+3).choose (k+1) : ℝ) =
      (4*(k:ℝ)+6) * ((2*k+1).choose k : ℝ) := by
  have h₀ := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k+1 by omega)
  have h₁ := Nat.choose_mul_factorial_mul_factorial (show k+1 ≤ 2*k+3 by omega)
  rw [show 2*k+1-k=k+1 by omega] at h₀
  rw [show 2*k+3-(k+1)=k+2 by omega] at h₁
  have H₀ : ((2*k+1).choose k : ℝ) * k.factorial * (k+1).factorial =
      (↑(2*k+1).factorial : ℝ) := by exact_mod_cast h₀
  rw [Nat.factorial_succ (k+1), Nat.factorial_succ (2*k+2),
    Nat.factorial_succ (2*k+1)] at h₁
  have H₁ : ((2*k+3).choose (k+1) : ℝ) * (k+1).factorial *
        ((↑k+2) * (↑(k+1).factorial : ℝ)) =
      (2*↑k+3) * ((2*↑k+2) * (↑(2*k+1).factorial : ℝ)) := by exact_mod_cast h₁
  rw [← H₀, Nat.factorial_succ k] at H₁
  push_cast at H₁
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  apply mul_right_cancel₀ (show ((k:ℝ)+1)^2 * (k.factorial:ℝ)^2 ≠ 0 by positivity)
  linarith only [H₁]

theorem majority_deficit_step (k : ℕ) (r : ℝ) :
    ((k:ℝ)+2) * (majority (2*k+3) r - majority (2*k+5) r) =
    (4*(k:ℝ)+6) * (r*(1-r)) * (majority (2*k+1) r - majority (2*k+3) r) := by
  have h := majority_two_trial_increment (k+1) r
  rw [show 2*(k+1)+3 = 2*k+5 by omega, show 2*(k+1)+1 = 2*k+3 by omega,
    pow_succ (r*(1-r)) (k+1)] at h
  rw [← neg_sub (majority (2*k+5) r) (majority (2*k+3) r), ← neg_sub (majority (2*k+3) r) (majority (2*k+1) r),
    h, majority_two_trial_increment k r]
  linear_combination -(2*r-1)*(r*(1-r))^(k+1)*(r*(1-r)) * odd_choose_step k

#print axioms odd_choose_step
#print axioms majority_deficit_step

run_cmd do
  for decl in [``odd_choose_step,
      ``majority_deficit_step] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

/- Source: Mixed Research Program, paper-328. The sharp upper factor on the full small-response range. -/
open Filter in
theorem majority_contraction {r : ℝ} (hr : 0 ≤ r) (hu : r < 1/3) (k : ℕ) :
    majority (2*k+3) r ≤ 4*(r*(1-r)) * majority (2*k+1) r := by
  let M : ℕ → ℝ := fun n => majority (2*n+1) r
  let c := 4 * (r*(1-r))
  have htop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n+1 by dsimp; omega) tendsto_id
  have hlim : Tendsto M atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1+3*r)/2 by linarith) (by linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp htop)
      (fun n => (majority_tilt hr (by linarith) (2*n+1)).1)
      (fun n => (majority_tilt hr (by linarith) (2*n+1)).2)
  have hdec (n : ℕ) : 0 ≤ majority (2*n+1) r - majority (2*n+3) r := by
    rw [← neg_sub (majority (2*n+3) r), majority_two_trial_increment]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
      (pow_nonneg (mul_nonneg hr (by linarith)) _))
  let D : ℕ → ℝ := fun n => M (n+1) - c * M n
  have hmono : Monotone D := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [D,M,c]
    rw [show 2*(n+1)+1=2*n+3 by omega, show 2*(n+1+1)+1=2*n+5 by omega]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)+2 by positivity)
    have hp := mul_nonneg (mul_nonneg hr (show 0 ≤ 1-r by linarith)) (hdec n)
    linarith only [majority_deficit_step n r, hp]
  have hd : Tendsto D atTop (nhds 0) := by
    have hs : Tendsto (fun n : ℕ => n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => show id n ≤ n+1 by dsimp; omega) tendsto_id
    simpa [D, Function.comp_def] using (hlim.comp hs).sub (hlim.const_mul c)
  have hk : D k ≤ 0 := ge_of_tendsto hd (eventually_atTop.2 ⟨k, fun n hn => hmono hn⟩)
  dsimp [D, M, c] at hk
  rw [show 2*(k+1)+1 = 2*k+3 by omega] at hk
  exact sub_nonpos.mp hk

#print axioms majority_contraction

run_cmd do
  for decl in [``majority_contraction] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwinMellinWindow

end
