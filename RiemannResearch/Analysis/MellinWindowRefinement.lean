import RiemannResearch.Analysis.MellinWindowRecovery

/-!
# Wider prime windows by polynomial refinement

The input response is from the user-provided "Twin primes and zeta-zero
simplicity through Mellin windows", §1.2. We modify the kernel before summing.
This gives a different energy, with no assertion here about its Fourier bands.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow

def refinePair : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => (refinePair n x) ^ 2 * (3 - 2 * refinePair n x)

theorem refinePair_complement (n : ℕ) (x : ℝ) :
    1 - refinePair (n+1) x = (1 - refinePair n x) ^ 2 * (1 + 2 * refinePair n x) := by
  rw [refinePair]
  ring

theorem refinePair_range {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    0 ≤ refinePair n x ∧ refinePair n x ≤ 1 := by
  induction n with
  | zero => exact ⟨hx,hx'⟩
  | succ n ih =>
    constructor
    · rw [refinePair]
      exact mul_nonneg (sq_nonneg _) (by linarith [ih.2])
    · apply sub_nonneg.mp
      rw [refinePair_complement]
      exact mul_nonneg (sq_nonneg _) (by linarith [ih.1])

/-- Every iteration squares the scaled error at either endpoint. -/
theorem refinePair_error {x d : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : d = 0 ∨ d = 1)
    (he : 3 * |x - d| ≤ 1 / 2) (n : ℕ) :
    3 * |refinePair n x - d| ≤ (1 / 2 : ℝ) ^ (2 ^ n : ℕ) := by
  induction n with
  | zero => simpa only [refinePair, pow_zero, pow_one] using he
  | succ n ih =>
    obtain ⟨h,h'⟩ := refinePair_range hx hx' n
    have hs := pow_le_pow_left₀ (by positivity) ih 2
    rw [pow_succ, pow_mul]
    refine le_trans ?_ hs
    rcases hd with rfl|rfl
    · rw [sub_zero, sub_zero, abs_of_nonneg (refinePair_range hx hx' (n+1)).1,
        abs_of_nonneg h, refinePair]
      nlinarith only [mul_nonneg (sq_nonneg (refinePair n x)) h]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (refinePair_range hx hx' (n+1)).2),
        refinePair_complement, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h')]
      nlinarith only [mul_nonneg (sq_nonneg (1 - refinePair n x)) (sub_nonneg.mpr h')]

def refinedEnergy (P : Finset ℕ) (X : ℝ) (n : ℕ) :=
  ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q * refinePair n (pairValue X p q)

theorem refinedEnergy_zero (P : Finset ℕ) (X : ℝ) : refinedEnergy P X 0 = energy P X := rfl

theorem refined_error_identity (P : Finset ℕ) (X : ℝ) (n : ℕ) :
    refinedEnergy P X n - twinMass P =
      ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q *
        (refinePair n (pairValue X p q) - if q = p + 2 then 1 else 0) := by
  unfold refinedEnergy twinMass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split <;> ring

/-- No shrinking relative width is required. -/
theorem refined_error {P : Finset ℕ} {X η : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hη : 0 ≤ η) (he : η ≤ 1 / 8) (n : ℕ) :
    |refinedEnergy P X n - twinMass P| ≤ mass P ^ 2 * (((1/2 : ℝ) ^ (2 ^ n : ℕ)) / 3) := by
  have hx' : 0 < X := by linarith
  have hl (p : ℕ) (hp : p ∈ P) := Real.log_nonneg
    ((show 1 ≤ X by linarith).trans (hw p hp).2.1)
  have ho (p : ℕ) (hp : p ∈ P) : Odd p := by
    apply (hw p hp).1.odd_of_ne_two
    intro h
    have ha := (hw p hp).2.1
    rw [h,Nat.cast_ofNat] at ha
    linarith
  rw [refined_error_identity]
  unfold mass
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hl p hp) (hl q hq))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hl p hp) (hl q hq))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3), mul_comm _ (3:ℝ)]
  apply refinePair_error (response_nonneg _) (response_le_one _) (by split <;> simp) _ n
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

theorem refined_detection {P : Finset ℕ} {X η : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hl : 2 ≤ Real.log X) (hη : 0 ≤ η) (he : η ≤ 1 / 8)
    {n : ℕ} (hb : mass P ^ 2 ≤ (2 : ℝ) ^ (2 ^ n : ℕ)) :
    1 < refinedEnergy P X n ↔ ∃ p ∈ P, p + 2 ∈ P := by
  have ha : |refinedEnergy P X n - twinMass P| ≤ 1 / 3 := by
    refine (refined_error hw hx hη he n).trans ?_
    rw [← mul_div_assoc, one_div (2 : ℝ), inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hb) (by norm_num)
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

/-- The degree condition uses only the center. The relative width is exactly 1/8. -/
theorem wide_detection {X : ℝ} (hx : 2 < X) (hl : 2 ≤ Real.log X) {n : ℕ}
    (hn : (2 * X) ^ 4 ≤ (2 : ℝ) ^ (2 ^ n : ℕ)) :
    1 < refinedEnergy (fullWindow X (X/8)) X n ↔
      ∃ p ∈ fullWindow X (X/8), p + 2 ∈ fullWindow X (X/8) := by
  have hx' : 0 < X := by linarith
  have hw : PrimeWindow X (1/8) (fullWindow X (X/8)) := by
    intro p hp
    rw [show X * (1 + 1/8) = X + X/8 by ring]
    exact (mem_fullWindow (by positivity)).mp hp
  apply refined_detection hw hx hl (by norm_num) le_rfl
  have hc : ((fullWindow X (X/8)).card : ℝ) ≤ 2 * X :=
    (fullWindow_card hx'.le (by positivity)).trans (by linarith)
  have hL (p : ℕ) (hp : p ∈ fullWindow X (X/8)) : Real.log p ≤ 2 * X := by
    have h := hw p hp
    have h' := Real.log_le_sub_one_of_pos (hx'.trans_le h.2.1)
    linarith [h.2.2]
  obtain ⟨hm,hm'⟩ := mass_bound hw hx hL
  have hu := hm'.trans (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*X))
  refine (pow_le_pow_left₀ hm hu 2).trans (le_trans ?_ hn)
  exact le_of_eq (by ring)

theorem wide_depth_exists (X : ℝ) : ∃ n : ℕ, (2 * X) ^ 4 ≤ (2 : ℝ) ^ (2 ^ n : ℕ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 * X) ^ 4)
  refine ⟨k,hk.le.trans ?_⟩
  have h₁ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₂ : 2 ^ k < 2 ^ (2 ^ k : ℕ) := Nat.lt_two_pow_self
  exact_mod_cast (h₁.trans h₂).le

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.refined_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms refined_error

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.wide_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wide_detection

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.wide_depth_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wide_depth_exists

end RiemannResearch.Analysis.TwinMellinWindow

end
