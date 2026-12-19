import RiemannResearch.Analysis.TwinMobiusMoving

/-! # Signed credit after masking actual shifted prime rows
A fixed mask can be analyzed from its retained squarefree mass and the
two signed populations on the whole dyadic block. The complement terms
measure exactly what is discarded in a marginal bound.
-/
noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

/-- Positive Möbius sign at the partner of the actual prime row. -/
def posWeight (p : ℕ) : ℝ := if μ (p+2) = 1 then 1 else 0

/-- The two nonzero Möbius signs, with no twin indicator. -/
def liveWeight (p : ℕ) : ℝ := negWeight (fun _ => 1) p + posWeight p

/-- The mask and both retained and discarded signs are evaluated on the same rows. -/
theorem mask_credit_balance (x : ℝ) (keep : ℕ → Bool) :
    credit x (fun p => if keep p then negWeight (fun _ => 1) p else 0) =
      credit x (fun p => if keep p then liveWeight p else 0) - credit x posWeight +
      credit x (fun p => if keep p then 0 else posWeight p) := by
  unfold credit
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  cases h : keep p <;> simp [liveWeight, h]

/-- Losing all positive signs on the retained rows is the worst marginal case. -/
theorem mask_credit_lower (x : ℝ) (keep : ℕ → Bool) :
    credit x (fun p => if keep p then liveWeight p else 0) - credit x posWeight ≤
      credit x (fun p => if keep p then negWeight (fun _ => 1) p else 0) := by
  rw [mask_credit_balance]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro p _
  simp only [posWeight]
  split_ifs <;> norm_num

/-- A dyadic lower estimate transfers with its precise signed constant;
the hypotheses are asymptotics of the actual finite block statistics. -/
theorem mask_credit_eventually {X D : ℕ → ℝ} {keep : ℕ → ℕ → Bool}
    {u v : ℝ} (hD : ∀ᶠ n in atTop, 0 < D n)
    (hu : Tendsto (fun n => credit (X n) (fun p => if keep n p then liveWeight p else 0) / D n)
      atTop (𝓝 u))
    (hv : Tendsto (fun n => credit (X n) posWeight / D n) atTop (𝓝 v))
    {c : ℝ} (hc : c < u-v) :
    ∀ᶠ n in atTop, c * D n <
      credit (X n) (fun p => if keep n p then negWeight (fun _ => 1) p else 0) := by
  filter_upwards [(hu.sub hv).eventually (lt_mem_nhds hc), hD] with n hn hd
  apply lt_of_lt_of_le _ (mask_credit_lower (X n) (keep n))
  apply (lt_div_iff₀ hd).mp
  rw [sub_div]
  exact hn

/-- A row veto restricted to the dyadic factor band. A row fails only when
a band prime divides its actual partner and the cubic size test fails. -/
def bandPass (m h p : ℕ) : Prop :=
  ∀ q ∈ band m (2*m), q ∣ p+2 → p+2 < (q+h)^3

instance (m h p : ℕ) : Decidable (bandPass m h p) := by unfold bandPass; infer_instance

/-- The credit lost to this veto is bounded by actual prime progression
counts. No twin indicator or row-independence premise enters the bound. -/
theorem band_credit_loss (m h : ℕ) (x : ℝ) (y : ℕ → ℝ)
    (hy : ∀ p ∈ primeRows x, y p ≤ 1) :
    credit x y - credit x (fun p => if bandPass m h p then y p else 0) ≤
      ∑ q ∈ band m (2*m), (((primeRows x).filter (fun p => q ∣ p+2)).card : ℝ) := by
  classical
  unfold credit
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primeRows x, ∑ q ∈ band m (2*m), (if q ∣ p+2 then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro p hp
      by_cases hb : bandPass m h p
      · rw [if_pos hb, sub_self]
        exact sum_nonneg fun _ _ => by split <;> norm_num
      · rw [if_neg hb, sub_zero]
        unfold bandPass at hb
        push Not at hb
        obtain ⟨q,hq,hd,_⟩ := hb
        have one := single_le_sum (f := fun q : ℕ => if q ∣ p+2 then (1:ℝ) else 0)
          (s := band m (2*m)) (fun i _ => by split <;> norm_num) hq
        rw [if_pos hd] at one
        exact (hy p hp).trans one
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      simp

/-- The exact complement correction at the moving cube cutoff. -/
theorem moving_signed_balance (m h : ℕ) :
    let keep := fun p : ℕ => decide ((∀ q ∈ band m (2*m), q ∣ p+2 → p+2 < (q+h)^3) ∧ hits m p = 0)
    credit (cubeWindow m) (moving m h (fun _ => 1)) =
      credit (cubeWindow m) (fun p => if keep p then liveWeight p else 0) -
      credit (cubeWindow m) posWeight +
      credit (cubeWindow m) (fun p => if keep p then 0 else posWeight p) := by
  classical
  intro keep
  rw [← mask_credit_balance]
  apply sum_congr rfl
  intro p _
  simp only [moving, rough, keep, decide_eq_true_eq]
  split_ifs <;> simp_all

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.mask_credit_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mask_credit_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.mask_credit_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mask_credit_lower

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.mask_credit_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mask_credit_eventually

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.moving_signed_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_signed_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.band_credit_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_credit_loss

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
