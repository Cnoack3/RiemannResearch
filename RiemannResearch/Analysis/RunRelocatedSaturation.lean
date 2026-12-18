/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunPrimeBandSaving
import RiemannResearch.Analysis.RunIntervalSaving
import RiemannResearch.Analysis.RunBanachDensity
import RiemannResearch.Analysis.RunTriangleWindows
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.HeatPrimeInversion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A twin-free set with the same Gaussian saturation

Move every odd prime congruent to 3 mod 4 one step to the right.
All sites now lie in residues 0 and 1 mod 4. We evaluate the logarithmic
weight and the cutoff at the new site. Even the normalized Gaussian limit
survives this change. This tests the information in the statistic and
makes no assertion of logical independence for the actual primes.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest JumpWindow
namespace Relocated

def move (p : ℕ) := if p % 4 = 3 then p+1 else p

def support (m : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 2 < p ∧ move p = m

private theorem residue {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hd : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  omega

private theorem moved_residue {m : ℕ} (h : support m) : m % 4 = 0 ∨ m % 4 = 1 := by
  obtain ⟨p,hp,hl,rfl⟩ := h
  have := residue hp hl
  unfold move
  split <;> omega

theorem no_twins (m : ℕ) : ¬ (support m ∧ support (m+2)) := by
  rintro ⟨hm,hn⟩
  have h₁ := moved_residue hm
  have h₂ := moved_residue hn
  omega

def weight (j : ℕ) (h : ℝ) (n : ℕ) : ℝ :=
  Real.log n * heatWeight h (h / j) (Real.log n)

open scoped Classical in
def mass (j : ℕ) (h : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 2 ⌊Real.exp (2*h)⌋₊).filter support, weight j h n

def reading (j : ℕ) (h : ℝ) := (runMain j h - mass j h) / runScale j h

private def kept (h : ℝ) (p : ℕ) : Prop :=
  2 < p ∧ move p ≤ ⌊Real.exp (2*h)⌋₊

open scoped Classical in
theorem mass_eq (j : ℕ) (h : ℝ) :
    mass j h = ∑ p ∈ heatPrimes h, if kept h p then weight j h (move p) else 0 := by
  let S := (heatPrimes h).filter (kept h)
  have he : (Finset.Icc 2 ⌊Real.exp (2*h)⌋₊).filter support = S.image move := by
    ext n
    constructor
    · intro hn
      obtain ⟨hi,p,hp,hl,rfl⟩ := Finset.mem_filter.mp hn
      have hu := (Finset.mem_Icc.mp hi).2
      have ha : p ≤ move p := by unfold move; split <;> omega
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl.le,ha.trans hu⟩,hp⟩,hl,hu⟩,rfl⟩
    · intro hn
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hi,hl,hu⟩ := Finset.mem_filter.mp hp
      have ha : p ≤ move p := by unfold move; split <;> omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl.le.trans ha,hu⟩,
        p,(Finset.mem_filter.mp hi).2,hl,rfl⟩
  have hi : Set.InjOn move (↑S : Set ℕ) := by
    intro p hp q hq heq
    obtain ⟨hp',hl,_⟩ := Finset.mem_filter.mp (show p ∈ S from hp)
    obtain ⟨hq',hk,_⟩ := Finset.mem_filter.mp (show q ∈ S from hq)
    have h₁ := residue (Finset.mem_filter.mp hp').2 hl
    have h₂ := residue (Finset.mem_filter.mp hq').2 hk
    unfold move at heq
    split at heq <;> split at heq <;> omega
  rw [mass,he,Finset.sum_image hi,← Finset.sum_filter]

private theorem exp_dist {x y : ℝ} (hx : x ≤ 0) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ x - y := by
  have ht := Real.add_one_le_exp (y - x)
  have hh := mul_le_mul_of_nonneg_right ht (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at hh
  have hu := mul_le_of_le_one_right (sub_nonneg.mpr h) (Real.exp_le_one_iff.mpr hx)
  linarith

private theorem exp_gap {x y b : ℝ} (hx : x ≤ 0) (hy : y ≤ 0)
    (h : |x - y| ≤ b) : |Real.exp x - Real.exp y| ≤ b := by
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))]
    exact (exp_dist hx hxy).trans (abs_le.mp h).2
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))]
    exact (exp_dist hy hxy).trans (by linarith [(abs_le.mp h).1])

private theorem gaussian_gap {x y h j : ℝ} (hj : 0 < j) (hh : 0 < h)
    (hx : 0 ≤ x) (hy : y ≤ 2 * h) (hxy : x ≤ y) :
    |Real.exp (-((y-h)^2)/(h/j)) - Real.exp (-((x-h)^2)/(h/j))| ≤ 2*j*(y-x) := by
  have ha : 0 < h/j := by positivity
  apply exp_gap (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ha.le)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ha.le)
  rw [← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha,
    show -((y-h)^2) - -((x-h)^2) = (y-x)*(2*h-x-y) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]
  calc
    _ ≤ (y-x)*(2*h) := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩)
      (sub_nonneg.mpr hxy)
    _ = _ := by field_simp

private theorem weight_gap {j p q : ℕ} {h : ℝ} (hj : 4 ≤ j) (hh : 0 < h)
    (hw : 1 ≤ Real.sqrt (Real.pi * (h / j))) (hp : 2 ≤ p)
    (hl : p ≤ q) (hu : q ≤ p + 1) (ht : q ≤ ⌊Real.exp (2 * h)⌋₊) :
    |weight j h q - weight j h p| ≤ (1 + 4*h*j) * (1/(p:ℝ)) := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hj' : 0 < (j:ℝ) := by positivity
  let x := Real.log p
  let y := Real.log q
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hy : y ≤ 2*h := (Real.log_le_iff_le_exp hq).mpr ((Nat.le_floor_iff (by positivity)).mp ht)
  have hxy : x ≤ y := Real.log_le_log hp' (Nat.cast_le.mpr hl)
  have hgap : y-x ≤ 1/(p:ℝ) := by
    unfold x y
    rw [← Real.log_div hq.ne' hp'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp')).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hp',add_mul,div_mul_cancel₀ _ hp'.ne',one_mul,add_comm]
    exact_mod_cast hu
  let f := fun t : ℝ => Real.exp (-((t-h)^2)/(h/j))
  have hfy : |f y| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hfx : |f y - f x| ≤ 2*j*(y-x) := gaussian_gap hj' hh hx hy hxy
  unfold weight heatWeight
  rw [← mul_div_assoc (Real.log q),← mul_div_assoc (Real.log p),← sub_div,abs_div,
    abs_of_pos (by linarith : 0 < Real.sqrt (Real.pi * (h / j)))]
  apply (div_le_self (abs_nonneg _) hw).trans
  change |y * f y - x * f x| ≤ _
  rw [show y*f y - x*f x = (y-x)*f y + x*(f y-f x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg hx]
  calc
    _ ≤ (y-x)*1 + (2*h)*(2*j*(y-x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hfy (sub_nonneg.mpr hxy))
        (mul_le_mul (hxy.trans hy) hfx (abs_nonneg _) (by positivity))
    _ = (1 + 4*h*j)*(y-x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

private theorem reciprocal_bound (h : ℝ) (hh : 0 ≤ h) :
    (∑ p ∈ heatPrimes h, 1 / (p:ℝ)) ≤ 2*h := by
  let N := ⌊Real.exp (2*h)⌋₊
  let f (p : ℕ) := Real.log (p-1 : ℕ)
  have hd (p : ℕ) (hp : 2 ≤ p) : 1 / (p:ℝ) ≤ f (p+1) - f p := by
    have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
    unfold f
    rw [Nat.add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    have he := Real.log_le_sub_one_of_pos
      (show 0 < ((p:ℝ) - 1) / p by exact div_pos (by linarith) (by linarith))
    rw [Real.log_div (by linarith) (by linarith),sub_div,div_self (by linarith : (p:ℝ) ≠ 0)] at he
    linarith only [he]
  have hs : heatPrimes h ⊆ Finset.range (N+1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2)
  calc
    _ ≤ ∑ p ∈ heatPrimes h, (f (p+1) - f p) :=
      Finset.sum_le_sum fun p hp => hd p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    _ ≤ ∑ p ∈ Finset.range (N+1), (f (p+1) - f p) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro p _ _
      by_cases hp : 2 ≤ p
      · exact (by positivity : 0 ≤ 1 / (p:ℝ)).trans (hd p hp)
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> norm_num [f]
    _ = Real.log N := by rw [Finset.sum_range_sub]; simp [f]
    _ ≤ _ := by
      have hn : 1 ≤ N :=
        Nat.le_floor (by simpa using (Real.one_le_exp (show 0 ≤ 2*h by positivity)))
      exact (Real.log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (by positivity))

open scoped Classical in
theorem mass_bound {j : ℕ} (hj : 4 ≤ j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    |mass j h - runPrimeSum j h| ≤ (1 + 4*h*j) * (2*h) + 4*h := by
  have hj' : 0 < (j:ℝ) := by positivity
  have hh' : 0 < h := hj'.trans_le hh
  have hw : 1 ≤ Real.sqrt (Real.pi * (h/j)) := by
    apply Real.one_le_sqrt.mpr
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
      ((le_div_iff₀ hj').mpr (by simpa))
  let N := ⌊Real.exp (2*h)⌋₊
  let edge (k p : ℕ) : ℝ := if p = k then 2*h else 0
  have hn (k p : ℕ) : 0 ≤ edge k p := by unfold edge; split <;> positivity
  have hedge (k : ℕ) : (∑ p ∈ heatPrimes h, edge k p) ≤ 2*h := by
    by_cases hk : k ∈ heatPrimes h
    · simp [edge,hk]
    · simp [edge,hk,hh'.le]
  let B := 1 + 4*h*j
  have hb : 0 ≤ B := by unfold B; positivity
  rw [mass_eq]
  change |(∑ p ∈ heatPrimes h, _) - ∑ p ∈ heatPrimes h, weight j h p| ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ heatPrimes h, (B * (1 / (p:ℝ)) + (edge 2 p + edge N p)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp',hup⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      by_cases hk : kept h p
      · rw [if_pos hk]
        have hle : p ≤ move p ∧ move p ≤ p+1 := by unfold move; split <;> omega
        exact (weight_gap hj hh' hw hp' hle.1 hle.2 hk.2).trans
          (le_add_of_nonneg_right (add_nonneg (hn _ _) (hn _ _)))
      rw [if_neg hk,zero_sub,abs_neg]
      have hl : 0 ≤ Real.log p := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ p by omega))
      have hu : Real.log p ≤ 2*h := (Real.log_le_iff_le_exp (by positivity)).mpr
        ((Nat.le_floor_iff (by positivity)).mp hup)
      have hsmall : |weight j h p| ≤ 2*h := by
        rw [weight,abs_of_nonneg (mul_nonneg hl (heatWeight_nonneg _ _ _))]
        apply le_trans _ hu
        apply mul_le_of_le_one_right hl
        rw [heatWeight,div_le_iff₀ (by linarith : 0 < Real.sqrt (Real.pi * (h/j))),one_mul]
        exact (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))).trans hw
      have he : p = 2 ∨ p = N := by
        have hle : move p ≤ p+1 := by unfold move; split <;> omega
        unfold kept at hk
        unfold N
        omega
      apply hsmall.trans
      apply le_add_of_nonneg_of_le (mul_nonneg hb (by positivity))
      rcases he with he | he
      · exact (show 2*h = edge 2 p from (if_pos he).symm).trans_le
          (le_add_of_nonneg_right (hn _ _))
      · exact (show 2*h = edge N p from (if_pos he).symm).trans_le
          (le_add_of_nonneg_left (hn _ _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (reciprocal_bound h hh'.le) hb)
        ((add_le_add (hedge _) (hedge _)).trans (by linarith))

private theorem polynomial_limit (j : ℕ) :
    Tendsto (fun h : ℝ => ((1 + 4*h*j)*(2*h) + 4*h) / Real.exp (h/2))
      atTop (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_id.atTop_mul_const (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hh
  have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hh
  have hx := (h₁.const_mul 12).add (h₂.const_mul (32 * (j:ℝ)))
  rw [mul_zero,mul_zero,add_zero] at hx
  refine hx.congr ?_
  intro h
  simp only [Function.comp_apply,Real.exp_neg,div_eq_mul_inv]
  ring

theorem reading_limit (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) :
    Tendsto (reading j) atTop (𝓝 (1 / 2)) := by
  have hd : Tendsto (fun h => (runPrimeSum j h - mass j h) / runScale j h)
      atTop (𝓝 0) := by
    have ha : Tendsto (fun h => |(runPrimeSum j h - mass j h) / runScale j h|)
        atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ (polynomial_limit j)
      filter_upwards [eventually_ge_atTop (j:ℝ)] with h hh
      have hn := (Nat.cast_nonneg j).trans hh
      rw [abs_div,abs_of_pos (runScale_pos _ _),abs_sub_comm]
      refine (div_le_div_of_nonneg_right (mass_bound hj hh) (runScale_pos _ _).le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
    have hn := ha.neg
    rw [neg_zero] at hn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn ha
      (fun h => neg_abs_le _) (fun h => le_abs_self _)
  have h := (prime_limit_of_RH hr hj).add hd
  rw [add_zero] at h
  apply h.congr
  intro x
  change (runMain j x - runPrimeSum j x) / runScale j x +
    (runPrimeSum j x - mass j x) / runScale j x = reading j x
  rw [← add_div,sub_add_sub_cancel,reading]

/-- Apply the same two tests to the relocated readings. The successor of
the even index has slope four. -/
def excessFlag (j k : ℕ) (c : ℝ) (r : ℕ) : ℝ :=
  let h := runCenter (runIndex (testValuation j k) r)
  if reading j h < -c then 1 else 0

def unitFlag (j k : ℕ) (r : ℕ) : ℝ :=
  let n := runIndex (testValuation j k) r
  if 1 < reading 4 (runCenter (n+1)) - reading j (runCenter n) then 1 else 0

theorem flags_zero (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j)
    (k : ℕ) {c : ℝ} (hc : -1 / 2 < c) :
    ∀ᶠ r in atTop, excessFlag j k c r = 0 ∧ unitFlag j k r = 0 := by
  let v := testValuation j k
  have hs : Tendsto (fun r => runIndex v r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ (runIndex v r)) (runIndex_tendsto v)
  have he := (reading_limit hr hj).comp (runCenter_tendsto.comp (runIndex_tendsto v))
  have ho := (reading_limit hr (j := 4) le_rfl).comp (runCenter_tendsto.comp hs)
  filter_upwards [he.eventually_const_lt (show -c < 1/2 by linarith),
    (ho.sub he).eventually_lt_const (show (1:ℝ)/2 - 1/2 < 1 by norm_num)] with r h₁ h₂
  exact ⟨if_neg (not_lt.mpr h₁.le),if_neg (not_lt.mpr h₂.le)⟩

theorem densities_zero (hr : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j)
    (k : ℕ) {c : ℝ} (hc : -1 / 2 < c) :
    lowerDensity (excessFlag j k c) = 0 ∧ lowerDensity (unitFlag j k) = 0 := by
  have h := flags_zero hr hj k hc
  constructor
  · exact density_eventually_zero (by intro i; unfold excessFlag; dsimp only; split <;> norm_num)
      (h.mono fun _ hx => hx.1)
  · exact density_eventually_zero (by intro i; unfold unitFlag; dsimp only; split <;> norm_num)
      (h.mono fun _ hx => hx.2)

/-- A concrete limitation of saturation as a statistic of sets. Both
band scores agree with those of the primes. The support contains no twins. -/
theorem saturation_without_twins (hr : RiemannHypothesis) {M : ℕ} (hm : 4 ≤ M)
    {c : ℝ} (hc : -1 / 2 < c) :
    (∀ m, ¬ (support m ∧ support (m+2))) ∧
    (∑ j ∈ Finset.Icc M (M^2), max (1/2 - lowerDensity (excessFlag j 0 c)) 0) =
      primeBand M c ∧
    (∑ j ∈ Finset.Icc M (M^2), ⨆ k : ℕ, max (1/2 - lowerDensity (unitFlag j k)) 0) =
      bandSaving M (fun _ => 0) := by
  obtain ⟨h₁,h₂⟩ := exact_saturation hr hm hc
  have hcount : (∑ _j ∈ Finset.Icc M (M^2), (1:ℝ) / 2) = ((M:ℝ)^2 - M + 1) / 2 := by
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.cast_sub (by nlinarith : M ≤ M^2+1)]
    push_cast
    ring
  refine ⟨no_twins,?_,?_⟩
  · rw [h₁,h₂,← hcount]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(densities_zero hr (hm.trans (Finset.mem_Icc.mp hj).1) 0 hc).1]
    norm_num
  · rw [h₂,← hcount]
    apply Finset.sum_congr rfl
    intro j hj
    have hz (k : ℕ) := (densities_zero hr (hm.trans (Finset.mem_Icc.mp hj).1) k hc).2
    simp_rw [hz]
    norm_num

#print axioms mass_bound
#print axioms reading_limit
#print axioms saturation_without_twins

end Relocated

end RiemannResearch.Analysis.PrimeRuns
