/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.XiPrimeDividedCount
import RiemannResearch.RH.ParetoHorizontalZeroBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fejér localization at an individual actual zero

Fix one actual anchor before taking the growing cutoff. The sum over partners
retains all copies. Subtracting the order of the anchor removes every copy
of that complex zero. At physical bandwidth log T (unfolded radius one)
the other heights contribute O_anchor(1/(log T)^2), uniformly in the
partner cutoff, by local finiteness and the summable reciprocal squares.
For a reflected pair of order m, each anchored row has residual at least m.
Weighting both rows by their orders restores the global contribution 2m².

The reflection argument uses the horizontal fibres of Goldston, Lee, Schettler
and Suriajaya, https://arxiv.org/abs/2503.15449, §7. The normalization of the
Fourier triangle follows MontgomeryFejerCertificate. The estimate here keeps
the anchor fixed while the bandwidth and partner cutoff grow together.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryFixedAnchorFejer
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroHorizontalEnergy
open MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate
open RiemannResearch.RH.ParetoHorizontalZeroBridge

/-- Full order of the horizontal fibre, including the anchor itself. -/
def heightMass (a : ℝ) : ℝ := realSum a (fun z => if z.im = a then 1 else 0)

/-- Unnormalized row per anchor occurrence, with the own complex root removed. -/
def excess (z : ℂ) (T B : ℝ) : ℝ :=
  realSum T (fun y => cauchyWeight (z.im-y.im) * sincSquared B (z.im-y.im)) - zeroMult z

def remainder (a T B : ℝ) : ℝ :=
  realSum T (fun y => if y.im = a then 0 else cauchyWeight (a-y.im)*sincSquared B (a-y.im))

theorem remainder_nonneg (a T B : ℝ) : 0 ≤ remainder a T B := by
  apply realSum_nonneg
  intro y _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by unfold cauchyWeight; positivity) (sincSquared_nonneg _ _)

theorem excess_eq {z : ℂ} {T : ℝ} (hz : z.im ≤ T) (B : ℝ) :
    excess z T B = (heightMass z.im - zeroMult z) + remainder z.im T B := by
  let f := fun y : ℂ => if y.im = z.im then (1:ℝ) else 0
  have he : heightMass z.im = realSum T f := by
    apply Finset.sum_subset
    · intro y hy
      obtain ⟨h,hp,hu⟩ := mem_cutoff.mp hy
      exact mem_cutoff.mpr ⟨h,hp,hu.trans hz⟩
    intro y hy hn
    have hne : y.im ≠ z.im := by
      intro hh
      exact hn (mem_cutoff.mpr ⟨(mem_cutoff.mp hy).1,(mem_cutoff.mp hy).2.1,hh.le⟩)
    simp [hne]
  have hs : realSum T (fun y => cauchyWeight (z.im-y.im)*sincSquared B (z.im-y.im)) =
      realSum T f + remainder z.im T B := by
    unfold remainder realSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : y.im = z.im <;> simp [h,f,cauchyWeight]
  unfold excess
  rw [he,hs]
  ring

private theorem inv_sum_le (T : ℝ) :
    realSum T (fun z => 1/(1+z.im^2)) ≤ ordinateInverseSquareSum := by
  classical
  let e := XiPrimeDividedDifferences.cutoffToZero T
  let S := (Finset.univ : Finset ↥(cutoff T)).map e
  have hs := ordinateInverseSquareTerm_summable.sum_le_tsum S
    (fun z _ => ordinateInverseSquareTerm_nonneg z)
  rw [Finset.sum_map] at hs
  change (∑ z : ↥(cutoff T), (zeroMult z.1:ℝ)/(1+z.1.im^2)) ≤ ordinateInverseSquareSum at hs
  rw [realSum, ← Finset.sum_attach (cutoff T)]
  simpa only [mul_one_div, Finset.attach_eq_univ] using hs

/-- Finite near-ordinate sum. The inverse of a zero gap is set to zero. -/
def nearCost (a : ℝ) : ℝ := 1 + ∑ y ∈ cutoff (a+1), ((a-y.im)^2)⁻¹

private theorem near_le {T : ℝ} {y : ℂ} (hy : y ∈ cutoff T) (a : ℝ) :
    ((a-y.im)^2)⁻¹ ≤ nearCost a := by
  have h (z : ℂ) (_ : z ∈ cutoff (a+1)) : 0 ≤ ((a-z.im)^2)⁻¹ := by positivity
  unfold nearCost
  by_cases hh : y.im ≤ a+1
  · have hm := mem_cutoff.mp hy
    have hs := Finset.single_le_sum h (mem_cutoff.mpr ⟨hm.1,hm.2.1,hh⟩)
    linarith only [hs]
  · have hd : 1 ≤ (a-y.im)^2 := by nlinarith
    have hv := one_div_le_one_div_of_le zero_lt_one hd
    rw [div_one,one_div] at hv
    linarith only [hv,Finset.sum_nonneg h]

def cost (a : ℝ) : ℝ := 4 * ((1+2*a^2)*nearCost a + 2) * ordinateInverseSquareSum

/-- Uniform in the partner cutoff. No zero-spacing conjecture is required. -/
theorem remainder_bound (a T : ℝ) {B : ℝ} (hB : 0 < B) : remainder a T B ≤ cost a/B^2 := by
  let C := 4 * ((1+2*a^2)*nearCost a + 2) / B^2
  have hC : 0 ≤ C := by dsimp [C,nearCost]; positivity
  have hh (y : ℂ) (hy : y ∈ cutoff T) :
      (if y.im = a then 0 else cauchyWeight (a-y.im)*sincSquared B (a-y.im)) ≤
        (1/(1+y.im^2))*C := by
    by_cases he : y.im = a
    · rw [if_pos he]; positivity
    rw [if_neg he]
    have hd : a-y.im ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hd2 : 0 < (a-y.im)^2 := sq_pos_of_ne_zero hd
    have hc : cauchyWeight (a-y.im) ≤ 1 := by
      unfold cauchyWeight
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hds := (div_le_iff₀ hd2).mp (show 1/(a-y.im)^2 ≤ nearCost a by
      simpa only [one_div] using near_le hy a)
    have hp := mul_le_mul_of_nonneg_left hds (by positivity : 0 ≤ 1+2*a^2)
    have hu : 1+y.im^2 ≤ ((1+2*a^2)*nearCost a+2)*(a-y.im)^2 := by
      nlinarith only [hp,sq_nonneg (2*a-y.im)]
    calc
      _ ≤ sincSquared B (a-y.im) := mul_le_of_le_one_left (sincSquared_nonneg _ _) hc
      _ ≤ 4/(B^2*(a-y.im)^2) := sincSquared_le_inverse_square hB.ne' hd
      _ = (4/B^2) * (1/(a-y.im)^2) := by field_simp
      _ ≤ (4/B^2)*(((1+2*a^2)*nearCost a+2)/(1+y.im^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_div_iff₀ hd2 (by positivity)).mpr (by simpa using hu)
      _ = _ := by unfold C; ring
  calc
    _ ≤ realSum T (fun y => 1/(1+y.im^2) * C) := realSum_mono T _ _ hh
    _ = realSum T (fun y => 1/(1+y.im^2)) * C := realSum_mul_const _ _ _
    _ ≤ ordinateInverseSquareSum * C := mul_le_mul_of_nonneg_right (inv_sum_le T) hC
    _ = _ := by unfold C cost; ring


theorem excess_limit (z : ℂ) :
    Tendsto (fun T : ℝ => excess z T (Real.log T)) atTop (𝓝 (heightMass z.im-zeroMult z)) := by
  have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).pow 2
  have hu : Tendsto (fun T : ℝ => cost z.im/(Real.log T)^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h.const_mul (cost z.im)
  have hr : Tendsto (fun T : ℝ => remainder z.im T (Real.log T)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => remainder_nonneg _ _ _) ?_ hu
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact remainder_bound _ _ (Real.log_pos ht)
  have hl := hr.const_add (heightMass z.im-zeroMult z)
  rw [add_zero] at hl
  exact hl.congr' ((eventually_ge_atTop z.im).mono (fun _ hz => (excess_eq hz _).symm))

theorem heightMass_of_critical_prefix {H : ℝ} {z : ℂ} (hz : z ∈ cutoff H)
    (hall : ∀ y ∈ cutoff H, y.re = 1/2) : heightMass z.im = zeroMult z := by
  obtain ⟨h,hp,hu⟩ := mem_cutoff.mp hz
  have hm : z ∈ cutoff z.im := mem_cutoff.mpr ⟨h,hp,le_rfl⟩
  unfold heightMass realSum
  rw [Finset.sum_eq_single z]
  · simp
  · intro y hy hne
    have he : y.im ≠ z.im := by
      intro hh
      have hc := mem_cutoff.mp hy
      have hr := hall y (mem_cutoff.mpr ⟨hc.1,hc.2.1,hh.le.trans hu⟩)
      exact hne (Complex.ext (hr.trans (hall z hz).symm) hh)
    simp [he]
  · exact fun hn => (hn hm).elim

/-- The reflected root lies in the same row at every cutoff containing the anchor. -/
theorem excess_ge_order_of_off_line {z : ℂ} {T : ℝ} (hz : z ∈ cutoff T)
    (hoff : z.re ≠ 1/2) (B : ℝ) : (zeroMult z:ℝ) ≤ excess z T B := by
  classical
  obtain ⟨h,hp,hu⟩ := mem_cutoff.mp hz
  have hm : z ∈ cutoff z.im := mem_cutoff.mpr ⟨h,hp,le_rfl⟩
  have hne : z ≠ reflect z := by
    intro hh
    have he := congrArg Complex.re hh
    rw [reflect_re] at he
    exact hoff (by linarith)
  have hsub : ({z,reflect z} : Finset ℂ) ⊆ cutoff z.im := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hm,reflect_mem hm⟩
  let f := fun y : ℂ => (zeroMult y:ℝ)*(if y.im = z.im then 1 else 0)
  have hpos (y : ℂ) : 0 ≤ f y := by dsimp [f]; split_ifs <;> positivity
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun y _ _ => hpos y)
  change _ ≤ heightMass z.im at hb
  rw [Finset.sum_pair hne] at hb
  have hv : zeroMult (reflect z) = zeroMult z := zetaSeam.mult_reflect z h
  simp only [f,reflect_im,hv,ite_true,mul_one] at hb
  rw [excess_eq hu B]
  linarith only [hb,remainder_nonneg z.im T B]

/-- Each fixed actual anchor can be tested at unfolded Fejér radius one.
The requirement is absolute and the sufficient cutoff can depend on the anchor. -/
theorem fixed_anchor_criterion_iff_RH :
    (∀ z : ℂ, IsNontrivialZero z → 0 < z.im →
      ∃ᶠ T : ℝ in atTop, excess z T (Real.log T) < 1) ↔ RiemannHypothesis := by
  rw [← cofinal_fejer_critical_line_iff_RH,cofinal_fejer_critical_line_iff]
  constructor
  · intro h H z hz
    obtain ⟨hv,hp,ht⟩ := mem_cutoff.mp hz
    obtain ⟨T,hsmall,hu⟩ := ((h z hv hp).and_eventually (eventually_ge_atTop z.im)).exists
    by_contra hoff
    have ha := excess_ge_order_of_off_line (mem_cutoff.mpr ⟨hv,hp,hu⟩) hoff (Real.log T)
    have hm : (1:ℝ) ≤ zeroMult z := by exact_mod_cast multiplicity_pos hz
    linarith
  · intro hall z hz hp
    have hm := heightMass_of_critical_prefix (mem_cutoff.mpr ⟨hz,hp,le_rfl⟩) (hall z.im)
    have hl := excess_limit z
    rw [hm,sub_self] at hl
    exact (hl.eventually_lt_const zero_lt_one).frequently

private theorem prefix_verified {H : ℝ} (hH : H ≤ 1007/50) (z : ℂ) (hz : z ∈ cutoff H) :
    z.re = 1/2 := by
  obtain ⟨hv,hp,hu⟩ := mem_cutoff.mp hz
  apply (XiEvenGridZeroWindow.simple_critical_through_1007_div_50 ⟨z,hv⟩ ?_).2
  change |z.im| ≤ 1007/50
  rw [abs_of_pos hp]
  exact hu.trans hH

/-- An unconditional fixed-anchor estimate for the prime-certified prefix.
Partners range up to T even when T is far beyond the certified prefix. -/
theorem fixed_anchor_verified {z : ℂ} (hz : z ∈ cutoff (1007/50)) :
    Tendsto (fun T : ℝ => excess z T (Real.log T)) atTop (𝓝 0) := by
  have hl := excess_limit z
  rw [heightMass_of_critical_prefix hz (prefix_verified le_rfl),sub_self] at hl
  exact hl

/-- Summing the anchored rows, with one weight per occurrence, recovers the
original unnormalized Fejér excess with the squared analytic orders removed. -/
theorem sum_excess {T R : ℝ} (ht : 1 < T) (hr : 0 < R) :
    realSum T (fun z => excess z T (R*Real.log T)) =
      (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T:ℝ) := by
  have hD : T * Real.log T / (2 * Real.pi) ≠ 0 :=
    (div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)).ne'
  have ha : (analyticPairCount T:ℝ) = realSum T (fun z => zeroMult z) := by
    simp [realSum,analyticPairCount_eq_sum_sq,pow_two]
  rw [ha,fejerFormFactor_eq_kernelEnergy T hr,mul_div_cancel₀ _ hD]
  simp only [excess,realSum_eq_copies, Finset.sum_sub_distrib,kernelEnergy,copyOrdinate,
    sincSquared,mul_assoc]

open XiFirstOrdinateCertificate XiEvenGridZeroWindow XiEvenGridCertificate
open InterlacedXiKernels FirstOrdinateHeightBudget XiPrimeDividedDifferences

/-- The four real prime readings at 16, 18, 20, 22 exclude a second
occurrence through 16.6 after accounting for the first below 14.6. -/
theorem count_le_one_through_83_div_5 : Ncount 0 (83/5) ≤ 1 := by
  have hs := evenGrid_separated (s:=16) (by decide) 4
  have h := first_ordinate_prime_budget (n:=3) hs (T:=83/5) (by norm_num)
    (fun _ hw => (first_ordinate_bracket hw).2.le)
  rw [← dividedDifference_xi_eq_prime (n:=3) hs] at h
  have hu := h.trans_lt even_grid_reading_bounds.2.2
  norm_num [denominatorProduct,Finset.prod_range_succ,evenGrid] at hu
  by_contra! hn
  have hn' : (2:ℝ) ≤ Ncount 0 (83/5) := by exact_mod_cast (by omega : 2 ≤ Ncount 0 (83/5))
  linarith only [hu,hn']

private theorem card_le_count (T : ℝ) : (cutoff T).card ≤ Ncount 0 T := by
  rw [count_eq_sum]
  calc
    _ = ∑ z ∈ cutoff T, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ h => multiplicity_pos h

private theorem verified_order {T : ℝ} (ht : T ≤ 1007/50) {z : ℂ} (hz : z ∈ cutoff T) :
    zeroMult z = 1 := by
  obtain ⟨h,hp,hu⟩ := mem_cutoff.mp hz
  exact (simple_critical_through_1007_div_50 ⟨z,h⟩
    (show |z.im| ≤ _ by rw [abs_of_pos hp]; exact hu.trans ht)).1

private theorem kernel_lt_half {d : ℝ} (hd : 4 < d^2) (B : ℝ) :
    cauchyWeight d * sincSquared B d < 1/2 := by
  have hc : cauchyWeight d < 1/2 :=
    (div_lt_iff₀ (by positivity : 0 < 4+d^2)).mpr (by linarith)
  refine (mul_le_of_le_one_right (by unfold cauchyWeight; positivity) ?_).trans_lt hc
  unfold sincSquared
  have h := (sq_le_sq₀ (abs_nonneg (Real.sinc (B*d/2))) zero_le_one).mpr
    (Real.abs_sinc_le_one (B*d/2))
  simpa only [sq_abs,one_pow] using h

/-- At most two labels occur, both simple. If two occur, their distance
exceeds two by the first bracket and the improved single-label count.
The Cauchy weight therefore bounds each directed term by less than 1/2. -/
theorem fejer_verified_prefix {T R : ℝ} (ht : 1 < T) (hu : T ≤ 1007/50) (hr : 0 < R) :
    (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ) < 1 := by
  classical
  rw [← sum_excess ht hr]
  let B := R*Real.log T
  have hc := (card_le_count T).trans
    ((Ncount_mono le_rfl hu).trans count_le_two_through_1007_div_50)
  by_cases hn : (cutoff T).card < 2
  · by_cases he : (cutoff T).card = 0
    · simp [realSum,Finset.card_eq_zero.mp he]
    · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (by omega : (cutoff T).card = 1)
      simp [excess,realSum,hz,cauchyWeight]
  have hv : 83/5 < T := by
    by_contra! hh
    have hp := (card_le_count T).trans ((Ncount_mono le_rfl hh).trans count_le_one_through_83_div_5)
    omega
  obtain ⟨z,hz,_,_,_,hm⟩ := unique_first_ordinate
  have hz15 : z ∈ cutoff 15 := by simp [hz]
  obtain ⟨hzero,hpos,hlo⟩ := mem_cutoff.mp hz15
  have hup := (first_ordinate_bracket hz15).2
  have hmem : z ∈ cutoff T := mem_cutoff.mpr ⟨hzero,hpos,by linarith⟩
  have herase := Finset.card_erase_of_mem hmem
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (by omega : ((cutoff T).erase z).card = 1)
  have hyr : y ∈ (cutoff T).erase z := by rw [hy]; simp
  obtain ⟨hne,hyT⟩ := Finset.mem_erase.mp hyr
  have hmy := verified_order hu hyT
  have hbig : 83/5 < y.im := by
    by_contra! hh
    have hy' := mem_cutoff.mp hyT
    have hc' := (card_le_count _).trans count_le_one_through_83_div_5
    exact hne (Finset.card_le_one.mp hc' _ (mem_cutoff.mpr ⟨hy'.1,hy'.2.1,hh⟩)
      _ (mem_cutoff.mpr ⟨hzero,hpos,by linarith⟩))
  have he : cutoff T = {z,y} := by rw [← Finset.insert_erase hmem,hy]
  have hgap : 2 < y.im-z.im := by linarith
  have h₁ := kernel_lt_half (d:=y.im-z.im) (by nlinarith) B
  have h₂ := kernel_lt_half (d:=z.im-y.im) (by nlinarith) B
  have h0 : cauchyWeight 0 = 1 := by norm_num [cauchyWeight]
  change realSum T (fun z => excess z T B) < _
  simp [excess,realSum,he,Ne.symm hne,hm,hmy,h0]
  linarith only [h₁,h₂]

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.excess_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms excess_eq

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.remainder_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms remainder_bound

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.excess_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms excess_limit

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.excess_ge_order_of_off_line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms excess_ge_order_of_off_line

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.fixed_anchor_criterion_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_anchor_criterion_iff_RH

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.fixed_anchor_verified'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_anchor_verified

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.fejer_verified_prefix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_verified_prefix

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.sum_excess'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_excess

/--
info: 'RiemannResearch.Analysis.MontgomeryFixedAnchorFejer.count_le_one_through_83_div_5'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms count_le_one_through_83_div_5

end RiemannResearch.Analysis.MontgomeryFixedAnchorFejer
