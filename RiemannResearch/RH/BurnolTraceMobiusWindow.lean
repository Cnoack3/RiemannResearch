import RiemannResearch.RH.BurnolTraceCapacity
import RiemannResearch.RH.CanonicalMobiusFullEnergy
import RiemannResearch.RH.MertensDefectPowerArithmetic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A finite Möbius sum controlling the legal tail deficit and the Burnol trace

We average the existing legal Möbius rows over N ≤ Y ≤ N² with weights
proportional to 1/Y. This choice keeps an exactly fitted head and averages
across a growing interval on logarithmic scale. The far tail beyond
(N+1)^6 is at most 4/(N+1)^2. The intervening weighted sum is a finite
arithmetic quantity. Its decay remains an open estimate.

For the classical distinction between head interpolation and convergence in
the full Hilbert norm see L. Báez-Duarte, https://arxiv.org/abs/math/0011254.
The harmonic averaging schedule and the polynomial cutoff specify this trial.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow
open RiemannResearch.RH.Pareto
open CoefficientStabilization PrimePowerSchur
open RiemannResearch.NumberTheory.PrimeNumberTheorem

def scales (N : ℕ) : Finset ℕ := Finset.Icc N (N^2)

def mass (N : ℕ) : ℝ := ∑ y ∈ scales N, (y : ℝ)⁻¹

def weight (N y : ℕ) : ℝ := (y : ℝ)⁻¹ / mass N

theorem mass_pos {N : ℕ} (hN : 0 < N) : 0 < mass N := by
  have hle : N ≤ N^2 := by nlinarith
  apply Finset.sum_pos
  · intro y hy
    exact inv_pos.mpr (Nat.cast_pos.mpr (hN.trans_le (Finset.mem_Icc.mp hy).1))
  · exact ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩

theorem weight_nonneg {N : ℕ} (hN : 0 < N) (y : ℕ) : 0 ≤ weight N y :=
  div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mass_pos hN).le

theorem sum_weight {N : ℕ} (hN : 0 < N) : (∑ y ∈ scales N, weight N y) = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (mass_pos hN).ne'

/-- A legal Hilbert vector with finite support in the dictionary of conductors. -/
def trial (N : ℕ) : ThresholdHilbert :=
  ∑ y ∈ scales N, weight N y • canonicalMobiusHilbert y

def value (N j : ℕ) : ℝ := ∑ y ∈ scales N, weight N y * canonicalMobiusHead y j

theorem trial_legal (N : ℕ) : trial N ∈ CoefficientStabilization.closedSpace := by
  exact CoefficientStabilization.closedSpace.sum_mem fun y _ =>
    CoefficientStabilization.closedSpace.smul_mem _ (canonicalMobiusHilbert_mem_closedSpace y)

theorem trial_value (N j : ℕ) : hilbertSequence (trial N) j = value N j := by
  change hilbertSequenceLinear (trial N) j = _
  simp only [trial, value, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [show hilbertSequenceLinear (canonicalMobiusHilbert y) j = canonicalMobiusHead y j from
    congrFun (canonicalMobiusHilbert_sequence y) j]

theorem value_head {N j : ℕ} (hN : 0 < N) (hj : 0 < j) (hjN : j ≤ N) : value N j = 1 := by
  calc
    value N j = ∑ y ∈ scales N, weight N y := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [canonicalMobiusHead_exact y j hj (hjN.trans (Finset.mem_Icc.mp hy).1), mul_one]
    _ = 1 := sum_weight hN

/-- All signs stay inside the finite sum before squaring. -/
theorem value_defect_mertens {N j : ℕ} (hN : 0 < N) (hj : 0 < j) :
    1 - value N j = ∑ y ∈ scales N, weight N y *
      ((∑ k ∈ Finset.Icc 1 (j/(y+1)), M ((j/k : ℕ) : ℝ)) +
        ((j/(y+1) : ℕ) : ℝ) * (((y+1 : ℕ) : ℝ)*mobiusReciprocalSum y - M (y : ℝ))) := by
  calc
    1 - value N j = ∑ y ∈ scales N, weight N y * (1-canonicalMobiusHead y j) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_weight hN, value]
    _ = _ := Finset.sum_congr rfl fun y _ => by
      rw [canonicalMobiusHead_defect_eq_grouped_mertens_sum y j hj]

private theorem value_bound {N : ℕ} (hN : 0 < N) (j : ℕ) :
    |value N j| ≤ 2*(N : ℝ)^2 := by
  calc
    _ ≤ ∑ y ∈ scales N, |weight N y * canonicalMobiusHead y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ scales N, weight N y * (2*(N:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hy₁,hy₂⟩ := Finset.mem_Icc.mp hy
      rw [abs_mul, abs_of_nonneg (weight_nonneg hN y)]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hN y)
      have hy : (y : ℝ) ≤ (N : ℝ)^2 := by exact_mod_cast hy₂
      exact (canonicalMobiusHead_abs_le_two_mul y (hN.trans_le hy₁) j).trans (by linarith only [hy])
    _ = _ := by rw [← Finset.sum_mul, sum_weight hN, one_mul]

private theorem defect_bound {N : ℕ} (hN : 0 < N) (j : ℕ) :
    |1-value N j| ≤ 2*((N:ℝ)+1)^2 := by
  calc
    _ ≤ |(1:ℝ)| + |value N j| := by simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (1:ℝ) (-value N j))
    _ ≤ _ := by rw [abs_one]; nlinarith [value_bound hN j, Nat.cast_nonneg (α := ℝ) N]

/-- Pareto mass times the squared arithmetic error at a positive integer.
The convention at zero is harmless because its mass is zero. -/
def siteLoss (N j : ℕ) : ℝ := positiveWeight j * (1-value N j)^2

private theorem siteLoss_eq (N j : ℕ) :
    positiveWeight j * (hilbertSequence (hilbertOne - trial N) j)^2 = siteLoss N j := by
  by_cases hj : j = 0
  · simp [hj, siteLoss, positiveWeight]
  · change positiveWeight j * (hilbertSequenceLinear (hilbertOne-trial N) j)^2 = _
    rw [map_sub]
    change positiveWeight j * (hilbertSequence hilbertOne j - hilbertSequence (trial N) j)^2 = _
    simp [siteLoss, hilbertOne_sequence, zeroAnchor, hj, trial_value]

private theorem siteLoss_summable (N : ℕ) : Summable (siteLoss N) :=
  (hilbertSequence_square_summable (hilbertOne-trial N)).congr (siteLoss_eq N)

private theorem siteLoss_head {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) : siteLoss N j = 0 := by
  by_cases h : j = 0
  · simp [h, siteLoss, positiveWeight]
  · simp [siteLoss, value_head hN (Nat.pos_of_ne_zero h) hj]

def cutoff (N : ℕ) : ℕ := (N+1)^6

/-- Fully finite middle sum over N < j < (N+1)^6. -/
def middle (N : ℕ) : ℝ := ∑ j ∈ Finset.Ioo N (cutoff N), siteLoss N j

def far (N : ℕ) : ℝ := ∑' k : ℕ, siteLoss N (k+cutoff N)

theorem error_split {N : ℕ} (hN : 0 < N) :
    ‖hilbertOne - trial N‖^2 = middle N + far N := by
  have he : (∑ j ∈ Finset.range (cutoff N), siteLoss N j) = middle N := by
    symm
    apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2
    · intro j hj hnot
      apply siteLoss_head hN
      have hj' := Finset.mem_range.mp hj
      by_contra! hjN
      exact hnot (Finset.mem_Ioo.mpr ⟨hjN,hj'⟩)
  rw [hilbert_norm_weighted_sq, tsum_congr (siteLoss_eq N),
    ← (siteLoss_summable N).sum_add_tsum_nat_add (cutoff N), he, far]

theorem far_nonneg (N : ℕ) : 0 ≤ far N :=
  tsum_nonneg fun k => mul_nonneg (positiveWeight_nonneg (k+cutoff N)) (sq_nonneg _)

theorem far_le {N : ℕ} (hN : 0 < N) : far N ≤ 4/((N:ℝ)+1)^2 := by
  let T := cutoff N
  let B := 2*((N:ℝ)+1)^2
  have hT : 0 < T := by dsimp [T,cutoff]; positivity
  have ht := (summable_nat_add_iff T).mpr (siteLoss_summable N)
  have hw := (summable_nat_add_iff T).mpr positiveWeight_summable
  calc
    far N ≤ ∑' k : ℕ, positiveWeight (k+T) * B^2 := by
      apply ht.tsum_le_tsum _ (hw.mul_right (B^2))
      intro k
      apply mul_le_mul_of_nonneg_left _ (positiveWeight_nonneg _)
      have h := mul_self_le_mul_self (abs_nonneg (1-value N (k+T))) (defect_bound hN (k+T))
      simpa only [← pow_two, sq_abs] using h
    _ = (1/(T:ℝ))*B^2 := by rw [tsum_mul_right, positiveWeight_tail_tsum T hT]
    _ = _ := by
      dsimp [T,cutoff,B]
      push_cast
      field_simp
      ring

theorem tail_bound_tendsto_zero :
    Tendsto (fun N : ℕ => 4/((N:ℝ)+1)^2) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  simpa only [div_pow, one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_one_div] using
    h.const_mul (4:ℝ)

theorem far_tendsto_zero : Tendsto far atTop (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall far_nonneg) _ tail_bound_tendsto_zero
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact far_le hN

/-- Every finite legal scale has this completely arithmetic upper bound on its deficit. -/
theorem stage_deficit_le_middle {N : ℕ} (hN : 0 < N) (K : ℕ) :
    1 - normalizedLegalTailMeanCapacity K ≤ middle N + 4/((N:ℝ)+1)^2 := by
  have he := stage_deficit_le_legal_trial K (trial_legal N)
  rw [error_split hN] at he
  linarith only [he,far_le hN]

theorem totalTrace_le_middle {N : ℕ} (hN : 0 < N) :
    totalTrace ≤ (100/99) * (middle N + 4/((N:ℝ)+1)^2) := by
  exact (totalTrace_le_stage_deficit N).trans
    (mul_le_mul_of_nonneg_left (stage_deficit_le_middle hN N) (by norm_num))

/-- Even one off-line zero forces a persistent positive middle contribution. -/
theorem single_zero_le_middle {N : ℕ} (hN : 0 < N) (r : RightZero) :
    inclusion r - 4/((N:ℝ)+1)^2 ≤ middle N := by
  have h := (stage_capacity_le_product N).trans (productSq_le_weightedFactorSq r)
  unfold inclusion
  linarith only [h,stage_deficit_le_middle hN N]

/-- Only a subsequence is needed. Its decay is the remaining arithmetic input. -/
theorem totalTrace_zero_of_middle_subsequence {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun k => middle (n k)) atTop (𝓝 0)) : totalTrace = 0 := by
  have ht := tail_bound_tendsto_zero.comp hn
  have hlim : Tendsto (fun k => (100/99 : ℝ)*(middle (n k)+4/((n k:ℝ)+1)^2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero, mul_zero] using (hm.add ht).const_mul (100/99 : ℝ)
  apply le_antisymm _ totalTrace_nonneg
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop 1)] with k hk
  exact totalTrace_le_middle hk

/-- A block of N harmonic weights gives a uniform lower bound for the normalizer. -/
theorem half_le_mass {N : ℕ} (hN : 0 < N) : (1/2:ℝ) ≤ mass N := by
  let s := Finset.Ico N (N+N)
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hs : s ⊆ scales N := by
    intro y hy
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hy
    apply Finset.mem_Icc.mpr
    refine ⟨hl, ?_⟩
    have hp : (N:ℤ)+N ≤ (N:ℤ)^2+1 := by nlinarith [sq_nonneg ((N:ℤ)-1)]
    have hp' : N+N ≤ N^2+1 := by exact_mod_cast hp
    omega
  calc
    (1/2:ℝ) = ∑ _y ∈ s, (1/(2*(N:ℝ))) := by
      simp [s, Nat.card_Ico, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ y ∈ s, (y:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hy
      rw [← one_div]
      apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (hN.trans_le hl))
      have hu' : (y:ℝ) < (N:ℝ)+N := by exact_mod_cast hu
      linarith
    _ ≤ mass N := Finset.sum_le_sum_of_subset_of_nonneg hs fun y _ _ =>
      inv_nonneg.mpr (Nat.cast_nonneg y)

/-- Each row starts contributing only after its own fitted head. With harmonic
weights its absolute contribution at a site is at most six. -/
theorem defect_le_six_mul_distance {N j : ℕ} (hN : 0 < N) (hj : N < j) :
    |1 - value N j| ≤ 6 * (((j-N : ℕ) : ℝ)) := by
  classical
  let s := (scales N).filter (· < j)
  let e := fun y => weight N y * (1-canonicalMobiusHead y j)
  have he : (∑ y ∈ s, e y) = ∑ y ∈ scales N, e y := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y hy hn
    have hjy : j ≤ y := by
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨hy,h⟩)
    simp [e, canonicalMobiusHead_exact y j (hN.trans hj) hjy]
  have hfit : 1 - value N j = ∑ y ∈ s, e y := by
    rw [he]
    simp only [e, mul_sub, mul_one, Finset.sum_sub_distrib, sum_weight hN, value]
  have hsub : s ⊆ Finset.Ico N j := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp h₁).1,h₂⟩
  have hcard : s.card ≤ j-N := by simpa only [Nat.card_Ico] using Finset.card_le_card hsub
  rw [hfit]
  calc
    _ ≤ ∑ y ∈ s, |e y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ s, (6:ℝ) := by
      apply Finset.sum_le_sum
      intro y hy
      have hy₀ : 0 < y := hN.trans_le (Finset.mem_Ico.mp (hsub hy)).1
      have hy₁ : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y from hy₀)
      have hb : |1-canonicalMobiusHead y j| ≤ 3*(y:ℝ) := by
        have ht : |1-canonicalMobiusHead y j| ≤ |(1:ℝ)| + |canonicalMobiusHead y j| := by
          simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le (1:ℝ) (-canonicalMobiusHead y j))
        rw [abs_one] at ht
        linarith only [ht, hy₁, canonicalMobiusHead_abs_le_two_mul y hy₀ j]
      calc
        |e y| = weight N y * |1-canonicalMobiusHead y j| := by
          change |weight N y * (1-canonicalMobiusHead y j)| = _
          rw [abs_mul, abs_of_nonneg (weight_nonneg hN y)]
        _ ≤ weight N y * (3*(y:ℝ)) := mul_le_mul_of_nonneg_left hb (weight_nonneg hN y)
        _ = 3/mass N := by
          unfold weight
          field_simp [Nat.cast_ne_zero.mpr hy₀.ne', (mass_pos hN).ne']
        _ ≤ 6 := (div_le_iff₀ (mass_pos hN)).mpr (by linarith only [half_le_mass hN])
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : (s.card:ℝ) ≤ ((j-N : ℕ):ℝ) := by exact_mod_cast hcard
      linarith

/-- For N=m² this is the part of the middle sum over N < j ≤ N+√N. -/
def shortBand (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc (m^2) (m^2+m), siteLoss (m^2) j

theorem shortBand_le {m : ℕ} (hm : 0 < m) : shortBand m ≤ 36 / (m:ℝ) := by
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  calc
    shortBand m ≤ ∑ _j ∈ Finset.Ioc (m^2) (m^2+m), (1/(m:ℝ)^4)*(6*(m:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hj
      have hjl : (m:ℝ)^2 ≤ (j:ℝ) := by exact_mod_cast hl.le
      have hw : positiveWeight j ≤ 1/(m:ℝ)^4 := by
        unfold positiveWeight
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith only [mul_self_le_mul_self (sq_nonneg _) hjl, Nat.cast_nonneg (α:=ℝ) j]
      have hd : |1-value (m^2) j| ≤ 6*(m:ℝ) := by
        have hh : (j-m^2 : ℕ) ≤ m := by omega
        exact (defect_le_six_mul_distance (pow_pos hm 2) hl).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))
      have hh := mul_self_le_mul_self (abs_nonneg (1-value (m^2) j)) hd
      simp only [← pow_two, sq_abs] at hh
      exact mul_le_mul hw hh (sq_nonneg _) (by positivity)
    _ = _ := by
      simp [Nat.card_Ioc, nsmul_eq_mul]
      field_simp
      ring

theorem shortBand_tendsto_zero : Tendsto shortBand atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => 36 / (m:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (36:ℝ)
  apply squeeze_zero' (Filter.Eventually.of_forall fun m =>
    Finset.sum_nonneg fun j _ => mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _)) _ h
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact shortBand_le hm

/-- Residual finite window after the initial square-root band has been removed. -/
def interior (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioo (m^2+m) (cutoff (m^2)), siteLoss (m^2) j

theorem middle_square_split (m : ℕ) :
    middle (m^2) = shortBand m + interior m := by
  have hm : m ≤ m^2 := by cases m <;> nlinarith
  have hcut : m^2+m < cutoff (m^2) := by
    dsimp [cutoff]
    have h₁ : m^2+m < (m^2+1)^2 := by nlinarith only [hm, Nat.zero_le (m^4)]
    have h₂ : 1 ≤ (m^2+1)^4 := pow_pos (Nat.succ_pos _) 4
    calc
      m^2+m < (m^2+1)^2 := h₁
      _ = (m^2+1)^2 * 1 := (Nat.mul_one _).symm
      _ ≤ (m^2+1)^2 * (m^2+1)^4 := Nat.mul_le_mul_left _ h₂
      _ = _ := by ring
  let s := Finset.Ioc (m^2) (m^2+m)
  let t := Finset.Ioo (m^2+m) (cutoff (m^2))
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun j hs ht =>
    (Finset.mem_Ioo.mp ht).1.not_ge (Finset.mem_Ioc.mp hs).2
  have he : Finset.Ioo (m^2) (cutoff (m^2)) = s ∪ t := by
    ext j
    simp only [s,t,Finset.mem_Ioo,Finset.mem_union,Finset.mem_Ioc]
    omega
  unfold middle
  rw [he, Finset.sum_union hd]
  rfl

theorem totalTrace_le_interior {m : ℕ} (hm : 0 < m) :
    totalTrace ≤ (100/99 : ℝ)*(interior m + 36/(m:ℝ) + 4/((m:ℝ)^2+1)^2) := by
  have he := totalTrace_le_middle (pow_pos hm 2)
  rw [middle_square_split, Nat.cast_pow] at he
  linarith only [he, shortBand_le hm]

theorem single_zero_le_interior {m : ℕ} (hm : 0 < m) (r : RightZero) :
    inclusion r - 36/(m:ℝ) - 4/((m:ℝ)^2+1)^2 ≤ interior m := by
  have he := single_zero_le_middle (pow_pos hm 2) r
  rw [middle_square_split, Nat.cast_pow] at he
  linarith only [he, shortBand_le hm]

/-- Independent arithmetic cancellation on any unbounded subsequence of
these interior windows would force the diagonal trace to vanish. -/
theorem totalTrace_zero_of_interior_subsequence {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hi : Tendsto (fun k => interior (m k)) atTop (𝓝 0)) : totalTrace = 0 := by
  have hs : Tendsto (fun k => (m k)^2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hm.eventually (Filter.eventually_ge_atTop b)] with k hk
    exact hk.trans (by cases hv : m k <;> nlinarith : m k ≤ (m k)^2)
  apply totalTrace_zero_of_middle_subsequence hs
  have hh := (shortBand_tendsto_zero.comp hm).add hi
  simpa only [middle_square_split, Function.comp_def, add_zero] using hh

end RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.value_defect_mertens'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.value_defect_mertens

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.far_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.far_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.totalTrace_le_middle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.totalTrace_le_middle

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.shortBand_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.shortBand_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.totalTrace_le_interior'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.totalTrace_le_interior

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.single_zero_le_interior'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.single_zero_le_interior

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.totalTrace_zero_of_interior_subsequence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.MobiusWindow.totalTrace_zero_of_interior_subsequence
