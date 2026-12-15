import RiemannResearch.Analysis.MontgomerySampledModularTrace
import RiemannResearch.Analysis.MicroscopicMomentConsequences
import RiemannResearch.Analysis.MontgomeryExceptionalPairs
import RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.FirstHarmonicCounts
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Modular sampling of the actual forward counts at arbitrary angles

We use the microscopic Cauchy rows of Lamzouri, arXiv:2611.14486, Lemma 2.3,
via the project's unconditional moment theorem. The open left endpoint
deletes the entire tie at the sampled ordinate. No assumption is made on
the fraction of such ties or the proportion of zeros on the line.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs
open FirstHarmonicCounts DyadicZeroWasserstein

theorem clippedOccurrenceCount_sum {T q : ℝ} (ht : 1 < T) (hq : 0 < q) :
    (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)) / unfoldedCutoff T =
      positiveGapMass T q := by
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have h := positiveGapMass_eq_ordinate_window_counts ht (div_pos hq hl)
  rw [div_mul_cancel₀ _ hl.ne'] at h
  exact h.symm

/-- The row includes all later occurrences up to the clipped upper endpoint. -/
theorem clippedOccurrenceCount_le_row {T q Q : ℝ} (ht : 1 < T) (hq : 0 < q)
    (hu : q ≤ Q) (i : Copies T) :
    (clippedOccurrenceCount T q i : ℝ) ≤
      (1 + (2 * Real.pi * Q)^2) * rowMass Finset.univ (gapWeight T) i := by
  let x := copyOrdinate T i
  let y := min T (x + q / unfoldingScale T)
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have hx : 0 ≤ x := (mem_cutoff.mp i.1.property).2.1.le
  have hxT : x ≤ T := (mem_cutoff.mp i.1.property).2.2
  have hxy : x ≤ y := le_min hxT (le_add_of_nonneg_right (div_pos hq hl).le)
  have hy : y ≤ T := min_le_left _ _
  have hc : (clippedOccurrenceCount T q i : ℝ) =
      (Ncount 0 y : ℝ) - (Ncount 0 x : ℝ) := by
    rw [Ncount_add hx hxy, Nat.cast_add, add_sub_cancel_left]
    rfl
  rw [hc, cumulative_copy_steps hy, cumulative_copy_steps hxT, ← Finset.sum_sub_distrib,
    rowMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hn := mul_nonneg (show 0 ≤ 1 + (2 * Real.pi * Q)^2 by positivity)
    (gapWeight_nonneg T i j)
  by_cases hj : copyOrdinate T j ≤ x
  · simpa only [if_pos hj, if_pos (hj.trans hxy), sub_self] using hn
  rw [if_neg hj, sub_zero]
  split_ifs with hh
  · let d := unfoldingScale T * (copyOrdinate T j - x)
    have hd : 0 ≤ d := mul_nonneg hl.le (sub_nonneg.mpr (le_of_not_ge hj))
    have hb : d ≤ Q := by
      apply le_trans _ hu
      rw [show d = (copyOrdinate T j - x) * unfoldingScale T by unfold d; ring]
      exact (le_div_iff₀ hl).mp (by linarith only [hh.trans (min_le_right _ _)])
    have he : (i.1.1.im - j.1.1.im) * Real.log T = -(2 * Real.pi * d) := by
      dsimp [d, unfoldingScale, x, copyOrdinate]
      field_simp [Real.pi_ne_zero]
      ring
    have hs := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hd)
      (mul_le_mul_of_nonneg_left hb (by positivity)) 2
    rw [gapWeight, he, neg_sq, ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using add_le_add_left hs 1)
  · exact hn

/-- One height threshold and one constant suffice for all upper endpoints.
The dependence on the endpoint is explicit. -/
theorem clippedOccurrenceCount_uniform (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ Q q : ℝ, 0 < q → q ≤ Q →
      (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^k) / unfoldedCutoff T ≤
        (1 + (2 * Real.pi * Q)^2)^k * C := by
  obtain ⟨A,hA,ha⟩ := VerticalDisk.microscopic_rows k hk
  refine ⟨2*A, by positivity, ?_⟩
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [ha, eventually_gt_atTop (1:ℝ),
    hc.eventually_const_lt zero_lt_one, hc.eventually_le_const (by norm_num : (1:ℝ)<2)]
    with T hrow ht hn hu
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  have hn' : 0 < (Ncount 0 T : ℝ) := (div_pos_iff_of_pos_right hd).mp hn
  intro Q q hq hQ
  let B := 1 + (2 * Real.pi * Q)^2
  have hB : 0 ≤ B := by unfold B; positivity
  let R := rowMass Finset.univ (gapWeight T)
  have hsum : (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^k) ≤
      B^k * ∑ i : Copies T, R i ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (clippedOccurrenceCount_le_row ht hq hQ i) _
  rw [← Finset.mul_sum, ← div_eq_inv_mul] at hrow
  calc
    _ ≤ (B^k * ∑ i : Copies T, R i ^ k) / unfoldedCutoff T :=
      div_le_div_of_nonneg_right hsum hd.le
    _ = B^k * (((Ncount 0 T : ℝ) / unfoldedCutoff T) *
        ((∑ i : Copies T, R i^k) / (Ncount 0 T : ℝ))) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hrow hn.le).trans (mul_le_mul_of_nonneg_right hu hA))
      (pow_nonneg hB k)

/-! ### Growth in the window width

Source: user-provided argument and the unit-bin proof in
`MODULAR_RESIDUAL_20261215.md`. We use unit intervals in γ log T, so an
occupied bin is controlled by twice the Cauchy row at any one of its copies.
The shift estimate below avoids any restriction on the integer order. -/

private def binPop {ι : Type*} [Fintype ι] (b : ι → ℕ) (a : ℕ) : ℝ :=
  ∑ i, if b i = a then 1 else 0

private lemma binPop_nonneg {ι : Type*} [Fintype ι] (b : ι → ℕ) (a : ℕ) :
    0 ≤ binPop b a := by
  unfold binPop
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

private lemma binPop_sum {ι : Type*} [Fintype ι] (b : ι → ℕ)
    (B : Finset ℕ) (hB : ∀ i, b i ∈ B) (g : ℕ → ℝ) :
    ∑ a ∈ B, binPop b a * g a = ∑ i, g (b i) := by
  simp only [binPop, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (b i) (hB i)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]

/-- One translated bin costs at most twice the on-site moment, by charging
each product to the larger of its two populations. -/
private lemma binPop_shift {ι : Type*} [Fintype ι] (b : ι → ℕ) (k p : ℕ) :
    (∑ i, binPop b (b i + k)^p) ≤ 2 * ∑ i, binPop b (b i)^p := by
  classical
  let B := Finset.univ.image b
  let n := binPop b
  have hn (a : ℕ) : 0 ≤ n a := binPop_nonneg b a
  have hB (i : ι) : b i ∈ B := Finset.mem_image_of_mem b (Finset.mem_univ i)
  have hcross (a : ℕ) :
      n a * n (a+k)^p ≤ n a * n a^p + n (a+k) * n (a+k)^p := by
    rcases le_total (n a) (n (a+k)) with h|h
    · exact (mul_le_mul_of_nonneg_right h (pow_nonneg (hn _) _)).trans
        (le_add_of_nonneg_left (mul_nonneg (hn _) (pow_nonneg (hn _) _)))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _) h _) (hn _)).trans
        (le_add_of_nonneg_right (mul_nonneg (hn _) (pow_nonneg (hn _) _)))
  let S := B.image (fun a => a+k)
  have hshift : (∑ a ∈ B, n (a+k) * n (a+k)^p) ≤ ∑ i, n (b i)^p := by
    calc
      _ = ∑ a ∈ S, n a * n a^p := by
        unfold S
        rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
      _ ≤ ∑ a ∈ S ∪ B, n a * n a^p := Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left (fun a _ _ => mul_nonneg (hn _) (pow_nonneg (hn _) _))
      _ = _ := binPop_sum b _ (fun i => Finset.mem_union_right _ (hB i)) (fun a => n a^p)
  change (∑ i, n (b i + k)^p) ≤ 2 * ∑ i, n (b i)^p
  rw [← binPop_sum b B hB (fun a => n (a+k)^p)]
  refine (Finset.sum_le_sum (fun a (_ : a ∈ B) => hcross a)).trans ?_
  rw [Finset.sum_add_distrib, show (∑ a ∈ B, n a * n a^p) = ∑ i, n (b i)^p from
    binPop_sum b B hB (fun a => n a^p), two_mul]
  exact add_le_add le_rfl hshift

private lemma binPop_cover {ι : Type*} [Fintype ι] (b : ι → ℕ) (m p : ℕ) (hp : 1 ≤ p) :
    (∑ i, (∑ k ∈ Finset.range m, binPop b (b i + k))^p) ≤
      (m:ℝ)^p * (2 * ∑ i, binPop b (b i)^p) := by
  let f := fun (i : ι) (k : ℕ) => binPop b (b i + k)
  have hrow (i : ι) :
      (∑ k ∈ Finset.range m, f i k)^p ≤
        (m:ℝ)^(p-1) * ∑ k ∈ Finset.range m, (f i k)^p := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.range m) (f := f i)
      (p := (p:ℝ)) (by exact_mod_cast hp) (fun k _ => binPop_nonneg _ _)
    have he : (p:ℝ)-1 = ((p-1:ℕ):ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
    simpa only [he, Real.rpow_natCast, Finset.card_range] using h
  refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    _ ≤ (m:ℝ)^(p-1) * ∑ _k ∈ Finset.range m, (2 * ∑ i, binPop b (b i)^p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => binPop_shift b k p) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hp]

private def logBin (T : ℝ) (i : Copies T) : ℕ :=
  ⌊copyOrdinate T i * Real.log T⌋₊

private lemma logBin_le_row {T : ℝ} (ht : 1 < T) (i : Copies T) :
    binPop (logBin T) (logBin T i) ≤ 2 * rowMass Finset.univ (gapWeight T) i := by
  rw [binPop, rowMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with he
  · let x (u : Copies T) := copyOrdinate T u * Real.log T
    have hx (u : Copies T) : (logBin T u : ℝ) ≤ x u :=
      Nat.floor_le (mul_nonneg (mem_cutoff.mp u.1.property).2.1.le (Real.log_pos ht).le)
    have hy (u : Copies T) : x u < (logBin T u : ℝ) + 1 := Nat.lt_floor_add_one _
    have hu := hx j
    have hv := hy j
    rw [he] at hu hv
    have hsq : (x i - x j)^2 ≤ 1 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1 - (x i - x j) by linarith [hy i])
        (show 0 ≤ 1 + (x i - x j) by linarith [hx i])]
    rw [gapWeight, sub_mul, ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (by positivity)).mpr (by
      change 1 * (1 + (x i - x j)^2) ≤ 2
      linarith only [hsq])
  · exact mul_nonneg (by norm_num) (gapWeight_nonneg T i j)

private lemma clipped_le_bins {T q : ℝ} (ht : 1 < T) (hq : 0 < q) (i : Copies T) :
    (clippedOccurrenceCount T q i : ℝ) ≤
      ∑ k ∈ Finset.range (⌈2*Real.pi*q⌉₊+1), binPop (logBin T) (logBin T i + k) := by
  let x := copyOrdinate T i
  let y := min T (x + q / unfoldingScale T)
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have hx : 0 ≤ x := (mem_cutoff.mp i.1.property).2.1.le
  have hxT : x ≤ T := (mem_cutoff.mp i.1.property).2.2
  have hxy : x ≤ y := le_min hxT (le_add_of_nonneg_right (div_pos hq hl).le)
  have hy : y ≤ T := min_le_left _ _
  have hc : (clippedOccurrenceCount T q i : ℝ) =
      (Ncount 0 y : ℝ) - (Ncount 0 x : ℝ) := by
    rw [Ncount_add hx hxy, Nat.cast_add, add_sub_cancel_left]
    rfl
  rw [hc, cumulative_copy_steps hy, cumulative_copy_steps hxT, ← Finset.sum_sub_distrib]
  simp only [binPop]
  rw [Finset.sum_comm (s := Finset.range _)]
  apply Finset.sum_le_sum
  intro j _
  have hn (k : ℕ) (_ : k ∈ Finset.range (⌈2*Real.pi*q⌉₊+1)) :
      (0:ℝ) ≤ if logBin T j = logBin T i + k then 1 else 0 := by split_ifs <;> norm_num
  by_cases hj : copyOrdinate T j ≤ x
  · rw [if_pos hj, if_pos (hj.trans hxy), sub_self]
    exact Finset.sum_nonneg hn
  rw [if_neg hj, sub_zero]
  split_ifs with hh
  · have hlo : logBin T i ≤ logBin T j :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_not_ge hj) (Real.log_pos ht).le)
    have hhi : logBin T j ≤ logBin T i + ⌈2*Real.pi*q⌉₊ := by
      have ha : copyOrdinate T j - x ≤ q / unfoldingScale T := by
        linarith only [hh.trans (min_le_right _ _)]
      have hb := (le_div_iff₀ hl).mp ha
      rw [unfoldingScale, ← mul_div_assoc] at hb
      have hd := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hb
      unfold logBin
      rw [← Nat.floor_add_natCast (mul_nonneg hx (Real.log_pos ht).le)]
      exact Nat.floor_mono (by linarith only [hd, Nat.le_ceil (2*Real.pi*q)])
    have hmem : logBin T j - logBin T i ∈ Finset.range (⌈2*Real.pi*q⌉₊+1) :=
      Finset.mem_range.mpr (by omega)
    simpa only [Nat.add_sub_of_le hlo, if_true] using Finset.single_le_sum hn hmem
  · exact Finset.sum_nonneg hn

/-- All widths simultaneously, for each fixed positive integer order.
The constant and the height threshold may depend on the order. -/
theorem clippedOccurrenceCount_linear (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q →
      (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^k) / unfoldedCutoff T ≤
        C * (1+q)^k := by
  obtain ⟨A,hA,ha⟩ := VerticalDisk.microscopic_rows k hk
  refine ⟨(2*Real.pi+2)^k * (2 * 2^k * (2*A)), by positivity, ?_⟩
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [ha, eventually_gt_atTop (1:ℝ),
    hc.eventually_const_lt zero_lt_one, hc.eventually_le_const (by norm_num : (1:ℝ)<2)]
    with T hrow ht hn hu
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  have hn' : 0 < (Ncount 0 T : ℝ) := (div_pos_iff_of_pos_right hd).mp hn
  intro q hq
  let m := ⌈2*Real.pi*q⌉₊+1
  let R := rowMass Finset.univ (gapWeight T)
  have hm : (m:ℝ) ≤ (2*Real.pi+2)*(1+q) := by
    unfold m
    push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*Real.pi*q by positivity), Real.pi_pos, hq]
  have hbin : (∑ i : Copies T, binPop (logBin T) (logBin T i)^k) ≤
      2^k * ∑ i : Copies T, R i^k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (pow_le_pow_left₀ (binPop_nonneg _ _) (logBin_le_row ht i) k).trans_eq (mul_pow _ _ _)
  rw [← Finset.mul_sum, ← div_eq_inv_mul] at hrow
  have hR : (∑ i : Copies T, R i^k) / unfoldedCutoff T ≤ 2*A := by
    calc
      _ = ((Ncount 0 T : ℝ) / unfoldedCutoff T) *
          ((∑ i : Copies T, R i^k) / (Ncount 0 T : ℝ)) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left hrow hn.le).trans (mul_le_mul_of_nonneg_right hu hA)
  have hs := (binPop_cover (logBin T) m k hk).trans (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hm k) (mul_le_mul_of_nonneg_left hbin (by norm_num))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      pow_nonneg (binPop_nonneg _ _) _)) (by positivity))
  refine (div_le_div_of_nonneg_right ((Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (clipped_le_bins ht hq i) k).trans hs) hd.le).trans ?_
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.clippedOccurrenceCount_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clippedOccurrenceCount_linear

/-- All positive integer moments are bounded simultaneously in the width
on a fixed compact range, with the same normalization as the pair law. -/
theorem clippedOccurrenceCount_moment (Q : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q →
      (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^k) / unfoldedCutoff T ≤ C := by
  obtain ⟨C,hC,h⟩ := clippedOccurrenceCount_uniform k hk
  refine ⟨(1 + (2 * Real.pi * Q)^2)^k * C, by positivity, ?_⟩
  filter_upwards [h] with T ht
  exact ht Q

/-- Count units at an arbitrary angle, which may be independent of height. -/
def countHarmonic (T q t : ℝ) : ℝ :=
  (∑ i : Copies T, Real.sin (t * clippedOccurrenceCount T q i) / t) / unfoldedCutoff T

theorem countHarmonic_error (Q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q → ∀ t : ℝ, 0 < t →
      0 ≤ positiveGapMass T q - countHarmonic T q t ∧
      positiveGapMass T q - countHarmonic T q t ≤ C*t^2 := by
  obtain ⟨C,hC,h⟩ := clippedOccurrenceCount_moment Q 3 (by norm_num)
  refine ⟨C/6, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with T hu ht
  intro q hq hQ t hp
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  rw [← clippedOccurrenceCount_sum ht hq, countHarmonic, ← sub_div, ← Finset.sum_sub_distrib]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ =>
    row_sub_sin_nonneg hp (Nat.cast_nonneg _)) hd.le, ?_⟩
  calc
    _ ≤ (t^2 / 6 * ∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^3) /
        unfoldedCutoff T := by
      apply div_le_div_of_nonneg_right _ hd.le
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => row_sub_sin_le_cube hp (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (hu q hq hQ) (by positivity : 0 ≤ t^2 / 6)).trans_eq
        (by ring)

theorem occurrenceFirstHarmonic_quartic (Q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q →
      0 ≤ positiveGapMass T q - occurrenceFirstHarmonic T q ∧
      positiveGapMass T q - occurrenceFirstHarmonic T q ≤ C / ((Ncount 0 T : ℝ)+1)^4 := by
  obtain ⟨C,hC,h⟩ := countHarmonic_error Q
  refine ⟨C*(2*Real.pi)^2, by positivity, ?_⟩
  filter_upwards [h] with T hu
  intro q hq hQ
  have he : occurrenceAngle T = 2 * Real.pi / ((Ncount 0 T : ℝ)+1)^2 := by
    simp [occurrenceAngle, occurrenceModulus]
  have ha : 0 < occurrenceAngle T := by rw [he]; positivity
  obtain ⟨hl,hr⟩ := hu q hq hQ _ ha
  refine ⟨hl,hr.trans_eq ?_⟩
  rw [he,div_pow,← pow_mul,← mul_div_assoc]

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.occurrenceFirstHarmonic_quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occurrenceFirstHarmonic_quartic

end RiemannResearch.Analysis.MontgomeryPositiveGap
