/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GeometricPrimeAnchorEnergy
import RiemannResearch.Analysis.SineGaussianMoment

/-!
# A uniform sine replacement on actual anchored dyadic gaps

On sufficiently late physical blocks, the error between the geometric
prime squared kernel and the sine squared kernel, summed at the actual
unfolded gaps, is bounded by C times the block mass times dilation divided
by the number of selected rows. The estimate includes the true successor
of the last label. Taking dilation 2^l and 4^l rows gives a uniform
O(2^(-l)) error after normalization. Taking l equal to the height block
index gives an inverse-height bound. This controls replacement of the
kernel, without any hypothesis about the distribution of gaps.

The proof uses `GeometricPrimeGUERows`, the sine inequality of
`SineGaussianMoment`, and dyadic counting as in `DyadicPrimeSineGap`.
The single-occurrence Fejér coupling in `ActualDyadicMetricEndpoint`
and the successive-row transfer in `ConsecutiveOrdinateAiryTransfer`
measure different errors. No estimate on the signed correlation across
different rows is inferred from those results.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeometricPrimeGUERows
open ActualZeroOrdinate ActualZeroCollisionCertificate ThreePrimeFirstGap AnchoredPrimeStopLoss

private theorem avg_bound {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    |avg m f| ≤ 1 := by
  have h := avg_error hm (f:=f) (g:=fun _ => 0) (B:=1) (fun j _ => by simpa using hf j)
  simpa [avg_const hm] using h

private theorem sinc_loss (t : ℝ) : 0 ≤ 1-Real.sinc t ^ 2 ∧ 1-Real.sinc t ^ 2 ≤ |t| := by
  have hg := abs_le.mp (Real.abs_sinc_le_one t)
  constructor
  · nlinarith
  by_cases h : |t| ≤ 1
  · have hf := GaussianGapTests.one_sub_sinc_sq_le t
    nlinarith [sq_abs t, abs_nonneg t, mul_nonneg (abs_nonneg t) (sub_nonneg.mpr h)]
  · nlinarith [sq_nonneg (Real.sinc t)]

private theorem square_diff {x y B : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : |x-y| ≤ B) :
    |x^2-y^2| ≤ 2*B := by
  rw [show x^2-y^2 = (x+y)*(x-y) by ring,abs_mul]
  exact mul_le_mul (by linarith [abs_add_le x y]) h (abs_nonneg _) (by norm_num)

theorem kernel_square_error {q : ℝ} {m n : ℕ} (hm : 0 < m) (hg : good q m n) (x : ℝ) :
    |kernel q m n x ^ 2 - Real.sinc (Real.pi*x) ^ 2| ≤ 3 * |Real.pi*x| / m := by
  let a := Real.pi*x
  have hk : |kernel q m n x| ≤ 1 := avg_bound hm (cellRow_bound q m n hg.1 x)
  have ht : |mid m a| ≤ 1 := avg_bound hm (fun _ => Real.abs_cos_le_one _)
  let t := (a/m)/2
  have hz := sinc_loss t
  have hb : mid m a ^ 2 ≤ 1 := by have := abs_le.mp ht; nlinarith
  have hs : |mid m a ^ 2 - Real.sinc a ^ 2| ≤ |a|/m := by
    rw [← mid_sinc hm a, show mid m a ^ 2 - (mid m a * Real.sinc t)^2 =
      mid m a ^ 2 * (1-Real.sinc t ^ 2) by ring, abs_of_nonneg (mul_nonneg (sq_nonneg _) hz.1)]
    calc
      _ ≤ 1-Real.sinc t ^ 2 := mul_le_of_le_one_left hz.1 hb
      _ ≤ |t| := hz.2
      _ ≤ _ := by
        simp only [t, abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ ↑m), abs_two]
        linarith [show 0 ≤ |a|/(m:ℝ) by positivity]
  calc
    _ ≤ |kernel q m n x ^ 2 - mid m a ^ 2| + |mid m a ^ 2 - Real.sinc a ^ 2| :=
      abs_sub_le _ _ _
    _ ≤ 2 * (|a|/m) + |a|/m := add_le_add (square_diff hk ht (quad_error hm hg a)) hs
    _ = _ := by dsimp [a]; ring

private theorem gamma_pos (j : ℕ) : 0 < ordinate j := by
  rw [← not_le, AriasRodgersHeight.ordinate_le_iff_count, count_eq_sum]
  have hh : cutoff (0:ℝ) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h =>
    (mem_cutoff.mp h).2.1.not_ge (mem_cutoff.mp h).2.2
  simp [hh]

private theorem gamma_mono (j : ℕ) : ordinate j ≤ ordinate (j+1) :=
  (AriasRodgersHeight.ordinate_le_iff_count _ _).mpr
    ((Nat.lt_succ_self j).trans (lt_endRank (j+1)))

private theorem gap_sum (k a m : ℕ) :
    ∑ i ∈ Finset.range m, |gap k (a+i)| =
      Real.log ((2:ℝ)^(k+1)) / (2*Real.pi) * (ordinate (a+m) - ordinate a) := by
  have hp := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k+1))
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, gap, contourOrdinate_eq zero_lt_one
      ActualZeroReciprocalConstant.cutoff_one_empty, contourOrdinate_eq zero_lt_one
      ActualZeroReciprocalConstant.cutoff_one_empty, abs_of_nonneg
      (mul_nonneg (div_nonneg hp (by positivity)) (sub_nonneg.mpr (gamma_mono (a+m))))]
    rw [Nat.add_assoc]
    ring

/-- The first moment includes the successor outside the upper boundary.
The next nonempty block contains that successor. -/
theorem eventual_gap_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∑ i ∈ Finset.range (size k),
      |gap k (start k+i)| ≤ B * size k := by
  obtain ⟨c,_,hc,_,hb⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  have hp : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨b,hb'⟩ := eventually_atTop.mp (size_top.eventually_gt_atTop 0)
  refine ⟨8/c,by positivity,?_⟩
  filter_upwards [hp.eventually hb,hp.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop b] with k hk h2 hb0
  let U := (2:ℝ)^k
  have hu : 2 ≤ U := h2
  have hu0 : 0 < U := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ U by linarith)
  have hnext := hb' (k+1) (by omega)
  have hstart : start (k+1) < start ((k+1)+1) := by rw [size_add_start (k+1)]; omega
  have hy := (AriasRodgersHeight.ordinate_le_iff_count (start (k+1)) ((2:ℝ)^((k+1)+1))).mpr hstart
  have hy' : ordinate (start (k+1)) ≤ 4*U := by rw [pow_succ,pow_succ] at hy; linarith
  have hs : c*U*Real.log U ≤ size k := by
    simpa [U, size, DyadicZeroWasserstein.mass, pow_succ, mul_comm] using hk.1
  have hl : Real.log ((2:ℝ)^(k+1)) ≤ 2*Real.log U := by
    rw [pow_succ, Real.log_mul hu0.ne' (by norm_num)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hu]
  have hp0 := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k+1))
  have hf : Real.log ((2:ℝ)^(k+1)) / (2*Real.pi) ≤ 2*Real.log U :=
    (div_le_self hp0 (by linarith [Real.pi_gt_three])).trans hl
  rw [gap_sum, ← size_add_start]
  calc
    _ ≤ Real.log ((2:ℝ)^(k+1)) / (2*Real.pi) * (4*U) :=
      mul_le_mul_of_nonneg_left (by linarith [gamma_pos (start k)]) (by positivity)
    _ ≤ (2*Real.log U)*(4*U) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = (8/c) * (c*U*Real.log U) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem uniform_dyadic_sine_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ (q : ℝ) (l m n : ℕ), 0 < m → good q m n →
      |energy q k l m n - sineEnergy k l| / (size k:ℝ) ≤ C * (2:ℝ)^l / m := by
  obtain ⟨B,hB,hgap⟩ := eventual_gap_bound
  refine ⟨3*Real.pi*B,by positivity,?_⟩
  filter_upwards [hgap,size_top.eventually_gt_atTop 0] with k hk hp q l m n hm hg
  let f := fun i => (2:ℝ)^l * gap k (start k+i)
  let A := 3*Real.pi*(2:ℝ)^l/(m:ℝ)
  have row (i : ℕ) : |kernel q m n (f i)^2 - Real.sinc (Real.pi*f i)^2| ≤
      A * |gap k (start k+i)| := by
    convert kernel_square_error hm hg (f i) using 1
    simp only [f,A,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (show 0 < (2:ℝ)^l by positivity)]
    ring
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp), energy,sineEnergy,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (size k), |kernel q m n (f i)^2 - Real.sinc (Real.pi*f i)^2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (size k), A * |gap k (start k+i)| :=
      Finset.sum_le_sum fun i _ => row i
    _ ≤ A * (B * size k) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hk (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; ring

theorem uniform_diagonal_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ (q : ℝ) (l n : ℕ), good q (width l) n →
      |energy q k l (width l) n - sineEnergy k l| / (size k:ℝ) ≤ C / (2:ℝ)^l := by
  obtain ⟨C,hC,hb⟩ := uniform_dyadic_sine_error
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with k hk q l n hg
  have h := hk q l (width l) n (by unfold width; positivity) hg
  refine h.trans_eq ?_
  simp only [width,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.kernel_square_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_square_error

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.uniform_dyadic_sine_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_dyadic_sine_error

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.uniform_diagonal_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_diagonal_error

end RiemannResearch.Analysis.GeometricPrimeGUERows
