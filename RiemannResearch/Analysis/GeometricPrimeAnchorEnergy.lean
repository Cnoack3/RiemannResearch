/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GeometricPrimeGUERows
import RiemannResearch.Analysis.StationaryDyadicTieLaw

/-!
# A geometric prime determinant test on actual anchored gaps

At each consecutive gap in a coarse dyadic height block, evaluate the
geometric prime kernel at a dyadic multiple of the unfolded separation.
The deficit of its two-point determinant from one is the square of the
kernel. A tie contributes one at every array size and every dilation.
For a fixed block the kernel limit gives sinc squared, then the dilation
limit retains only the ties. Thus there are finite array parameters with
total deficit arbitrarily close to the exact tie count on each block.

The comparison uses the actual ordered ranks recovered by the signed
prime contour. No GUE, PCC, HMH, or RH hypothesis occurs. For density
one an additional estimate is needed on the sampled determinants:
arbitrarily small mean deficit on every sufficiently late block. The
deterministic kernel limit at prescribed real arguments gives no such
bound on its own. Sources are `GeometricPrimeGUERows`,
`StationaryDyadicTieLaw` and `AriasRodgersHeightCondition`.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeometricPrimeGUERows
open ActualZeroOrdinate ActualZeroCollisionCertificate ThreePrimeFirstGap AnchoredPrimeStopLoss

def gap (k j : ℕ) : ℝ := Real.log ((2:ℝ)^(k+1)) / (2*Real.pi) *
  (contourOrdinate 1 (j+1) - contourOrdinate 1 j)

theorem gap_zero {k j : ℕ} : gap k j = 0 ↔ j+1 < endRank j := by
  have hp : 1 < (2:ℝ)^(k+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
  have hs : Real.log ((2:ℝ)^(k+1)) / (2*Real.pi) ≠ 0 :=
    (div_pos (Real.log_pos hp) (by positivity)).ne'
  simp only [gap, contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
    mul_eq_zero, hs, false_or, sub_eq_zero]
  exact ⟨fun he => (AriasRodgersHeight.ordinate_le_iff_count _ _).mp he.le,
    zero_gap_of_skipped⟩

theorem kernel_even (q : ℝ) (m n : ℕ) (x : ℝ) : kernel q m n (-x) = kernel q m n x := by
  simp [kernel, quad, mul_neg, neg_div]

theorem pair_deficit {q : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : ℝ) :
    1 - Matrix.det (fun i j : Fin 2 => kernel q m n (![0,x] i - ![0,x] j)) =
      kernel q m n x ^ 2 := by
  change 1 - (Matrix.of (fun i j : Fin 2 => kernel q m n (![0,x] i - ![0,x] j))).det = _
  rw [Matrix.det_fin_two]
  simp [kernel_zero hm hn, kernel_even, pow_two]

def energy (q : ℝ) (k l m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (size k), kernel q m n ((2:ℝ)^l * gap k (start k+i)) ^ 2

def sineEnergy (k l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (size k), Real.sinc (Real.pi*((2:ℝ)^l * gap k (start k+i))) ^ 2

/-- One at a tie, and nonnegative at every other sampled gap. -/
theorem ties_le_energy {q : ℝ} {k l m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (ties k:ℝ) ≤ energy q k l m n := by
  simp only [ties, AnchoredPrimeStopLoss.block, Nat.cast_sum, energy]
  apply Finset.sum_le_sum
  intro i _
  rw [mark_eq]
  by_cases h : start k+i+1 < endRank (start k+i)
  · simp [h, (gap_zero (k:=k)).mpr h, kernel_zero hm hn]
  · simp only [if_neg h, Nat.cast_zero]
    exact sq_nonneg _

theorem energy_limit {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m)) (k l : ℕ) :
    Tendsto (fun m => energy q k l m (n m)) atTop (𝓝 (sineEnergy k l)) := by
  apply tendsto_finset_sum
  intro i _
  exact (kernel_tendsto hg _).pow 2

private theorem sinc_dilate {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun l : ℕ => Real.sinc ((2:ℝ)^l*x)) atTop (𝓝 0) := by
  have hp : Tendsto (fun l : ℕ => (2:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply squeeze_zero_norm' _ (hp.const_div_atTop (1/|x|))
  filter_upwards with l
  rw [Real.norm_eq_abs, Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hx),
    abs_div, abs_mul, abs_of_pos (show 0 < (2:ℝ)^l by positivity)]
  calc
    _ ≤ 1 / ((2:ℝ)^l * |x|) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ = _ := by rw [div_div, mul_comm]

/-- Quadratically many rows permit the dilation and row limits to be taken together. -/
def width (l : ℕ) : ℕ := (2^l)^2

private theorem width_pos (l : ℕ) : 0 < width l := by unfold width; positivity

private theorem width_ratio (l : ℕ) (a : ℝ) : (2:ℝ)^l * a / width l = a / (2:ℝ)^l := by
  simp only [width, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem diagonal_kernel {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m))
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun l => kernel q (width l) (n (width l)) ((2:ℝ)^l*x)) atTop (𝓝 0) := by
  let a := Real.pi*x
  have hp : Tendsto (fun l : ℕ => (2:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hu : Tendsto (fun l : ℕ => Real.sinc ((a/(2:ℝ)^l)/2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_sinc.tendsto _).comp ((hp.const_div_atTop a).div_const 2)
  have ht := (sinc_dilate (x:=a) (mul_ne_zero Real.pi_ne_zero hx)).div hu one_ne_zero
  have hm : Tendsto (fun l => mid (width l) ((2:ℝ)^l*a)) atTop (𝓝 0) := by
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [hu.eventually (lt_mem_nhds zero_lt_one)] with l hl
    have hv := mid_sinc (width_pos l) ((2:ℝ)^l*a)
    rw [width_ratio] at hv
    exact ((eq_div_iff hl.ne').mpr hv).symm
  have he : Tendsto (fun l => quad q (width l) (n (width l)) ((2:ℝ)^l*a) -
      mid (width l) ((2:ℝ)^l*a)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hp.const_div_atTop |a|)
    filter_upwards with l
    have hb := quad_error (width_pos l) (hg (width l)) ((2:ℝ)^l*a)
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^l), width_ratio] at hb
    exact hb
  simpa [kernel, a, mul_left_comm] using he.add hm

theorem diagonal_energy {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m)) (k : ℕ) :
    Tendsto (fun l => energy q k l (width l) (n (width l))) atTop (𝓝 (ties k:ℝ)) := by
  simp only [ties, AnchoredPrimeStopLoss.block, Nat.cast_sum, energy]
  apply tendsto_finset_sum
  intro i _
  rw [mark_eq]
  by_cases h : start k+i+1 < endRank (start k+i)
  · have ht (l : ℕ) := kernel_zero (width_pos l) (hg (width l)).1 q
    simp [if_pos h, (gap_zero (k:=k)).mpr h, ht]
  · simpa [if_neg h] using (diagonal_kernel hg ((gap_zero (k:=k)).not.mpr h)).pow 2

theorem sineEnergy_limit (k : ℕ) : Tendsto (sineEnergy k) atTop (𝓝 (ties k:ℝ)) := by
  simp only [ties, AnchoredPrimeStopLoss.block, Nat.cast_sum]
  unfold sineEnergy
  apply tendsto_finset_sum
  intro i _
  rw [mark_eq]
  by_cases h : start k+i+1 < endRank (start k+i)
  · simp [if_pos h, (gap_zero (k:=k)).mpr h]
  · have he := sinc_dilate (mul_ne_zero Real.pi_ne_zero ((gap_zero (k:=k)).not.mpr h))
    simpa [if_neg h, mul_left_comm] using he.pow 2

/-- Sharpness at a fixed block. Dilation and row parameters can depend on
the block. The arrays used to realize the kernel are independent of the gaps. -/
theorem energy_sharp {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ l m n, 0 < m ∧ good q m n ∧ energy q k l m n < (ties k:ℝ) + ε := by
  obtain ⟨n,_,hg⟩ := exists_schedule h0 h1
  obtain ⟨l,hl⟩ := ((sineEnergy_limit k).eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).exists
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop 0).and
    ((energy_limit hg k l).eventually (gt_mem_nhds hl))).exists
  exact ⟨l,m,n m,hm,hg m,he⟩

def GeometricBudget (q : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
  ∃ l m n, 0 < m ∧ good q m n ∧ energy q k l m n ≤ ε * size k

theorem budget_iff_ties {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    GeometricBudget q ↔ CoarseTieBudget := by
  constructor
  · intro h ε he
    filter_upwards [h ε he] with k hk
    obtain ⟨l,m,n,hm,hg,hl⟩ := hk
    exact (ties_le_energy hm hg.1).trans hl
  · intro h ε he
    filter_upwards [h (ε/2) (half_pos he), size_top.eventually_gt_atTop 0] with k hk hn
    have hsize : (0:ℝ) < size k := Nat.cast_pos.mpr hn
    obtain ⟨l,m,n,hm,hg,hl⟩ := energy_sharp h0 h1 k (mul_pos (half_pos he) hsize)
    exact ⟨l,m,n,hm,hg,by linarith⟩

/-- One prescribed sequence of arrays works for the sharp infimum on all
finite blocks. The dilation can be selected separately on each block. -/
def DiagonalBudget (q : ℝ) (n : ℕ → ℕ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
  ∃ l, energy q k l (width l) (n (width l)) ≤ ε * size k

theorem diagonal_iff_ties {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m)) :
    DiagonalBudget q n ↔ CoarseTieBudget := by
  constructor
  · intro h ε he
    filter_upwards [h ε he] with k hk
    obtain ⟨l,hl⟩ := hk
    exact (ties_le_energy (width_pos l) (hg (width l)).1).trans hl
  · intro h ε he
    filter_upwards [h (ε/2) (half_pos he),size_top.eventually_gt_atTop 0] with k hk hn
    have hp : (0:ℝ) < size k := Nat.cast_pos.mpr hn
    have ht := hk.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp)
    obtain ⟨l,hl⟩ := ((diagonal_energy hg k).eventually (gt_mem_nhds ht)).exists
    exact ⟨l,hl.le⟩

theorem diagonal_iff_simple {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m)) :
    DiagonalBudget q n ↔
      Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ) / Ncount 0 T) atTop (𝓝 1) :=
  (diagonal_iff_ties hg).trans (coarse_ties_iff_loss.trans anchoredLoss_zero_iff_simple)

/-- Signed contributions from distinct selected exponents, excluding the
ordinary diagonal. The row means are kept signed throughout. -/
def cross (m : ℕ) (f : ℕ → ℝ) :=
  (∑ r ∈ Finset.range m, f r * ∑ s ∈ (Finset.range m).erase r, f s) / (m:ℝ)^2

theorem cross_add_square (m : ℕ) (f : ℕ → ℝ) :
    cross m f + (∑ r ∈ Finset.range m, f r ^ 2) / (m:ℝ)^2 = avg m f ^ 2 := by
  unfold cross avg
  rw [← add_div, div_pow, ← Finset.sum_add_distrib]
  congr 1
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [pow_two, ← mul_add, Finset.sum_erase_add _ _ hr]

theorem signed_cross_bounds {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ)
    (hf : ∀ j < m, |f j| ≤ 1) :
    cross m f ≤ avg m f ^ 2 ∧ avg m f ^ 2 ≤ cross m f + 1/(m:ℝ) := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd : (∑ r ∈ Finset.range m, f r ^ 2) ≤ (m:ℝ) := calc
    _ ≤ ∑ _ ∈ Finset.range m, (1:ℝ) := Finset.sum_le_sum fun r hr => by
      have hb := abs_le.mp (hf r (Finset.mem_range.mp hr))
      nlinarith [mul_nonneg (show 0 ≤ 1 + f r by linarith) (show 0 ≤ 1 - f r by linarith)]
    _ = _ := by simp
  have h1 : 0 ≤ (∑ r ∈ Finset.range m, f r ^ 2) / (m:ℝ)^2 := by positivity
  have h2 := div_le_div_of_nonneg_right hd (sq_nonneg (m:ℝ))
  rw [show (m:ℝ)/(m:ℝ)^2 = 1/(m:ℝ) by field_simp] at h2
  have he := cross_add_square m f
  constructor <;> linarith

def cellRow (q : ℝ) (m n : ℕ) (x : ℝ) (r : ℕ) := avg (n^3) fun i =>
  Real.cos ((position q n (r+1) i - 1/2) * ((Real.pi*x)/m))

theorem cellRow_bound (q : ℝ) (m n : ℕ) (hn : 0 < n) (x : ℝ) (r : ℕ) :
    |cellRow q m n x r| ≤ 1 := by
  let f := fun i => Real.cos ((position q n (r+1) i - 1/2) * ((Real.pi*x)/m))
  have h := avg_error (pow_pos hn 3) (f:=f) (g:=fun _ => 0) (B:=1)
    (fun i _ => by simpa [f] using Real.abs_cos_le_one ((position q n (r+1) i - 1/2) *
      ((Real.pi*x)/m)))
  simpa only [avg_const (pow_pos hn 3), sub_zero, cellRow, f] using h

def signedCross (q : ℝ) (k l m n : ℕ) := ∑ i ∈ Finset.range (size k),
  cross m (cellRow q m n ((2:ℝ)^l * gap k (start k+i)))

/-- The discarded row diagonal costs at most M/m on a block of M labels. -/
theorem signed_energy_bounds (q : ℝ) (k l m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    signedCross q k l m n ≤ energy q k l m n ∧
    energy q k l m n ≤ signedCross q k l m n + (size k:ℝ)/m := by
  let f := fun i => cellRow q m n ((2:ℝ)^l * gap k (start k+i))
  have h (i : ℕ) := signed_cross_bounds hm (f i) (fun j _ => cellRow_bound q m n hn _ j)
  constructor
  · exact Finset.sum_le_sum fun i _ => (h i).1
  calc
    _ ≤ ∑ i ∈ Finset.range (size k), (cross m (f i) + 1/(m:ℝ)) :=
      Finset.sum_le_sum fun i _ => (h i).2
    _ = _ := by simp [Finset.sum_add_distrib, signedCross, f, div_eq_mul_inv]

/-- The only remaining arithmetic input is an upper bound for the signed
correlation across different geometric rows. -/
def SignedCrossBudget (q : ℝ) (n : ℕ → ℕ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
  ∃ l, 1 / (width l:ℝ) ≤ ε ∧ signedCross q k l (width l) (n (width l)) ≤ ε * size k

theorem signed_cross_iff_ties {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m)) :
    SignedCrossBudget q n ↔ CoarseTieBudget := by
  have bounds (k l : ℕ) :=
    signed_energy_bounds q k l (width l) (n (width l)) (width_pos l) (hg (width l)).1
  constructor
  · intro h ε he
    filter_upwards [h (ε/2) (half_pos he)] with k hk
    obtain ⟨l,hwidth,hs⟩ := hk
    have hw := mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg (α:=ℝ) (size k))
    rw [mul_one_div] at hw
    have ht := ties_le_energy (q:=q) (k:=k) (l:=l) (width_pos l) (hg (width l)).1
    linarith [(bounds k l).2]
  · intro h ε he
    have ht : Tendsto (fun l => (width l:ℝ)) atTop atTop := by
      have he (l : ℕ) : (width l:ℝ) = (4:ℝ)^l := by
        simp only [width, Nat.cast_pow, Nat.cast_ofNat, pow_two, ← mul_pow]
        norm_num
      simp_rw [he]
      exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [h (ε/2) (half_pos he),size_top.eventually_gt_atTop 0] with k hk hn
    have hv := hk.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (Nat.cast_pos.mpr hn))
    obtain ⟨l,h1,h2⟩ := (((ht.const_div_atTop 1).eventually (gt_mem_nhds he)).and
      ((diagonal_energy hg k).eventually (gt_mem_nhds hv))).exists
    exact ⟨l,h1.le,(bounds k l).1.trans h2.le⟩

theorem signed_cross_iff_simple {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m)) :
    SignedCrossBudget q n ↔
      Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ) / Ncount 0 T) atTop (𝓝 1) :=
  (signed_cross_iff_ties hg).trans (coarse_ties_iff_loss.trans anchoredLoss_zero_iff_simple)

theorem geometric_iff_stationary {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (u : ℕ → ℝ → ℝ) :
    GeometricBudget q ↔ ZeroStationaryMark u :=
  (budget_iff_ties h0 h1).trans (zero_stationary_iff_ties u).symm

theorem geometric_iff_band {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    GeometricBudget q ↔
      Tendsto (fun T : ℝ => (bandTies T (g T):ℝ) / Ncount 0 T) atTop (𝓝 0) :=
  (budget_iff_ties h0 h1).trans (coarse_ties_iff_loss.trans (anchoredLoss_zero_iff_band g hg))

theorem geometric_iff_simple {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    GeometricBudget q ↔
      Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ) / Ncount 0 T) atTop (𝓝 1) :=
  (budget_iff_ties h0 h1).trans (coarse_ties_iff_loss.trans anchoredLoss_zero_iff_simple)

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.pair_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_deficit

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.energy_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_sharp

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.geometric_iff_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geometric_iff_stationary

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.geometric_iff_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geometric_iff_band

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.geometric_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geometric_iff_simple

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.diagonal_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_energy

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.diagonal_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_iff_simple

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.signed_energy_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_energy_bounds

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.signed_cross_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_cross_iff_simple

end RiemannResearch.Analysis.GeometricPrimeGUERows
