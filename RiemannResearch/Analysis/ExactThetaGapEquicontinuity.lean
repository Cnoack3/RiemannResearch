import RiemannResearch.Analysis.AriasRodgersSpacingCondition
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform-index equicontinuity for the exact theta unfolding
Cumulative forward positions retain every successor and tied occurrence.
Absolute increments are controlled even where theta is decreasing. -/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology Interval
namespace RiemannResearch.Analysis.ExactThetaGapEquicontinuity
open ActualZeroOrdinate ActualZeroDiscrepancy ThreePrimeFirstGap AriasRodgersHeight
open OrdinateLagPhase

private theorem ord_mono : Monotone ordinate := by
  intro i j hij
  exact (ordinate_le_iff_count i _).mpr (hij.trans_lt ((ordinate_le_iff_count j _).mp le_rfl))

private theorem ord_pos (j : ℕ) : 0 < ordinate j := by
  obtain ⟨T,h,he⟩ := exists_cutoff_ordinate j
  rw [he]
  exact (cutoffOrdinate_bounds h).1

private theorem ord_atTop : Tendsto ordinate atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_ge_atTop (Ncount 0 B)] with n hn
  exact (lt_of_not_ge (fun h => (not_lt_of_ge hn) ((ordinate_le_iff_count n B).mp h))).le

private theorem slope_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u → |mu u| ≤ K*(1+Real.log (u+3)) := by
  obtain ⟨K,hK,hb⟩ := RvM.mu_le_log gammaFacts
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((RvM.mu_continuous gammaFacts).continuousOn : ContinuousOn mu (Icc (0:ℝ) 1))
  refine ⟨max (max 0 D) K, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro u hu
  have hln := Real.log_nonneg (show 1 ≤ u+3 by linarith)
  by_cases h : u ≤ 1
  · have hd := hD u ⟨hu,h⟩
    rw [Real.norm_eq_abs] at hd
    exact (hd.trans ((le_max_right 0 D).trans (le_max_left _ _))).trans
      (le_mul_of_one_le_right (hK.le.trans (le_max_right _ _)) (by linarith))
  · exact (hb u (le_of_not_ge h)).trans (mul_le_mul (le_max_right _ _)
      (by linarith) hln (hK.le.trans (le_max_right _ _)))

private theorem smooth_inc_bound {K H a b : ℝ} (hK : 0 ≤ K)
    (hbnd : ∀ u : ℝ, 0 ≤ u → |mu u| ≤ K*(1+Real.log (u+3)))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    |smoothCount b - smoothCount a| ≤ K*(1+Real.log (H+3))*(b-a) := by
  rw [smoothCount_sub]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := mu)
      (C := K*(1+Real.log (H+3))) (fun u hu => by
        rw [uIoc_of_le hab] at hu
        rw [Real.norm_eq_abs]
        exact (hbnd u (ha.trans hu.1.le)).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Real.log_le_log (show 0 < u+3 by linarith [hu.1])
            (show u+3 ≤ H+3 by linarith [hu.2]))) hK))

/-- The height of the mth zero times its local gamma scale is O(m).
The half-height count avoids any assumption on the multiplicity at that label. -/
theorem eventually_index_height_log :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop,
      ordinate m*(1+Real.log (ordinate m+3)) ≤ B*m := by
  let c : ℝ := 7/(16*Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨b,hb⟩ := eventually_atTop.mp eventually_count_ge_seven_log
  refine ⟨6/c, by positivity, ?_⟩
  filter_upwards [ord_atTop.eventually_ge_atTop (2*b), ord_atTop.eventually_ge_atTop 8,
    ord_atTop.eventually_ge_atTop (2*Real.exp 1)] with m hm h8 he
  let H := ordinate m
  have ht : 0 < H/2 := by dsimp [H]; linarith
  have hcount : Ncount 0 (H/2) ≤ m := by
    apply Nat.le_of_not_gt
    intro h
    have hh := (ordinate_le_iff_count m (H/2)).mpr h
    change H ≤ H/2 at hh
    linarith
  have hden : c*(H/2)*Real.log (H/2) ≤ (m:ℝ) :=
    (hb (H/2) (by dsimp [H]; linarith)).trans (by exact_mod_cast hcount)
  have hlog : 1 ≤ Real.log (H/2) := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ H/2 by dsimp [H]; linarith)
    simpa using h
  have hlog' : Real.log (H+3) ≤ 2*Real.log (H/2) := by
    have hsq : H+3 ≤ (H/2)^2 := by
      have hH : 8 ≤ H := h8
      nlinarith [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ H by linarith)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith) hsq
  change H*(1+Real.log (H+3)) ≤ 6/c*m
  calc
    H*(1+Real.log (H+3)) ≤ H*(3*Real.log (H/2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = (6/c)*(c*(H/2)*Real.log (H/2)) := by field_simp [hc.ne'] <;> ring
    _ ≤ (6/c)*m := mul_le_mul_of_nonneg_left hden (by positivity)

def blockSize (d j : ℕ) : ℝ := ∑ i : Fin (d+1), |positions j i.val|

/-- Uniform-label empirical first absolute moments of every exact forward block. -/
theorem eventually_mean_blockSize_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ Finset.range N, blockSize d j)/(N:ℝ) ≤ C := by
  obtain ⟨K,hK,hb⟩ := slope_bound
  obtain ⟨B,hB,hind⟩ := eventually_index_height_log
  let k := d+1
  refine ⟨2*(k:ℝ)^2*K*B, by positivity, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat k).eventually hind, eventually_ge_atTop k]
    with N hH hkN
  let H := ordinate (N+k)
  let A := K*(1+Real.log (H+3))
  have hh := ord_pos (N+k)
  have hHpos : 0 < H := hh
  have hA : 0 ≤ A := mul_nonneg hK (by linarith [Real.log_nonneg (show 1 ≤ H+3 by linarith)])
  have hcoord (j : ℕ) (hj : j ∈ Finset.range N) (i : Fin (d+1)) :
      |positions j i.val| ≤ A*(ordinate (j+k)-ordinate j) := by
    have hi : j+i.val+1 ≤ j+k := by dsimp [k]; omega
    have hN := Finset.mem_range.mp hj
    have htop := ord_mono (show j+i.val+1 ≤ N+k by omega)
    have h := smooth_inc_bound hK hb (ord_pos j).le
      (ord_mono (show j ≤ j+i.val+1 by omega)) htop
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (ord_mono hi) _) hA)
  have hrow (j : ℕ) (hj : j ∈ Finset.range N) :
      blockSize d j ≤ ((k:ℝ)*A)*(ordinate (j+k)-ordinate j) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hcoord j hj i)
    simpa [blockSize,k,mul_assoc,nsmul_eq_mul] using h
  have hsum := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum] at hsum
  have htelescope := lag_gap_sum_le ordinate ord_mono N k
  have hspan : (∑ j ∈ Finset.range N, (ordinate (j+k)-ordinate j)) ≤ (k:ℝ)*H :=
    htelescope.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (ord_pos 0).le)
      (Nat.cast_nonneg _))
  have hn : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N by dsimp [k] at hkN; omega)
  apply (div_le_iff₀ hn).mpr
  have h2 : ((N+k:ℕ):ℝ) ≤ 2*N := by
    push_cast
    have : (k:ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  have hh1 : H*(1+Real.log (H+3)) ≤ B*(N+k:ℕ) := hH
  calc
    _ ≤ ((k:ℝ)*A)*((k:ℝ)*H) := hsum.trans (mul_le_mul_of_nonneg_left hspan (by positivity))
    _ = (k:ℝ)^2*K*(H*(1+Real.log (H+3))) := by dsimp [A]; ring
    _ ≤ (k:ℝ)^2*K*(B*(2*N)) := mul_le_mul_of_nonneg_left
      (hh1.trans (mul_le_mul_of_nonneg_left h2 hB.le)) (by positivity)
    _ = _ := by ring

/-- Characteristic function for root labels 1 through N, with true successors.
By AriasRodgersSpacing.forwardBlock_succ the coordinates are exactly those
in condition (iv), with no cut off at the last root label. -/
def indexCF (d N : ℕ) (s : Fin (d+1) → ℝ) : ℂ :=
  (∑ j ∈ Finset.range N, phase 1 (∑ i, s i * positions j i.val))/(N:ℂ)

theorem eventually_indexCF_lipschitz (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s t : Fin (d+1) → ℝ) (e : ℝ), 0 ≤ e → (∀ i, |s i-t i| ≤ e) →
        ‖indexCF d N s - indexCF d N t‖ ≤ e*C := by
  obtain ⟨C,hC,hb⟩ := eventually_mean_blockSize_le d
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with N hN
  intro s t e he hst
  let D := fun j : ℕ => phase 1 (∑ i, s i * positions j i.val) -
                          phase 1 (∑ i, t i * positions j i.val)
  have hd (j : ℕ) : ‖D j‖ ≤ e*blockSize d j := by
    have hx := phase_norm_sub_le (1:ℝ) (∑ i, s i * positions j i.val)
      (∑ i, t i * positions j i.val)
    simp only [abs_one,one_mul,← Finset.sum_sub_distrib,← sub_mul] at hx
    apply hx.trans
    calc
      _ ≤ ∑ i : Fin (d+1), |(s i-t i)*positions j i.val| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i : Fin (d+1), e*|positions j i.val| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hst i) (abs_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have hs : ‖∑ j ∈ Finset.range N, D j‖ ≤ e*(∑ j ∈ Finset.range N, blockSize d j) := by
    rw [Finset.mul_sum]
    exact (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hd j))
  unfold indexCF
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div]
  change ‖∑ j ∈ Finset.range N, D j‖ / ‖(N:ℂ)‖ ≤ _
  simp only [Complex.norm_natCast]
  calc
    _ ≤ (e*(∑ j ∈ Finset.range N, blockSize d j))/(N:ℝ) :=
      div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = e*((∑ j ∈ Finset.range N, blockSize d j)/(N:ℝ)) := by ring
    _ ≤ e*C := mul_le_mul_of_nonneg_left hN he

end RiemannResearch.Analysis.ExactThetaGapEquicontinuity
