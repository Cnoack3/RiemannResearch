import RiemannResearch.Probability.WindowFredholmComparison
import RiemannResearch.Probability.ContinuousProjectionCompression
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite count determinants and an ordered trace gap

For two finite positive contractions with A ≤ Q, the difference of thinned
void/count determinants is bounded above and below by their trace gap.
The lower factor retains the reference determinant. A nonzero limiting
reference determinant therefore makes vanishing determinant difference
equivalent to vanishing trace gap. This finite statement does not identify
any actual legal kernel with its auxiliary reduced-Palm comparison.
-/

noncomputable section
open Matrix RHLinalg Finset Filter
open scoped ComplexOrder BigOperators Topology
namespace RiemannResearch.WindowComparison

private theorem ordered_product_difference_bounds {ι : Type*} (S : Finset ι)
    (f g : ι → ℝ) (h : ∀ i : ι, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ 1) :
    S.prod g * S.sum (fun i : ι => f i - g i) ≤ S.prod f - S.prod g ∧
      S.prod f - S.prod g ≤ S.sum (fun i : ι => f i - g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      let P := S.prod f
      let Q := S.prod g
      let d := S.sum (fun j : ι => f j - g j)
      have hQ0 : 0 ≤ Q := prod_nonneg fun j _ => (h j).1
      have hQ1 : Q ≤ 1 := prod_le_one (fun j _ => (h j).1)
        (fun j _ => (h j).2.1.trans (h j).2.2)
      have hd0 : 0 ≤ d := sum_nonneg fun j _ => sub_nonneg.mpr (h j).2.1
      have hf0 : 0 ≤ f i := (h i).1.trans (h i).2.1
      have hδ : 0 ≤ f i - g i := sub_nonneg.mpr (h i).2.1
      have hg1 : g i ≤ 1 := (h i).2.1.trans (h i).2.2
      rw [prod_insert hi, prod_insert hi, sum_insert hi]
      change (g i * Q) * (f i - g i + d) ≤ f i * P - g i * Q ∧
        f i * P - g i * Q ≤ f i - g i + d
      constructor
      · calc
          (g i * Q) * (f i - g i + d) =
              g i * (Q * d) + (g i * (f i - g i)) * Q := by ring
          _ ≤ f i * (P-Q) + (f i-g i) * Q := add_le_add
            (mul_le_mul (h i).2.1 ih.1 (mul_nonneg hQ0 hd0) hf0)
            (mul_le_mul_of_nonneg_right
              (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 hδ) hQ0)
          _ = f i * P - g i * Q := by ring
      · calc
          f i * P - g i * Q = f i * (P-Q) + (f i-g i) * Q := by ring
          _ ≤ f i * d + (f i-g i) * 1 := add_le_add
            (mul_le_mul_of_nonneg_left ih.2 hf0)
            (mul_le_mul_of_nonneg_left hQ1 hδ)
          _ ≤ d + (f i-g i) := by
            simpa only [mul_one, one_mul, add_comm] using
              add_le_add_right (mul_le_mul_of_nonneg_right (h i).2.2 hd0) (f i-g i)
          _ = f i-g i+d := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At q=1-z this is the finite count PGF at z. -/
def thinnedVoidDet (A : Mat ι) (q : ℝ) : ℝ :=
  (1 - (q : ℂ) • A).det.re

theorem thinnedVoidDet_eq_product {A : Mat ι} (hA : A.IsHermitian) (q : ℝ) :
    thinnedVoidDet A q = ∏ i, (1 - q * hA.eigenvalues i) := by
  have he : (1 - (q : ℂ) • A).det =
      ((∏ i, (1-q*hA.eigenvalues i) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_one, sub_eq_add_neg, neg_smul, neg_mul] using
      hA.det_one_add_smul_eq_prod_complex (-(q : ℂ))
  simpa only [thinnedVoidDet, Complex.ofReal_re] using congrArg Complex.re he

theorem thinnedVoidDet_nonneg {A : Mat ι} (hA : A.PosSemidef)
    (hI : (1-A).PosSemidef) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ thinnedVoidDet A q := by
  rw [thinnedVoidDet_eq_product hA.isHermitian]
  apply prod_nonneg
  intro i _
  have hle : q * hA.isHermitian.eigenvalues i ≤ q := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hA.complex_eigenvalues_mem_Icc hI i).2 hq.1
  exact sub_nonneg.mpr (hle.trans hq.2)

theorem thinnedVoidDet_pos {A : Mat ι} (hA : A.PosSemidef)
    (hI : (1-A).PosSemidef) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < thinnedVoidDet A q := by
  rw [thinnedVoidDet_eq_product hA.isHermitian]
  apply prod_pos
  intro i _
  have hle : q * hA.isHermitian.eigenvalues i ≤ q := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hA.complex_eigenvalues_mem_Icc hI i).2 hq0
  exact sub_pos.mpr (hle.trans_lt hq1)

/-- Rank-independent two-sided comparison, including both endpoint q values. -/
theorem thinnedVoidDet_trace_gap_bounds {A Q : Mat ι}
    (hA : A.PosSemidef) (hQ : Q.PosSemidef)
    (hAQ : (Q-A).PosSemidef) (hI : (1-Q).PosSemidef)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    q * thinnedVoidDet Q q * rtrace (Q-A) ≤
        thinnedVoidDet A q - thinnedVoidDet Q q ∧
      thinnedVoidDet A q - thinnedVoidDet Q q ≤ q * rtrace (Q-A) := by
  let a := hA.isHermitian.eigenvalues
  let b := hQ.isHermitian.eigenvalues
  have hab (i : ι) : a i ≤ b i := by
    simpa only [a,b,← eigenvalues_eigEquiv, Equiv.apply_symm_apply] using
      hA.isHermitian.eigenvalues₀_le_of_sub_posSemidef hQ.isHermitian hAQ
        ((eigEquiv (n := ι)).symm i)
  have hh (i : ι) : 0 ≤ 1-q*b i ∧ 1-q*b i ≤ 1-q*a i ∧ 1-q*a i ≤ 1 := by
    have hm := hQ.complex_eigenvalues_mem_Icc hI i
    have hu : q*b i ≤ 1 :=
      (mul_le_mul hq.2 hm.2 hm.1 zero_le_one).trans_eq (one_mul _)
    refine ⟨sub_nonneg.mpr hu,?_,?_⟩
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hab i) hq.1) 1
    · exact sub_le_self _ (mul_nonneg hq.1 (hA.eigenvalues_nonneg i))
  have hs : (∑ i, ((1-q*a i)-(1-q*b i))) = q*rtrace (Q-A) := by
    have he (i : ι) : (1-q*a i)-(1-q*b i) = q*(b i-a i) := by ring
    simp_rw [he]
    rw [← mul_sum, sum_sub_distrib]
    change q*((∑ i, hQ.isHermitian.eigenvalues i) -
      (∑ i, hA.isHermitian.eigenvalues i)) = q*rtrace (Q-A)
    rw [← rtrace_eq_sum_eigenvalues hQ.isHermitian,
      ← rtrace_eq_sum_eigenvalues hA.isHermitian]
    simp [rtrace, Matrix.trace_sub]
  have hb := ordered_product_difference_bounds univ
    (fun i => 1-q*a i) (fun i => 1-q*b i) hh
  rw [hs] at hb
  rw [thinnedVoidDet_eq_product hQ.isHermitian,
    thinnedVoidDet_eq_product hA.isHermitian]
  simpa only [a,b,mul_assoc,mul_left_comm,mul_comm] using hb

/-- For a fixed positive thinning, including the unthinned hole at `q = 1`,
a positive reference determinant limit
makes vanishing determinant difference equivalent to vanishing trace gap.
The finite ranks may vary arbitrarily with the sequence index. -/
theorem thinnedVoidDet_difference_tendsto_zero_iff_trace_gap
    {n : ℕ → ℕ} {A Q : (m : ℕ) → Mat (Fin (n m))}
    (hA : ∀ m, (A m).PosSemidef) (hQ : ∀ m, (Q m).PosSemidef)
    (hAQ : ∀ m, (Q m-A m).PosSemidef) (hI : ∀ m, (1-Q m).PosSemidef)
    {q D : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hD : 0 < D)
    (hG : Tendsto (fun m => thinnedVoidDet (Q m) q) atTop (𝓝 D)) :
    Tendsto (fun m => thinnedVoidDet (A m) q - thinnedVoidDet (Q m) q)
        atTop (𝓝 0) ↔
      Tendsto (fun m => rtrace (Q m-A m)) atTop (𝓝 0) := by
  have hb (m : ℕ) :=
    thinnedVoidDet_trace_gap_bounds (hA m) (hQ m) (hAQ m) (hI m)
      (q := q) ⟨hq0.le,hq1⟩
  have ht (m : ℕ) : 0 ≤ rtrace (Q m-A m) := by
    rw [rtrace_eq_sum_eigenvalues (hAQ m).isHermitian]
    exact sum_nonneg fun i _ => (hAQ m).eigenvalues_nonneg i
  have hw0 (m : ℕ) : 0 ≤ q * thinnedVoidDet (Q m) q * rtrace (Q m-A m) :=
    mul_nonneg (mul_nonneg hq0.le
      (thinnedVoidDet_nonneg (hQ m) (hI m) ⟨hq0.le,hq1⟩)) (ht m)
  constructor
  · intro hd
    have hw : Tendsto (fun m => q * thinnedVoidDet (Q m) q * rtrace (Q m-A m))
        atTop (𝓝 0) := squeeze_zero hw0 (fun m => (hb m).1) hd
    have hquot : Tendsto (fun m =>
        (q * thinnedVoidDet (Q m) q * rtrace (Q m-A m)) /
          (q * thinnedVoidDet (Q m) q)) atTop (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hw.div (hG.const_mul q) (mul_pos hq0 hD).ne'
    have hpos : ∀ᶠ m in atTop, 0 < thinnedVoidDet (Q m) q :=
      hG.eventually (Ioi_mem_nhds hD)
    apply hquot.congr'
    filter_upwards [hpos] with m hm
    exact (div_eq_iff (mul_pos hq0 hm).ne').mpr (mul_comm _ _)
  · intro hd
    apply squeeze_zero (fun m => ?_) (fun m => (hb m).2)
      (by simpa only [mul_zero] using hd.const_mul q)
    exact (hw0 m).trans (hb m).1

private theorem rpow_le_bernoulli_factor {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1-q)^t ≤ 1-q*t := by
  have hbase : 0 < 1-q := sub_pos.mpr hq1
  have hprod : q*t ≤ q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hq0
  have hright : 0 < 1-q*t := sub_pos.mpr (hprod.trans_lt hq1)
  have hmix : t*(1-q) + (1-t)*1 = 1-q*t := by ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-q ∈ Set.Ioi (0 : ℝ) from hbase)
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    ht.1 (sub_nonneg.mpr ht.2) (by ring : t+(1-t)=1)
  have hlog : t * Real.log (1-q) ≤ Real.log (1-q*t) := by
    simpa only [smul_eq_mul, Real.log_one, mul_zero, add_zero, hmix] using h
  calc
    (1-q)^t = Real.exp (t * Real.log (1-q)) := by
      rw [Real.rpow_def_of_pos hbase, mul_comm]
    _ ≤ Real.exp (Real.log (1-q*t)) := Real.exp_le_exp.mpr hlog
    _ = 1-q*t := Real.exp_log hright

/-- The reference determinant has a trace-controlled lower bound, uniformly in the rank. -/
theorem one_sub_rpow_rtrace_le_thinnedVoidDet {Q : Mat ι}
    (hQ : Q.PosSemidef) (hI : (1-Q).PosSemidef) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1-q) ^ rtrace Q ≤ thinnedVoidDet Q q := by
  classical
  rw [rtrace_eq_sum_eigenvalues hQ.isHermitian, thinnedVoidDet_eq_product hQ.isHermitian,
    Real.rpow_sum_of_pos (sub_pos.mpr hq1)]
  exact Finset.prod_le_prod
    (fun i _ => (Real.rpow_pos_of_pos (sub_pos.mpr hq1) (hQ.isHermitian.eigenvalues i)).le)
    (fun i _ => rpow_le_bernoulli_factor hq0 hq1 (hQ.complex_eigenvalues_mem_Icc hI i))

/-- A bounded auxiliary trace replaces reference determinant convergence for fixed
interior thinning; the dimensions may vary with the row. -/
theorem thinnedVoidDet_difference_tendsto_zero_iff_of_bounded_rtrace
    {n : ℕ → ℕ} {A Q : (m : ℕ) → Mat (Fin (n m))}
    (hA : ∀ m, (A m).PosSemidef) (hQ : ∀ m, (Q m).PosSemidef)
    (hAQ : ∀ m, (Q m-A m).PosSemidef) (hI : ∀ m, (1-Q m).PosSemidef)
    {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : ∀ m, rtrace (Q m) ≤ C) :
    Tendsto (fun m => thinnedVoidDet (A m) q - thinnedVoidDet (Q m) q)
        atTop (𝓝 0) ↔
      Tendsto (fun m => rtrace (Q m-A m)) atTop (𝓝 0) := by
  let k := q * (1-q)^C
  have hk : 0 < k := mul_pos hq0 (Real.rpow_pos_of_pos (sub_pos.mpr hq1) C)
  have hbase : 1-q ≤ 1 := sub_le_self _ hq0.le
  have href (m : ℕ) : (1-q)^C ≤ thinnedVoidDet (Q m) q :=
    (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hq1) hbase (hC m)).trans
      (one_sub_rpow_rtrace_le_thinnedVoidDet (hQ m) (hI m) hq0.le hq1)
  have hb (m : ℕ) := thinnedVoidDet_trace_gap_bounds (hA m) (hQ m) (hAQ m) (hI m)
    (q := q) ⟨hq0.le,hq1.le⟩
  have ht (m : ℕ) : 0 ≤ rtrace (Q m-A m) := by
    rw [rtrace_eq_sum_eigenvalues (hAQ m).isHermitian]
    exact sum_nonneg fun i _ => (hAQ m).eigenvalues_nonneg i
  have hlow (m : ℕ) : k * rtrace (Q m-A m) ≤
      thinnedVoidDet (A m) q - thinnedVoidDet (Q m) q :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (href m) hq0.le) (ht m)).trans (hb m).1
  constructor
  · intro hd
    have hu : Tendsto (fun m => (thinnedVoidDet (A m) q - thinnedVoidDet (Q m) q) / k)
        atTop (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hd.div_const k
    apply squeeze_zero ht _ hu
    intro m
    exact (le_div_iff₀ hk).mpr ((mul_comm _ _).le.trans (hlow m))
  · intro hd
    apply squeeze_zero (fun m => (mul_nonneg hk.le (ht m)).trans (hlow m))
      (fun m => (hb m).2)
    simpa only [mul_zero] using hd.const_mul q

end RiemannResearch.WindowComparison
