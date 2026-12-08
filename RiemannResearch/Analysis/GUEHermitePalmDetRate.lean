import RiemannResearch.Analysis.GUEHermiteBulkRate
import RiemannResearch.Analysis.GramLogarithmicDerivative
import RiemannResearch.Analysis.SinePalmRankTail
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.LinearAlgebra.DeterminantTraceBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.Matrix

/-!
# A rate for the finite Hermite reduced Palm determinant

Jacobi's polynomial differentiation
formula applies all along a positive semidefinite interpolation. The cofactor
estimate holds for singular tuples. The Fredholm series used below is the
existing exact n-by-n determinant identity in GUEHermitePalmGap.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology MatrixOrder

namespace RiemannResearch.Analysis.GUEHermite.PalmGap

open RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.Analysis.PrimeCountingWindow
open RiemannResearch.Analysis.SinePalmRankTail

private theorem schur_abs_sub {e x X a A b B d : ℝ}
    (he : 0 ≤ e) (he2 : e ≤ 1 / 2)
    (hx : |x - X| ≤ e) (ha : |a - A| ≤ e) (hb : |b - B| ≤ e) (hd : |d - 1| ≤ e)
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) :
    |(x-a*b/d) - (X-A*B)| ≤ 8*e := by
  have hdlo := (abs_le.mp hd).1
  have hd' : 0 < d := by linarith
  have hbb : |b| ≤ 1+e := calc
    _ = |(b-B)+B| := by congr 1; ring
    _ ≤ |b-B|+|B| := abs_add_le _ _
    _ ≤ _ := by linarith
  have hnum : |a*b-d*A*B| ≤ (3+e)*e := by
    rw [show a*b-d*A*B = (a-A)*b+(A*(b-B)+(1-d)*A*B) by ring]
    calc
      _ ≤ |(a-A)*b|+(|A*(b-B)|+|(1-d)*A*B|) :=
        (abs_add_le ..).trans (add_le_add le_rfl (abs_add_le ..))
      _ ≤ e*(1+e)+(1*e+e*1*1) := by
        simp only [abs_mul, abs_sub_comm 1 d]
        gcongr
      _ = _ := by ring
  have hfrac : |(a*b-d*A*B)/d| ≤ 7*e := by
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
    calc
      _ ≤ (3+e)*e := hnum
      _ ≤ (3+1/2)*e := by gcongr
      _ ≤ 7*e*d := by nlinarith [mul_nonneg he (show 0 ≤ d-1/2 by linarith)]
  calc
    _ = |(x-X)-(a*b-d*A*B)/d| := by
      congr 1
      field_simp [hd'.ne']
      ring
    _ ≤ |x-X|+|(a*b-d*A*B)/d| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x-X) (-((a*b-d*A*B)/d))
    _ ≤ _ := by linarith

private theorem size_conditions {s : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (hn : 2 * bulkRateConstant s ≤ (n : ℝ)) :
    2 ≤ n ∧ Real.pi^2*s^2 ≤ (n : ℝ) ∧ 0 ≤ bulkRateConstant s/(n : ℝ) ∧
      bulkRateConstant s/(n : ℝ) ≤ 1/2 := by
  have hc : 1 ≤ bulkRateConstant s := by
    unfold bulkRateConstant
    linarith [mul_nonneg (by positivity : 0 ≤ 3*Real.pi) hs,
      mul_nonneg (by positivity : 0 ≤ (9/2 : ℝ)*Real.pi^2) (sq_nonneg s)]
  have hn' : (2:ℝ) ≤ n := by linarith
  have hp : 0 < (n : ℝ) := by linarith
  refine ⟨by exact_mod_cast hn', ?_, div_nonneg (by linarith) hp.le,
    (div_le_iff₀ hp).2 (by linarith)⟩
  unfold bulkRateConstant at hn
  nlinarith only [hn, mul_nonneg Real.pi_pos.le hs, mul_nonneg (sq_nonneg Real.pi) (sq_nonneg s)]

theorem palmKernel_error_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hn : 2 * bulkRateConstant s ≤ (n : ℝ)) {x y : ℝ} (hx : x ∈ Icc 0 s) (hy : y ∈ Icc 0 s) :
    |palmKernel n x y - reducedSineKernel x y| ≤ 8*(bulkRateConstant s/(n : ℝ)) := by
  obtain ⟨h2, hsz, he, he2⟩ := size_conditions hs hn
  have hz : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  unfold palmKernel reducedSineKernel
  apply schur_abs_sub he he2 (bulkKernel_error_le h2 hs hsz hx hy)
  · simpa only [sub_zero] using bulkKernel_error_le h2 hs hsz hx hz
  · simpa only [zero_sub, mul_neg, Real.sinc_neg] using bulkKernel_error_le h2 hs hsz hz hy
  · simpa using bulkKernel_error_le h2 hs hsz hz hz
  · exact Real.abs_sinc_le_one _
  · exact Real.abs_sinc_le_one _

private theorem adj_psd {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) :
    A.adjugate.PosSemidef := by
  classical
  obtain ⟨V, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private theorem det_from_diagonal {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {L : ℝ}
    (hL : 0 < L) (hA : A.PosSemidef) (hd : ∀ i, A i i ≤ L) : A.det ≤ L^k := by
  let M := L⁻¹ • A
  have hM : M.PosSemidef := hA.smul (inv_nonneg.mpr hL.le)
  have htr : M.trace ≤ (k:ℝ) := calc
    M.trace ≤ ∑ _i : Fin k, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      change L⁻¹ * A i i ≤ 1
      rw [← div_eq_inv_mul, div_le_one hL]
      exact hd i
    _ = _ := by simp
  have hneg : -(1-M).trace ≤ 0 := by
    simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    linarith
  have he := hM.det_le_exp_neg_trace_defect.trans
    ((Real.exp_le_exp.mpr hneg).trans_eq Real.exp_zero)
  change (L⁻¹ • A).det ≤ 1 at he
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← div_eq_inv_mul, div_le_one (pow_pos hL _)] at he
  exact he

private theorem entry_of_psd {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hA : A.PosSemidef) (hd : ∀ i, A i i ≤ L) (i j : Fin k) : |A i j| ≤ L := by
  let v : Fin 2 → Fin k := ![i,j]
  have h := (hA.submatrix v).det_nonneg
  rw [Matrix.det_fin_two] at h
  have hsym : A j i = A i j := by simpa only [star_trivial] using hA.isHermitian.apply i j
  simp [v, Matrix.submatrix, hsym] at h
  have hd2 : A i i * A j j ≤ L*L :=
    mul_le_mul (hd i) (hd j) hA.diag_nonneg hL
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hL
  rw [sq_abs]
  nlinarith only [h, hd2]

private theorem cofactor_bound {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {L : ℝ}
    (hL : 0 < L) (hA : A.PosSemidef) (hd : ∀ i, A i i ≤ L) (i j : Fin (k + 1)) :
    |A.adjugate i j| ≤ L^k := by
  apply entry_of_psd (pow_nonneg hL.le _) (adj_psd hA) _ i j
  intro l
  let M := A.submatrix l.succAbove l.succAbove
  have hM : M.PosSemidef := hA.submatrix _
  have hg : M.det ≤ L^k := det_from_diagonal hL hM (fun a => hd (l.succAbove a))
  calc
    _ ≤ |A.adjugate l l| := le_abs_self _
    _ = |M.det| := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow]
      simp [M]
    _ ≤ _ := by rwa [abs_of_nonneg hM.det_nonneg]

private theorem det_diff_bound {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} {L η : ℝ}
    (hL : 0 < L) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : ∀ i, A i i ≤ L) (hb : ∀ i, B i i ≤ L) (he : ∀ i j, |A i j - B i j| ≤ η) :
    |A.det-B.det| ≤ (k:ℝ)^2*η*L^(k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    let M := fun t : ℝ => (1-t) • B + t • A
    have hder (t : ℝ) : HasDerivAt (fun v => (M v).det) (((M t).adjugate*(A-B)).trace) t := by
      apply GramLogarithmicDerivative.det_hasDerivAt
      intro i j
      change HasDerivAt (fun v : ℝ => (1-v)*B i j + v*A i j) (A i j - B i j) t
      convert! (((hasDerivAt_id t).const_sub 1).mul_const (B i j)).add
        ((hasDerivAt_id t).mul_const (A i j)) using 1
      ring
    have hbound (t : ℝ) (ht : t ∈ Icc 0 1) :
        ‖((M t).adjugate*(A-B)).trace‖ ≤ ((k+1 : ℕ):ℝ)^2*η*L^k := by
      have hM : (M t).PosSemidef :=
        (hB.smul (sub_nonneg.mpr ht.2)).add (hA.smul ht.1)
      have hd (i) : M t i i ≤ L := calc
        _ = (1-t)*B i i + t*A i i := rfl
        _ ≤ (1-t)*L+t*L := add_le_add
          (mul_le_mul_of_nonneg_left (hb i) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (ha i) ht.1)
        _ = _ := by ring
      have hentry (i j : Fin (k + 1)) :
          ‖(M t).adjugate i j * (A-B) j i‖ ≤ L^k*η := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (cofactor_bound hL hM hd i j) (he j i) (abs_nonneg _) (by positivity)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      calc
        _ ≤ ∑ i : Fin (k + 1), ‖∑ j, (M t).adjugate i j * (A-B) j i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (k + 1), ∑ _j : Fin (k + 1), L^k*η :=
          Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => hentry i j)
        _ = _ := by simp; ring
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (_ : t ∈ Icc (0:ℝ) 1) => (hder t).hasDerivWithinAt) hbound (convex_Icc 0 1)
      (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    simpa [M, Real.norm_eq_abs] using h

private theorem palm_psd (n k : ℕ) (x : Fin k → ℝ) :
    (Matrix.of fun i j => palmKernel n (x i) (x j)).PosSemidef := by
  let V : Matrix (Fin n) (Fin k) ℝ := fun l i => palmFeature n l (x i)
  have hv : V.conjTranspose * V = Matrix.of fun i j => palmKernel n (x i) (x j) := by
    ext i j
    change (∑ l : Fin n, star (palmFeature n l (x i)) * palmFeature n l (x j)) = _
    simpa only [Matrix.of_apply, star_trivial] using palmFeature_gram n (x i) (x j)
  exact hv ▸ Matrix.posSemidef_conjTranspose_mul_self V

private theorem palm_diag_bound {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hn : 2 * bulkRateConstant s ≤ (n : ℝ))
    {x : ℝ} (hx : x ∈ Icc 0 s) : palmKernel n x x ≤ 3/2 := by
  obtain ⟨h2, hsz, _, he2⟩ := size_conditions hs hn
  have h := bulkKernel_error_le h2 hs hsz hx hx
  simp only [sub_self, mul_zero, Real.sinc_zero] at h
  have hsym : bulkKernel n 0 x = bulkKernel n x 0 := by simp only [bulkKernel, mul_comm]
  have h00 := bulkKernel_origin_pos (show 0 < n by omega)
  unfold palmKernel
  rw [hsym]
  exact (sub_le_self _ (div_nonneg (mul_self_nonneg _) h00.le)).trans
    (by linarith [(abs_le.mp h).2])

private theorem continuous_entries (n : ℕ) :
    (∀ {X : Type} [TopologicalSpace X] (f g : X → ℝ), Continuous f → Continuous g →
      Continuous (fun x => palmKernel n (f x) (g x))) ∧
    (∀ {X : Type} [TopologicalSpace X] (f g : X → ℝ), Continuous f → Continuous g →
      Continuous (fun x => reducedSineKernel (f x) (g x))) := by
  constructor
  · intro X _ f g hf hg
    unfold palmKernel bulkKernel feature scaledMode mode
    fun_prop
  · intro X _ f g hf hg
    unfold reducedSineKernel
    exact (Real.continuous_sinc.comp (continuous_const.mul (hf.sub hg))).sub
      ((Real.continuous_sinc.comp (continuous_const.mul hf)).mul
       (Real.continuous_sinc.comp (continuous_const.mul hg)))

private theorem moment_difference {n : ℕ} {s w : ℝ} (hs : 0 ≤ s)
    (hn : 2 * bulkRateConstant s ≤ (n : ℝ)) (hw : 0 ≤ w) (hws : w ≤ s) (k : ℕ) :
    |windowMoment n w k - palmWindowMoment 0 w k| ≤
      (k:ℝ)^2*(8*(bulkRateConstant s/(n : ℝ)))*(3/2 : ℝ)^(k-1)*w^k/(k.factorial:ℝ) := by
  let B := Set.univ.pi (fun _ : Fin k => Ioc (0:ℝ) w)
  let C := Set.univ.pi (fun _ : Fin k => Icc (0:ℝ) w)
  let A := fun x : Fin k → ℝ => Matrix.of fun i j => palmKernel n (x i) (x j)
  let D := fun x : Fin k → ℝ => Matrix.of fun i j => reducedSineKernel (x i) (x j)
  let η := 8*(bulkRateConstant s/(n : ℝ))
  let b := (k:ℝ)^2*η*(3/2 : ℝ)^(k-1)
  have hBC : B ⊆ C := fun x hx i hi => Ioc_subset_Icc_self (hx i hi)
  have hμ : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  let _ : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B, Real.volume_pi_Ioc]⟩
  have hvol : volume.real B = w^k := by
    simpa [B, Measure.real] using Real.volume_pi_Ioc_toReal
      (a := fun _ : Fin k => (0:ℝ)) (b := fun _ => w) (fun _ => hw)
  have hC : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨hfin, hsine⟩ := continuous_entries n
  have intdet (M : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ)
      (hM : ∀ i j, Continuous fun x => M x i j) :
      IntegrableOn (fun x => (M x).det) B := by
    have hm : Continuous (fun x => (M x).det) := by
      apply Continuous.matrix_det
      apply continuous_pi
      intro i
      apply continuous_pi
      exact hM i
    exact (hm.continuousOn.integrableOn_compact hC).mono_set hBC
  have hI := intdet A fun i j => hfin _ _ (continuous_apply i) (continuous_apply j)
  have hJ := intdet D fun i j => hsine _ _ (continuous_apply i) (continuous_apply j)
  have hb : ∀ᵐ x ∂(volume.restrict B), ‖(A x).det-(D x).det‖ ≤ b := by
    filter_upwards [ae_restrict_mem (μ := volume) hμ] with x hx
    have hxs (i) : x i ∈ Icc 0 s := ⟨(hx i (mem_univ i)).1.le, (hx i (mem_univ i)).2.trans hws⟩
    rw [Real.norm_eq_abs]
    apply det_diff_bound (L := 3/2) (η := η) (by norm_num)
      (palm_psd n k x) (reducedSineKernel_posSemidef x) (fun i => palm_diag_bound hs hn (hxs i))
    · intro i
      change reducedSineKernel (x i) (x i) ≤ _
      rw [reducedSineKernel_diag]
      nlinarith [sq_nonneg (Real.sinc (Real.pi*x i))]
    · exact fun i j => palmKernel_error_le hs hn (hxs i) (hxs j)
  have hi := norm_integral_le_of_norm_le_const hb
  rw [measureReal_restrict_apply_univ, hvol] at hi
  have hmoment : palmWindowMoment 0 w k = (∫ x in B, (D x).det)/(k.factorial:ℝ) := by
    simp only [palmWindowMoment, neg_zero, B, D]
  rw [hmoment]
  change |(∫ x in B, (A x).det)/(k.factorial:ℝ) - (∫ x in B, (D x).det)/(k.factorial:ℝ)| ≤ _
  rw [← sub_div, ← integral_sub hI hJ, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [Real.norm_eq_abs, b, η, mul_comm] using hi

private theorem weighted_exp_sum (L w : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ)^2*L^(k-1)*w^k/(k.factorial:ℝ)) (w*(1+L*w)*Real.exp (L*w)) := by
  let x := L*w
  have h0 : HasSum (fun k : ℕ => x^k/(k.factorial:ℝ)) (Real.exp x) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have h1 : HasSum (fun k : ℕ => (k:ℝ)*x^k/(k.factorial:ℝ)) (x*Real.exp x) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    convert! h0.mul_left x using 1
    funext k
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [show (k.factorial:ℝ) ≠ 0 by positivity, show (k:ℝ)+1 ≠ 0 by positivity]
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
    zero_div, sub_zero]
  convert! (h0.add h1).mul_left w using 1
  · funext k
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, x, mul_pow,
      pow_succ w]
    field_simp [show (k.factorial:ℝ) ≠ 0 by positivity, show (k:ℝ)+1 ≠ 0 by positivity]
    ring
  · dsimp [x]; ring

/-- A single size bound works simultaneously for every subwindow [0,w] of [0,s]. -/
theorem windowDet_error_le {n : ℕ} {s w : ℝ} (hs : 0 ≤ s)
    (hn : 2 * bulkRateConstant s ≤ (n : ℝ)) (hw : 0 ≤ w) (hws : w ≤ s) :
    ‖(1-windowGram n w).det - (palmTwoGapVoid 0 w : ℂ)‖ ≤
      8*(bulkRateConstant s/(n : ℝ))*w*(1+(3/2:ℝ)*w)*Real.exp ((3/2:ℝ)*w) := by
  let η := 8*(bulkRateConstant s/(n : ℝ))
  let f := fun k : ℕ => (((-1:ℝ)^k*windowMoment n w k : ℝ) : ℂ)
  let g := fun k : ℕ => (((-1:ℝ)^k*palmWindowMoment 0 w k : ℝ) : ℂ)
  let b := fun k : ℕ => η*((k:ℝ)^2*(3/2:ℝ)^(k-1)*w^k/(k.factorial:ℝ))
  have hb : HasSum b (η*(w*(1+(3/2:ℝ)*w)*Real.exp ((3/2:ℝ)*w))) :=
    (weighted_exp_sum (3/2) w).mul_left η
  have hdiff (k : ℕ) : ‖f k-g k‖ ≤ b k := by
    dsimp only [f, g]
    rw [← Complex.ofReal_sub, ← mul_sub, Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_eq_abs]
    exact (moment_difference hs hn hw hws k).trans_eq (by dsimp [b, η]; ring)
  have hds : Summable (fun k => f k-g k) := hb.summable.of_norm_bounded hdiff
  have hg : Summable g := by
    apply (NormedSpace.expSeries_div_hasSum_exp w).summable.of_norm_bounded
    intro k
    have hm := palmWindowMoment_bounds (a := 0) le_rfl hw k
    simpa only [g, Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_nonneg hm.1, zero_add] using hm.2
  have hf : Summable f := by simpa only [Pi.add_apply, sub_add_cancel] using hds.add hg
  rw [windowDet_eq_series, palmTwoGapVoid, Complex.ofReal_tsum]
  change ‖(∑' k, f k) - ∑' k, g k‖ ≤ _
  rw [← hf.tsum_sub hg]
  calc
    _ ≤ ∑' k, ‖f k-g k‖ := norm_tsum_le_tsum_norm hds.norm
    _ ≤ ∑' k, b k := hds.norm.tsum_le_tsum hdiff hb.summable
    _ = _ := by rw [hb.tsum_eq]; dsimp [η]; ring

/-- info: 'RiemannResearch.Analysis.GUEHermite.PalmGap.palmKernel_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms palmKernel_error_le

/-- info: 'RiemannResearch.Analysis.GUEHermite.PalmGap.windowDet_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms windowDet_error_le

end RiemannResearch.Analysis.GUEHermite.PalmGap
