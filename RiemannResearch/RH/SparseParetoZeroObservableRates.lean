import RiemannResearch.RH.SparseParetoZeroLipschitz
import RiemannResearch.RH.SparseParetoOneSidedMass
import RiemannResearch.Probability.WindowPrincipalDeterminantComparison
import RiemannResearch.Probability.WindowTraceDeterminantComparison
import RiemannResearch.Analysis.SquareSummableSynthesis
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fredholm and selected-count rates on the actual zero labels

A common positive matrix bounds both coupled finite Grams. Eigenvalue
monotonicity controls their matching cost by two trace gaps. A principal
lift controls the remaining continuum modes. In particular the selected
label count uses the determinant ratio at parameters z and one.
-/

noncomputable section
open Filter Set Matrix RHLinalg MeasureTheory Zeta23
open scoped Topology BigOperators ComplexOrder ENNReal

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates

open MellinFrequency RiemannResearch.WindowComparison
open ProbabilityTheory.ContinuousProjectionDPP (windowCompression)
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.SquareSummableSynthesis (columnPair_single)

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem ordered_eigs {A B : Mat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (B - A).PosSemidef) (i : ι) :
    hA.isHermitian.eigenvalues i ≤ hB.isHermitian.eigenvalues i := by
  simpa only [← eigenvalues_eigEquiv,Equiv.apply_symm_apply] using
    hA.isHermitian.eigenvalues₀_le_of_sub_posSemidef hB.isHermitian h
      ((eigEquiv (n := ι)).symm i)

omit [DecidableEq ι] in
private theorem gram_trace (v : ι → H) :
    rtrace (Matrix.gram ℂ v) = ∑ i, ‖v i‖^2 := by
  change (Matrix.gram ℂ v).trace.re = ∑ i, ‖v i‖^2
  simp only [Matrix.trace, Matrix.diag, Matrix.gram_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm

omit [DecidableEq ι] in
private theorem rtrace_rsmul (h : ℝ) (A : Mat ι) : rtrace (h • A) = h*rtrace A := by
  simp [rtrace,Matrix.trace_smul,Complex.real_smul]

private theorem gram_sandwich (u v w : ι → H) {h B : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (he : ∀ i, u i = v i + (h : ℂ) • w i)
    (hbudget : (∑ i, ‖v i‖^2) + (∑ i, ‖w i‖^2) ≤ B) :
    let a := (Matrix.posSemidef_gram ℂ u).isHermitian.eigenvalues
    let b := (Matrix.posSemidef_gram ℂ v).isHermitian.eigenvalues
    (∑ i, |a i-b i|) ≤ 4*B*h ∧ (∑ i, max (a i) (b i)) ≤ 3*B := by
  let A := Matrix.gram ℂ u
  let V := Matrix.gram ℂ v
  let W := Matrix.gram ℂ w
  let D := Matrix.gram ℂ (fun i => v i - w i)
  let C := A + h • D
  have hA := Matrix.posSemidef_gram ℂ u
  have hV := Matrix.posSemidef_gram ℂ v
  have hW := Matrix.posSemidef_gram ℂ w
  have hCD : (C-A).PosSemidef := by
    change (A+h • D-A).PosSemidef
    simpa only [add_sub_cancel_left] using (Matrix.posSemidef_gram ℂ (fun i => v i-w i)).smul hh
  have hC : C.PosSemidef := hA.add ((Matrix.posSemidef_gram ℂ (fun i => v i-w i)).smul hh)
  have hCV : C - V = h • V + (h+h^2) • W := by
    ext i j
    simp only [C,A,V,W,D,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.gram_apply,he,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.real_smul,
      Complex.ofReal_add,Complex.ofReal_pow]
    ring
  have hDomV : (C-V).PosSemidef := by
    rw [hCV]
    exact (hV.smul hh).add (hW.smul (by positivity))
  let a := hA.isHermitian.eigenvalues
  let b := hV.isHermitian.eigenvalues
  let c := hC.isHermitian.eigenvalues
  have ac := ordered_eigs hA hC hCD
  have bc := ordered_eigs hV hC hDomV
  have gap : (∑ i, |a i-b i|) ≤ rtrace (C-A) + rtrace (C-V) := by
    calc
      _ ≤ ∑ i, ((c i-a i)+(c i-b i)) := Finset.sum_le_sum fun i _ =>
        abs_le.mpr ⟨by dsimp [a,b,c]; linarith [bc i],by dsimp [a,b,c]; linarith [ac i]⟩
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
        simp [c,a,b,A,V,← rtrace_eq_sum_eigenvalues,rtrace,Matrix.trace_sub]
  have mx : (∑ i, max (a i) (b i)) ≤ rtrace C := by
    rw [rtrace_eq_sum_eigenvalues hC.isHermitian]
    exact Finset.sum_le_sum fun i _ => max_le (ac i) (bc i)
  have tv0 : 0 ≤ rtrace V := by rw [gram_trace]; positivity
  have tw0 : 0 ≤ rtrace W := by rw [gram_trace]; positivity
  have htr : rtrace V + rtrace W ≤ B := by simpa only [V,W,gram_trace] using hbudget
  have hD : rtrace D ≤ 2*(rtrace V+rtrace W) := by
    simp only [D,V,W,gram_trace]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hstep := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v i) (w i)) 2
    nlinarith [sq_nonneg (‖v i‖-‖w i‖)]
  have hCA : rtrace (C-A) = h*rtrace D := by
    change rtrace (A+h • D-A) = _
    rw [add_sub_cancel_left,rtrace_rsmul]
  have hCB : rtrace (C-V) = h*rtrace V+(h+h^2)*rtrace W := by
    rw [hCV]
    have hadd (X Y : Mat ι) : rtrace (X+Y) = rtrace X + rtrace Y := by
      simp [rtrace,Matrix.trace_add]
    rw [hadd,rtrace_rsmul,rtrace_rsmul]
  have hpower : h^2 ≤ h := by nlinarith [mul_nonneg hh (sub_nonneg.mpr hh1)]
  have hdelta : rtrace (C-V) ≤ 2*h*B := by
    rw [hCB]
    nlinarith [mul_le_mul_of_nonneg_right hpower tw0,
      mul_le_mul_of_nonneg_left htr hh, mul_nonneg hh tv0]
  constructor
  · change (∑ i, |a i-b i|) ≤ _
    rw [hCA] at gap
    nlinarith [mul_le_mul_of_nonneg_left hD hh,mul_le_mul_of_nonneg_left htr hh]
  · change (∑ i, max (a i) (b i)) ≤ _
    have he' : rtrace (C-V) = rtrace C - rtrace V := by simp [rtrace,Matrix.trace_sub]
    have hB : 0 ≤ B := (add_nonneg tv0 tw0).trans htr
    rw [he'] at hdelta
    linarith [mul_le_mul_of_nonneg_right hh1 hB]

private def Q (r : ℕ) := windowCompression frequencyMeasure (features r) unitBand

private theorem Qgram (r : ℕ) : Q r = Matrix.gram ℂ (fun i : Fin r => column unitBand i.val) := by
  ext i j
  rw [Matrix.gram_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [column_ae unitBand i.val,column_ae unitBand j.val] with t hi hj
  rw [hi,hj]
  simp [features,RCLike.inner_apply,mul_comm]

private theorem Qpos (r : ℕ) : (Q r).PosSemidef := by
  rw [Qgram]
  exact Matrix.posSemidef_gram ℂ _

private theorem pulledGram {T : ℝ} (q : Quantile T) (r : ℕ) :
    occurrenceGram r T 1 = Matrix.gram ℂ (fun i : Fin r => pulled q i.val) := by
  ext i j
  have h := sampled_entry q r i j
  rw [columnPair_single,sampled_apply,if_pos i.isLt,sampled_apply,if_pos j.isLt] at h
  exact h.symm

private theorem sampled_diff_sq {T : ℝ} (q : Quantile T) (r : ℕ) :
    (∑ i : Fin r, ‖pulled q i.val - column unitBand i.val‖^2) = ‖sampled q r-standard r‖^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖pulled q k-column unitBand k‖^2) r,
    RiemannResearch.Analysis.SquareSummableSynthesis.norm_sq]
  have ht : (∑' k, ‖(sampled q r-standard r) k‖^2) =
      ∑ k ∈ Finset.range r, ‖(sampled q r-standard r) k‖^2 := by
    apply tsum_eq_sum
    intro k hk
    have hkr : ¬ k < r := mt Finset.mem_range.mpr hk
    simp [lp.coeFn_sub,sampled_apply,standard_apply,hkr]
  rw [ht]
  apply Finset.sum_congr rfl
  intro k hk
  simp [lp.coeFn_sub,sampled_apply,standard_apply,Finset.mem_range.mp hk]

private theorem normalized_factorization {A : Mat ι} (hA : A.PosSemidef) (z : ℂ) :
    (1+z • A).det/(1+(1 : ℂ) • A).det = ∏ i, selFactor z (hA.isHermitian.eigenvalues i) := by
  simp only [selFactor,linFactor,Finset.prod_div_distrib,
    hA.isHermitian.det_one_add_smul_eq_prod_complex]

/-- A finite rank estimate driven by displacement h and the actual Lipschitz
modulus. All spectra here are the eigenvalues of explicit finite matrices. -/
theorem coupled_prefix_observables {T h L : ℝ} (q : Quantile T) (r : ℕ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 0 ≤ L) (hlip : PrefixModulus L)
    (hdisp : ∀ t ∈ unitBand, |q.Q t - t| ≤ h) (z : ℂ) :
    let M := ‖allColumns‖^2 + L^2
    ‖occurrenceDet r T z 1 - prefixPolynomial unitBand z r‖ ≤
        ‖z‖*Real.exp (‖z‖*(3*M))*(4*M*h) ∧
      (‖z‖ ≤ 1 → ‖subsetCountPGF r T z -
        prefixPolynomial unitBand z r / prefixPolynomial unitBand 1 r‖ ≤ ‖z-1‖*(4*M*h)) := by
  let u := fun i : Fin r => pulled q i.val
  let v := fun i : Fin r => column unitBand i.val
  let w := fun i : Fin r => ((h:ℂ)⁻¹) • (u i-v i)
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he (i : Fin r) : u i = v i + (h:ℂ) • w i := by simp [w,smul_smul,hn]
  have hw (i : Fin r) : ‖w i‖^2 = (h^2)⁻¹ * ‖u i-v i‖^2 := by
    simp [w,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,mul_pow]
  have hsumW : (∑ i, ‖w i‖^2) ≤ L^2 := by
    simp_rw [hw]
    rw [← Finset.mul_sum,show (∑ i, ‖u i-v i‖^2) = ‖sampled q r-standard r‖^2 from sampled_diff_sq q r]
    have hc := pow_le_pow_left₀ (norm_nonneg _) (sampled_cost q r hL hh.le hlip hdisp) 2
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (h^2)⁻¹)).trans_eq ?_
    rw [mul_pow]
    field_simp
  have hsumV : (∑ i, ‖v i‖^2) ≤ ‖allColumns‖^2 := by
    simp only [v,column_sq,Fin.sum_univ_eq_sum_range,allColumns_sq]
    exact (mass_summable unitWindow_subset_box).sum_le_tsum _ (fun k _ => mass_nonneg _ k)
  have hpair := gram_sandwich u v w hh.le hh1 he (add_le_add hsumV hsumW)
  let hA := Matrix.posSemidef_gram ℂ u
  let hV := Matrix.posSemidef_gram ℂ v
  have H := finite_spectral_factors _ _ hA.eigenvalues_nonneg hV.eigenvalues_nonneg hpair.1 hpair.2 z
  have hdet (x : ℂ) : occurrenceDet r T x 1 = ∏ i, linFactor x (hA.isHermitian.eigenvalues i) := by
    rw [occurrenceDet,pulledGram q r]
    exact hA.isHermitian.det_one_add_smul_eq_prod_complex x
  have hpre (x : ℂ) : prefixPolynomial unitBand x r = ∏ i, linFactor x (hV.isHermitian.eigenvalues i) := by
    rw [← det_eq_prefixPolynomial]
    change (1+x • Q r).det = _
    rw [Qgram]
    exact hV.isHermitian.det_one_add_smul_eq_prod_complex x
  constructor
  · simpa only [hdet,hpre] using H.1
  · intro hz
    rw [subsetCountPGF_eq,hdet,hdet,hpre,hpre]
    simpa only [selFactor,Finset.prod_div_distrib] using H.2 hz

/-- The normalized continuum PGF costs at most the omitted mass times
the distance from z to one. The probabilities are lambda/(1+lambda). -/
theorem selection_prefix_tail (r : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖prefixPolynomial unitBand z r / prefixPolynomial unitBand 1 r -
      localFredholm unitBand z / localFredholm unitBand 1‖ ≤ ‖z-1‖*tailMass r := by
  have hfinite (m : ℕ) :
      ‖prefixPolynomial unitBand z r / prefixPolynomial unitBand 1 r -
        prefixPolynomial unitBand z (m+r) / prefixPolynomial unitBand 1 (m+r)‖ ≤
      ‖z-1‖*tailMass r := by
    let e : Fin r ↪ Fin (m+r) :=
      ⟨fun j => ⟨j.val,by have := j.isLt; omega⟩,
        fun _ _ h => Fin.ext (congrArg (fun x : Fin (m+r) => x.val) h)⟩
    have he : (Q (m+r)).submatrix e e = Q r := rfl
    obtain ⟨C,hC,hDQ,htr,hpoly⟩ := principal_lift (Qpos (m+r)) e
    rw [he] at htr hpoly
    let hQ := Qpos (m+r)
    let a := hC.isHermitian.eigenvalues
    let b := hQ.isHermitian.eigenvalues
    have hab : ∀ i, a i ≤ b i := ordered_eigs hC hQ hDQ
    have ht : rtrace (Q (m+r))-rtrace (Q r) = ∑ j ∈ Finset.range m, mass unitBand (j+r) := by
      simp only [Q,windowCompression_rtrace_eq_prefixMass]
      rw [Nat.add_comm m r,Finset.sum_range_add,add_sub_cancel_left]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
    have hg : (∑ i, |a i-b i|) ≤ tailMass r := by
      calc
        _ = ∑ i, (b i-a i) := Finset.sum_congr rfl fun i _ => by rw [abs_of_nonpos (sub_nonpos.mpr (hab i))]; ring
        _ = rtrace (Q (m+r)-C) := by
          rw [Finset.sum_sub_distrib]
          dsimp only [a,b]
          rw [← rtrace_eq_sum_eigenvalues,← rtrace_eq_sum_eigenvalues]
          simp [rtrace,Matrix.trace_sub]
        _ = _ := htr
        _ = _ := ht
        _ ≤ _ := ((summable_nat_add_iff r).2 (mass_summable unitWindow_subset_box)).sum_le_tsum _
          (fun j _ => mass_nonneg _ _)
    have H := (finite_spectral_factors a b hC.eigenvalues_nonneg hQ.eigenvalues_nonneg
      hg (le_rfl : (∑ i, max (a i) (b i)) ≤ _) z).2 hz
    have hp (n : ℕ) (w : ℂ) : prefixPolynomial unitBand w n = (1+w • Q n).det :=
      (det_eq_prefixPolynomial _ _ _).symm
    rw [hp,hp,hp,hp,← hpoly z,← hpoly 1,normalized_factorization hC,normalized_factorization hQ]
    exact H
  have hs : Tendsto (fun m : ℕ => m+r) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    omega
  have hF : localFredholm unitBand 1 ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le one_le_positive_fredholm)
  have hlim := ((prefixPolynomial_tendsto unitWindow_subset_box z).comp hs).div
    ((prefixPolynomial_tendsto unitWindow_subset_box 1).comp hs) hF
  apply le_of_tendsto (tendsto_const_nhds.sub hlim).norm
  exact Eventually.of_forall hfinite

/-- Uniform finite-height determinant and selected-count bounds. Constants
are independent of rank, height, and the complex determinant argument. -/
theorem actual_occurrence_observable_rates :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ z : ℂ,
      ‖occurrenceDet r T z 1 - localFredholm unitBand z‖ ≤
        ‖z‖ * Real.exp (‖z‖*M) * (C/Real.log T + tailMass r) ∧
      (‖z‖ ≤ 1 → ‖subsetCountPGF r T z - localFredholm unitBand z /
        localFredholm unitBand 1‖ ≤ ‖z-1‖ * (C/Real.log T + tailMass r)) := by
  obtain ⟨L,hL,hlip⟩ := exists_prefixModulus
  obtain ⟨K,hK,hD⟩ := actual_discrepancy_rate
  let B := ‖allColumns‖^2+L^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := 1+4*B*K
  let M := 1+3*B
  have hC : 0 < C := by dsimp [C]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨C,M,hC,hM,?_⟩
  filter_upwards [hD,Real.tendsto_log_atTop.eventually_ge_atTop K,
    eventually_gt_atTop (1:ℝ),eventually_count_pos] with T H hlog ht hn
  intro r hr z
  let h := K/Real.log T
  have hT := zero_lt_one.trans ht
  have hpos := Real.log_pos ht
  have hh : 0 < h := div_pos hK hpos
  have hh1 : h ≤ 1 := (div_le_one hpos).mpr hlog
  obtain ⟨E,hE,he⟩ := H
  let q := Classical.choice (quantile_exists hT hn)
  have hhQ : ∀ t ∈ unitBand, |q.Q t-t| ≤ h :=
    fun t ht' => (displacement q hT hn hE t ht').trans he
  have hpre := coupled_prefix_observables q r hh hh1 hL hlip hhQ z
  have hcoef : 4*B*h ≤ C/Real.log T := by
    change 4*B*(K/Real.log T) ≤ (1+4*B*K)/Real.log T
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hmaj : ‖allColumns‖^2 ≤ M := by dsimp [M,B]; nlinarith [sq_nonneg ‖allColumns‖,sq_nonneg L]
  have h3 : 3*B ≤ M := by dsimp [M]; linarith
  have hpowE := fun {x : ℝ} (hx : x ≤ M) => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (norm_nonneg z))) (norm_nonneg z)
  constructor
  · have htau : (∑' i, mass unitBand i) = ‖allColumns‖^2 := allColumns_sq.symm
    have htail := localFredholm_error_mass (N:=r) unitWindow_subset_box z
    rw [norm_sub_rev,htau] at htail
    have H := norm_add_le
      (occurrenceDet r T z 1 - prefixPolynomial unitBand z r)
      (prefixPolynomial unitBand z r - localFredholm unitBand z)
    rw [sub_add_sub_cancel] at H
    apply H.trans
    rw [mul_add]
    refine add_le_add (hpre.1.trans (mul_le_mul (hpowE h3) hcoef
      (by positivity : 0 ≤ 4*B*h) (by positivity))) (htail.trans ?_)
    exact mul_le_mul_of_nonneg_right (hpowE hmaj) (tsum_nonneg fun i => mass_nonneg _ _)
  · intro hz
    let p := prefixPolynomial unitBand z r / prefixPolynomial unitBand 1 r
    let F := localFredholm unitBand z / localFredholm unitBand 1
    have htri := norm_add_le (subsetCountPGF r T z-p) (p-F)
    rw [sub_add_sub_cancel] at htri
    refine htri.trans ?_
    rw [mul_add]
    exact add_le_add ((hpre.2 hz).trans (mul_le_mul_of_nonneg_left hcoef (norm_nonneg _)))
      (selection_prefix_tail r z hz)

/-- For the observables a rank with 2^r at least log T is sufficient.
The padded column-Gram schedule has a squared logarithm at this step. -/
theorem actual_occurrence_observables_balanced :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℕ, 1 ≤ r →
      Real.log T ≤ (2:ℝ)^r → ∀ z : ℂ,
      ‖occurrenceDet r T z 1 - localFredholm unitBand z‖ ≤
        ‖z‖ * Real.exp (‖z‖*M) * (C/Real.log T) ∧
      (‖z‖ ≤ 1 → ‖subsetCountPGF r T z - localFredholm unitBand z /
        localFredholm unitBand 1‖ ≤ ‖z-1‖ * (C/Real.log T)) := by
  obtain ⟨C,M,hC,hM,H⟩ := actual_occurrence_observable_rates
  refine ⟨C+1,M,by positivity,hM,?_⟩
  filter_upwards [H,eventually_gt_atTop (1:ℝ)] with T ht hT
  intro r hr hrank z
  have hp := Real.log_pos hT
  have htail := one_sided_tail hr
  rw [one_div,inv_pow,← one_div] at htail
  have hd : tailMass r ≤ 1/Real.log T :=
    htail.trans (div_le_div_of_nonneg_left (by norm_num) hp hrank)
  have he : C/Real.log T + tailMass r ≤ (C+1)/Real.log T := by
    rw [add_div]
    exact add_le_add le_rfl hd
  exact ⟨(ht r hr z).1.trans (mul_le_mul_of_nonneg_left he (by positivity)),
    fun hz => ((ht r hr z).2 hz).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))⟩

/-- Signed parity and the empty selected subset. Each estimate uses its
own unit-disc constant. -/
theorem actual_parity_empty_rates :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℕ, 1 ≤ r →
      ‖subsetCountPGF r T (-1) - localFredholm unitBand (-1)/localFredholm unitBand 1‖ ≤
          2*(C/Real.log T + tailMass r) ∧
      ‖((occurrenceSubsetLaw r T ∅).toReal : ℂ) - (localFredholm unitBand 1)⁻¹‖ ≤
          C/Real.log T + tailMass r := by
  obtain ⟨C,_,hC,_,h⟩ := actual_occurrence_observable_rates
  have hr : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hF : localFredholm unitBand 0 = 1 := tendsto_nhds_unique
    (occurrenceDet_tendsto_fredholm hr 0) (by simpa [occurrenceDet] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1)))
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T H
  intro r hr'
  have he : (-1:ℂ)-1 = -2 := by ring
  constructor
  · simpa [he,show ‖(2:ℂ)‖ = 2 by norm_num] using (H r hr' (-1)).2 (by simp)
  · simpa [selection_zero,hF,one_div] using (H r hr' 0).2 (by simp)

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature.Rates
