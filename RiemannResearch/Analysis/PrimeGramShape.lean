import RiemannResearch.Analysis.PrimeGramPhaseDeterminant
import RiemannResearch.Analysis.PrimeGramSharp

/-! # Explicit quadratic shape estimate for arbitrary shrinking prime clusters -/
noncomputable section
open Finset Matrix Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

def momentTable (k : ℕ) (T : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun i j ↦ moment T (i.val+j.val) / ((i.val.factorial:ℝ)*j.val.factorial)

/-- The signed CDF controls every moment with the same error as the CDF itself. -/
theorem moment_one_sided_cdf {T E : ℝ} (ht : 1 < T)
    (hb : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ v-cdf T v ∧ v-cdf T v ≤ E) (j : ℕ) :
    |moment T j - 1 / ((j:ℝ)+1)| ≤ E := by
  cases j with
  | zero =>
    have hm := hb 1 ⟨zero_le_one,le_rfl⟩
    rw [cdf_one ht] at hm
    simpa only [Nat.cast_zero,zero_add,div_one,abs_of_nonpos (by linarith : moment T 0 - 1 ≤ 0)] using
      (show |moment T 0-1| ≤ E by rw [abs_of_nonpos (by linarith)]; linarith)
  | succ k =>
    have cast_succ : ((k+1:ℕ):ℝ)+1=(k:ℝ)+2 := by push_cast; ring
    rw [cast_succ]
    let d := fun v : ℝ ↦ ((k + 1:ℕ):ℝ) * v ^ k
    have hd : Continuous d := by dsimp [d]; fun_prop
    have hid : IntervalIntegrable (fun v : ℝ ↦ v * d v) volume 0 1 :=
      (continuous_id.mul hd).intervalIntegrable _ _
    have hF : IntervalIntegrable (fun v ↦ cdf T v * d v) volume 0 1 :=
      ((monotone_cdf ht).intervalIntegrable (μ := volume) (a := 0) (b := 1)).mul_continuousOn hd.continuousOn
    have hD : IntervalIntegrable (fun v ↦ (cdf T v - v) * d v) volume 0 1 := by
      simpa only [sub_mul] using hF.sub hid
    have hu : (∫ v in (0:ℝ)..1, d v) = 1 := by
      unfold d
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      simp [show (k:ℝ) + 1 ≠ 0 by positivity]
    have hmu : (∫ v in (0:ℝ)..1, v * d v) = ((k:ℝ) + 1) / ((k:ℝ) + 2) := by
      have he (v : ℝ) : v * d v = ((k:ℝ) + 1) * v ^ (k + 1) := by
        simp only [d, Nat.cast_add, Nat.cast_one, pow_succ]; ring
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      simp
      <;> ring
    have upper : (∫ v in (0:ℝ)..1, (cdf T v-v)*d v) ≤ 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_nonpos measurableSet_Ioc
      intro v hv
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hb v ⟨hv.1.le,hv.2⟩).1]) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv.1.le _))
    have lower : -E ≤ ∫ v in (0:ℝ)..1, (cdf T v-v)*d v := by
      calc
        -E = ∫ v in (0:ℝ)..1, (-E)*d v := by rw [intervalIntegral.integral_const_mul,hu,mul_one]
        _ ≤ _ := by
          apply intervalIntegral.integral_mono_on zero_le_one ((continuous_const.mul hd).intervalIntegrable _ _) hD
          intro v hv
          exact mul_le_mul_of_nonneg_right (by linarith [(hb v hv).2]) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv.1 _))
    have hm := hb 1 ⟨zero_le_one, le_rfl⟩
    rw [cdf_one ht] at hm
    have hsplit : (∫ v in (0:ℝ)..1, (cdf T v - v) * d v) =
        (∫ v in (0:ℝ)..1, cdf T v * d v) - ((k:ℝ) + 1) / ((k:ℝ) + 2) := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub hF hid, hmu]
    have he : moment T (k + 1) - 1 / ((k:ℝ) + 2) =
        (moment T 0 - 1) - ∫ v in (0:ℝ)..1, (cdf T v - v) * d v := by
      rw [hsplit, moment_succ_identity ht]
      change moment T 0 - (∫ v in (0:ℝ)..1, cdf T v * d v) - _ = _
      field_simp [show (k:ℝ) + 2 ≠ 0 by positivity] <;> ring
    rw [he]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem integralGram_entry_phase {k : ℕ} {T h : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (hh : 0 ≤ h) (hu : ∀ i < k, |u i| ≤ h) (i j : Fin k) :
    PhaseBound (integralGram k T u i j) (momentTable k T i j) (4*Real.pi*h) := by
  classical
  let z := fun (j : Fin k) (n : ℕ) ↦ volterra (2*Real.pi) (nodePrefix u j.val) (u j.val) (freq T n)
  let m := fun (j : Fin k) (n : ℕ) ↦ (freq T n)^j.val/(j.val.factorial:ℝ)
  have hrow (l : Fin k) (n : ℕ) (hn : n ∈ rows T) :
      PhaseBound (z l n) (m l n) (2*Real.pi*h) := by
    have hx := row_frequency_bounds ht hn
    have hpre : ∀ t ∈ nodePrefix u l.val, |t| ≤ h := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨i,hi,rfl⟩
      exact hu i ((List.mem_range.mp hi).trans l.isLt)
    have hpos : 0 ≤ 2*Real.pi*h := by positivity
    have h := volterra_phaseBound hh (2*Real.pi) (nodePrefix u l.val) (u l.val) hpre (hu _ l.isLt) hx.1
    simp only [abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),nodePrefix,List.length_map,List.length_range] at h
    exact h.radius_mono (mul_nonneg hpos hx.1) (by simpa using mul_le_mul_of_nonneg_left hx.2 hpos)
  have hp (n : ℕ) (hn : n ∈ rows T) :
      PhaseBound ((weight T n:ℂ)*(star (z i n)*z j n)) (weight T n*(m i n*m j n)) (4*Real.pi*h) := by
    have h := ((hrow i n hn).conj.mul (hrow j n hn) (by positivity) (by positivity)).weight (row_weight_nonneg ht n)
    convert h using 1 <;> ring
  have H := phaseBound_sum (rows T) hp
  have hz : integralGram k T u i j = ∑ n ∈ rows T, (weight T n:ℂ)*(star (z i n)*z j n) := by
    change (∑ n : Fin (⌊T⌋₊+1), ((integralRows k T u).conjTranspose*rowWeights T) i n *
      integralRows k T u n j) = _
    simp only [rowWeights,Matrix.mul_diagonal,Matrix.conjTranspose_apply,integralRows,Matrix.of_apply]
    change (∑ n : Fin (⌊T⌋₊+1), star (z i n)*(weight T n:ℂ)*z j n) = _
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ star (z i n)*(weight T n:ℂ)*z j n) (⌊T⌋₊+1)]
    apply Finset.sum_congr rfl
    intro n _; ring
  have hm : momentTable k T i j = ∑ n ∈ rows T, weight T n*(m i n*m j n) := by
    simp only [momentTable,Matrix.of_apply,moment,Finset.sum_div,pow_add]
    apply Finset.sum_congr rfl
    intro n _
    simp [m]
    <;> ring
  rw [hz,hm]
  exact H

private theorem moment_unit {T : ℝ} (ht : 1 < T) (r : ℕ) : moment T r ∈ Set.Icc (0:ℝ) 1 := by
  have hm := (prime_cdf_one_sided ht 1 ⟨zero_le_one,le_rfl⟩).1
  rw [cdf_one ht] at hm
  unfold moment at *
  simp only [pow_zero,mul_one] at hm
  constructor
  · exact Finset.sum_nonneg fun n hn ↦ mul_nonneg (row_weight_nonneg ht n)
      (pow_nonneg (row_frequency_bounds ht hn).1 _)
  · apply le_trans (Finset.sum_le_sum ?_) (sub_nonneg.mp hm)
    intro n hn
    exact mul_le_of_le_one_right (row_weight_nonneg ht n)
      (pow_le_one₀ (row_frequency_bounds ht hn).1 (row_frequency_bounds ht hn).2)

theorem integralGram_quadratic_shape {k : ℕ} {T h : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (hh : 0 ≤ h) (hu : ∀ i < k, |u i| ≤ h) :
    |(integralGram k T u).det.re-(momentTable k T).det| ≤ k.factorial*((k*4*Real.pi*h)^2/2) := by
  have hM (i j : Fin k) : momentTable k T i j ≤ 1 := by
    have hi : 1 ≤ (i.val.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i.val
    have hj : 1 ≤ (j.val.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j.val
    apply (div_le_one (by positivity)).mpr
    exact (moment_unit ht _).2.trans (one_le_mul_of_one_le_of_one_le hi hj)
  have H := phaseBound_det _ _ (by positivity : 0 ≤ 4*Real.pi*h) zero_le_one (integralGram_entry_phase ht u hh hu) hM
  exact H.trans_eq (by ring)
/-- The entrywise moment discrepancy transfers to the real determinant. -/
theorem det_error_of_entry_errors {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) {E : ℝ}
    (ha : ∀ i j, |A i j| ≤ 1) (hb : ∀ i j, |B i j| ≤ 1)
    (hd : ∀ i j, |A i j-B i j| ≤ E) :
    |A.det-B.det| ≤ k.factorial*(k*E) := by
  classical
  have hprod (σ : Equiv.Perm (Fin k)) :
      |(∏ i, A (σ i) i)-(∏ i, B (σ i) i)| ≤ k*E := by
    have H := product_change Finset.univ (fun i ↦ A (σ i) i) (fun i ↦ B (σ i) i)
      (fun i ↦ ha _ _) (fun i ↦ hb _ _)
    exact H.trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin k ↦ E) (fun i _ ↦ hd (σ i) i))
  rw [Matrix.det_apply,Matrix.det_apply,← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin k), k*E := by
      apply Finset.sum_le_sum
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
      · simpa [h] using hprod σ
      · simpa [h,neg_sub_neg,neg_add_eq_sub,abs_sub_comm] using hprod σ
    _ = _ := by simp [Fintype.card_perm]

def hilbertTable (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun i j ↦ 1 / (((i.val:ℝ)+j.val+1)*i.val.factorial*j.val.factorial)

theorem momentTable_det_error {k : ℕ} {T : ℝ} (ht : 1 < T) :
    |(momentTable k T).det-(hilbertTable k).det| ≤ k.factorial*(k*(2/Real.log T)) := by
  have hf (i : Fin k) : 1 ≤ (i.val.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i.val
  have hfactor (i j : Fin k) := one_le_mul_of_one_le_of_one_le (hf i) (hf j)
  have hm (i j : Fin k) := moment_unit ht (i.val+j.val)
  have he (i j : Fin k) := moment_one_sided_cdf ht (prime_cdf_one_sided ht) (i.val+j.val)
  apply det_error_of_entry_errors
  · intro i j
    change |moment T (i.val+j.val)/((i.val.factorial:ℝ)*j.val.factorial)| ≤ 1
    rw [abs_of_nonneg (div_nonneg (hm i j).1 (by positivity))]
    exact (div_le_one (by positivity)).mpr ((hm i j).2.trans (hfactor i j))
  · intro i j
    change |1 / (((i.val:ℝ)+j.val+1)*i.val.factorial*j.val.factorial)| ≤ 1
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_one (by positivity)).mpr
    apply one_le_mul_of_one_le_of_one_le _ (hf j)
    apply one_le_mul_of_one_le_of_one_le _ (hf i)
    linarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
  · intro i j
    have hp : 0 < (i.val.factorial:ℝ)*j.val.factorial := by positivity
    have h₁ : (0:ℝ) ≤ 2/Real.log T := div_nonneg (by norm_num) (Real.log_pos ht).le
    have hh := he i j
    push_cast at hh
    have id : momentTable k T i j - hilbertTable k i j =
        (moment T (i.val+j.val)-1/((i.val:ℝ)+j.val+1))/((i.val.factorial:ℝ)*j.val.factorial) := by
      simp only [momentTable,hilbertTable,Matrix.of_apply]
      field_simp <;> ring
    rw [id,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (hh.trans (by simpa using mul_le_mul_of_nonneg_left (hfactor i j) h₁))

theorem cluster_shape_frequency_error {k : ℕ} {T h : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (hh : 0 ≤ h) (hu : ∀ i < k, |u i| ≤ h) :
    |(integralGram k T u).det.re-(hilbertTable k).det| ≤
      k.factorial * ((k*4*Real.pi*h)^2/2 + k*(2/Real.log T)) := by
  have H := abs_sub_le (integralGram k T u).det.re (momentTable k T).det (hilbertTable k).det
  exact H.trans ((add_le_add (integralGram_quadratic_shape ht u hh hu)
    (momentTable_det_error ht)).trans_eq (by ring))

/-- Strip the factorials from the integral columns; this retains the precise
coefficient in the finite-rank error rather than bounding each factorial by one. -/
def factorialScale (k : ℕ) : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun j ↦ (j.val.factorial:ℂ)
def scaledIntegralGram (k : ℕ) (T : ℝ) (u : ℕ → ℝ) :=
  factorialScale k * integralGram k T u * factorialScale k
def squaredInverseFactorials (k : ℕ) : ℝ := (∏ j : Fin k, 1/(j.val.factorial:ℝ))^2
def phaseScale (k : ℕ) : ℝ := (∏ j : Fin k, (2*Real.pi)^j.val)^2*squaredInverseFactorials k

theorem scaledIntegralGram_entry_phase {k : ℕ} {T h : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (hh : 0 ≤ h) (hu : ∀ i < k, |u i| ≤ h) (i j : Fin k) :
    PhaseBound (scaledIntegralGram k T u i j) (moment T (i.val+j.val)) (4*Real.pi*h) := by
  have H := (integralGram_entry_phase ht u hh hu i j).weight
    (show 0 ≤ (i.val.factorial:ℝ)*j.val.factorial by positivity)
  convert H using 1
  · simp only [scaledIntegralGram,factorialScale,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  · simp [momentTable,mul_div_cancel₀,mul_comm,Nat.factorial_ne_zero]

theorem scaledIntegralGram_det_bound {k : ℕ} {T h : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (hh : 0 ≤ h) (hu : ∀ i < k, |u i| ≤ h) :
    |(scaledIntegralGram k T u).det.re-(hilbertMoment 1 k).det| ≤
      k.factorial*(k*(2/Real.log T)+(k*4*Real.pi*h)^2/2) := by
  let H : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ moment T (i.val+j.val)
  have hz := phaseBound_det (scaledIntegralGram k T u) H (by positivity : 0 ≤ 4*Real.pi*h)
    zero_le_one (scaledIntegralGram_entry_phase ht u hh hu) (fun i j ↦ (moment_unit ht _).2)
  have hf : |H.det-(hilbertMoment 1 k).det| ≤ k.factorial*(k*(2/Real.log T)) := by
    apply det_error_of_entry_errors
    · intro i j; simpa [H,abs_of_nonneg (moment_unit ht _).1] using (moment_unit ht (i.val+j.val)).2
    · intro i j
      simp only [hilbertMoment,Matrix.of_apply]
      rw [abs_of_nonneg (by positivity)]
      apply (div_le_one (by positivity)).mpr
      linarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
    · intro i j
      simpa [H,hilbertMoment,Nat.cast_add,add_comm,add_left_comm,add_assoc] using
        moment_one_sided_cdf ht (prime_cdf_one_sided ht) (i.val+j.val)
  exact (abs_sub_le _ H.det _).trans ((add_le_add hz hf).trans_eq (by ring))

theorem scaledIntegralGram_factor (k : ℕ) (T : ℝ) (u : ℕ → ℝ) :
    (primeGram T (fun j : Fin k ↦ u j.val)).det =
      ((phaseScale k*(vandermondeFactor (fun j : Fin k ↦ u j.val))^2:ℝ):ℂ) * (scaledIntegralGram k T u).det := by
  rw [primeGram_integral_factor,scaledIntegralGram,Matrix.det_mul,Matrix.det_mul,factorialScale,Matrix.det_diagonal]
  have hn : (∏ j : Fin k, (j.val.factorial:ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ by exact_mod_cast Nat.factorial_ne_zero j.val
  simp only [phaseScale,squaredInverseFactorials,Finset.prod_div_distrib,Finset.prod_const_one]
  push_cast
  field_simp <;> ring

theorem physical_cluster_error {k : ℕ} {T h : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (hh : 0 ≤ h) (hu : ∀ i < k, |u i| ≤ h) :
    let Δ := vandermondeFactor (fun j : Fin k ↦ u j.val)
    |(primeGram T (fun j : Fin k ↦ u j.val)).det.re-confluentCoefficient k*Δ^2| ≤
      phaseScale k*Δ^2*k.factorial * (k*(2/Real.log T)+(k*4*Real.pi*h)^2/2) := by
  dsimp only
  let Δ := vandermondeFactor (fun j : Fin k ↦ u j.val)
  have h₀ : 0 ≤ phaseScale k*Δ^2 := by unfold phaseScale squaredInverseFactorials; positivity
  have hx := scaledIntegralGram_det_bound ht u hh hu
  rw [scaledIntegralGram_factor]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change |phaseScale k*Δ^2*(scaledIntegralGram k T u).det.re - confluentCoefficient k*Δ^2| ≤ _
  rw [show confluentCoefficient k*Δ^2=phaseScale k*Δ^2*(hilbertMoment 1 k).det by
    unfold confluentCoefficient phaseScale squaredInverseFactorials; ring,← mul_sub,abs_mul,abs_of_nonneg h₀]
  exact (mul_le_mul_of_nonneg_left hx h₀).trans_eq (by ring)

/-- In diameter form common drift disappears and there is no spacing condition. -/
theorem physical_cluster_diameter {k : ℕ} {T d : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (a : ℝ) (hd : 0 ≤ d) (hu : ∀ i < k, u i ∈ Set.Icc a (a+d)) :
    let Δ := vandermondeFactor (fun j : Fin k ↦ u j.val)
    |(primeGram T (fun j : Fin k ↦ u j.val)).det.re-confluentCoefficient k*Δ^2| ≤
      phaseScale k*Δ^2*k.factorial * (k*(2/Real.log T)+2*Real.pi^2*k^2*d^2) := by
  let v := fun i ↦ u i-(a+d/2)
  have hv : ∀ i < k, |v i| ≤ d/2 := by
    intro i hi
    dsimp only [v]
    exact abs_le.mpr ⟨by linarith [(hu i hi).1], by linarith [(hu i hi).2]⟩
  have he : (fun j : Fin k ↦ (a+d/2)+v j.val) = fun j ↦ u j.val := by
    funext j; dsimp [v]; ring
  have hG := primeGram_translate T (a+d/2) (fun j : Fin k ↦ v j.val)
  have hV := vandermonde_translate (a+d/2) (fun j : Fin k ↦ v j.val)
  rw [he] at hG hV
  dsimp only
  rw [hG,hV]
  exact (physical_cluster_error ht v (by positivity) hv).trans_eq (by ring)

/-- A finite, spacing-independent threshold: within this diameter bound the
only singular prime Grams come from coincident nodes. -/
theorem physical_cluster_pos_iff {k : ℕ} {T d : ℝ} (ht : 1 < T) (u : ℕ → ℝ)
    (a : ℝ) (hd : 0 ≤ d) (hu : ∀ i < k, u i ∈ Icc a (a+d))
    (hsmall : phaseScale k * k.factorial * (k*(2/Real.log T)+2*Real.pi^2*k^2*d^2)
      < confluentCoefficient k) :
    0 < (primeGram T (fun j : Fin k ↦ u j.val)).det.re ↔
      Function.Injective (fun j : Fin k ↦ u j.val) := by
  let x := fun j : Fin k ↦ u j.val
  let D := (primeGram T x).det.re
  let Δ := vandermondeFactor x
  let E := phaseScale k*k.factorial*(k*(2/Real.log T)+2*Real.pi^2*k^2*d^2)
  have H : |D-confluentCoefficient k*Δ^2| ≤ E*Δ^2 := by
    have hb := physical_cluster_diameter ht u a hd hu
    exact hb.trans_eq (by dsimp [E,Δ,x]; ring)
  have he : Δ ≠ 0 ↔ Function.Injective x := by
    rw [show Δ=(Matrix.vandermonde x).det from (Matrix.det_vandermonde _).symm]
    exact Matrix.det_vandermonde_ne_zero_iff
  constructor
  · intro h
    apply he.mp
    intro hz
    simp [hz] at H
    exact h.ne' H
  · intro h
    have hΔ := sq_pos_of_ne_zero (he.mpr h)
    have hs := mul_lt_mul_of_pos_right (show E < confluentCoefficient k from hsmall) hΔ
    have hl := (abs_le.mp H).1
    change 0 < D
    linarith

theorem primeGram_det_im_zero {k : ℕ} (T : ℝ) (u : Fin k → ℝ) :
    (primeGram T u).det.im = 0 := by
  have hW : (rowWeights T).conjTranspose = rowWeights T := by
    simp [rowWeights,Matrix.diagonal_conjTranspose, Complex.star_def]
  have hH : (primeGram T u).conjTranspose = primeGram T u := by
    rw [primeGram_matrix]
    simp [Matrix.conjTranspose_mul,hW,Matrix.mul_assoc]
  have hdet := congrArg Matrix.det hH
  rw [Matrix.det_conjTranspose] at hdet
  have him := congrArg Complex.im hdet
  simp [Complex.star_def] at him
  linarith

end RiemannResearch.Analysis.PrimeGramCurvature
