import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer

/-!
# Arithmetic comparison for the unbounded prime-passage origin test

On the torus at a given cutoff the centered unmarked origin has norm at most
8 n⁵. Its individual coordinate sensitivity has the usual passage budget.
An auxiliary row exponent 9/40 leaves enough room in the verified Fourier
mode count to absorb the growing norm. This argument yields convergence of
the difference between the actual and product-Haar origin means.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open PrimeTorusHaar PrimeOrbitCosine ActualZeroOrdinate ActualInfinitePrimeTorus ActualPrimeTorusFMZ
open TensorFejer

private theorem wider_rows : ∀ᶠ T : ℝ in atTop, rows T + 1 ≤ rowCount (9/40) T := by
  let X := fun T : ℝ => Real.log (Real.log T)
  have hX : Tendsto X atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hY := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/40)).comp hX
  filter_upwards [hX.eventually_ge_atTop 1, hY.eventually_ge_atTop 2] with T hx hy
  have hp : 0 < X T := zero_lt_one.trans_le hx
  have hfl : (rows T:ℝ) ≤ (X T)^(1/5:ℝ) := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hpow : 1 ≤ (X T)^(1/5:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0:ℝ) ≤ 1/5)
  have h2 := mul_le_mul_of_nonneg_left (show 2 ≤ (X T)^(1/40:ℝ) from hy)
    (Real.rpow_nonneg hp.le (1/5:ℝ))
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (X T)^(1/5:ℝ) * (X T)^(1/40:ℝ) := by linarith only [hfl,hpow,h2]
    _ = _ := by rw [← Real.rpow_add hp]; norm_num [X]

/-- The polynomial norm cost is absorbed by the Fourier box on an
auxiliary admissible schedule. -/
theorem origin_weighted_mode_tendsto :
    Tendsto (fun T : ℝ => (rows T:ℝ)^5 * modeError (rows T) (mesh T) T) atTop (𝓝 0) := by
  have hlim := fejer_mode_count_tendsto_zero (α:=9/40) (β:=3)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [powerMesh_three] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
    unfold modeError
    positivity
  filter_upwards [wider_rows, cubic_schedule_limits.rows_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hwide hn hL
  let n := rows T
  let N := rowCount (9/40) T
  let D := dimension n (n^3)
  let E := dimension N (N^3)
  let W := 2*(cutoff n:ℝ)+1
  let V := 2*(cutoff N:ℝ)+1
  have hn1 : 1 ≤ n := hn
  have hN : n+1 ≤ N := hwide
  have hnN : n ≤ N := by omega
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hV : 1 ≤ V := by dsimp [V]; linarith [Nat.cast_nonneg (α:=ℝ) (cutoff N)]
  have hWV : W ≤ V := by
    dsimp [W,V,cutoff]
    push_cast
    gcongr <;> exact_mod_cast hnN
  have hm : 1 ≤ n^3 := by simpa using Nat.pow_le_pow_left hn1 3
  have hD : D + 2 ≤ E := calc
    _ ≤ 3*(n+1)*n^3 := by dsimp [D,dimension]; nlinarith only [hm]
    _ ≤ E := by dsimp [E,dimension]; gcongr
  have hW : (n:ℝ)^4 ≤ W := by dsimp [W,cutoff]; push_cast; linarith [pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 4]
  have hW0 : 0 ≤ W := (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 4).trans hW
  have h1 : (n:ℝ)^5 ≤ W^2 := calc
    _ ≤ (n:ℝ)^8 := pow_le_pow_right₀ hx (by decide)
    _ = ((n:ℝ)^4)^2 := by ring
    _ ≤ _ := by gcongr
  change (n:ℝ)^5 * (W^D / Real.log T) ≤ V^E / Real.log T
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hL.le
  calc
    _ ≤ W^2 * W^D := mul_le_mul_of_nonneg_right h1 (pow_nonneg
      ((pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 4).trans hW) _)
    _ = W^(D+2) := by rw [pow_add]; ring
    _ ≤ V^(D+2) := pow_le_pow_left₀ hW0 hWV _
    _ ≤ _ := pow_le_pow_right₀ hV hD

variable (K : Set (ℝ × ℝ)) [CompactSpace K] (hK : (0,0) ∈ K)

private theorem torus_origin_bound (order : RowOrder) {n : ℕ} (hn : 0<n)
    (x : Cells.PhaseTorus n (n^3)) :
    |Cells.torusField K n (n^3) order x ⟨(0,0),hK⟩| ≤ 8*(n:ℝ)^5 := by
  let m := n^3
  let X : Fin n → ℕ → ℝ := fun i r => if hr : r < 3*m then
    Real.sqrt 2 * (fourier 1 (x (Cells.cellPrimeEquiv n m order (i,⟨r,hr⟩)))).re else 0
  let O : Fin n → ℕ → ℝ := fun _ _ => 0
  have hzero : passage (Cells.row m O) 0 1 = 0 := by
    obtain ⟨s, _, hs, _⟩ := exists_max_score hn (Cells.row m O) (Cells.continuous_row m O) 0 1
    rw [hs]
    simp [score,Cells.row,O]
  have hρ := Cells.passage_cells_bound hn m X O 0 1
  rw [hzero,sub_zero] at hρ
  have hb : (∑ i : Fin n, ∑ r ∈ Finset.range (3*m), |X i r-O i r|) ≤
      2*(dimension n m:ℝ) := by
    calc
      _ ≤ ∑ i : Fin n, ∑ r ∈ Finset.range (3*m), (2:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro r hr
        rw [show O i r=0 from rfl,sub_zero,show X i r = _ from dif_pos (Finset.mem_range.mp hr),
          abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        let u := x (Cells.cellPrimeEquiv n m order (i,⟨r,Finset.mem_range.mp hr⟩))
        have hc : |(fourier 1 u).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
        exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hc).trans
          ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩)
      _ = _ := by simp [dimension]; ring
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 0<m from pow_pos hn 3)
  have hs1 : 1 ≤ Real.sqrt (m:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by simpa only [one_pow] using hm1)
  have hraw : |passage (Cells.row m X) 0 1| ≤ 2*(dimension n m : ℝ) := by
    apply hρ.trans
    apply (div_le_iff₀ (zero_lt_one.trans_le hs1)).mpr
    exact hb.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 2 * (dimension n m:ℝ)))
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hsc : (n:ℝ)^(1/6:ℝ) ≤ (n:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (1/6:ℝ) ≤ 1 by norm_num)
  have hsn : Real.sqrt (n:ℝ) ≤ n := (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,
    by nlinarith only [mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg (α:=ℝ) n)]⟩
  change |(n:ℝ)^(1/6:ℝ) * (passage (Cells.row m X) (left n 0) (right n 0) -
    2*Real.sqrt n - 2*((0:ℝ)-0)*(n:ℝ)^(1/6:ℝ))| ≤ _
  simp only [left,right,mul_zero,zero_mul,zero_add,add_zero,sub_zero, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hcen : |2*Real.sqrt (n:ℝ)| ≤ 2*n := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  calc
    _ ≤ (n:ℝ) * (2*(dimension n m:ℝ)+2*n) := mul_le_mul hsc
      ((abs_sub _ _).trans (add_le_add hraw hcen)) (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      dsimp [dimension,m]
      push_cast
      nlinarith only [pow_le_pow_right₀ hn1 (show 2 ≤ 5 by decide)]

variable [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)] [SecondCountableTopology C(K,ℝ)]

/-- Actual zero sampling and product Haar have asymptotically the same
centered unmarked origin mean. The test is unbounded on the field space. -/
theorem original_origin_haar_mean_difference_tendsto (order : RowOrder) :
    Tendsto (fun T : ℝ => (∫ g : C(K,ℝ), g ⟨(0,0),hK⟩ ∂(sampleLaw T (observation K .orbit order T) : Measure C(K,ℝ))) -
      ∫ g : C(K,ℝ), g ⟨(0,0),hK⟩ ∂(cubicHaarField K order T : Measure C(K,ℝ))) atTop (𝓝 0) := by
  let z : K := ⟨(0,0),hK⟩
  let f : C(K,ℝ) → ℝ := fun g => g z
  have hf : Continuous f := continuous_eval_const z
  obtain ⟨C,hC,hF⟩ := eventually_scaled_passage_test_bound (α:=1/5) (β:=3)
    (by norm_num) (by norm_num)
  have hz := (cubic_schedule_limits.smoothing.const_mul (12*Real.sqrt 2)).add
    (origin_weighted_mode_tendsto.const_mul (8*C))
  simp only [mul_zero,add_zero] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [hF,eventually_count_pos,cubic_schedule_limits.rows_atTop.eventually_ge_atTop 1]
    with T hT hN hn
  let n := rows T
  let m := mesh T
  let P := firstPrimes (dimension n m)
  let F := Cells.torusField K n m order
  let g := FieldLaws.fieldTest F f hf
  let M := 8*(n:ℝ)^5
  have hnorm : ‖g‖ ≤ M := (ContinuousMap.norm_le _ (by dsimp [M]; positivity)).2 fun x => by
    change ‖(F x z : ℂ)‖ ≤ M
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact torus_origin_bound K hK order hn x
  have hscale : Real.sqrt 2*(n:ℝ)^(1/6:ℝ)/Real.sqrt m ≤ passageCoordinateConstant n m := by
    unfold passageCoordinateConstant
    rw [mul_add]
    have hnon : 0 ≤ Real.sqrt 2 * (1/Real.sqrt (dimension n m)) := by positivity
    linarith only [hnon,show Real.sqrt 2*(n:ℝ)^(1/6:ℝ)/Real.sqrt m =
      Real.sqrt 2*((n:ℝ)^(1/6:ℝ)/Real.sqrt m) by ring]
  have hcoord (x y : Torus P) : ‖g x - g y‖ ≤
      ∑ p, (1*passageCoordinateConstant n m)*chord (x p-y p) := by
    change ‖(F x z : ℂ)-(F y z : ℂ)‖ ≤ _
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←Real.dist_eq,
      ←Finset.mul_sum,one_mul]
    simp_rw [chord_difference]
    apply (ContinuousMap.dist_apply_le_dist z).trans
    exact (Cells.torusField_dist_le K hn m order x y).trans
      (mul_le_mul_of_nonneg_right hscale (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  let compareAtMesh (j : ℕ) : Prop :=
    let Q := firstPrimes (dimension n j)
    ∀ A M : ℝ, 0 ≤ A → 0 ≤ M → ∀ u : C(Torus Q, ℂ), ‖u‖ ≤ M →
      (∀ x y : Torus Q, ‖u x-u y‖ ≤
        ∑ p, (A*passageCoordinateConstant n j)*chord (x p-y p)) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional Q T - haarIntegral (ι := Q)) u‖ ≤
        12*Real.sqrt 2*A*fejerError n j + M*C*modeError n j T
  have hgrowing : compareAtMesh (powerMesh 3 n) := hT
  have hcubic : compareAtMesh m := (congrArg compareAtMesh (powerMesh_three n)).mp hgrowing
  have ht := hcubic 1 M zero_le_one (by dsimp [M]; positivity) g hnorm hcoord
  change ‖(∫ g : C(K,ℝ), f g ∂(sampleLaw T (observation K .orbit order T) : Measure C(K,ℝ))) -
    ∫ g : C(K,ℝ), f g ∂(FieldLaws.haarFieldLaw F : Measure C(K,ℝ))‖ ≤ _
  rw [Real.norm_eq_abs, ←actualFieldLaw_orbit K order T,
    FieldLaws.abs_expectation_sub_eq_norm hN _ _ hf]
  change _ ≤ 12*Real.sqrt 2*fejerError n m + (8*C)*((n:ℝ)^5*modeError n m T)
  change _ ≤ 12*Real.sqrt 2*1*fejerError n m + M*C*modeError n m T at ht
  simpa only [M, mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm] using ht

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
