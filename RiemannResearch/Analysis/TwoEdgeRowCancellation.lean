import RiemannResearch.Analysis.EulerTwoEdgeRowContour
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by parts for the two prime-row edges

The right vertical side and the reversed upper half-side share the corner
at `2 + H * I`. Applying the fundamental theorem of calculus to the
imaginary part of a primitive cancels that corner before any estimation.
For the exact ξ logarithmic derivative the other two endpoint terms also
vanish by symmetry. This leaves a signed integral of its derivative.
-/

noncomputable section
open Complex Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus
open Zeta23.XiPrime (xi xi_analyticAt xi_ne_zero_of_re_pos)
open Zeta23.XiPrime.ZeroFree (logDeriv_xi_conj logDeriv_xi_one_sub)

private theorem rowRight_interval {H : ℝ} (hH : 0 ≤ H) {F : ℂ → ℂ}
    (hc : ContinuousOn F (xiTwoEdgeSet H)) :
    IntervalIntegrable (fun t => (F (xiRightEdge t)).re) volume 0 H := by
  apply ContinuousOn.intervalIntegrable_of_Icc hH
  apply Complex.continuous_re.comp_continuousOn
  apply hc.comp (show Continuous xiRightEdge by unfold xiRightEdge; fun_prop).continuousOn
  exact fun t ht => Or.inl ⟨t,ht,rfl⟩

private theorem rowTop_interval {H : ℝ} {F : ℂ → ℂ}
    (hc : ContinuousOn F (xiTwoEdgeSet H)) :
    IntervalIntegrable (fun σ => (F (xiUpperEdge H σ)).im) volume (1/2 : ℝ) 2 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (1/2:ℝ) ≤ 2)
  apply Complex.continuous_im.comp_continuousOn
  apply hc.comp (show Continuous (xiUpperEdge H) by unfold xiUpperEdge; fun_prop).continuousOn
  exact fun σ hσ => Or.inr ⟨σ,hσ,rfl⟩

/-- A complex primitive is only needed along the two integration segments.
The upper-right corner drops out of their signed difference exactly. -/
theorem twoEdgeReading_primitive {H : ℝ} (hH : 0 ≤ H) {P F : ℂ → ℂ}
    (hd : ∀ s ∈ xiTwoEdgeSet H, HasDerivAt P (F s) s)
    (hc : ContinuousOn F (xiTwoEdgeSet H)) :
    twoEdgeReading F H = ((P (xiUpperEdge H (1/2))).im - (P 2).im) / Real.pi := by
  have hv : (∫ t in (0:ℝ)..H, (F (xiRightEdge t)).re) =
      (P (xiRightEdge H)).im - (P (xiRightEdge 0)).im := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (rowRight_interval hH hc)
    intro t ht
    rw [uIcc_of_le hH] at ht
    have he : HasDerivAt (fun z : ℂ => 2 + z * I) I (t:ℂ) := by
      simpa using ((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (2:ℂ)
    have hp : HasDerivAt (fun u : ℝ => P (xiRightEdge u)) (F (xiRightEdge t) * I) t :=
      ((hd _ (Or.inl ⟨t,ht,rfl⟩)).comp (t:ℂ) he).comp_ofReal
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hp
    change HasDerivAt (fun u : ℝ => (P (xiRightEdge u)).im) (F (xiRightEdge t) * I).im t at hi
    simpa using hi
  have ht : (∫ σ in (1/2:ℝ)..2, (F (xiUpperEdge H σ)).im) =
      (P (xiUpperEdge H 2)).im - (P (xiUpperEdge H (1/2))).im := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ : ℝ => (P (xiUpperEdge H σ)).im) ?_ (rowTop_interval hc)
    intro σ hσ
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hσ
    have he : HasDerivAt (fun z : ℂ => z + (H:ℂ) * I) 1 (σ:ℂ) :=
      (hasDerivAt_id' (σ:ℂ)).add_const _
    have hp : HasDerivAt (fun u : ℝ => P (xiUpperEdge H u)) (F (xiUpperEdge H σ) * 1) σ :=
      ((hd _ (Or.inr ⟨σ,hσ,rfl⟩)).comp (σ:ℂ) he).comp_ofReal
    rw [mul_one] at hp
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hp
  change ((∫ t in (0:ℝ)..H, (F (xiRightEdge t)).re) -
    (∫ σ in (1/2:ℝ)..2, (F (xiUpperEdge H σ)).im)) / Real.pi = _
  rw [hv,ht]
  simp only [xiUpperEdge,xiRightEdge,ofReal_zero,zero_mul,add_zero,ofReal_ofNat]
  ring

private theorem twoEdgeReading_add_on {H : ℝ} (hH : 0 ≤ H) {F G : ℂ → ℂ}
    (hF : ContinuousOn F (xiTwoEdgeSet H)) (hG : ContinuousOn G (xiTwoEdgeSet H)) :
    twoEdgeReading (fun s => F s + G s) H = twoEdgeReading F H + twoEdgeReading G H := by
  unfold twoEdgeReading
  simp only [Complex.add_re,Complex.add_im]
  have hA := intervalIntegral.integral_add (rowRight_interval hH hF) (rowRight_interval hH hG)
  have hB := intervalIntegral.integral_add (rowTop_interval hF) (rowTop_interval hG)
  simp only [xiRightEdge] at hA
  simp only [xiUpperEdge] at hB
  rw [hA,hB]
  ring

/-- The odd primitive of the row's entire cosh kernel. -/
def xiRowPrimitive (m j : ℕ) (s : ℂ) : ℂ :=
  (∑ r ∈ Finset.range m, Complex.sinh ((s - 1/2) * (logCell m j (m+r) : ℂ)) /
    (logCell m j (m+r) : ℂ)) / (m : ℂ)

theorem hasDerivAt_xiRowPrimitive (m j : ℕ) (s : ℂ) :
    HasDerivAt (xiRowPrimitive m j) (xiRowKernel m j s) s := by
  unfold xiRowPrimitive xiRowKernel
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro r _
  let l : ℂ := (logCell m j (m+r) : ℂ)
  have hlpos : 0 < logCell m j (m+r) := by
    unfold logCell
    apply Real.log_pos
    exact_mod_cast (orderedPrime _).property.one_lt
  have hl : l ≠ 0 := by
    dsimp [l]
    exact_mod_cast hlpos.ne'
  have hd : HasDerivAt (fun z : ℂ => (z-1/2)*l) l s := by
    simpa using ((hasDerivAt_id' s).sub_const (1/2:ℂ)).mul_const l
  have he := ((Complex.hasDerivAt_sinh _).comp s hd).div_const l
  simpa only [Function.comp_apply,mul_div_cancel_right₀ _ hl] using he

private theorem xiRowPrimitive_conj (m j : ℕ) (s : ℂ) :
    xiRowPrimitive m j (conj s) = conj (xiRowPrimitive m j s) := by
  simp only [xiRowPrimitive,map_div₀,map_natCast,map_sum,← Complex.sinh_conj,map_mul,map_sub,
    map_one,map_ofNat,Complex.conj_ofReal]

private theorem xiRowPrimitive_one_sub (m j : ℕ) (s : ℂ) :
    xiRowPrimitive m j (1 - s) = -xiRowPrimitive m j s := by
  simp only [xiRowPrimitive,show 1-s-1/2 = -(s-1/2) by ring,neg_mul,Complex.sinh_neg,
    neg_div,Finset.sum_neg_distrib]

private theorem row_edge_logDeriv_analytic {H : ℝ} (hH : RegularRowHeight H)
    {s : ℂ} (hs : s ∈ xiTwoEdgeSet H) : AnalyticAt ℂ (logDeriv xi) s := by
  obtain ⟨hre,h1,hz⟩ := regular_xiTwoEdgeSet hH s hs
  have hn := xi_ne_zero_of_re_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hre) h1 hz
  exact (xi_analyticAt s).deriv.div (xi_analyticAt s) hn

/-- Both remaining endpoint products have zero imaginary part for the exact ξ integrand. -/
theorem row_primitive_endpoint_im (m j : ℕ) (H : ℝ) :
    (xiRowPrimitive m j (xiUpperEdge H (1/2)) * logDeriv xi (xiUpperEdge H (1/2))).im = 0 ∧
    (xiRowPrimitive m j 2 * logDeriv xi 2).im = 0 := by
  let P (s : ℂ) := xiRowPrimitive m j s * logDeriv xi s
  have hc (s : ℂ) : P (conj s) = conj (P s) := by
    simp only [P,xiRowPrimitive_conj,logDeriv_xi_conj,map_mul]
  have he (s : ℂ) : P (1-s) = P s := by
    simp only [P,xiRowPrimitive_one_sub,logDeriv_xi_one_sub,neg_mul_neg]
  have him {z : ℂ} (hz : P z = conj (P z)) : (P z).im = 0 := by
    have hi := congrArg Complex.im hz
    rw [Complex.conj_im] at hi
    linarith
  constructor
  · apply him
    rw [← hc]
    have hs : conj (xiUpperEdge H (1/2)) = 1 - xiUpperEdge H (1/2) := by
      apply Complex.ext <;> norm_num [xiUpperEdge,Complex.mul_re,Complex.mul_im]
    rw [hs,he]
  · have hz : conj (2 : ℂ) = 2 := by
      simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (2 : ℝ)
    have h2 := hc (2 : ℂ)
    rw [hz] at h2
    exact him (z := 2) h2

/-- The full two-endpoint integration-by-parts identity, before using
any reflection property of the logarithmic derivative. -/
theorem xiRowKernel_twoEdge_parts {H : ℝ} (hH : 0 ≤ H) (m j : ℕ) {g : ℂ → ℂ}
    (hg : ∀ s ∈ xiTwoEdgeSet H, AnalyticAt ℂ g s) :
    twoEdgeReading (fun s => xiRowKernel m j s * g s) H =
      ((xiRowPrimitive m j (xiUpperEdge H (1/2)) * g (xiUpperEdge H (1/2))).im -
        (xiRowPrimitive m j 2 * g 2).im) / Real.pi -
      twoEdgeReading (fun s => xiRowPrimitive m j s * deriv g s) H := by
  let F (s : ℂ) := xiRowKernel m j s * g s
  let G (s : ℂ) := xiRowPrimitive m j s * deriv g s
  have hF : ContinuousOn F (xiTwoEdgeSet H) := fun s hs =>
    ((xiRowKernel_differentiable _ _ s).continuousAt.mul (hg s hs).continuousAt).continuousWithinAt
  have hG : ContinuousOn G (xiTwoEdgeSet H) := fun s hs =>
    ((hasDerivAt_xiRowPrimitive _ _ s).continuousAt.mul
      (hg s hs).deriv.continuousAt).continuousWithinAt
  have hd (s : ℂ) (hs : s ∈ xiTwoEdgeSet H) :
      HasDerivAt (fun w => xiRowPrimitive m j w * g w) (F s + G s) s :=
    (hasDerivAt_xiRowPrimitive _ _ s).mul (hg s hs).differentiableAt.hasDerivAt
  have he := twoEdgeReading_primitive hH hd (hF.add hG)
  rw [twoEdgeReading_add_on hH hF hG] at he
  exact eq_sub_of_add_eq he

/-- The remaining signed two-edge integral after one integration by parts. -/
def xiRowDerivativeReading (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  twoEdgeReading (fun s => xiRowPrimitive (n^3) j s * deriv (logDeriv xi) s) H

/-- The common corner cancels. The bottom endpoint and the endpoint on
the critical line contribute zero imaginary part by conjugation and reflection. -/
theorem reflectedXiRowContour_eq_neg_derivativeReading {H : ℝ} (hH : RegularRowHeight H)
    {n : ℕ} (j : Fin n) :
    reflectedXiRowContour H n j = -xiRowDerivativeReading H n j := by
  obtain ⟨ht,hb⟩ := row_primitive_endpoint_im (n^3) j H
  unfold reflectedXiRowContour xiRowDerivativeReading
  rw [xiRowKernel_twoEdge_parts (zero_le_one.trans hH.1) (n^3) j
    (fun _ hs => row_edge_logDeriv_analytic hH hs),ht,hb,sub_self,zero_div,zero_sub]

/-- The finite Euler reading inherits the exact cancellation with a row-uniform
error tending to zero at each fixed regular height. -/
theorem eulerRow_add_derivativeReading_error {H : ℝ} (hH : RegularRowHeight H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      |eulerTwoEdgeRowContour H n j + xiRowDerivativeReading H n j| ≤ C * eulerRowRate n := by
  obtain ⟨C,hC,he⟩ := eulerTwoEdgeRowContour_error hH
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with n hn j
  simpa only [reflectedXiRowContour_eq_neg_derivativeReading hH j,sub_neg_eq_add] using hn j

/-- An actual unconditional upper bound for the Euler rows in the certified
zero window. The threshold for the rows may depend on the height and tolerance. -/
theorem eventually_eulerRow_lt_count_through_1007_div_50 {H ε : ℝ} (hH : RegularRowHeight H)
    (hwindow : H ≤ 1007 / 50) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, eulerTwoEdgeRowContour H n j < (Ncount 0 H : ℝ) + ε := by
  filter_upwards [eventually_eulerTwoEdgeRowContour_error_lt hH hε] with n hn j
  have hu := reflectedPrimeRowContourOne_le_count_through_1007_div_50 hwindow j
  rw [reflectedPrimeRowContour_eq_trace (by norm_num : (0:ℝ) < 1)
      ActualZeroReciprocalConstant.cutoff_one_empty,
      ← reflectedXiRowContour_eq_trace (zero_le_one.trans hH.1) hH.2] at hu
  linarith [(abs_lt.mp (hn j)).2]

/-- A concrete nonempty rational prefix. No regularity or criticality assumption
is needed at height 15. -/
theorem eventually_eulerRow_lt_one_at_fifteen {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, eulerTwoEdgeRowContour 15 n j < 1 + ε := by
  have h15 : RegularRowHeight 15 := by
    refine ⟨by norm_num, ?_⟩
    intro ρ hz he
    have hm : ρ ∈ ActualZeroOrdinate.cutoff 15 :=
      ActualZeroOrdinate.mem_cutoff.mpr ⟨hz,by rw [he]; norm_num,he.le⟩
    have hh := (XiEvenGridZeroWindow.first_ordinate_bracket hm).2
    rw [he] at hh
    norm_num at hh
  simpa only [XiFirstOrdinateCertificate.count_through_fifteen_eq_one,Nat.cast_one] using
    eventually_eulerRow_lt_count_through_1007_div_50 h15 (by norm_num) hε

/-- In a simultaneously aligned row one may retain the whole
multiplicity-weighted prefix in the estimate for the derivative reading. -/
theorem eventually_derivativeReading_le_neg_prefix {H : ℝ} (hH : RegularRowHeight H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ j : Fin n,
      xiRowDerivativeReading H n j ≤ -ActualZeroOrdinate.realSum H
        (fun ρ => Real.exp (|ρ.re - 1/2| * (lastLog n - C)) / 4) := by
  obtain ⟨C,hC,hrow⟩ := simultaneousPrefixRow H
  refine ⟨C,hC,?_⟩
  filter_upwards [hrow] with n ha
  obtain ⟨j,hj⟩ := ha
  refine ⟨j,?_⟩
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hl := reflectedPrimeRowTrace_lower_sum_of_aligned (H := H) (L := lastLog n - C) j
    (fun r hr => ⟨(sub_le_sub_right (lastLog_le_omitted hn) C).trans (hj r hr).1, (hj r hr).2⟩)
  rw [← reflectedXiRowContour_eq_trace (zero_le_one.trans hH.1) hH.2,
    reflectedXiRowContour_eq_neg_derivativeReading hH j] at hl
  linarith

/-- A zero off the critical line in the fixed prefix forces the remaining
signed derivative integral below every fixed threshold in some row of every
sufficiently large array. -/
theorem eventually_derivativeReading_lt_of_offline {H : ℝ} (hH : RegularRowHeight H)
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) (hoff : ρ.re ≠ 1 / 2) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin n, xiRowDerivativeReading H n j < B := by
  have hn : ¬ FixedCofinalRowBound (reflectedXiRowContour H) := by
    intro hb
    exact hoff ((fixedReflectedXiRowContour_iff_critical (zero_le_one.trans hH.1) hH.2).mp hb ρ hρ)
  unfold FixedCofinalRowBound at hn
  push Not at hn
  obtain ⟨N,hN⟩ := hn (-B)
  filter_upwards [eventually_ge_atTop N] with n hn'
  obtain ⟨j,hj⟩ := hN n hn'
  rw [reflectedXiRowContour_eq_neg_derivativeReading hH j] at hj
  exact ⟨j,by linarith⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.twoEdgeReading_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoEdgeReading_primitive

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.reflectedXiRowContour_eq_neg_derivativeReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflectedXiRowContour_eq_neg_derivativeReading

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eventually_eulerRow_lt_count_through_1007_div_50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_eulerRow_lt_count_through_1007_div_50

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eventually_derivativeReading_le_neg_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_derivativeReading_le_neg_prefix

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
