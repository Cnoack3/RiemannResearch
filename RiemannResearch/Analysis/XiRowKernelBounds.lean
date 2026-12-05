import RiemannResearch.Analysis.ReflectedXiRowContour
import RiemannResearch.Analysis.FiniteReflectedPrimeRowContour

/-!
# The row kernel and the error on the two surviving contour edges

On the right half of the strip the complex cosh kernel at a prime p
has norm at most exp((Re s − 1/2) log p). Every central prime in
the row is at most the last prime Q in the array. A pointwise
logarithmic derivative error of size C Q^(−Re s) log(2Q) therefore
costs at most C log(2Q)/√Q after multiplying by the kernel, with
a common bound for all rows. Integrating on the two segments gives
the length factor (H + 3/2)/π. The coefficient may depend on H.
These estimates concern the difference of the two signed contour
readings. An upper bound on either reading remains a separate question.

The kernel and the signs follow ReflectedXiRowContour. The prime
convention follows ReflectedPassageGrowth, with Q the last included
prime and n³ the number of central primes in each row.
-/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators Topology Interval
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus

def xiRightEdge (t : ℝ) : ℂ := 2 + t * I

def xiUpperEdge (H σ : ℝ) : ℂ := σ + H * I

def xiTwoEdgeSet (H : ℝ) : Set ℂ :=
  xiRightEdge '' Icc 0 H ∪ xiUpperEdge H '' Icc (1/2) 2

private theorem continuous_xiRightEdge : Continuous xiRightEdge := by unfold xiRightEdge; fun_prop

private theorem continuous_xiUpperEdge (H : ℝ) : Continuous (xiUpperEdge H) := by unfold xiUpperEdge; fun_prop

theorem isCompact_xiTwoEdgeSet (H : ℝ) : IsCompact (xiTwoEdgeSet H) :=
  (isCompact_Icc.image continuous_xiRightEdge).union (isCompact_Icc.image (continuous_xiUpperEdge H))

theorem xiTwoEdgeSet_re {H : ℝ} {s : ℂ} (hs : s ∈ xiTwoEdgeSet H) : (1/2 : ℝ) ≤ s.re := by
  rcases hs with ⟨t,_,rfl⟩ | ⟨σ,hσ,rfl⟩
  · norm_num [xiRightEdge]
  · simpa [xiUpperEdge] using hσ.1

private theorem norm_cosh_half_plane {z : ℂ} (hz : 0 ≤ z.re) : ‖Complex.cosh z‖ ≤ Real.exp z.re := by
  rw [Complex.cosh,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at h
  have hu : Real.exp (-z.re) ≤ Real.exp z.re := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Uniform across every row of the array. -/
theorem norm_xiRowKernel_le {n : ℕ} (j : Fin n) {s : ℂ} (hs : (1/2 : ℝ) ≤ s.re) :
    ‖xiRowKernel (n^3) j s‖ ≤ Real.exp ((s.re-1/2) * lastLog n) := by
  let f := fun r : ℕ => (s-1/2) * (logCell (n^3) j (n^3+r) : ℂ)
  let B := Real.exp ((s.re-1/2) * lastLog n)
  have hc (r : ℕ) (hr : r < n^3) : ‖Complex.cosh (f r)‖ ≤ B := by
    have he : (f r).re = (s.re-1/2) * logCell (n^3) j (n^3+r) := by simp [f,Complex.mul_re]
    have hl : 0 ≤ logCell (n^3) j (n^3+r) := by
      unfold logCell
      apply Real.log_nonneg
      exact_mod_cast (orderedPrime _).property.one_lt.le
    apply (norm_cosh_half_plane (z := f r) (by rw [he]; exact mul_nonneg (sub_nonneg.mpr hs) hl)).trans
    apply Real.exp_le_exp.mpr
    rw [he]
    exact mul_le_mul_of_nonneg_left (row_le_lastLog j (by omega)) (sub_nonneg.mpr hs)
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  rw [xiRowKernel,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (show (0:ℝ) < (n^3:ℕ) by positivity)).mpr
  calc
    _ ≤ ∑ r ∈ Finset.range (n^3), ‖Complex.cosh (f r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (n^3), B := Finset.sum_le_sum fun r hr => hc r (Finset.mem_range.mp hr)
    _ = _ := by simp [B,mul_comm]

private theorem interval_abs_error {a b E : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, |f x - g x| ≤ E) :
    |(∫ t in a..b, f t) - (∫ t in a..b, g t)| ≤ E * (b-a) := by
  rw [← intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable_of_Icc hab hf)
    (ContinuousOn.intervalIntegrable_of_Icc hab hg)]
  have hi : ‖∫ t in a..b, f t - g t‖ ≤ E * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Real.norm_eq_abs]
    apply h
    rw [← uIcc_of_le hab]
    exact uIoc_subset_uIcc hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using hi

/-- A uniform error in the complex integrand survives the two real
integrals with the sum of their segment lengths, divided by π. -/
theorem abs_twoEdgeReading_sub_le {H E : ℝ} (hH : 0 ≤ H) {F G : ℂ → ℂ}
    (hF : ContinuousOn F (xiTwoEdgeSet H)) (hG : ContinuousOn G (xiTwoEdgeSet H))
    (he : ∀ s ∈ xiTwoEdgeSet H, ‖F s - G s‖ ≤ E) :
    |twoEdgeReading F H - twoEdgeReading G H| ≤ ((H+3/2)/Real.pi) * E := by
  let A (P : ℂ → ℂ) := ∫ t in (0:ℝ)..H, (P (xiRightEdge t)).re
  let B (P : ℂ → ℂ) := ∫ σ in (1/2:ℝ)..2, (P (xiUpperEdge H σ)).im
  have hR : MapsTo xiRightEdge (Icc 0 H) (xiTwoEdgeSet H) := fun t ht => Or.inl ⟨t,ht,rfl⟩
  have hT : MapsTo (xiUpperEdge H) (Icc (1/2) 2) (xiTwoEdgeSet H) := fun σ hσ => Or.inr ⟨σ,hσ,rfl⟩
  have hcA {P : ℂ → ℂ} (hp : ContinuousOn P (xiTwoEdgeSet H)) :
      ContinuousOn (fun t => (P (xiRightEdge t)).re) (Icc 0 H) :=
    Complex.continuous_re.comp_continuousOn (hp.comp continuous_xiRightEdge.continuousOn hR)
  have hcB {P : ℂ → ℂ} (hp : ContinuousOn P (xiTwoEdgeSet H)) :
      ContinuousOn (fun σ => (P (xiUpperEdge H σ)).im) (Icc (1/2) 2) :=
    Complex.continuous_im.comp_continuousOn (hp.comp (continuous_xiUpperEdge H).continuousOn hT)
  have ha : |A F - A G| ≤ E * (H-0) := interval_abs_error hH (hcA hF) (hcA hG) (by
    intro t ht
    exact (Complex.abs_re_le_norm (F (xiRightEdge t) - G (xiRightEdge t))).trans (he _ (hR ht)))
  have hb : |B F - B G| ≤ E * (2-1/2) := interval_abs_error (by norm_num) (hcB hF) (hcB hG) (by
    intro σ hσ
    exact (Complex.abs_im_le_norm (F (xiUpperEdge H σ) - G (xiUpperEdge H σ))).trans (he _ (hT hσ)))
  have hab : |(A F - B F) - (A G - B G)| ≤ (H+3/2)*E := by
    rw [abs_le] at ha hb ⊢
    constructor <;> nlinarith only [ha.1,ha.2,hb.1,hb.2]
  change |(A F - B F)/Real.pi - (A G - B G)/Real.pi| ≤ _
  rw [← sub_div,abs_div,abs_of_pos Real.pi_pos,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hab Real.pi_pos.le

/-- Common scale of the fixed-height error with Q equal to the last prime. -/
def eulerRowRate (n : ℕ) : ℝ := Real.exp (-(lastLog n / 2)) * Real.log (2 * (lastRowPrime n : ℝ))

theorem eulerRowRate_eq (n : ℕ) :
    eulerRowRate n = Real.log (2 * (lastRowPrime n:ℝ)) / Real.sqrt (lastRowPrime n) := by
  have hq : (0:ℝ) < lastRowPrime n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (lastRowPrime_ge_two n))
  rw [eulerRowRate,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hq,log_lastRowPrime,Real.exp_neg]
  rw [show lastLog n * (1 / 2) = lastLog n / 2 by ring]
  ring

theorem eulerRowRate_tendsto_zero : Tendsto eulerRowRate atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n => lastLog n / 2) atTop atTop :=
    lastLog_tendsto_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hhalf
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hhalf
  have h := (h0.const_mul (Real.log 2)).add (h1.const_mul 2)
  convert h using 1
  · funext n
    have hq : (0:ℝ) < lastRowPrime n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (lastRowPrime_ge_two n))
    change eulerRowRate n = Real.log 2 * ((lastLog n / 2)^0 * Real.exp (-(lastLog n / 2))) +
      2 * ((lastLog n / 2)^1 * Real.exp (-(lastLog n / 2)))
    rw [eulerRowRate,Real.log_mul (by norm_num) hq.ne',log_lastRowPrime]
    ring
  · simp

/-- The exponent of the prime in the kernel cancels the varying
power in the pointwise error. -/
theorem weighted_twoEdgeReading_error {H C : ℝ} (hH : 0 ≤ H) {n : ℕ} (j : Fin n)
    {F G : ℂ → ℂ} (hF : ContinuousOn F (xiTwoEdgeSet H)) (hG : ContinuousOn G (xiTwoEdgeSet H))
    (he : ∀ s ∈ xiTwoEdgeSet H, ‖F s - G s‖ ≤
      C * Real.exp (-s.re * lastLog n) * Real.log (2 * (lastRowPrime n:ℝ))) :
    |twoEdgeReading (fun s => xiRowKernel (n^3) j s * F s) H -
      twoEdgeReading (fun s => xiRowKernel (n^3) j s * G s) H| ≤
      (((H+3/2)/Real.pi)*C) * eulerRowRate n := by
  have hk : ContinuousOn (xiRowKernel (n^3) j) (xiTwoEdgeSet H) :=
    (xiRowKernel_differentiable _ _).continuous.continuousOn
  rw [mul_assoc]
  apply abs_twoEdgeReading_sub_le hH (hk.mul hF) (hk.mul hG)
  intro s hs
  let x := (s.re-1/2) * lastLog n
  let y := -s.re * lastLog n
  let q := Real.log (2 * (lastRowPrime n:ℝ))
  have hxy : x+y = -(lastLog n/2) := by dsimp [x,y]; ring
  change ‖xiRowKernel (n^3) j s * F s - xiRowKernel (n^3) j s * G s‖ ≤ _
  rw [← mul_sub,norm_mul]
  calc
    _ ≤ Real.exp x * (C * Real.exp y * q) :=
      mul_le_mul (norm_xiRowKernel_le j (xiTwoEdgeSet_re hs)) (he s hs) (norm_nonneg _) (Real.exp_pos _).le
    _ = C * ((Real.exp x * Real.exp y) * q) := by ring
    _ = _ := by rw [← Real.exp_add,hxy]; rfl

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
