import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.VerticalWindowShells
import RiemannResearch.Analysis.ZeroCountReciprocalSquareTail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FunProp

/-!
# Explicit transfer from a simple prefix and the Bellotti–Wong count

Two external inputs remain explicit. Platt and Trudgian, Bull. Lond.
Math. Soc. 53 (2021), DOI 10.1112/blms.12460, report simplicity up to
3·10^12. The error for the counting function is the second estimate of
Bellotti and Wong, arXiv:2412.15470v2, Theorem 1.1. Here it is needed
only above that height. A jump estimate preserves the contribution of
one copy at each distinct zero, even in the unverified tail.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CompanionEndpoint
open ActualZeroOrdinate SquarefreeXiCompanion VerticalWindows

def countError (t : ℝ) :=
  0.112 * Real.log t + 0.12567 * Real.log (Real.log t) + 3.77417

def BellottiWongInput : Prop :=
  ∀ t : ℝ, 3000000000000 ≤ t →
    |(Ncount 0 t : ℝ) - tailCountMain t| ≤ countError t

private theorem log_start {t : ℝ} (ht : 3000000000000 ≤ t) : 20 ≤ Real.log t := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ 40)
    ((by norm_num : (2:ℝ) ^ 40 ≤ 3000000000000).trans ht)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Real.log_two_gt_d9]

private theorem count_control (bw : BellottiWongInput)
    (t : ℝ) (ht : 3000000000000 ≤ t) :
    |(Ncount 0 t : ℝ) - tailCountMain t| ≤ Real.log t := by
  have hl := log_start ht
  have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log t)
  apply (bw t ht).trans
  unfold countError
  linarith

/-- Take the left limit of the lower count estimate. At the zero itself
the full multiplicity is included in the upper estimate. -/
theorem count_jump (bw : BellottiWongInput) {z : ℂ} (hz : IsNontrivialZero z)
    (hy : 3000000000000 < z.im) : (zeroMult z : ℝ) ≤ 2 * countError z.im := by
  classical
  have hp : 0 < z.im := by linarith
  have hl : 0 < Real.log z.im := Real.log_pos (by linarith)
  have hlim : ContinuousAt (fun t => tailCountMain t - countError t) z.im := by
    unfold tailCountMain countError
    fun_prop (disch := positivity)
  have hleft : tailCountMain z.im - countError z.im ≤
      (Ncount 0 z.im : ℝ) - zeroMult z := by
    apply le_of_tendsto (hlim.continuousWithinAt (s := Set.Iio z.im))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds hy)] with t hty ht
    change t < z.im at hty
    change 3000000000000 < t at ht
    have hcount : zeroMult z ≤ Ncount t z.im := by
      rw [Ncount, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite t z.im)]
      have hm : z ∈ (zerosIn_finite t z.im).toFinset :=
        (zerosIn_finite t z.im).mem_toFinset.mpr ⟨hz,hty,le_rfl⟩
      exact Finset.single_le_sum (f := zeroMult) (fun _ _ => Nat.zero_le _) hm
    have hn : Ncount 0 t + zeroMult z ≤ Ncount 0 z.im := by
      rw [Ncount_add (a:=0) (b:=t) (c:=z.im) (by linarith) hty.le]
      exact Nat.add_le_add_left hcount _
    have hn' : (Ncount 0 t : ℝ) + zeroMult z ≤ (Ncount 0 z.im : ℝ) := by exact_mod_cast hn
    linarith only [hn',(abs_le.mp (bw t ht.le)).1]
  linarith only [hleft,(abs_le.mp (bw _ hy.le)).2]

/-- Rational upper tangent after raising to a small power. -/
private theorem log_tangent {x : ℝ} (hx : 0 < x) (k n : ℕ) :
    k * Real.log x ≤ n * Real.log 2 + (x ^ k / 2 ^ n - 1) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x ^ k / 2 ^ n)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  linarith

private theorem error_bound {t : ℝ} (ht : 3000000000000 < t) :
    countError t ≤ 0.112 * Real.log t +
      0.12567 * (5 * Real.log 2 + (Real.log t / 32 - 1)) + 3.77417 := by
  have h := log_tangent (Real.log_pos (by linarith : 1 < t)) 1 5
  norm_num at h
  unfold countError
  linarith

theorem mult_fourteen (bw : BellottiWongInput) {z : ℂ} (hz : IsNontrivialZero z)
    (hy : 3000000000000 < z.im) (hu : z.im ≤ 6000000000000) :
    zeroMult z ≤ 14 := by
  have h := log_tangent (by norm_num : (0:ℝ) < 6000000000000) 4 170
  norm_num at h
  have hl := Real.log_le_log (by linarith : 0 < z.im) hu
  have hm : (zeroMult z : ℝ) < 15 := by
    linarith only [h,hl,Real.log_two_lt_d9,error_bound hy,count_jump bw hz hy]
  exact Nat.le_of_lt_succ (by exact_mod_cast hm)

theorem mult_fifteen (bw : BellottiWongInput) {z : ℂ} (hz : IsNontrivialZero z)
    (hy : 3000000000000 < z.im) (hu : z.im ≤ 2 ^ 48) :
    zeroMult z ≤ 15 := by
  have hl := Real.log_le_log (by linarith : 0 < z.im) hu
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hm : (zeroMult z : ℝ) < 16 := by
    linarith only [hl,Real.log_two_lt_d9,error_bound hy,count_jump bw hz hy]
  exact Nat.le_of_lt_succ (by exact_mod_cast hm)

private theorem tail_numeric {H : ℝ} (hH : 3000000000000 ≤ H)
    (hu : H ≤ 2 ^ 48) (n : ℕ) :
    reciprocalSquareTailBound H ≤
      ((n * 0.693147181 + ((H / (2 * 3.141592)) ^ 5 / 2 ^ n - 1)) / 5 + 1) /
        (2 * 3.141592 * H) + (100 * 0.693147181 + 1/2) / H ^ 2 := by
  have hp : (3.141592:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
  have hh : 0 < H := by linarith
  have hpi : 2 * Real.pi ≤ H := by linarith [Real.pi_lt_four]
  have hx := Real.log_le_log (by positivity : 0 < H / (2 * Real.pi))
    (div_le_div_of_nonneg_left hh.le (by norm_num : (0:ℝ) < 2 * 3.141592)
      (by linarith))
  have ht := log_tangent (by positivity : 0 < H / (2 * 3.141592)) 5 n
  rw [Nat.cast_ofNat] at ht
  have hlog := Real.log_le_log hh hu
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have h2 : Real.log 2 ≤ 0.693147181 := by linarith [Real.log_two_lt_d9]
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)
  have h4 := Real.log_nonneg ((one_le_div (by positivity : 0 < 2 * Real.pi)).mpr hpi)
  unfold reciprocalSquareTailBound
  apply add_le_add
  · refine le_trans (div_le_div_of_nonneg_left (show 0 ≤ Real.log (H/(2*Real.pi))+1 by
      linarith) (show 0 < 2 * 3.141592 * H by positivity)
      (mul_le_mul_of_nonneg_right (by linarith : 2 * 3.141592 ≤ 2 * Real.pi) hh.le)) ?_
    exact div_le_div_of_nonneg_right (by linarith only [hx,ht,h3]) (by positivity)
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem tail_bounds :
    reciprocalSquareTailBound 3000000000000 ≤ 1479705 / 10^18 ∧
    reciprocalSquareTailBound 6000000000000 ≤ 758239 / 10^18 ∧
    reciprocalSquareTailBound (2 ^ 48) ≤ 18341 / 10^18 := by
  refine ⟨(tail_numeric (H:=3000000000000) le_rfl (by norm_num) 194).trans ?_,
    (tail_numeric (H:=6000000000000) (by norm_num) (by norm_num) 199).trans ?_,
    (tail_numeric (H:=2 ^ 48) (by norm_num) le_rfl 227).trans ?_⟩ <;> norm_num

private def above (H : ℝ) (ρ : NontrivialZero) : ℝ :=
  if H < ρ.val.im then (zeroMult ρ.val : ℝ) / ρ.val.im^2 else 0

private theorem above_sum (bw : BellottiWongInput) (S : Finset NontrivialZero)
    {H : ℝ} (h : 3000000000000 ≤ H) :
    ∑ ρ ∈ S, above H ρ ≤ reciprocalSquareTailBound H := by
  classical
  let A := S.filter fun ρ => H < ρ.val.im
  let U := A.image (fun ρ => ρ.val)
  have hu : ∀ z ∈ U, IsNontrivialZero z ∧ H < z.im := by
    intro z hz
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨ρ.property,(Finset.mem_filter.mp hρ).2⟩
  have hb := finite_ordinate_reciprocal_sq_le (H := H) (by linarith [Real.pi_lt_four])
    (fun t ht => count_control bw t (h.trans ht)) U hu
  unfold U at hb
  have hin : Set.InjOn (fun ρ : NontrivialZero => ρ.val) (↑A : Set NontrivialZero) :=
    fun _ _ _ _ he => Subtype.ext he
  have hi := Finset.sum_image (s:=A) (g:=fun ρ : NontrivialZero => ρ.val)
    (f:=fun z : ℂ => (zeroMult z : ℝ) / z.im^2) hin
  rw [hi] at hb
  unfold A at hb
  rw [Finset.sum_filter] at hb
  exact hb

private theorem loss_row (rh : RiemannHypothesis) (pt : PlattTrudgianInput)
    (bw : BellottiWongInput) (ρ : NontrivialZero) :
    posPart loss ρ ≤ 13/14 * above 3000000000000 ρ +
      1/210 * above 6000000000000 ρ + 1/15 * above (2^48) ρ := by
  have hm : 1 ≤ zeroMult ρ.val := zetaSeam.one_le_mult _ ρ.property
  have hmr : (1:ℝ) ≤ zeroMult ρ.val := by exact_mod_cast hm
  by_cases hy : 3000000000000 < ρ.val.im
  · have hp : 0 < ρ.val.im := by linarith
    have hw : weight ρ ≤ 1 / ρ.val.im^2 := by
      rw [weight_on_line rh]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hb := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hmr)
    rw [posPart,if_pos hp,loss]
    refine hb.trans ?_
    unfold above
    rw [if_pos hy]
    by_cases hu : 6000000000000 < ρ.val.im
    · rw [if_pos hu]
      by_cases hv : (2:ℝ)^48 < ρ.val.im
      · rw [if_pos hv]
        field_simp
        linarith
      · rw [if_neg hv]
        have h15 : (zeroMult ρ.val : ℝ) ≤ 15 := by
          exact_mod_cast mult_fifteen bw ρ.property hy (le_of_not_gt hv)
        field_simp
        linarith
    · rw [if_neg hu,if_neg (show ¬ (2:ℝ)^48 < ρ.val.im by norm_num; linarith)]
      have h14 : (zeroMult ρ.val : ℝ) ≤ 14 := by
        exact_mod_cast mult_fourteen bw ρ.property hy (le_of_not_gt hu)
      field_simp
      linarith
  · unfold above
    rw [if_neg hy,if_neg (show ¬ 6000000000000 < ρ.val.im by linarith),
      if_neg (show ¬ (2:ℝ)^48 < ρ.val.im by norm_num; linarith)]
    by_cases hp : 0 < ρ.val.im
    · have hz : ρ.val ∈ cutoff (3 * 10 ^ 12) :=
        mem_cutoff.mpr ⟨ρ.property,hp, by norm_num; linarith⟩
      simp [posPart,loss,(pt _ hz).2]
    · simp [posPart,hp]

theorem deficit_of_counts (rh : RiemannHypothesis) (pt : PlattTrudgianInput)
    (bw : BellottiWongInput) :
    deficit / 2 ≤ 13/14 * reciprocalSquareTailBound 3000000000000 +
      1/210 * reciprocalSquareTailBound 6000000000000 +
      1/15 * reciprocalSquareTailBound (2^48) := by
  have hd := loss_sum_positive rh
  rw [← hd.tsum_eq]
  apply hd.summable.tsum_le_of_sum_le
  intro S
  refine (Finset.sum_le_sum (s := S) fun ρ _ => loss_row rh pt bw ρ).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (above_sum bw S (H:=3000000000000) le_rfl) (by norm_num))
    (mul_le_mul_of_nonneg_left (above_sum bw S (H:=6000000000000) (by norm_num)) (by norm_num)))
    (mul_le_mul_of_nonneg_left (above_sum bw S (H:=2^48) (by norm_num)) (by norm_num))

theorem published_lower (rh : RiemannHypothesis) (pt : PlattTrudgianInput)
    (bw : BellottiWongInput) :
    target * Real.exp (-(1378846 / 10^18)) < ‖companion 1‖ := by
  obtain ⟨ha,hb,hc⟩ := tail_bounds
  rw [norm_identity]
  apply mul_lt_mul_of_pos_left _ (by rw [target_eq]; positivity)
  exact Real.exp_lt_exp.mpr (by linarith only [deficit_of_counts rh pt bw,ha,hb,hc])

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.count_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_jump

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.mult_fourteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mult_fourteen

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.mult_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mult_fifteen

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.deficit_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deficit_of_counts

/-- info: 'RiemannResearch.Analysis.CompanionEndpoint.published_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms published_lower

end RiemannResearch.Analysis.CompanionEndpoint
