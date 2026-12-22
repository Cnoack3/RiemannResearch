import RiemannResearch.Analysis.AbsoluteReciprocalCompatibility
import RiemannResearch.Analysis.ResidualZeroSensors
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Filter Zeta23 Finset
open scoped Topology
namespace RiemannResearch.Analysis.MobiusRectangle
open AbsoluteReciprocalCompatibility ResidualZeroSensors

/-!
# Signed Möbius sums at the scale 1/Y

Source: user-provided question (B). The finite transform retains the upper endpoint.
The right edge uses the absolute reciprocal Dirichlet series.
-/

def cutoff (Y : ℝ) : ℕ := ⌊Real.exp Y⌋₊ + 1

/-- At z ≠ 0 this is z times the finite transform of M(exp u) on [0,Y]. -/
def packet (Y : ℝ) (z : ℂ) : ℂ :=
  moebiusPartial z (cutoff Y) -
    moebiusPartial 0 (cutoff Y) * Complex.exp (-(Y : ℂ) * z)

/-- Cofinal form of (B), without a totalized supremum. -/
def SignedCancellation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ Y : ℝ in atTop,
    ∀ z : ℂ, z.re = 1/2 + 1/Y → ‖packet Y z‖ ≤ ε * Y^2 * ‖z‖

/-- The windows are allowed to depend on the fixed frequency bound. -/
def LocalCancellation : Prop :=
  ∀ H : ℝ, 0 < H → ∀ ε : ℝ, 0 < ε → ∃ᶠ Y : ℝ in atTop,
    ∀ z : ℂ, z.re = 1/2 + 1/Y → ‖z‖ ≤ H → ‖packet Y z‖ ≤ ε * Y^2

theorem local_of_signed (h : SignedCancellation) : LocalCancellation := by
  intro H hH ε hε
  refine (h (ε / H) (by positivity)).mono fun Y hy z hz h => ?_
  refine (hy z hz).trans
    ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ε / H * Y^2)).trans_eq ?_)
  field_simp

theorem packet_exact (Y : ℝ) (z : ℂ) :
    packet Y z = ∑ n ∈ range (cutoff Y),
      (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) z n -
       LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 0 n *
          Complex.exp (-(Y : ℂ) * z)) := by
  simp only [packet, moebiusPartial, partialSum, Finset.sum_sub_distrib, Finset.sum_mul]

theorem partial_crude (z : ℂ) (hz : 0 ≤ z.re) (N : ℕ) :
    ‖moebiusPartial z N‖ ≤ (N : ℝ) := by
  unfold moebiusPartial partialSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ range N, (1 : ℝ) := by
      refine sum_le_sum fun n _ => (term_norm_le_weight moebius_norm_le_one hz n).trans ?_
      rw [weight_eq]
      split <;> simp
    _ = _ := by simp

theorem cutoff_le {Y : ℝ} (hY : 0 ≤ Y) : (cutoff Y : ℝ) ≤ 2 * Real.exp Y := by
  unfold cutoff
  push_cast
  linarith [Nat.floor_le (Real.exp_pos Y).le, Real.add_one_le_exp Y]

theorem endpoint_bound {Y : ℝ} (hY : 0 ≤ Y) (z : ℂ) :
    ‖moebiusPartial 0 (cutoff Y) * Complex.exp (-(Y : ℂ)*z)‖ ≤
      2 * Real.exp (Y - Y * z.re) := by
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
    sub_eq_add_neg Y, Real.exp_add, ← mul_assoc, neg_mul]
  exact mul_le_mul_of_nonneg_right
    ((partial_crude 0 le_rfl _).trans (cutoff_le hY)) (Real.exp_pos _).le

theorem packet_crude {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖packet Y z‖ ≤ 4 * Real.exp Y := by
  have he := (Real.exp_le_exp.mpr (sub_le_self Y (mul_nonneg hY hz)))
  unfold packet
  exact (norm_sub_le _ _).trans (by
    linarith [endpoint_bound hY z, (partial_crude z hz (cutoff Y)).trans (cutoff_le hY)])

theorem right_edge {Y : ℝ} (hY : 2 ≤ Y) {z : ℂ} (hz : 2 ≤ z.re) :
    ‖riemannZeta z * packet Y z - 1‖ ≤ 8 * Real.exp (-Y) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h1 := lt_of_lt_of_le h2 hz
  have h0 : 0 ≤ Y := by linarith
  have hlarge : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
  have hN : 2 ≤ cutoff Y := by
    unfold cutoff
    have : 1 ≤ ⌊Real.exp Y⌋₊ :=
      Nat.le_floor (by simpa using (show (1 : ℝ) ≤ Real.exp Y by linarith))
    omega
  have hf : Real.exp Y / 2 ≤ (cutoff Y : ℝ) - 1 := by
    unfold cutoff
    push_cast
    linarith [Nat.lt_floor_add_one (Real.exp Y)]
  have ht : tail 2 (cutoff Y) ≤ 2 * Real.exp (-Y) := by
    refine (tail_le_power h2 hN).trans ?_
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
      show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.exp_neg]
    have he := Real.exp_pos Y
    have hp : 0 < (cutoff Y : ℝ) - 1 := by linarith
    rw [← div_eq_mul_inv, inv_eq_one_div]
    exact (div_le_div_iff₀ hp he).mpr (by linarith)
  have hm : ‖moebiusPartial z (cutoff Y) - LSeries
      (fun n => (ArithmeticFunction.moebius n : ℂ)) z‖ ≤ 2 * Real.exp (-Y) :=
    (partial_error_le_tail h2 moebius_norm_le_one hz _).trans ht
  have he := (endpoint_bound h0 z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show Y - Y * z.re ≤ -Y by nlinarith)) (by norm_num))
  have hzeta : ‖riemannZeta z‖ ≤ 2 := by
    rw [← LSeries_one_eq_riemannZeta h1]
    exact (LSeries_norm_le_mass h2 (by simp) hz).trans ((mass_le h2).trans (by norm_num))
  have hprod : riemannZeta z * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) z = 1 := by
    rw [← LSeries_one_eq_riemannZeta h1]
    exact LSeries_one_mul_Lseries_moebius h1
  rw [show riemannZeta z * packet Y z - 1 =
    riemannZeta z * (packet Y z - LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) z)
    by rw [mul_sub, hprod], norm_mul]
  unfold packet
  rw [sub_right_comm]
  refine (mul_le_mul hzeta (norm_sub_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  linarith

theorem packet_diff (Y : ℝ) : Differentiable ℂ (packet Y) := by
  have ht (n : ℕ) : Differentiable ℂ (fun z =>
      LSeries.term (fun k => (ArithmeticFunction.moebius k : ℂ)) z n) := by
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term]
    simp only [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero
      (show (n : ℂ) ≠ 0 by exact_mod_cast hn)]
    exact differentiable_const _ |>.div (by fun_prop) (fun _ => Complex.exp_ne_zero _)
  unfold packet moebiusPartial partialSum
  exact (Differentiable.fun_sum fun i _ => ht i).sub (by fun_prop)

/-! ## The signed off-diagonal estimate -/

def atom (Y : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) z n -
  LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 0 n *
    Complex.exp (-(Y : ℂ) * z)

def diagonal (Y : ℝ) (z : ℂ) : ℝ := ∑ n ∈ range (cutoff Y), ‖atom Y z n‖ ^ 2

def off (Y : ℝ) (z : ℂ) : ℝ :=
  ∑ n ∈ range (cutoff Y), ∑ m ∈ (range (cutoff Y)).erase n,
    ((atom Y z n).re * (atom Y z m).re + (atom Y z n).im * (atom Y z m).im)

theorem energy_exact (Y : ℝ) (z : ℂ) : ‖packet Y z‖ ^ 2 = diagonal Y z + off Y z := by
  have h : packet Y z = ∑ n ∈ range (cutoff Y), atom Y z n := packet_exact Y z
  rw [h,Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    sum_mul,sum_mul,← sum_add_distrib]
  unfold diagonal off
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,← add_sum_erase _ _ hn,
    Complex.sq_norm,Complex.normSq_apply]

theorem diagonal_le {Y : ℝ} (hy : 0 ≤ Y) {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    diagonal Y z ≤ 4 * (1 + Y) := by
  let N := ⌊Real.exp Y⌋₊
  have hb (n : ℕ) (hn : n ∈ Icc 1 N) : ‖atom Y z n‖ ^ 2 ≤ 4 * (n : ℝ)⁻¹ := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hn' : 0 < (n : ℝ) := by positivity
    have hnY : (n : ℝ) ≤ Real.exp Y :=
      (Nat.cast_le.mpr h2).trans (Nat.floor_le (Real.exp_pos _).le)
    have ht := term_norm_le_weight moebius_norm_le_one hz n
    have ht0 := term_norm_le_weight moebius_norm_le_one (show (0:ℝ) ≤ (0:ℂ).re by simp) n
    rw [weight_eq,if_neg hn0, ← Real.sqrt_eq_rpow] at ht
    rw [weight_eq,if_neg hn0,Real.rpow_zero,div_one] at ht0
    have he : ‖Complex.exp (-(Y : ℂ)*z)‖ ≤ 1 / Real.sqrt n := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero,one_div]
      calc
        _ ≤ Real.exp (-(Y / 2)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Real.sqrt (Real.exp Y))⁻¹ := by
          have hs : Real.exp Y = Real.exp (Y / 2) ^ 2 := by
            rw [sq, ← Real.exp_add, add_halves]
          rw [Real.exp_neg,hs,Real.sqrt_sq (Real.exp_pos _).le]
        _ ≤ _ := by
          rw [← one_div, ← one_div (Real.sqrt n)]
          exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt hnY)
    have hnorm : ‖atom Y z n‖ ≤ 2 / Real.sqrt n := by
      unfold atom
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      refine (add_le_add ht (mul_le_mul ht0 he (norm_nonneg _) zero_le_one)).trans_eq ?_
      rw [one_mul, ← add_div, one_add_one_eq_two]
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
    rw [div_pow,Real.sq_sqrt hn'.le]
    ring
  have hzero : atom Y z 0 = 0 := by simp [atom,LSeries.term]
  have hr : range (cutoff Y) = insert 0 (Icc 1 N) := by
    ext n
    simp only [mem_range,mem_insert,mem_Icc,cutoff,N]
    omega
  rw [diagonal,hr,sum_insert (by simp),hzero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum]
  have h := harmonic_floor_le_one_add_log (Real.exp Y) (Real.one_le_exp_iff.mpr hy)
  rw [Real.log_exp,harmonic_eq_sum_Icc] at h
  push_cast at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem trivial_energy {Y : ℝ} (hy : 0 ≤ Y) {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖packet Y z‖ ^ 2 ≤ 8 * Real.exp Y * (1 + Y) := by
  have hp : packet Y z = ∑ n ∈ range (cutoff Y), atom Y z n := packet_exact Y z
  rw [hp]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h : (∑ n ∈ range (cutoff Y), ‖atom Y z n‖) ^ 2 ≤
      (cutoff Y : ℝ) * diagonal Y z := by
    let u (n : ℕ) := ‖atom Y z n‖
    have hh (n : ℕ) : ∑ m ∈ range (cutoff Y), 2 * u n * u m ≤
        ∑ m ∈ range (cutoff Y), (u n ^ 2 + u m ^ 2) :=
      sum_le_sum fun m _ => by nlinarith [sq_nonneg (u n - u m)]
    have hs := sum_le_sum (s := range (cutoff Y)) (fun i _ => hh i)
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      ← sum_mul] at hs
    change (∑ n ∈ range (cutoff Y), u n) ^ 2 ≤
      (cutoff Y : ℝ) * ∑ n ∈ range (cutoff Y), u n ^ 2
    nlinarith only [hs]
  refine h.trans ?_
  exact (mul_le_mul (cutoff_le hy) (diagonal_le hy hz)
    (by unfold diagonal; positivity) (by positivity)).trans_eq (by ring)

/-- Only an upper estimate is needed, and only on a finite frequency interval. -/
def SignedPairs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ Y : ℝ in atTop, ∀ z : ℂ,
    z.re = 1/2 + 1/Y → ‖z‖ < Real.exp (Y/2) / Y → off Y z ≤ ε * Y^4 * ‖z‖^2

theorem signed_iff_pairs : SignedCancellation ↔ SignedPairs := by
  constructor
  · intro h ε hε
    refine (h (Real.sqrt ε) (by positivity)).mono fun Y hy z hz _ => ?_
    have hd : 0 ≤ diagonal Y z := by unfold diagonal; positivity
    have ht := pow_le_pow_left₀ (norm_nonneg _) (hy z hz) 2
    rw [energy_exact,mul_pow,mul_pow,Real.sq_sqrt hε.le] at ht
    linarith
  intro h ε hε
  refine ((h (ε^2/2) (by positivity)).and_eventually
    ((eventually_ge_atTop (64 / ε^2)).and (eventually_ge_atTop (2:ℝ)))).mono ?_
  rintro Y ⟨hy,hY,h2⟩ z hz
  have hp : 0 < Y := by linarith
  have h0 : 1/2 ≤ z.re := by rw [hz]; exact le_add_of_nonneg_right (by positivity)
  have h1 := h0.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have he : 64 ≤ ε^2 * Y := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp hY
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ε * Y^2 * ‖z‖)).mp
  by_cases hs : ‖z‖ < Real.exp (Y/2) / Y
  · rw [energy_exact]
    have hb := hy z hz hs
    have hd := diagonal_le hp.le h0
    have hm : 64 * Y ≤ ε^2 * Y^4 := by
      have ht : Y ≤ Y^3 := by nlinarith [mul_nonneg hp.le (show 0 ≤ Y^2 - 1 by nlinarith)]
      nlinarith only [ht,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Y^3)]
    have hn : 1/4 ≤ ‖z‖^2 := by nlinarith
    nlinarith only [hd,hb,h2,mul_le_mul hm hn (by norm_num) (by positivity)]
  · have hf := (div_le_iff₀ hp).mp (le_of_not_gt hs)
    have hf2 := pow_le_pow_left₀ (Real.exp_pos _).le hf 2
    rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(Y/2) = Y by push_cast; ring] at hf2
    have hl : 8 * (1 + Y) ≤ ε^2 * Y^2 := by
      nlinarith [mul_le_mul_of_nonneg_right he hp.le]
    exact (trivial_energy hp.le h0).trans (by
      nlinarith only [mul_le_mul hf2 hl (by positivity) (by positivity)])

/-! ## The analytic obstruction at a multiple zero -/

def reg : ℂ → ℂ := Function.update (fun z => (z - 1)*riemannZeta z) 1 1

lemma reg_eq {z : ℂ} (hz : z ≠ 1) : reg z = (z-1)*riemannZeta z :=
  Function.update_of_ne hz _ _

theorem reg_diff : Differentiable ℂ reg := by
  let f := fun z : ℂ => (z-1)*riemannZeta z
  have ht : Tendsto f (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one
  have hd : DifferentiableOn ℂ f (Set.univ \ {1}) := by
    intro z hz
    exact (((differentiableAt_id.sub_const _).mul
      (differentiableAt_riemannZeta hz.2))).differentiableWithinAt
  have hlo : (fun z => f z - f 1) =o[𝓝[≠] (1:ℂ)] fun z => (z - 1)⁻¹ :=
    by
      apply Asymptotics.isLittleO_of_tendsto
      · intro z hz
        simp only [inv_eq_zero, sub_eq_zero] at hz
        simp [hz]
      simp only [div_inv_eq_mul]
      have hx : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝 0) := by
        simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[≠] (1:ℂ)) (𝓝 1)).sub_const 1)
      simpa using (ht.sub_const (f 1)).mul hx
  have hd' := Complex.differentiableOn_update_limUnder_of_isLittleO (by simp) hd hlo
  rw [ht.limUnder_eq] at hd'
  exact differentiableOn_univ.mp hd'

def cap (Y : ℝ) : Set ℂ := {w | 1 / Y ≤ w.re} ∩ {w | w.re ≤ 2} ∩ {w | ‖w‖ ≤ 5}

theorem cap_closed (Y : ℝ) : IsClosed (cap Y) :=
  ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_re continuous_const)).inter
    (isClosed_le continuous_norm continuous_const)

theorem edge {Y : ℝ} {w : ℂ} (hw : w ∈ frontier (cap Y)) :
    1 / Y = w.re ∨ w.re = 2 ∨ ‖w‖ = 5 := by
  rcases frontier_inter_subset _ _ hw with ha | hb
  · rcases frontier_inter_subset _ _ ha.1 with h | h
    · exact Or.inl (frontier_le_subset_eq continuous_const Complex.continuous_re h.1)
    · exact Or.inr (Or.inl (frontier_le_subset_eq Complex.continuous_re continuous_const h.2))
  · exact Or.inr (Or.inr (frontier_le_subset_eq continuous_norm continuous_const hb.2))

/-- A double zero gives a uniformly bounded second divided difference on a fixed disk. -/
theorem quadratic {ρ : ℂ} (hρ : IsNontrivialZero ρ) (hm : 1 < zeroMult ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 5 → ‖reg (ρ+w)‖ ≤ C * ‖w‖^2 := by
  have hn : ρ ≠ 1 := hρ.not_trivial.2
  have h0 : reg ρ = 0 := by rw [reg_eq hn, hρ.1, mul_zero]
  have hd : deriv riemannZeta ρ = 0 := by
    simpa only [iteratedDeriv_one] using zeta_lower_derivatives_zero ρ hρ 1 hm
  have he : reg =ᶠ[𝓝 ρ] fun z => (z-1)*riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hn] with z hz using reg_eq hz
  have h1 : deriv reg ρ = 0 := by
    rw [he.deriv_eq, deriv_fun_mul (by fun_prop) (differentiableAt_riemannZeta hn), hρ.1, hd]
    simp
  have hds : DifferentiableOn ℂ (dslope (dslope reg ρ) ρ) Set.univ :=
    (Complex.differentiableOn_dslope (by simp)).mpr
      ((Complex.differentiableOn_dslope (by simp)).mpr reg_diff.differentiableOn)
  have hc := (differentiableOn_univ.mp hds).continuous
  obtain ⟨C,hC⟩ := (isCompact_closedBall ρ 5).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro w hw
  by_cases h : w = 0
  · simp [h,h0]
  have hne : ρ+w ≠ ρ := by simpa using h
  have hb := hC (ρ+w) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
  rw [dslope_of_ne _ hne, slope_def_field, dslope_same, h1, sub_zero,
    dslope_of_ne _ hne, slope_def_field, h0, sub_zero, add_sub_cancel_left,
    norm_div, norm_div] at hb
  have hw0 := norm_pos_iff.mpr h
  have ha := (div_le_iff₀ hw0).mp ((div_le_iff₀ hw0).mp hb)
  rw [mul_assoc, ← sq] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Two analytic weights coincide at the test point 1024/Y. -/
def tilt (Y : ℝ) (w : ℂ) : ℂ := (Y:ℂ) * (w + w*w) / 8
def first (Y : ℝ) (w : ℂ) : ℂ := Complex.exp (tilt Y w)
def second (Y : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (tilt Y w + (2048 - 2 * (Y:ℂ) * w))

lemma tilt_re (Y : ℝ) (w : ℂ) :
    (tilt Y w).re = Y * (w.re + w.re*w.re - w.im*w.im) / 8 := by
  rw [tilt, div_eq_mul_inv]
  simp [Complex.mul_re, Complex.add_re]
  ring

lemma second_norm (Y : ℝ) (w : ℂ) :
    ‖second Y w‖ = Real.exp ((tilt Y w).re + (2048 - 2*Y*w.re)) := by
  rw [second, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

def probe (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  (first Y w * ((ρ+w-1) - reg (ρ+w) * packet Y (ρ+w)) +
   second Y w * (reg (ρ+w) * packet Y (ρ+w))) / w^2

theorem probe_diff {ρ : ℂ} {Y : ℝ} (hy : 0 < Y) :
    DifferentiableOn ℂ (probe ρ Y) (cap Y) := by
  intro w hw
  have hw0 : w ≠ 0 := by
    have h : 0 < w.re := lt_of_lt_of_le (by positivity : 0 < 1 / Y) hw.1.1
    intro he
    simp [he] at h
  have ha : Differentiable ℂ (fun v => reg (ρ + v)) :=
    reg_diff.comp (by fun_prop : Differentiable ℂ fun v => ρ + v)
  have hd : Differentiable ℂ (fun v => packet Y (ρ + v)) :=
    (packet_diff Y).comp (by fun_prop : Differentiable ℂ fun v => ρ + v)
  unfold probe first second tilt
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := simp [hw0])

lemma test_point {Y : ℝ} (hy : 4096 ≤ Y) :
    ((1024 / Y : ℝ) : ℂ) ∈ cap Y := by
  have hp : 0 < Y := by linarith
  have h : 1024 / Y ≤ (1/4 : ℝ) := (div_le_iff₀ hp).mpr (by linarith)
  simp only [cap, Set.mem_inter_iff, Set.mem_ofPred_eq, Complex.ofReal_re,
    Complex.norm_of_nonneg (by positivity : 0 ≤ 1024 / Y)]
  exact ⟨⟨div_le_div_of_nonneg_right (by norm_num) hp.le, by linarith⟩,by linarith⟩

lemma center_large {ρ : ℂ} (hr : ρ.re = 1 / 2) {Y : ℝ} (hy : 4096 ≤ Y) :
    100 * (‖ρ-1‖ + 6) * Y^2 < ‖probe ρ Y ((1024 / Y : ℝ) : ℂ)‖ := by
  let w : ℂ := ((1024 / Y : ℝ) : ℂ)
  have hp : 0 < Y := by linarith
  have hw : ‖w‖ = 1024 / Y := Complex.norm_of_nonneg (by positivity)
  have hre : w.re = 1024 / Y := rfl
  have him : w.im = 0 := rfl
  have hq : ‖w‖ ≤ 1 / 4 := by rw [hw]; exact (div_le_iff₀ hp).mpr (by linarith)
  have hco : second Y w = first Y w := by
    have he : 2048 - 2 * (Y : ℂ) * w = 0 := by
      unfold w
      push_cast
      have h0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
      ring
    simp [second, he, first]
  have hr0 : 1/2 ≤ ‖ρ-1‖ := by
    have h := Complex.abs_re_le_norm (ρ - 1)
    rw [Complex.sub_re, Complex.one_re, hr] at h
    exact le_trans (by norm_num) h
  have hn : ‖ρ - 1‖ + 6 ≤ 32 * ‖ρ + w - 1‖ := by
    have h := norm_sub_le (ρ+w-1) w
    rw [show ρ+w-1-w = ρ-1 by ring] at h
    linarith
  have he : 5000000000 ≤ ‖first Y w‖ := by
    rw [first, Complex.norm_exp]
    have hl : 128 ≤ (tilt Y w).re := by
      rw [tilt_re, him]
      have h : Y * w.re = 1024 := by rw [hre]; field_simp
      nlinarith [mul_nonneg hp.le (sq_nonneg w.re)]
    refine le_trans ?_ (Real.exp_le_exp.mpr hl)
    have h : (17 : ℝ)^8 ≤ Real.exp 128 := by
      have h1 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp 16]
      have h2 := pow_le_pow_left₀ (by norm_num) h1 8
      rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * 16 = 128 by norm_num] at h2
      exact h2
    exact le_trans (by norm_num) h
  change _ < ‖probe ρ Y w‖
  rw [probe, hco, ← mul_add, sub_add_cancel, norm_div, norm_mul, norm_pow, hw]
  apply (lt_div_iff₀ (by positivity : 0 < (1024/Y)^2)).mpr
  rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hp.ne']
  nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (ρ+w-1)), norm_nonneg (ρ-1)]

lemma cap_scale {Y : ℝ} (hy : 0 < Y) {w : ℂ} (hw : w ∈ cap Y) :
    1 ≤ Y^2 * ‖w‖^2 := by
  have h : 1 / Y ≤ ‖w‖ :=
    hw.1.1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [← mul_pow]
  have hk : 1 ≤ Y * ‖w‖ := by rw [mul_comm]; exact (div_le_iff₀ hy).mp h
  nlinarith

lemma cap_norm {ρ w : ℂ} (hw : ‖w‖ ≤ 5) : ‖ρ+w-1‖ ≤ ‖ρ-1‖+6 := by
  rw [show ρ+w-1 = ρ-1+w by ring]
  exact (norm_add_le _ _).trans (by linarith)

lemma left_bound {ρ w : ℂ} {Y C : ℝ} (hy : 4096 ≤ Y) (hw : w ∈ cap Y)
    (hx : 1 / Y = w.re) (hc : 1 ≤ C)
    (ha : ‖reg (ρ + w)‖ ≤ C * ‖w‖ ^ 2)
    (hd : ‖packet Y (ρ + w)‖ ≤ (1 / (C * Real.exp 2048)) * Y ^ 2) :
    ‖first Y w * ((ρ+w-1) - reg (ρ+w) * packet Y (ρ+w)) +
      second Y w * (reg (ρ+w) * packet Y (ρ+w))‖ ≤
      100 * (‖ρ-1‖+6) * Y^2 * ‖w‖^2 := by
  have hp : 0 < Y := by linarith
  have hc0 : 0 < C := by linarith
  have hu := cap_scale hp hw
  have hx1 : Y * w.re = 1 := by rw [← hx]; field_simp
  have ht : (tilt Y w).re ≤ 1 := by
    rw [tilt_re]
    nlinarith [congrArg (fun r => r * w.re) hx1, hw.1.2, mul_nonneg hp.le (sq_nonneg w.im)]
  have he : ‖first Y w‖ ≤ 3 := by
    rw [first, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ht).trans (by linarith [Real.exp_one_lt_d9])
  have he' : ‖second Y w‖ ≤ Real.exp 2048 := by
    rw [second_norm]
    apply Real.exp_le_exp.mpr
    linarith
  have hbig : 1 ≤ Real.exp 2048 := by linarith [Real.add_one_le_exp 2048]
  have hh : ‖reg (ρ+w) * packet Y (ρ+w)‖ ≤ Y^2 * ‖w‖^2 / Real.exp 2048 := by
    rw [norm_mul]
    refine (mul_le_mul ha hd (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have ha' : ‖reg (ρ+w) * packet Y (ρ+w)‖ ≤ Y^2 * ‖w‖^2 :=
    hh.trans (div_le_self (by positivity) hbig)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul (second Y w)]
  have he1 := mul_le_mul he ((norm_sub_le _ _).trans
    (add_le_add (cap_norm (ρ := ρ) hw.2) ha')) (norm_nonneg _) (by norm_num)
  have he2 := mul_le_mul he' hh (norm_nonneg _) (Real.exp_pos _).le
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at he2
  nlinarith only [he1, he2, hu, norm_nonneg (ρ-1),
    mul_le_mul_of_nonneg_left hu (norm_nonneg (ρ-1))]

lemma outer_bound {ρ w : ℂ} {Y C : ℝ} (hr : ρ.re = 1 / 2)
    (hy : 4096 ≤ Y) (hc : 1 ≤ C) (hyc : 4 * Real.exp 2048 * C ≤ Y)
    (hw : w ∈ cap Y) (hx : w.re = 2 ∨ ‖w‖ = 5)
    (ha : ‖reg (ρ + w)‖ ≤ C * ‖w‖ ^ 2) :
    ‖first Y w * ((ρ+w-1) - reg (ρ+w) * packet Y (ρ+w)) +
      second Y w * (reg (ρ+w) * packet Y (ρ+w))‖ ≤
      100 * (‖ρ-1‖+6) * Y^2 * ‖w‖^2 := by
  have hp : 0 < Y := by linarith
  have hc0 : 0 < C := by linarith
  have hx0 : 0 ≤ w.re := (by positivity : 0 ≤ 1/Y).trans hw.1.1
  have hx2 : w.re ≤ 2 := hw.1.2
  have hz : 0 ≤ (ρ+w).re := by rw [Complex.add_re,hr]; linarith
  have hd := packet_crude hp.le hz
  have hu := cap_scale hp hw
  have hnorm := cap_norm (ρ := ρ) hw.2
  have ht : (tilt Y w).re ≤ Y ∧ (tilt Y w).re - 2*Y*w.re ≤ -Y ∧
      (w.re = 2 ∨ (tilt Y w).re ≤ -Y) := by
    rw [tilt_re]
    rcases hx with h | h
    · rw [h]
      refine ⟨?_,?_,Or.inl rfl⟩ <;> nlinarith [mul_nonneg hp.le (sq_nonneg w.im)]
    · have hh := Complex.sq_norm_sub_sq_re w
      rw [h] at hh
      have hl : w.re + w.re*w.re - w.im*w.im ≤ -8 := by nlinarith
      have h' := mul_le_mul_of_nonneg_left hl hp.le
      exact ⟨by linarith,by nlinarith [mul_nonneg hp.le hx0],Or.inr (by linarith)⟩
  have he : ‖second Y w‖ ≤ Real.exp 2048 * Real.exp (-Y) := by
    rw [second_norm, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [ht.2.1])
  have he1 : ‖first Y w * ((ρ+w-1) - reg (ρ+w) * packet Y (ρ+w))‖ ≤
      8 * (‖ρ-1‖+6) * (Y^2 * ‖w‖^2) + Y^2 * ‖w‖^2 := by
    rcases ht.2.2 with h | h
    · have hright : 2 ≤ (ρ+w).re := by rw [Complex.add_re, hr, h]; norm_num
      have hne : ρ+w ≠ 1 := by intro h1; rw [h1,Complex.one_re] at hright; norm_num at hright
      rw [reg_eq hne, mul_assoc (ρ+w-1)]
      have her := right_edge (by linarith : 2 ≤ Y) hright
      have hfst : ‖first Y w‖ ≤ Real.exp Y := by
        rw [first,Complex.norm_exp]; exact Real.exp_le_exp.mpr ht.1
      rw [norm_mul, norm_sub_rev, ← mul_sub_one, norm_mul]
      refine (mul_le_mul hfst (mul_le_mul hnorm her (norm_nonneg _) (by positivity))
        (by positivity) (Real.exp_pos _).le).trans ?_
      rw [Real.exp_neg]
      have heq : Real.exp Y * ((‖ρ-1‖+6) * (8 * (Real.exp Y)⁻¹)) = 8 * (‖ρ-1‖+6) := by
        field_simp
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (ρ-1))]
    · have hf : ‖first Y w‖ ≤ Real.exp (-Y) := by
        rw [first, Complex.norm_exp]; exact Real.exp_le_exp.mpr h
      rw [norm_mul]
      refine (mul_le_mul hf ((norm_sub_le _ _).trans
        (add_le_add hnorm ((norm_mul_le _ _).trans
          (mul_le_mul ha hd (norm_nonneg _) (by positivity)))))
          (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [mul_add,show Real.exp (-Y) * (C * ‖w‖^2 * (4 * Real.exp Y)) =
        4*C*‖w‖^2 by rw [Real.exp_neg]; field_simp]
      have ha1 := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)) (by positivity : 0 ≤ ‖ρ-1‖+6)
      have hcy : 4*C ≤ Y^2 := by
        nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 2048) hc0.le]
      nlinarith only [ha1, hu, norm_nonneg (ρ-1),
        mul_le_mul_of_nonneg_left hu (norm_nonneg (ρ-1)),
        mul_le_mul_of_nonneg_right hcy (sq_nonneg ‖w‖)]
  have he2 : ‖second Y w * (reg (ρ+w) * packet Y (ρ+w))‖ ≤ Y^2 * ‖w‖^2 := by
    rw [norm_mul, norm_mul]
    refine (mul_le_mul he (mul_le_mul ha hd (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [show Real.exp 2048 * Real.exp (-Y) * (C * ‖w‖^2 * (4 * Real.exp Y)) =
      (4 * Real.exp 2048 * C) * ‖w‖^2 by rw [Real.exp_neg]; field_simp]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  refine (norm_add_le _ _).trans ?_
  nlinarith only [he1,he2,hu,norm_nonneg (ρ-1),
    mul_le_mul_of_nonneg_left hu (norm_nonneg (ρ-1))]

/-- Each zero with multiplicity at least two forces a signed Möbius peak near its
ordinate for every sufficiently large real Y. No assumption on other zeros. -/
theorem multiple_forces_peak {ρ : ℂ} (hρ : IsNontrivialZero ρ)
    (hr : ρ.re = 1 / 2) (hm : 1 < zeroMult ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∃ z : ℂ, z.re = 1/2 + 1/Y ∧
      ‖z-ρ‖ ≤ 5 ∧ c * Y^2 < ‖packet Y z‖ := by
  obtain ⟨C,hc,ha⟩ := quadratic hρ hm
  have hc0 : 0 < C := by linarith
  refine ⟨1 / (C * Real.exp 2048),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4096 : ℝ),eventually_ge_atTop
    (4 * Real.exp 2048 * C)] with Y hy hyc
  have hp : 0 < Y := by linarith
  by_contra! h
  have hb : Bornology.IsBounded (cap Y) := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 5)).subset
    intro w hw
    simpa [Metric.mem_closedBall] using (show ‖w‖ ≤ 5 from hw.2)
  have hd : DiffContOnCl ℂ (probe ρ Y) (cap Y) := by
    apply DifferentiableOn.diffContOnCl
    rw [(cap_closed Y).closure_eq]
    exact probe_diff hp
  apply (center_large hr hy).not_ge
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hb hd ?_
    (subset_closure (test_point hy))
  intro w hw
  have hmem := (cap_closed Y).frontier_subset hw
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity : 0 < 1/Y)
    (hmem.1.1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  rw [probe,norm_div,norm_pow]
  apply (div_le_iff₀ (by positivity : 0 < ‖w‖^2)).mpr
  rcases edge hw with hx | hx
  · apply left_bound hy hmem hx hc (ha w hmem.2)
    exact h (ρ+w) (by rw [Complex.add_re,hr,hx]) (by simpa using (show ‖w‖ ≤ 5 from hmem.2))
  · exact outer_bound hr hy hc hyc hmem hx (ha w hmem.2)

theorem simple_of_local (rh : RiemannHypothesis) (h : LocalCancellation)
    (ρ : ℂ) (hz : IsNontrivialZero ρ) : zeroMult ρ = 1 := by
  refine le_antisymm (le_of_not_gt fun hm => ?_) (zetaSeam.one_le_mult ρ hz)
  obtain ⟨c,hc,hp⟩ := multiple_forces_peak hz (RH_implies_on_line rh hz) hm
  obtain ⟨Y,hy,z,hz',hw,hl⟩ := ((h (‖ρ‖+5) (by positivity) c hc).and_eventually hp).exists
  exact hl.not_ge (hy z hz' (by
    have htri := norm_add_le ρ (z-ρ)
    rw [show ρ+(z-ρ)=z by ring] at htri
    linarith))

theorem simple_of_signed (rh : RiemannHypothesis) (h : SignedCancellation) :
    ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 :=
  simple_of_local rh (local_of_signed h)

end RiemannResearch.Analysis.MobiusRectangle
