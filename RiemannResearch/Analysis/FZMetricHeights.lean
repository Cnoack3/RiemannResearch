import RiemannResearch.Analysis.FZMetricSpectrum
import RiemannResearch.Analysis.FZTwoWidths
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The sharp interval law for almost every fixed scale

Target and normalization from Ford–Soundararajan–Zaharescu, arXiv:0805.2745,
Conjecture 1. This result is metric in the scale. It is uniform in both
endpoints and all large real heights, with an explicit power saving.
The null set is not controlled at a prescribed scale.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def rootHeight (T : ℝ) := T ^ (1/32:ℝ)

theorem root_top : Tendsto rootHeight atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)

theorem root_identity {T : ℝ} (ht : 0 < T) : rootHeight T ^ 32 = T := by
  rw [rootHeight,← Real.rpow_mul_natCast ht.le]
  norm_num

theorem grid_spacing {x y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ x) (hx : x ≤ y + 1) (n : ℕ) :
    x * (x^n - y^n) ≤ (n:ℝ) * x^n := by
  have h0 := hy.trans hy'
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : (x-y)*y^n ≤ x^n :=
      (mul_le_of_le_one_left (by positivity) (by linarith : x-y ≤ 1)).trans
        (pow_le_pow_left₀ hy hy' n)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ih h0,mul_le_mul_of_nonneg_left hl h0]

theorem grid_interpolate {T D α : ℝ} (ht : 1 ≤ T) (hd : 1 ≤ D) (hs : CountSlope T D)
    {m : ℕ} (hm : 2 ≤ m) (hl : (m : ℝ) ≤ rootHeight T) (hu : rootHeight T ≤ m + 1)
    (h : SmallModes ((m : ℝ) ^ 32) α (1 / (m : ℝ) ^ 4) (m ^ 3)) {u : ℝ}
    (hmem : u ∈ Icc (0 : ℝ) 1) :
    |M α T u| ≤ 69 * D / rootHeight T := by
  let x := rootHeight T
  let S := (m:ℝ)^32
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have ht0 : 0 < T := by linarith
  have hd0 : 0 < D := by linarith
  have hx : 1 ≤ x := by unfold x; linarith
  have hx0 : 0 < x := by linarith
  have hs1 : 1 ≤ S := one_le_pow₀ (by linarith : (1:ℝ) ≤ m)
  have hs0 : 0 < S := by linarith
  have hsT : S ≤ T := (pow_le_pow_left₀ hp.le hl 32).trans_eq (root_identity ht0)
  have hxT : x ≤ T := (le_self_pow₀ hx (by norm_num : (32:ℕ) ≠ 0)).trans_eq (root_identity ht0)
  have hdel : x*(T-S+1) ≤ 33*T := by
    have he := grid_spacing hp.le hl hu 32
    rw [root_identity ht0] at he
    norm_num at he
    change x*(T-S) ≤ 32*T at he
    linarith
  have hn := slope_count hs1 hd0.le
    (show CountSlope S D from fun a b ha hab hb => hs a b ha hab (hb.trans hsT))
  have hc : (Ncount 0 S:ℝ)/S ≤ 2*D := (div_le_iff₀ hs0).mpr hn
  have hr : |raw α S u| ≤ 18*D*S/m := by
    have hh : |M α S u| ≤ (8*((Ncount 0 S:ℝ)/S)+2)/m :=
      packet_prefix hs0 hm h hmem
    rw [M,mul_comm (Ncount 0 S:ℝ),abs_div,abs_of_pos hs0,div_le_iff₀ hs0] at hh
    refine hh.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hs0.le) hp.le
  have hr' : x*|raw α S u| ≤ 36*D*T := by
    have hx' : x ≤ 2*m := by unfold x; linarith
    refine (mul_le_mul hx' hr (abs_nonneg _) (by positivity)).trans ?_
    rw [show 2*(m:ℝ)*(18*D*S/m) = 36*D*S by field_simp; ring]
    gcongr
  have ht' := (raw_increment hsT α hmem).trans (hs S T hs0.le hsT le_rfl)
  have ha := (abs_sub_le (raw α T u) (raw α S u) 0)
  rw [sub_zero, sub_zero] at ha
  change |M α T u| ≤ 69*D / x
  rw [M,mul_comm (Ncount 0 T:ℝ),abs_div,abs_of_pos ht0,div_le_div_iff₀ ht0 hx0]
  change |raw α T u| * x ≤ _
  linarith only [hr',mul_le_mul_of_nonneg_left ha hx0.le,
    mul_le_mul_of_nonneg_left ht' hx0.le, mul_le_mul_of_nonneg_left hdel hd0.le]

theorem log_slope : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    1 ≤ C*Real.log T ∧ CountSlope T (C*Real.log T) := by
  obtain ⟨A,hA,h⟩ := global_slope
  refine ⟨6*A+1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T ht hl
  have ht' : 0 < T := by linarith
  have hx := Real.log_le_log (show 0 < T+4 by linarith) (show T+4 ≤ 5*T by linarith)
  rw [Real.log_mul (by norm_num) ht'.ne'] at hx
  have he : 1+Real.log (T+4) ≤ 6*Real.log T := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num)]
  refine ⟨by nlinarith,?_⟩
  intro a b ha hab hb
  exact (h T ht.le a b ha hab hb).trans (mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left he hA.le]) (by linarith))

/-- There is one constant, although the starting height can depend on the scale. -/
theorem ae_sharp_power :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ α : ℝ, ∀ᶠ T : ℝ in atTop,
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |sharp α T x y| ≤ C*Real.log T / rootHeight T ∧
      T / (Ncount 0 T:ℝ) * |sharp α T x y| ≤ C / rootHeight T := by
  obtain ⟨A,hA,hs⟩ := log_slope
  obtain ⟨c,hc,hn⟩ := exists_count_normalization
  let K := 138*A
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K+K/c,by positivity,?_⟩
  filter_upwards [ae_modes] with α hα
  have ht : Tendsto (fun T => ⌊rootHeight T⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp root_top
  filter_upwards [hs,hn,ht.eventually hα,ht.eventually (eventually_ge_atTop (2:ℕ)),
    eventually_gt_atTop (1:ℝ)] with T hS hN hm h2 hT
  intro x hx y hy
  have ht0 : 0 < T := by linarith
  have hl := Real.log_pos hT
  have hr : 0 < rootHeight T := by unfold rootHeight; positivity
  have hbound {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :=
    grid_interpolate hT.le hS.1 hS.2 h2 (Nat.floor_le hr.le) (Nat.lt_floor_add_one _).le hm hu
  have hh : |sharp α T x y| ≤ K*Real.log T/rootHeight T := by
    refine (abs_sub _ _).trans ((add_le_add (hbound hy) (hbound hx)).trans_eq ?_)
    unfold K
    ring
  have hK : K ≤ K+K/c := le_add_of_nonneg_right (by positivity)
  constructor
  · exact hh.trans (by gcongr)
  refine (mul_le_mul (div_le_div_of_nonneg_left ht0.le (by positivity) hN)
    hh (abs_nonneg _) (by positivity)).trans ?_
  rw [show T / (c*T*Real.log T) * (K * Real.log T / rootHeight T) =
    K/c/rootHeight T by field_simp]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hk.le) hr.le

theorem ae_flat_interval : ∀ᵐ α : ℝ, IntervalLaw α (fun _ => 0) := by
  obtain ⟨C,hC,h⟩ := ae_sharp_power
  have he : Tendsto (fun T : ℝ => C * Real.log T / rootHeight T) atTop (𝓝 0) := by
    have hlim := (Real.log_div_self_tendsto_zero.comp root_top).const_mul (C*32)
    rw [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    have heq := congrArg Real.log (root_identity ht)
    rw [Real.log_pow] at heq
    push_cast at heq
    change C*32*(Real.log (rootHeight T)/rootHeight T) = _
    rw [← heq]
    ring
  filter_upwards [h] with α hα
  intro ε hε
  filter_upwards [hα,he.eventually_lt_const hε] with T ht he'
  intro x hx y hy
  simpa using (ht x hx y hy).1.trans_lt he'

/-- Almost every fixed scale satisfies the FSZ law with its arithmetic profile. -/
theorem ae_interval_conjecture :
    ∀ᵐ α : ℝ, α ≠ 0 ∧ Nonresonant |α| ∧ IntervalLaw α (fun _ => 0) := by
  have hn (x : ℝ) : ∀ᵐ α : ℝ, α ≠ x := by
    rw [ae_iff]
    simp
  have hf (n m : ℕ) : ∀ᵐ α : ℝ, 0 < n →
      omega |α| n ≠ Real.log m := by
    let w := Real.log m / (2*Real.pi*n)
    filter_upwards [hn w,hn (-w)] with α h₁ h₂ hpos he
    have he' : |α| = w := by
      apply (eq_div_iff (by positivity : 2*Real.pi*(n:ℝ) ≠ 0)).mpr
      unfold omega at he
      push_cast at he
      rwa [mul_comm]
    rcases le_total 0 α with h|h
    · rw [abs_of_nonneg h] at he'
      exact h₁ he'
    · rw [abs_of_nonpos h] at he'
      exact h₂ (by linarith)
  filter_upwards [hn 0,ae_flat_interval,ae_all_iff.mpr (fun n => ae_all_iff.mpr (hf n))]
    with α hα h h'
  exact ⟨hα,fun n m hp _ => h' n m hp,h⟩

#print axioms ae_sharp_power
#print axioms ae_interval_conjecture

end RiemannResearch.Analysis.FZInterval
