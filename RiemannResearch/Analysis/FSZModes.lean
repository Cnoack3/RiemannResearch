import RiemannResearch.Analysis.FZKernelSum
import RiemannResearch.Analysis.FZLandauDecay
import RiemannResearch.Analysis.FZExactRH
import RiemannResearch.Analysis.FZActualPrimitive
import RiemannResearch.Analysis.FZWeakLimits
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.FZGrowingBand
import RiemannResearch.Analysis.FZAnnularRH
import RiemannResearch.Analysis.FZMetricPacket

/-!
# The logarithmic interval band

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, Conjecture 3 and
Theorem 2. We use the absolute log-frequency |u|, so the two signs stand
for conjugate terms in the sum (1.5). The argument needs cancellation
only at the multiples of a single frequency and only above the Landau band.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate GeneralFrequencyFMZ

def UpperBand (α : ℝ) : Prop :=
  ∀ A ε : ℝ, 1 < A → 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ k : ℤ,
    2 * Real.log T - 5 * Real.log (Real.log T) ≤ |omega α k| →
    |omega α k| ≤ A * Real.log T → ‖ordinateSum T (omega α k)‖ / T ≤ ε

def ConjectureThree : Prop :=
  ∀ A ε : ℝ, 1 < A → 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
    2 * Real.log T - 5 * Real.log (Real.log T) ≤ |u| →
    |u| ≤ A * Real.log T → ‖ordinateSum T u‖ / T ≤ ε

theorem ConjectureThree.upper (h : ConjectureThree) (α : ℝ) : UpperBand α := by
  intro A ε hA he
  filter_upwards [h A ε hA he] with T ht
  exact fun k => ht (omega α k)

/-- Contribution of an upper-band mode, including its normalization by T. -/
def highMode (α T : ℝ) (k : ℤ) : ℝ :=
  if 2 * Real.log T - 5 * Real.log (Real.log T) ≤ |omega α k| then
    ‖ordinateSum T (omega α k)‖ / T else 0

/-- Only an L¹ estimate is needed. The denominator is log T even if very few
modes lie in the upper band. -/
def MeanBand (α : ℝ) : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ B * Real.log T →
    (∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), highMode α T k) ≤ ε * Real.log T

theorem UpperBand.mean {α : ℝ} (ha : 0 < α) (h : UpperBand α) : MeanBand α := by
  intro B ε hb he
  let a := 2 * π * α
  have ha' : 0 < a := by unfold a; positivity
  let δ := ε / (4 * B + 1)
  have hd : 0 < δ := by unfold δ; positivity
  let A := 2 + 2 * a * B
  have hA : 1 < A := by unfold A; nlinarith [mul_pos ha' hb]
  filter_upwards [h A δ hA hd, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ht hl
  intro n hn
  let S := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  have hpt (k : ℤ) (hk : k ∈ S) : highMode α T k ≤ δ := by
    unfold highMode
    split
    · next hki =>
      apply ht k hki
      have hkb : |(k : ℝ)| ≤ 2 * (n : ℝ) := by
        exact_mod_cast (show |k| ≤ 2 * (n : ℤ) from abs_le.mpr (Finset.mem_Icc.mp hk))
      rw [show omega α k = a * (k : ℝ) by unfold omega a; ring, abs_mul, abs_of_pos ha']
      unfold A
      linarith [mul_le_mul_of_nonneg_left hkb ha'.le, mul_le_mul_of_nonneg_left hn ha'.le]
    · exact hd.le
  refine (Finset.sum_le_sum hpt).trans ?_
  have hc : S.card = 4 * n + 1 := by unfold S; rw [Int.card_Icc]; omega
  rw [Finset.sum_const,nsmul_eq_mul,hc]
  push_cast
  calc
    _ ≤ ((4 * B + 1) * Real.log T) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ = ε * Real.log T := by unfold δ; field_simp

private theorem mode_bound (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, a ≤ |u| →
      ‖mainMode u‖ ≤ C * Real.exp (-|u| / 4) ∧
      ∀ T : ℝ, 1 < T → |u| ≤ Real.log T / 4 →
        ‖ordinateMode T u‖ ≤ C * Real.exp (-|u| / 4) := by
  obtain ⟨D,hD,F⟩ := landau_exp_band ha
  refine ⟨D,hD,fun u hu => ?_⟩
  have h (T : ℝ) (ht : 1 < T) (hh : |u| ≤ Real.log T / 4) :
      ‖ordinateMode T u‖ ≤ D * Real.exp (-|u| / 4) := by
    have hp : 0 < T := by linarith
    rw [GrowingBand.mode_norm hp (abs_pos.mp (ha.trans_le hu)),rh_exact rh, div_le_iff₀ hp]
    exact (F T u ht hu hh).trans_eq (by ring)
  refine ⟨le_of_tendsto (ordinateMode_limit u).norm ?_, h⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * |u|)] with T ht hl
  exact h T ht (by linarith)

/-- Above a quarter of log T and up to the lower end of (1.5) the
normalized error is uniformly small. -/
theorem transition (rh : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.log T / 4 ≤ |u| →
      |u| ≤ 2 * Real.log T - 5 * Real.log (Real.log T) → GrowingBand.err T u ≤ ε := by
  obtain ⟨C,hC,H⟩ := GrowingBand.envelope rh (show (0 : ℝ) < 1 by norm_num)
  have ht := Real.tendsto_log_atTop
  have aux {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
      ∀ᶠ T : ℝ in atTop, C * Real.exp (-(f T)) < ε / 2 := by
    have hx := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hf)).const_mul C
    rw [mul_zero] at hx
    exact hx.eventually_lt_const (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_ge_atTop 4,
    aux (ht.atTop_div_const (by norm_num : (0 : ℝ)<16)),
    aux ((ht.comp ht).atTop_div_const (by norm_num : (0 : ℝ)<2))] with T hT hl h₁ h₂
  intro u hu hv
  have hl' := Real.log_nonneg (by linarith : 1 ≤ Real.log T)
  apply (H T |u| u (by linarith) hT (by linarith) rfl (by linarith)).trans
  have hsmall : C * Real.exp (-|u| / 4) ≤ ε / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -|u| / 4 ≤ -(Real.log T / 16) by linarith)) hC.le) h₁.le
  have hpow : (Real.log T) ^ 2 = Real.exp (2 * Real.log (Real.log T)) := by
    rw [two_mul,Real.exp_add,Real.exp_log (by linarith : 0 < Real.log T),pow_two]
  have hlarge : C * (Real.log T) ^ 2 * Real.exp (|u| / 2) / T ≤ ε / 2 := by
    refine le_trans ?_ h₂.le
    change _ ≤ C * Real.exp (-(Real.log (Real.log T) / 2))
    rw [div_le_iff₀ hT,hpow,mul_assoc,← Real.exp_add]
    conv_rhs => rhs; rw [← Real.exp_log hT]
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
  linarith

private theorem rate_ge {k : ℤ} (hk : k ≠ 0) :
    1 ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ ‖rate k‖ := by
  have hk' : 1 ≤ |(k : ℝ)| := by
    rcases lt_or_gt_of_ne hk with h|h
    · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ -k by omega)) (neg_le_abs _)
    · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ k by omega)) (le_abs_self _)
  refine ⟨hk',?_⟩
  simp only [rate,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

theorem center_identity {α : ℝ} (ha : 0 < α) {G : ℝ → ℝ} (hp : Profile α G)
    (T : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ‖rate k‖ * ‖pair (centered α G T) (wave k)‖ = GrowingBand.err T (omega α k) := by
  rw [← norm_mul,pair_centered α T hp.cont (wave_cont k), int_wave,if_neg hk,
    mul_zero,sub_zero,mul_sub,primitive_wave,reading_wave ha,hp.modes k hk,
    neg_sub_neg,norm_sub_rev]
  rfl

/-- The normalized primitive has vanishing total Fourier mass on every
fixed multiple of the log scale. All endpoints use the same estimate. -/
theorem small_primitive_mean (rh : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {G : ℝ → ℝ} (hp : Profile α G) (hub : MeanBand α)
    {B ε : ℝ} (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ B * Real.log T →
      (∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), ‖pair (centered α G T) (wave k)‖) ≤ ε := by
  let a := 2 * π * α
  have ha' : 0 < a := by unfold a; positivity
  obtain ⟨C,hC,h⟩ := mode_bound rh ha'
  let g (k : ℤ) := 2 * C * Real.exp (-(a / 4) * |(k : ℝ)|)
  have hg : Summable g := (mode_tail_summable (show 0 < a / 4 by positivity)).mul_left _
  have hg0 (k : ℤ) : 0 ≤ g k := by unfold g; positivity
  let p (T : ℝ) (k : ℤ) := ‖pair (centered α G T) (wave k)‖
  let m (T : ℝ) (k : ℤ) := min (p T k) (g k)
  have hm (T : ℝ) (k : ℤ) : 0 ≤ m T k := le_min (norm_nonneg _) (hg0 _)
  have hdom (T : ℝ) (k : ℤ) : ‖m T k‖ ≤ g k := by
    rw [Real.norm_of_nonneg (hm T k)]
    exact min_le_right _ _
  have ht : Tendsto (fun T => ∑' k, m T k) atTop (𝓝 0) := by
    rw [← show (∑' _ : ℤ, (0 : ℝ)) = 0 by simp]
    apply tendsto_tsum_of_dominated_convergence hg
    · intro k
      have hw := (wave_test ha hp k).norm
      rw [norm_zero] at hw
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
        (fun T => hm T k) (fun _ => min_le_left _ _)
    · exact Eventually.of_forall hdom
  let δ := ε / (8 * a * (4 * B + 2))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [ht.eventually_lt_const (show 0 < ε / 2 by positivity),
    hub B δ hb hd, transition rh hd, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hmT hhi hmid hT hl
  intro n hn
  have hL := Real.log_pos hT
  have hT' : 0 < T := by linarith
  let S := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  let e (k : ℤ) := 4 * a * (δ + highMode α T k) / Real.log T
  have hhigh (k : ℤ) : 0 ≤ highMode α T k := by unfold highMode; split <;> positivity
  have hpt (k : ℤ) (_hk : k ∈ S) : p T k ≤ m T k + e k := by
    have hp' := hhigh k
    have he' : 0 ≤ e k := by unfold e; positivity
    have hmin : p T k ≤ g k + e k → p T k ≤ m T k + e k := by
      unfold m
      rcases le_total (p T k) (g k) with h₁|h₁
      · rw [min_eq_left h₁]; exact fun _ => le_add_of_nonneg_right he'
      · rw [min_eq_right h₁]; exact id
    apply hmin
    by_cases h0 : k = 0
    · subst k
      have hz : p T 0 = 0 := by
        have hi : (∫ x, M α T x - G x ∂unitMeasure) =
            (∫ x, M α T x ∂unitMeasure) - ∫ x, G x ∂unitMeasure :=
          integral_sub (int_M α T) (on_unit hp.cont)
        unfold p
        rw [pair_centered α T hp.cont (wave_cont 0), int_wave, if_pos rfl]
        simp [pair,wave_zero,hi,integral_complex_ofReal]
      rw [hz]
      exact add_nonneg (hg0 _) he'
    obtain ⟨hk1,hkr⟩ := rate_ge h0
    have hv : |omega α k| = a * |(k : ℝ)| := by
      rw [show omega α k = a * (k : ℝ) by unfold omega a; ring, abs_mul, abs_of_pos ha']
    have hva : a ≤ |omega α k| := hv.symm ▸ le_mul_of_one_le_right ha'.le hk1
    have hge : g k = 2 * C * Real.exp (-|omega α k| / 4) := by
      unfold g
      rw [hv,show -(a / 4) * |(k : ℝ)| = -(a * |(k : ℝ)|) / 4 by ring]
    have hr := hk1.trans hkr
    have heq : ‖rate k‖ * p T k = GrowingBand.err T (omega α k) := center_identity ha hp T h0
    have hmain := (h _ hva).1
    have htr : GrowingBand.err T (omega α k) ≤
        ‖ordinateMode T (omega α k)‖ + ‖mainMode (omega α k)‖ := norm_sub_le _ _
    rcases le_total |omega α k| (Real.log T / 4) with hi | hi
    · have hpair := le_mul_of_one_le_left (show 0 ≤ p T k from norm_nonneg _) hr
      rw [hge]
      linarith [(h _ hva).2 T hT hi]
    have hed : δ + highMode α T k ≤ ‖rate k‖ * e k := by
      unfold e
      rw [← mul_div_assoc, le_div_iff₀ hL]
      rw [hv] at hi
      linarith [mul_le_mul_of_nonneg_right hi (add_nonneg hd.le hp'),
        mul_le_mul_of_nonneg_left hkr (mul_nonneg ha'.le (add_nonneg hd.le hp'))]
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hr)).mp
    rw [mul_add,heq]
    have hgg := le_mul_of_one_le_left (hg0 k) hr
    rcases le_total |omega α k| (2 * Real.log T - 5 * Real.log (Real.log T)) with hm'|hm'
    · linarith [hmid _ hi hm',(hg0 k)]
    rw [highMode, if_pos hm', ← GrowingBand.mode_norm hT' (abs_pos.mp (ha'.trans_le hva))] at hed
    rw [hge] at hgg ⊢
    linarith [norm_nonneg (mainMode (omega α k))]
  have hc : (S.card : ℝ) = 4 * (n : ℝ) + 1 := by
    have hcard : S.card = 4 * n + 1 := by unfold S; rw [Int.card_Icc]; omega
    rw [hcard]; push_cast; ring
  have htotal : ∑ k ∈ S, e k ≤ ε / 2 := by
    unfold e
    rw [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hc]
    have hsu : ∑ k ∈ S, highMode α T k ≤ δ * Real.log T := hhi n hn
    calc
      _ ≤ 4 * a * ((4 * B + 2) * Real.log T * δ) / Real.log T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_right hn hd.le,
            mul_le_mul_of_nonneg_right hl hd.le]) (by positivity)) hL.le
      _ = ε / 2 := by unfold δ; field_simp; ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  have hms : Summable (m T) := Summable.of_norm_bounded hg (hdom T)
  linarith [hms.sum_le_tsum S (fun k _ => hm T k)]

theorem small_primitive_band (rh : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {G : ℝ → ℝ} (hp : Profile α G) (hub : UpperBand α)
    {B ε : ℝ} (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ B * Real.log T →
      (∑ k ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)), ‖pair (centered α G T) (wave k)‖) ≤ ε :=
  small_primitive_mean rh ha hp (hub.mean ha) hb he

end RiemannResearch.Analysis.FZInterval

end
