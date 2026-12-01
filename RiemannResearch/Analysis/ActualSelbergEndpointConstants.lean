/-
Copyright (c) 2026 RiemannResearch contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergEndpointPenalty

/-!
# Optimal constants for the strict Selberg slopes

Baluyot, *On the zeros of Riemann's zeta-function*, Theorem 1.2.1, gives
density at each fixed slope below 8/7. This file uses that family explicitly
to make the discounted suprema finite. The size of its constants as the
slope approaches 8/7 remains arithmetic. Taking the suprema over all strikes
retains the actual inclusive counts at every height starting at 2.
-/

noncomputable section
open Filter Set

namespace RiemannResearch.Analysis.ActualZeroOrdinate

private def discountedStrikeRatios (δ : ℝ) : Set ℝ :=
  {z | ∃ v : ℝ, 0 ≤ v ∧ endpointStrikePenalty v * Real.exp (-(δ*v)) = z}

/-- Least height-uniform constant at slope 8/7−δ, floored at one. The
strict-slope literature ensures finiteness whenever δ is positive. -/
def bestSubcriticalDensityConstant (δ : ℝ) : ℝ := sSup (discountedStrikeRatios δ)

private theorem discounted_le_iff {v δ K : ℝ} :
    endpointStrikePenalty v * Real.exp (-(δ*v)) ≤ K ↔
      endpointStrikePenalty v ≤ K * Real.exp (δ*v) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]

private theorem discounted_nonempty (δ : ℝ) : (discountedStrikeRatios δ).Nonempty :=
  ⟨_, 0, le_rfl, rfl⟩

private theorem discounted_bdd (h : ConreyBaluyotDensityHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove (discountedStrikeRatios δ) := by
  obtain ⟨K,_,hK⟩ := conreyBaluyotDensity_iff_subexponential_penalty.mp h δ hδ
  refine ⟨K, ?_⟩
  rintro z ⟨v,hv,rfl⟩
  exact discounted_le_iff.mpr (hK v hv)

/-- Exact universal property of the least discounted endpoint constant. -/
theorem bestSubcriticalDensityConstant_le_iff (h : ConreyBaluyotDensityHypothesis)
    {δ K : ℝ} (hδ : 0 < δ) :
    bestSubcriticalDensityConstant δ ≤ K ↔
      ∀ v : ℝ, 0 ≤ v → endpointStrikePenalty v ≤ K * Real.exp (δ*v) := by
  constructor
  · intro hc v hv
    exact discounted_le_iff.mp ((le_csSup (discounted_bdd h hδ)
      (show _ ∈ discountedStrikeRatios δ from ⟨v,hv,rfl⟩)).trans hc)
  · intro hv
    apply csSup_le (discounted_nonempty δ)
    rintro z ⟨v,hv₀,rfl⟩
    exact discounted_le_iff.mpr (hv v hv₀)

/-- The same constant is optimal for the actual height/abscissa ratios,
with the floor at one kept explicit. -/
theorem bestSubcriticalDensityConstant_le_iff_actual (h : ConreyBaluyotDensityHypothesis)
    {δ K : ℝ} (hδ : 0 < δ) :
    bestSubcriticalDensityConstant δ ≤ K ↔ 1 ≤ K ∧
      ∀ T σ : ℝ, 2 ≤ T → σ ∈ Icc (1/2 : ℝ) 1 →
        endpointDensityRatio T σ ≤ K * Real.exp (δ*densityStrike T σ) := by
  rw [bestSubcriticalDensityConstant_le_iff h hδ]
  constructor
  · intro hk
    have hk₀ := (one_le_endpointStrikePenalty 0).trans (hk 0 le_rfl)
    refine ⟨by simpa using hk₀, ?_⟩
    intro T σ hT hσ
    have hu : 0 ≤ densityStrike T σ :=
      mul_nonneg (sub_nonneg.mpr hσ.1) (Real.log_nonneg (by linarith))
    exact (endpointDensityRatio_le_penalty hT hσ).trans (hk _ hu)
  · rintro ⟨hK,hc⟩ v hv
    apply (endpointStrikePenalty_le_iff _ _).mpr
    refine ⟨hK.trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_exp (mul_nonneg hδ.le hv))), ?_⟩
    intro T σ hT hσ huv
    exact (hc T σ hT hσ).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hδ.le)) (by linarith))

theorem bestSubcriticalDensityConstant_antitone (h : ConreyBaluyotDensityHypothesis) :
    AntitoneOn bestSubcriticalDensityConstant (Ioi (0 : ℝ)) := by
  intro δ hδ η hη hδη
  apply (bestSubcriticalDensityConstant_le_iff h hη).mpr
  have h₁ := ((bestSubcriticalDensityConstant_le_iff_actual h hδ).mp le_rfl).1
  intro v hv
  exact (((bestSubcriticalDensityConstant_le_iff h hδ).mp le_rfl) v hv).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδη hv))
      (by linarith))

/-- The logarithm of the optimal constant is convex in the gap. Thus two
established strict-slope constants interpolate multiplicatively, at every
intermediate gap and with all physical heights retained. -/
theorem log_bestSubcriticalDensityConstant_convex (h : ConreyBaluyotDensityHypothesis)
    {δ η t : ℝ} (hδ : 0 < δ) (hη : 0 < η) (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.log (bestSubcriticalDensityConstant (t*δ+(1-t)*η)) ≤
      t * Real.log (bestSubcriticalDensityConstant δ) +
        (1-t) * Real.log (bestSubcriticalDensityConstant η) := by
  let gap := t*δ+(1-t)*η
  have hgap : 0 < gap := by
    dsimp [gap]
    by_cases h₀ : t=0
    · simpa [h₀] using hη
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h₀)) hδ)
        (mul_nonneg (sub_nonneg.mpr ht.2) hη.le)
  have hpos (s : ℝ) (hs : 0 < s) : 0 < bestSubcriticalDensityConstant s :=
    zero_lt_one.trans_le (((bestSubcriticalDensityConstant_le_iff_actual h hs).mp le_rfl).1)
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (hpos gap hgap)]
  apply (bestSubcriticalDensityConstant_le_iff h hgap).mpr
  intro v hv
  have hp := zero_lt_one.trans_le (one_le_endpointStrikePenalty v)
  have hbound (s : ℝ) (hs : 0 < s) :
      Real.log (endpointStrikePenalty v) ≤ Real.log (bestSubcriticalDensityConstant s) + s*v := by
    have hlog := Real.log_le_log hp (((bestSubcriticalDensityConstant_le_iff h hs).mp le_rfl) v hv)
    rwa [Real.log_mul (hpos s hs).ne' (Real.exp_ne_zero _),Real.log_exp] at hlog
  rw [← Real.exp_add,← Real.exp_log hp]
  apply Real.exp_le_exp.mpr
  dsimp only [gap]
  nlinarith only [mul_le_mul_of_nonneg_left (hbound δ hδ) ht.1,
    mul_le_mul_of_nonneg_left (hbound η hη) (sub_nonneg.mpr ht.2)]

/-- Along any positive null sequence, one obtains exactly the same constant
at the endpoint as a frequently occurring upper bound for the strict slopes. -/
theorem endpointPenalty_le_iff_frequently_le_bestConstants
    (h : ConreyBaluyotDensityHypothesis) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hzero : Tendsto δ atTop (nhds 0)) (K : ℝ) :
    (∀ v : ℝ, 0 ≤ v → endpointStrikePenalty v ≤ K) ↔
      ∃ᶠ n in atTop, bestSubcriticalDensityConstant (δ n) ≤ K := by
  constructor
  · intro hK
    have hk := (one_le_endpointStrikePenalty 0).trans (hK 0 le_rfl)
    apply (Eventually.of_forall ?_).frequently
    intro n
    apply (bestSubcriticalDensityConstant_le_iff h (hδ n)).mpr
    intro v hv
    exact (hK v hv).trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_exp (mul_nonneg (hδ n).le hv)))
  · intro hK
    intro v hv
    by_contra! hlt
    have hlim : Tendsto (fun n => K * Real.exp (δ n * v)) atTop (nhds K) := by
      simpa only [Function.comp_def,zero_mul,Real.exp_zero,mul_one] using
        (tendsto_const_nhds (x := K)).mul
          ((Real.continuous_exp.tendsto (0*v)).comp (hzero.mul_const v))
    obtain ⟨n,hn,hn'⟩ := (hK.and_eventually (hlim.eventually_lt_const hlt)).exists
    exact (not_lt_of_ge (((bestSubcriticalDensityConstant_le_iff h (hδ n)).mp hn) v hv)) hn'

/-- A bounded subsequence of best constants characterizes the endpoint.
No uniformity of the large-height thresholds in the source is required. -/
theorem endpointDensity_iff_frequently_bounded_bestConstants
    (h : ConreyBaluyotDensityHypothesis) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hzero : Tendsto δ atTop (nhds 0)) :
    UniformSelbergDensity (8/7) ↔
      ∃ K : ℝ, ∃ᶠ n in atTop, bestSubcriticalDensityConstant (δ n) ≤ K := by
  rw [endpointDensity_iff_bounded_strikePenalty]
  exact exists_congr (endpointPenalty_le_iff_frequently_le_bestConstants h hδ hzero)

/-- Endpoint failure forces the least constants along every positive null
sequence to escape every finite bound. -/
theorem bestConstants_tendsto_top_of_endpoint_failure
    (h : ConreyBaluyotDensityHypothesis) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hzero : Tendsto δ atTop (nhds 0))
    (hf : ¬ UniformSelbergDensity (8/7)) :
    Tendsto (fun n => bestSubcriticalDensityConstant (δ n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  have hn : ¬ ∃ᶠ n in atTop, bestSubcriticalDensityConstant (δ n) ≤ K :=
    fun hh => hf ((endpointDensity_iff_frequently_bounded_bestConstants h hδ hzero).mpr ⟨K,hh⟩)
  change ¬ ¬ (∀ᶠ n : ℕ in atTop, ¬ bestSubcriticalDensityConstant (δ n) ≤ K) at hn
  filter_upwards [not_not.mp hn] with n hh
  exact (lt_of_not_ge hh).le

/-- When the endpoint holds, the optimal constants along every positive
sequence of gaps tending to zero converge to the optimal endpoint constant. -/
theorem bestConstants_tendsto_endpointConstant
    (h : ConreyBaluyotDensityHypothesis) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hzero : Tendsto δ atTop (nhds 0))
    (he : UniformSelbergDensity (8/7)) :
    Tendsto (fun n => bestSubcriticalDensityConstant (δ n)) atTop
      (nhds (bestSubcriticalDensityConstant 0)) := by
  obtain ⟨M,hM⟩ := endpointDensity_iff_bounded_strikePenalty.mp he
  have hbb : BddAbove (discountedStrikeRatios 0) := by
    refine ⟨M,?_⟩
    rintro z ⟨v,hv,rfl⟩
    simpa only [zero_mul,neg_zero,Real.exp_zero,mul_one] using hM v hv
  have hsup (v : ℝ) (hv : 0 ≤ v) : endpointStrikePenalty v ≤ bestSubcriticalDensityConstant 0 := by
    have hh := le_csSup hbb (show _ ∈ discountedStrikeRatios 0 from ⟨v,hv,rfl⟩)
    simpa only [bestSubcriticalDensityConstant,zero_mul,neg_zero,Real.exp_zero,mul_one] using hh
  have hpos := (one_le_endpointStrikePenalty 0).trans (hsup 0 le_rfl)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hbad : ¬ ∃ᶠ n in atTop, bestSubcriticalDensityConstant (δ n) ≤ a := by
      intro hh
      have hf := (endpointPenalty_le_iff_frequently_le_bestConstants h hδ hzero a).mpr hh
      apply not_le_of_gt ha
      apply csSup_le (discounted_nonempty 0)
      rintro z ⟨v,hv,rfl⟩
      simpa only [zero_mul,neg_zero,Real.exp_zero,mul_one] using hf v hv
    change ¬ ¬ (∀ᶠ n : ℕ in atTop, ¬ bestSubcriticalDensityConstant (δ n) ≤ a) at hbad
    filter_upwards [not_not.mp hbad] with n hn
    exact lt_of_not_ge hn
  · intro b hb
    filter_upwards with n
    apply lt_of_le_of_lt _ hb
    apply (bestSubcriticalDensityConstant_le_iff h (hδ n)).mpr
    intro v hv
    exact (hsup v hv).trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_exp (mul_nonneg (hδ n).le hv)))

private theorem power_discount_le {δ b v : ℝ} (hδ : 0 < δ) (hb : 0 < b) (hv : 0 ≤ v) :
    (1+v)^b * Real.exp (-(δ*v)) ≤ (b/δ)^b * Real.exp (δ-b) := by
  have hx : 0 < 1+v := by linarith
  have hr := div_pos hb hδ
  rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hr,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hr)
  rw [Real.log_div hx.ne' hr.ne'] at hh
  have he : b*((1+v)/(b/δ)-1) = δ*(1+v)-b := by field_simp <;> ring
  have hc := mul_le_mul_of_nonneg_left hh hb.le
  rw [he] at hc
  linarith

/-- Exact polynomial transfer, including the constant. One only needs slope
gaps in (0,b]. The extremizing gap for a strike v is b/(1+v). -/
theorem endpointPenalty_le_polynomial_iff_bestConstants
    (h : ConreyBaluyotDensityHypothesis) {K b : ℝ} (hK : 0 ≤ K) (hb : 0 < b) :
    (∀ v : ℝ, 0 ≤ v → endpointStrikePenalty v ≤ K*(1+v)^b) ↔
      ∀ δ : ℝ, 0 < δ → δ ≤ b →
        bestSubcriticalDensityConstant δ ≤ K * ((b/δ)^b * Real.exp (δ-b)) := by
  constructor
  · intro hf δ hδ _
    apply csSup_le (discounted_nonempty δ)
    rintro z ⟨v,hv,rfl⟩
    calc
      _ ≤ (K*(1+v)^b)*Real.exp (-(δ*v)) :=
        mul_le_mul_of_nonneg_right (hf v hv) (Real.exp_nonneg _)
      _ = K*((1+v)^b*Real.exp (-(δ*v))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (power_discount_le hδ hb hv) hK
  · intro hC v hv
    have hv₁ : 0 < 1+v := by linarith
    let δ := b/(1+v)
    have hδ : 0 < δ := div_pos hb hv₁
    have hδb : δ ≤ b := (div_le_iff₀ hv₁).mpr (by nlinarith [mul_nonneg hb.le hv])
    have hcancel : δ-b+δ*v = 0 := by dsimp [δ]; field_simp; ring
    have hquot : b/δ = 1+v := by dsimp [δ]; field_simp
    have hh := ((bestSubcriticalDensityConstant_le_iff h hδ).mp (hC δ hδ hδb)) v hv
    calc
      _ ≤ _ := hh
      _ = K*(1+v)^b := by
        rw [hquot, show K*((1+v)^b*Real.exp (δ-b))*Real.exp (δ*v) =
          (K*(1+v)^b)*(Real.exp (δ-b)*Real.exp (δ*v)) by ring,
          ← Real.exp_add, hcancel,Real.exp_zero,mul_one]

/-- Polynomial blow-up K δ^(−b) on gaps up to δ₀ gives the optimized bound
with coefficient K exp(b) at every strike v≥b/δ₀. -/
theorem endpointPenalty_le_of_power_blowup (h : ConreyBaluyotDensityHypothesis)
    {K b δ₀ v : ℝ} (hb : 0 < b) (hδ₀ : 0 < δ₀) (hv : b/δ₀ ≤ v)
    (hC : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → bestSubcriticalDensityConstant δ ≤ K*δ^(-b)) :
    endpointStrikePenalty v ≤ K * Real.exp b * (v/b)^b := by
  have hvp : 0 < v := (div_pos hb hδ₀).trans_le hv
  have hratio := div_pos hb hvp
  have hr : b/v ≤ δ₀ := (div_le_iff₀ hvp).mpr (by
    linarith only [(div_le_iff₀ hδ₀).mp hv])
  have hf := ((bestSubcriticalDensityConstant_le_iff h hratio).mp (hC _ hratio hr)) v hvp.le
  rw [div_mul_cancel₀ _ hvp.ne',Real.rpow_neg hratio.le,
    ← Real.inv_rpow hratio.le,inv_div] at hf
  linarith only [hf]

private theorem sqrt_discount_le {B δ v : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hv : 0 ≤ v) :
    2*Real.sqrt (B*(1+v)) - δ*v ≤ B/δ+δ := by
  let t := Real.sqrt (B*(1+v))
  have ht : t^2 = B*(1+v) := Real.sq_sqrt (mul_nonneg hB.le (by linarith))
  have hsq := sq_nonneg (B-δ*t)
  have hmain : 2*δ*t ≤ B+δ^2*(1+v) := by
    apply (mul_le_mul_iff_right₀ hB).mp
    nlinarith only [hsq,show δ^2*t^2 = δ^2*(B*(1+v)) by rw [ht]]
  have hh : 2*t-δ*v-δ ≤ B/δ := (le_div_iff₀ hδ).mpr (by nlinarith only [hmain])
  dsimp only [t] at hh
  linarith only [hh]

/-- Exact square-root-exponential transfer. For v≥0 the extremizing gap
is B/sqrt(B(1+v)), which lies in (0,sqrt B]. -/
theorem endpointPenalty_le_sqrtExp_iff_bestConstants
    (h : ConreyBaluyotDensityHypothesis) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 < B) :
    (∀ v : ℝ, 0 ≤ v → endpointStrikePenalty v ≤ K * Real.exp (2*Real.sqrt (B*(1+v)))) ↔
      ∀ δ : ℝ, 0 < δ → δ ≤ Real.sqrt B →
        bestSubcriticalDensityConstant δ ≤ K * Real.exp (B/δ+δ) := by
  constructor
  · intro hp δ hδ _
    apply csSup_le (discounted_nonempty δ)
    rintro z ⟨v,hv,rfl⟩
    calc
      _ ≤ (K * Real.exp (2*Real.sqrt (B*(1+v)))) * Real.exp (-(δ*v)) :=
        mul_le_mul_of_nonneg_right (hp v hv) (Real.exp_nonneg _)
      _ = K * Real.exp (2*Real.sqrt (B*(1+v))-δ*v) := by rw [Real.exp_sub,Real.exp_neg]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sqrt_discount_le hB hδ hv)) hK
  · intro hc v hv
    let t := Real.sqrt (B*(1+v))
    let δ := B/t
    have hx : 0 < 1+v := by linarith
    have htp : 0 < t := Real.sqrt_pos.mpr (mul_pos hB hx)
    have ht2 : t^2 = B*(1+v) := Real.sq_sqrt (mul_nonneg hB.le hx.le)
    have hδ : 0 < δ := div_pos hB htp
    have hBt : Real.sqrt B ≤ t := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hB.le hv])
    have hδb : δ ≤ Real.sqrt B := (div_le_iff₀ htp).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hBt (Real.sqrt_nonneg B),Real.sq_sqrt hB.le])
    have hrecip : B/δ = t := by dsimp [δ]; field_simp
    have htδ : δ*(1+v)=t := by
      dsimp [δ]; rw [div_mul_eq_mul_div,div_eq_iff htp.ne']; nlinarith only [ht2]
    have he : B/δ+δ+δ*v = 2*t := by rw [hrecip]; nlinarith only [htδ]
    have hh := ((bestSubcriticalDensityConstant_le_iff h hδ).mp (hc δ hδ hδb)) v hv
    rwa [mul_assoc,← Real.exp_add,he] at hh

#print axioms bestSubcriticalDensityConstant_le_iff_actual
#print axioms log_bestSubcriticalDensityConstant_convex
#print axioms endpointDensity_iff_frequently_bounded_bestConstants
#print axioms endpointPenalty_le_polynomial_iff_bestConstants
#print axioms endpointPenalty_le_of_power_blowup
#print axioms bestConstants_tendsto_endpointConstant
#print axioms endpointPenalty_le_sqrtExp_iff_bestConstants

end RiemannResearch.Analysis.ActualZeroOrdinate
