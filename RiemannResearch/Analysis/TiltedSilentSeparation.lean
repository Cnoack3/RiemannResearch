import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwoPrimeTailEnergy
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.TiltedBandwidth
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Separate cofinal tests for the strict silent criterion

The two diagonal tests may run on unrelated sequences of blocks and heights.
An upward step of the dyadic twin rate eventually cannot cross the whole
open band. At the endpoints we keep the strict exponential tests at finite
height, without inferring strict passage from a non-strict limit.
The neutral two-prime test can use a third sequence of heights.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent
open ActualZeroOrdinate ActualZeroCollisionCertificate UnifiedPrimeOrdinate
open PrimeTupleCountLaws TwoPrimeTail

private def countBlock (X : ℕ) :=
  (Ioc X (2 * X)).filter fun n => n.Prime ∧ (n+2).Prime

private theorem count_step (X : ℕ) :
    (countBlock (X + 1)).card ≤ (countBlock X).card + 2 := by
  have h : countBlock (X + 1) ⊆ countBlock X ∪ Ioc (2 * X) (2*(X + 1)) := by
    intro n hn
    obtain ⟨hI,hp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hI
    apply mem_union.mpr
    by_cases h : n ≤ 2 * X
    · exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,h⟩,hp⟩)
    · exact Or.inr (mem_Ioc.mpr ⟨by omega,hu⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ioc]
  omega

private theorem scale_step {x : ℝ} (hx : 1 ≤ x) (hl : 3 ≤ Real.log x) :
    Real.log (x + 1) ^ 2 / (x + 1) ≤ Real.log x ^ 2 / x := by
  have hp : 0 < x := by linarith
  have hi : 1 / x ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hh := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
  rw [Real.log_div (by positivity) hp.ne', add_div, div_self hp.ne'] at hh
  have hb : Real.log (x + 1) ≤ Real.log x + 1 / x := by linarith
  rw [div_le_div_iff₀ (by positivity) hp]
  calc
    _ ≤ (Real.log x + 1 / x) ^ 2 * x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hb 2) hp.le
    _ = Real.log x ^ 2 * x + 2 * Real.log x + 1 / x := by field_simp; ring
    _ ≤ _ := by nlinarith [sq_nonneg (Real.log x - 3)]

/-- Only two new candidate starts can enter in a unit step. -/
theorem eventually_no_jump :
    ∀ᶠ X : ℕ in atTop, rate twin X ≤ S / 2 → rate twin (X + 1) < 3 * S / 2 := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_def, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3,
    (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const (half_pos S_pos)]
    with X hx hl hsmall
  intro h
  rw [twin_rate] at h ⊢
  change Real.log (X:ℝ) ^ 2 / X * ((countBlock X).card : ℝ) ≤ S / 2 at h
  change Real.log (X:ℝ) ^ 2 / X < S / 2 at hsmall
  change Real.log ((X + 1 : ℕ):ℝ) ^ 2 / ((X + 1 : ℕ):ℝ) * ((countBlock (X + 1)).card : ℝ) < _
  rw [Nat.cast_add, Nat.cast_one]
  have hs := scale_step (x := X) (by exact_mod_cast hx) hl
  have hc : ((countBlock (X + 1)).card : ℝ) ≤ (countBlock X).card + (2:ℝ) := by
    exact_mod_cast count_step X
  refine lt_of_le_of_lt (mul_le_mul hs hc (by positivity) (by positivity)) ?_
  linarith only [h, hsmall]

def UpperTest (X : ℕ) (T : ℝ) : Prop :=
  (∑ i, Real.exp (shift X T i)) < (Ncount 0 T : ℝ) + 2

def LowerTest (X : ℕ) (T : ℝ) : Prop :=
  (∑ i, Real.exp (-shift X T i)) < (Ncount 0 T : ℝ) + 2

theorem diagonal_iff (X : ℕ) (T : ℝ) :
    diagonal X T < 2 ↔ UpperTest X T ∧ LowerTest X T := by
  rw [diagonal, sub_lt_iff_lt_add, add_comm (2:ℝ), max_lt_iff]
  rfl

private theorem minus_budget {T : ℝ} (u : Copies T → ℝ) (h : ∀ i, u i ≤ 0) :
    (∑ i, Real.exp (u i)) < (Ncount 0 T : ℝ) + 2 := by
  calc
    _ ≤ ∑ _i : Copies T, (1 : ℝ) :=
      sum_le_sum fun i _ => Real.exp_le_one_iff.mpr (h i)
    _ < _ := by
      rw [sum_const, card_univ, card_copies, nsmul_eq_mul, mul_one]
      linarith

private theorem shift_eq (X : ℕ) (T : ℝ) (i : Copies T) :
    shift X T i = 4 / S * (signal twin X T (copyOrdinate T i) - S) / (Ncount 0 T : ℝ) := by
  have hresp : response silent T i = 1 := by simp [response, test, silent]
  unfold shift tilt
  rw [hresp, mul_one, model, silent_target, add_zero, mul_one]
  rfl

private theorem upper_auto {X : ℕ} (hx : 1 ≤ X) (h : rate twin X ≤ S / 2) :
    ∀ᶠ T : ℝ in atTop, UpperTest X T := by
  filter_upwards [uniform_signal twin hx (half_pos S_pos)] with T ht
  apply minus_budget (shift X T)
  intro i
  rw [shift_eq]
  have hs := S_pos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  linarith [(abs_lt.mp (ht (copyOrdinate T i))).2]

private theorem lower_auto {X : ℕ} (hx : 1 ≤ X) (h : 3 * S / 2 ≤ rate twin X) :
    ∀ᶠ T : ℝ in atTop, LowerTest X T := by
  filter_upwards [uniform_signal twin hx (half_pos S_pos)] with T ht
  apply minus_budget (fun i => -shift X T i)
  intro i
  rw [neg_nonpos, shift_eq]
  have hs := S_pos
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by positivity)
  linarith [(abs_lt.mp (ht (copyOrdinate T i))).1]

/-- Failure of recurrence forces the rate eventually to stay on just one side.
The endpoint cases retain their finite-height tests. -/
theorem separate_signs :
    (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, diagonal X T < 2) ↔
    (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, UpperTest X T) ∧
    (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, LowerTest X T) := by
  constructor
  · intro h
    exact ⟨h.mono fun X hX => hX.mono fun T ht => ((diagonal_iff X T).mp ht).1,
      h.mono fun X hX => hX.mono fun T ht => ((diagonal_iff X T).mp ht).2⟩
  rintro ⟨hp,hm⟩
  by_contra h
  have he : ∀ᶠ X : ℕ in atTop, ¬ (∃ᶠ T : ℝ in atTop, diagonal X T < 2) :=
    not_frequently.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (eventually_no_jump.and (eventually_ge_atTop 1)))
  have outside (X : ℕ) (hX : N ≤ X) (hu : rate twin X < 3 * S / 2) :
      rate twin X ≤ S / 2 := by
    by_contra! hl
    have hd := (diagonal_limit (hN X hX).2.2).eventually_lt_const
      ((cost_lt_iff X).mpr ⟨hl,hu⟩)
    exact (hN X hX).1 hd.frequently
  obtain ⟨A,hA,ha⟩ := (hp.and_eventually (eventually_ge_atTop N)).exists
  have hlo : rate twin A ≤ S / 2 := by
    apply outside A ha
    by_contra! hhi
    apply (hN A ha).1
    exact (hA.and_eventually (lower_auto (hN A ha).2.2 hhi)).mono fun T hT =>
      (diagonal_iff A T).mpr hT
  have stay (X : ℕ) (hx : A ≤ X) : rate twin X ≤ S / 2 := by
    induction X, hx using Nat.le_induction with
    | base => exact hlo
    | succ X hX ih =>
      exact outside (X + 1) (by omega) ((hN X (ha.trans hX)).2.1 ih)
  obtain ⟨B,hB,hb⟩ := (hm.and_eventually (eventually_ge_atTop A)).exists
  have hnb := hN B (ha.trans hb)
  exact hnb.1 ((hB.and_eventually (upper_auto hnb.2.2 (stay B hb))).mono fun T hT =>
    (diagonal_iff B T).mpr ⟨hT.2,hT.1⟩)

/-- The negative sign alone already forces the closed lower rate bound.
There is no neutral spectral hypothesis in this implication. -/
theorem rate_of_lower {X : ℕ} (hx : 1 ≤ X)
    (h : ∃ᶠ T : ℝ in atTop, LowerTest X T) : S / 2 ≤ rate twin X := by
  by_contra! hlt
  obtain ⟨T,hT,hn,hm⟩ := (h.and_eventually
    (eventually_count_pos.and ((silent_limit hx).eventually_lt_const hlt))).exists
  have he := sum_le_sum (s := univ) (fun i _ => Real.add_one_le_exp (-shift X T i))
  rw [sum_add_distrib, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, card_copies, sum_shift X hn] at he
  unfold LowerTest at hT
  have hh : -(2 : ℝ) < 4 / S * (moment twin X silent T - S) := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ S_pos] at hh
  linarith

theorem twins_of_lower (h : ∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, LowerTest X T) :
    CalibratedTwins.Twins := by
  intro N
  obtain ⟨X,hX,hx,h1⟩ := (h.and_eventually
    ((eventually_ge_atTop N).and (eventually_ge_atTop 1))).exists
  have hp := (half_pos S_pos).trans_le (rate_of_lower h1 hX)
  rw [twin_rate] at hp
  have hcard : 0 < (countBlock X).card := by
    by_contra! hzero
    have he : (countBlock X).card = 0 := by omega
    unfold countBlock at he
    simp [he] at hp
  obtain ⟨p,hp'⟩ := card_pos.mp hcard
  obtain ⟨hi,ha,hb⟩ := mem_filter.mp hp'
  exact ⟨p,hx.trans_lt (mem_Ioc.mp hi).1,ha,hb⟩

theorem neutral_iff (H T : ℝ) :
    (∃ f : Fit H, f.cost (copyOrdinate T) 0 < (Ncount 0 T : ℝ) + 2) ↔
      Function.Injective (copyOrdinate T) := by
  have h := (band_iff H (copyOrdinate T) 0 _).symm.trans
    (common_band_exact (copyOrdinate T) 0)
  simp only [neg_zero, max_self, Pi.zero_apply, Real.exp_zero, sum_const, card_univ,
    card_copies, nsmul_eq_mul, mul_one] at h
  exact h.trans (and_iff_left (by linarith))

/-- Three genuinely separate sequences. The tail cutoff can depend on height.
This equivalence does not assume RH, simplicity or a twin-prime estimate. -/
theorem reduced_iff_separate (cut : ℝ → ℝ) :
    Reduced ↔
      (∃ᶠ T : ℝ in atTop, ∃ f : Fit (cut T),
        f.cost (copyOrdinate T) 0 < (Ncount 0 T : ℝ) + 2) ∧
      (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, UpperTest X T) ∧
      (∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, LowerTest X T) := by
  rw [← separate_signs]
  unfold Reduced
  constructor
  · intro h
    obtain ⟨X,hX⟩ := h.exists
    exact ⟨hX.mono fun T ht =>
      (neutral_iff (cut T) T).mpr ((Silent.pass_iff X T).mp ht).1,
      h.mono fun Y hY => hY.mono fun T ht => ((Silent.pass_iff Y T).mp ht).2⟩
  rintro ⟨hn,hd⟩
  have hi (T : ℝ) : Function.Injective (copyOrdinate T) := by
    obtain ⟨U,hu,htu⟩ := (hn.and_eventually (eventually_ge_atTop T)).exists
    have hall := (copyOrdinate_injective_iff U).mp ((neutral_iff (cut U) U).mp hu)
    apply (copyOrdinate_injective_iff T).mpr
    intro ρ hρ
    obtain ⟨hz,hp,ht⟩ := mem_cutoff.mp hρ
    exact hall ρ (mem_cutoff.mpr ⟨hz,hp,ht.trans htu⟩)
  exact hd.mono fun X hX => hX.mono fun T ht =>
    (Silent.pass_iff X T).mpr ⟨hi T,ht⟩

end RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent

run_cmd do
  for decl in [``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.separate_signs,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.twins_of_lower,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.reduced_iff_separate] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
