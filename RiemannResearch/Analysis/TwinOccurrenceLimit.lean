import RiemannResearch.Analysis.TwinOccurrenceWave
import RiemannResearch.Analysis.TwinOccurrenceBackground
import RiemannResearch.Analysis.TwinLogOrdinate
import RiemannResearch.Analysis.TwinLogRigidity
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict and vanishing margins for the actual off-diagonal

The analytic comparison is an explicit hypothesis. Even under that
hypothesis the fixed positive margin remains open.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.TwinLogFilter
open CalibratedTwins

def normOff (a : ℝ → ℝ → ℂ) (X : ℝ) :=
  Real.log X ^ 2 / X * Qoff (a X) X

def normCount (X : ℝ) := Real.log X ^ 2 / X * ((hits X).card : ℝ)

def PositiveOrder : Prop := ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ X in atTop, δ ≤ normCount X

def Comparison (a : ℝ → ℝ → ℂ) : Prop :=
  ∀ᶠ X in atTop, |Real.log X ^ 2 / X * weilOff (a X) X - normCount X +
    background (Real.log X) (degree X)| ≤ 1/(48*Real.log X)

def AdmissibleFamily (a : ℝ → ℝ → ℂ) : Prop :=
  ∀ᶠ X in atTop, ContDiff ℝ 2 (a X) ∧ HasCompactSupport (a X) ∧ Narrow (a X)

theorem off_sandwich (rh : RiemannHypothesis) {a : ℝ → ℝ → ℂ}
    (ha : AdmissibleFamily a) (he : Comparison a) :
    ∀ᶠ X in atTop,
      1/(48*Real.log X) ≤ normOff a X + c₀ - normCount X ∧
      normOff a X + c₀ - normCount X ≤ 2/Real.log X := by
  filter_upwards [ha, he, eventually_ge_atTop (16:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X hA hE hX hL
  have hp : 0 < Real.log X := by linarith
  have hk := degree_ge_log hL
  have hq : 1/(384*(degree X:ℝ)) ≤ 1/(384*Real.log X) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨hb,hb'⟩ := background_bounds hL (degree_bounds hX).1
  obtain ⟨h₁,h₂⟩ := abs_le.mp hE
  unfold normOff
  rw [Qoff_eq_weil rh hA.1 hA.2.1 hA.2.2]
  have hh : 0 < 1 / Real.log X := by positivity
  constructor <;> linarith [show 1/(24*Real.log X) = (1/24)*(1/Real.log X) by ring,
    show 1/(48*Real.log X) = (1/48)*(1/Real.log X) by ring,
    show 1/(384*Real.log X) = (1/384)*(1/Real.log X) by ring,
    show 2/Real.log X = 2*(1/Real.log X) by ring]

private theorem normCount_nonneg {X : ℝ} (hX : 16 ≤ X) : 0 ≤ normCount X := by
  have hx : 0 < X := by linarith
  unfold normCount
  positivity

theorem pointwise_strict (rh : RiemannHypothesis) {a : ℝ → ℝ → ℂ}
    (ha : AdmissibleFamily a) (he : Comparison a) :
    ∀ᶠ X in atTop, -c₀ < normOff a X := by
  filter_upwards [off_sandwich rh ha he, eventually_ge_atTop (16:ℝ)] with X h hX
  have hp := Real.log_pos (by linarith : 1 < X)
  linarith [h.1, normCount_nonneg hX, show 0 < 1/(48*Real.log X) by positivity]

theorem off_floor (rh : RiemannHypothesis) {a : ℝ → ℝ → ℂ}
    (ha : AdmissibleFamily a) (he : Comparison a) :
    ((-c₀ : ℝ) : EReal) ≤ upper (normOff a) :=
  le_limsup_of_frequently_le ((pointwise_strict rh ha he).frequently.mono
    (fun _ h => EReal.coe_le_coe_iff.mpr h.le))

theorem strict_iff_order (rh : RiemannHypothesis) {a : ℝ → ℝ → ℂ}
    (ha : AdmissibleFamily a) (he : Comparison a) :
    ((-c₀ : ℝ) : EReal) < upper (normOff a) ↔ PositiveOrder := by
  constructor
  · intro h
    obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real h
    have hh : -c₀ < b := EReal.coe_lt_coe_iff.mp hb
    have hf : ∃ᶠ X in atTop, (b:EReal) < (normOff a X : EReal) :=
      frequently_lt_of_lt_limsup (h := hb')
    have ht : Tendsto (fun X : ℝ => 2/Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine ⟨(b+c₀)/2, by linarith, ?_⟩
    apply (hf.and_eventually ((off_sandwich rh ha he).and
      (ht.eventually (gt_mem_nhds (show 0 < (b+c₀)/2 by linarith))))).mono
    rintro X ⟨hX,⟨_,hu⟩,hd⟩
    change 2/Real.log X < (b+c₀)/2 at hd
    linarith [EReal.coe_lt_coe_iff.mp hX]
  · rintro ⟨δ,hδ,hf⟩
    have hu : ∃ᶠ X in atTop, ((δ-c₀ : ℝ) : EReal) ≤ (normOff a X : EReal) := by
      apply (hf.and_eventually ((off_sandwich rh ha he).and
        (eventually_ge_atTop (16:ℝ)))).mono
      rintro X ⟨hX,⟨hl,_⟩,hx⟩
      have hp := Real.log_pos (by linarith : 1 < X)
      apply EReal.coe_le_coe_iff.mpr
      linarith [show 0 < 1/(48*Real.log X) by positivity]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith : -c₀ < δ-c₀))
      (le_limsup_of_frequently_le hu)

theorem twins_of_order (ho : PositiveOrder) : Twins := by
  obtain ⟨δ,hδ,hf⟩ := ho
  apply often_iff.mp
  apply (hf.and_eventually (eventually_ge_atTop (16:ℝ))).mono
  rintro X ⟨hX,hx⟩
  apply (crossing hx).mp
  by_contra h
  rw [normCount, not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hX
  exact hδ.not_ge hX

theorem twins_of_strict (rh : RiemannHypothesis) {a : ℝ → ℝ → ℂ}
    (ha : AdmissibleFamily a) (he : Comparison a)
    (hs : ((-c₀ : ℝ) : EReal) < upper (normOff a)) : Twins :=
  twins_of_order ((strict_iff_order rh ha he).mp hs)

/-- Equality at the limiting threshold is consistent with the eventual
pointwise strict inequality from the finite-scale correction. -/
theorem boundary_iff (rh : RiemannHypothesis) {a : ℝ → ℝ → ℂ}
    (ha : AdmissibleFamily a) (he : Comparison a) :
    upper (normOff a) = ((-c₀ : ℝ) : EReal) ↔ ¬PositiveOrder := by
  rw [← strict_iff_order rh ha he, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (off_floor rh ha he)⟩

/-- The finite moving band gives the positive-order test without any
background asymptotics. Counts are recovered by nearest integer. -/
def movingOrder (X : ℝ) :=
  Real.log X ^ 2 / X * (⌊movingJ profile X + 1/2⌋₊ : ℝ)

theorem movingOrder_eq (rh : RiemannHypothesis) :
    movingOrder =ᶠ[atTop] normCount := by
  filter_upwards [profile_eq rh, eventually_ge_atTop (16:ℝ)] with X he hx
  have hm := abs_le.mp ((margin hx).trans (one_div_le_one_div_of_le (by norm_num) hx))
  have hh : ⌊J X + 1/2⌋₊ = (hits X).card := by
    apply (Nat.floor_eq_iff (by linarith [hm.1, Nat.cast_nonneg (α := ℝ) (hits X).card])).mpr
    constructor <;> linarith [hm.1, hm.2]
  rw [movingOrder, normCount, he, hh]

theorem order_iff_moving (rh : RiemannHypothesis) :
    PositiveOrder ↔ (0:EReal) < upper movingOrder := by
  have hu : upper movingOrder = upper normCount := by
    apply limsup_congr
    filter_upwards [movingOrder_eq rh] with X hX
    rw [hX]
  rw [hu]
  constructor
  · rintro ⟨δ,hδ,hf⟩
    have he : ∃ᶠ X in atTop, (δ:EReal) ≤ (normCount X : EReal) :=
      hf.mono fun _ h => EReal.coe_le_coe_iff.mpr h
    exact lt_of_lt_of_le (by exact_mod_cast hδ : (0:EReal) < δ)
      (le_limsup_of_frequently_le he)
  · intro h
    obtain ⟨δ,hδ,hf⟩ := EReal.exists_between_coe_real h
    have he : ∃ᶠ X in atTop, (δ:EReal) < (normCount X : EReal) :=
      frequently_lt_of_lt_limsup (h := hf)
    exact ⟨δ, by exact_mod_cast hδ, he.mono fun _ hx => (EReal.coe_lt_coe_iff.mp hx).le⟩

theorem strict_iff_moving (rh : RiemannHypothesis) {a : ℝ → ℝ → ℂ}
    (ha : AdmissibleFamily a) (he : Comparison a) :
    ((-c₀ : ℝ) : EReal) < upper (normOff a) ↔ (0:EReal) < upper movingOrder :=
  (strict_iff_order rh ha he).trans (order_iff_moving rh)

theorem rigid_of_strict (rh : RiemannHypothesis) {a : ℝ → ℝ → ℂ}
    (ha : AdmissibleFamily a) (he : Comparison a)
    (hs : ((-c₀ : ℝ) : EReal) < upper (normOff a)) : Rigid :=
  rigid_iff.mpr (twins_of_strict rh ha he hs)

end RiemannResearch.Analysis.TwinLogFilter
