/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ArithmeticKPZFlat
import RiemannResearch.Analysis.ArithmeticKPZ
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Critical-line families and geometric truncation
The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/grh.html#family.
The two external theorem interfaces use the strip consequences of the statements
at https://math.mit.edu/~drew/erh/ (openai/math, revision 0a7d702ba75d).
We keep the inputs explicit. A label can occur more than once.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.ArithmeticKPZ
open IntegratedThetaHeatTrace PrimePhasePassage.SharedArray IntegratedThetaPrimePassage

def StripLine (Z : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → Z z = 0 → z.re = 1 / 2

def PrimitiveLines : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → StripLine χ.LFunction

def ContinuedZeta (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def FieldLines : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ContinuedZeta K Z → StripLine Z

inductive FamilyMember : (ℂ → ℂ) → Prop
  | character (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
      FamilyMember χ.LFunction
  | field (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) (hz : ContinuedZeta K Z) :
      FamilyMember Z

theorem mixed_lines_iff :
    (∀ Z, FamilyMember Z → StripLine Z) ↔ PrimitiveLines ∧ FieldLines := by
  constructor
  · intro h
    constructor
    · intro q hq χ hp
      exact h _ (.character q χ hp)
    · intro K hK hn Z hz
      exact h _ (.field K Z hz)
  · rintro ⟨hd,he⟩ Z hm
    cases hm with
    | character q χ hp => exact hd q χ hp
    | field K Z hz => exact he K Z hz

structure TraceRow (ι : Type*) where
  Z : ℂ → ℂ
  z : ι → ℂ
  w : ι → ℂ
  zero : ∀ i, Z (z i) = 0
  strip : ∀ i, (z i).re ∈ Ioo (0:ℝ) 1
  finite : Summable fun i => ‖w i‖

namespace TraceRow
variable {ι : Type*} (a : TraceRow ι)

def mass := ∑' i, ‖a.w i‖
def wave (x : ℝ) := ∑' i, a.w i * Complex.exp ((a.z i - 1/2) * (x : ℂ))
def profile (x : ℝ) := ‖a.wave |x|‖ / (1 + a.mass)

theorem unit_phase (h : StripLine a.Z) (i : ι) (x : ℝ) :
    ‖a.w i * Complex.exp ((a.z i - 1/2) * (x : ℂ))‖ = ‖a.w i‖ := by
  have hz := h _ (a.strip i).1 (a.strip i).2 (a.zero i)
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.sub_re, hz]
  norm_num

theorem wave_bound (h : StripLine a.Z) (x : ℝ) : ‖a.wave x‖ ≤ a.mass :=
  tsum_of_norm_bounded a.finite.hasSum fun i => (a.unit_phase h i x).le

theorem profile_bound (h : StripLine a.Z) (x : ℝ) :
    a.profile x ∈ Icc 0 (1 - 1 / (1 + a.mass)) := by
  have hn : 0 ≤ a.mass := tsum_nonneg fun i => norm_nonneg _
  unfold profile
  constructor
  · positivity
  · rw [show 1 - 1 / (1 + a.mass) = a.mass / (1 + a.mass) by field_simp; ring]
    exact div_le_div_of_nonneg_right (a.wave_bound h _) (by positivity)

theorem profile_unit (h : StripLine a.Z) (x : ℝ) : a.profile x ∈ Icc (0:ℝ) 1 := by
  have hn : 0 ≤ a.mass := tsum_nonneg fun i => norm_nonneg _
  exact ⟨(a.profile_bound h x).1,
    (a.profile_bound h x).2.trans (sub_le_self _ (by positivity))⟩

theorem profile_continuous (h : StripLine a.Z) : Continuous a.profile := by
  have hc : Continuous a.wave := by
    apply continuous_tsum (u := fun i => ‖a.w i‖) _ a.finite
    · intro i x
      exact (a.unit_phase h i x).le
    · intro i
      fun_prop
  exact (hc.comp continuous_abs).norm.div_const _

end TraceRow

variable {ι : ℕ → Type*} (a : ∀ j, TraceRow (ι j))

theorem mixed_band (hd : PrimitiveLines) (he : FieldLines)
    (hm : ∀ j, FamilyMember (a j).Z) :
    MassBand (familyMass (fun j => (a j).profile)) 2 :=
  family_band fun j => (a j).profile_unit (mixed_lines_iff.mpr ⟨hd,he⟩ _ (hm j))

theorem mixed_speeds (hd : PrimitiveLines) (he : FieldLines)
    (hm : ∀ j, FamilyMember (a j).Z) (keep : ℝ → ℕ → Bool)
    {K : ℝ → ℝ → ℝ} (hK : Shape K) (hk : ∀ s, Measurable (K s)) :
    let g := fun s j => if keep s j then (a j).profile else fun _ => (0 : ℝ)
    Speed (fun s => airy (familyMass (g s)) K s) 0 ∧
    Speed (fun s => kpz (familyMass (g s)) K s) 0 := by
  have h j := mixed_lines_iff.mpr ⟨hd,he⟩ _ (hm j)
  apply family_speeds _ _ hK hk
  · intro s j x
    split
    · exact (a j).profile_unit (h j) x
    · exact ⟨le_rfl,zero_le_one⟩
  · intro s j
    split
    · exact ((a j).profile_continuous (h j)).measurable
    · exact measurable_const


/-- All unobserved terms together have mass at most 2⁻ᴺ, even for a
choice of rows or weights made after seeing the first N rows. -/
theorem family_tail {g : ℕ → ℝ → ℝ} (hg : ∀ j x, g j x ∈ Icc (0 : ℝ) 1)
    (N : ℕ) (x : ℝ) :
    familyMass g x - (1 + ∑ j ∈ Finset.range N, (1/2:ℝ)^j * (1/2) * g j x)
      ∈ Icc (0:ℝ) ((1/2:ℝ)^N) := by
  let w := fun j : ℕ => (1/2:ℝ)^j * (1/2)
  let f := fun j : ℕ => w j * g j x
  have hw : HasSum w 1 := by
    have h := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).mul_right (1/2 : ℝ)
    norm_num at h
    exact h
  have hn j : 0 ≤ f j := mul_nonneg (by unfold w; positivity) (hg j x).1
  have hu j : f j ≤ w j := mul_le_of_le_one_right (by unfold w; positivity) (hg j x).2
  have hf := Summable.of_nonneg_of_le hn hu hw.summable
  have ht : HasSum (fun i => w (i+N)) ((1/2:ℝ)^N) := by
    simpa only [w, pow_add, mul_right_comm _ ((1/2:ℝ)^N), one_mul] using
      hw.mul_right ((1/2:ℝ)^N)
  change 1 + (∑' j, f j) - (1 + ∑ j ∈ Finset.range N, f j) ∈ _
  rw [← hf.sum_add_tsum_nat_add N, add_sub_add_left_eq_sub, add_sub_cancel_left]
  exact ⟨tsum_nonneg fun i => hn _, ((hf.comp_injective
    (show Function.Injective (fun i : ℕ => i+N) from fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum
      (fun i => hu _) ht.summable).trans_eq ht.tsum_eq⟩


def prefixMass (g : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) :=
  1 + ∑ j ∈ Finset.range N, (1/2:ℝ)^j * (1/2) * g j x

theorem family_heights {g : ℕ → ℝ → ℝ} (hg : ∀ j x, g j x ∈ Icc (0 : ℝ) 1)
    (N : ℕ) {K : ℝ → ℝ → ℝ} (t : ℝ)
    (hm : Measurable (familyMass g)) (hp : Measurable (prefixMass g N))
    (hb : BddAbove (range (K t))) (hi : Integrable fun x => Real.exp (K t x)) :
    airy (familyMass g) K t - airy (prefixMass g N) K t ∈ Icc 0 (Real.log (1+(1/2:ℝ)^N)) ∧
    kpz (familyMass g) K t - kpz (prefixMass g N) K t ∈ Icc 0 (Real.log (1+(1/2:ℝ)^N)) := by
  let P := prefixMass g N
  let R := fun x => familyMass g x / P x
  let L := fun s x => Real.log (P x) + K s x
  have h x : familyMass g x - P x ∈ Icc 0 ((1/2:ℝ)^N) := family_tail hg N x
  have hP : MassBand P 2 := by
    intro x
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (hg j x).1), ?_⟩
    exact (sub_nonneg.mp (h x).1).trans (family_band hg x).2
  have hr : MassBand R (1+(1/2:ℝ)^N) := by
    intro x
    refine ⟨(one_le_div (hP.pos x)).mpr (sub_nonneg.mp (h x).1),
      (div_le_iff₀ (hP.pos x)).mpr ?_⟩
    rw [add_mul, one_mul]
    exact (sub_le_iff_le_add'.mp (h x).2).trans (add_le_add_right
      (le_mul_of_one_le_right (by positivity) (hP x).1) _)
  have he x : Real.exp (L t x) = P x * Real.exp (K t x) := by
    unfold L
    rw [Real.exp_add, Real.exp_log (hP.pos x)]
  have hb' : BddAbove (range (L t)) := by
    refine ⟨Real.log 2 + (⨆ y, K t y), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact add_le_add (Real.log_le_log (hP.pos x) (hP x).2) (le_ciSup hb x)
  have hi' : Integrable (fun x => Real.exp (L t x)) := by
    simp_rw [he]
    apply (hi.const_mul 2).mono' (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with x
    change ‖P x * Real.exp (K t x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hP.pos x) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_right (hP x).2 (Real.exp_pos _).le
  have ha : airy R L t = airy (familyMass g) K t := by
    unfold airy
    congr 1
    funext x
    unfold R L
    rw [Real.log_div ((family_band hg).pos x).ne' (hP.pos x).ne']
    ring
  have hk : kpz R L t = kpz (familyMass g) K t := by
    unfold kpz
    simp_rw [he, ← mul_assoc, show ∀ x, R x * P x = familyMass g x from
      fun x => div_mul_cancel₀ _ (hP.pos x).ne']
  have a := hr.airy_flat (K := L) (t := t) hb'
  have b := hr.kpz_flat (K := L) (t := t) (hm.div hp) hi'
  rw [ha] at a
  rw [hk] at b
  simp_rw [he] at b
  exact ⟨a,b⟩

end RiemannResearch.Analysis.ArithmeticKPZ
