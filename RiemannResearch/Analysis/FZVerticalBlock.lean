import RiemannResearch.Analysis.FZFlatBoundary
import RiemannResearch.Analysis.FZVerticalMoment
import Mathlib.Tactic

/-!
# A block of actual sampled zeta products

This isolates the critical-line input for RH/FZCommonShift.md.
The same imaginary displacement is used at all nodes of a block.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


def verticalChart (L t : ℝ) (w : ℂ) := linePoint t + w / (L : ℂ)

def verticalRow (X Y : ℕ) (L t : ℝ) (w : ℂ) := flatError X Y (verticalChart L t w)

theorem row_represents {L : ℝ} (hl : 0 < L) (X Y : ℕ) (t : ℝ) :
    Represents L t (verticalRow X Y L t) := by
  refine ⟨flatMollifier X Y, flat_analytic X Y, fun w => ?_⟩
  have hn : (L : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have e : verticalChart L t (scaled L t w) = w := by
    unfold verticalChart scaled linePoint
    field_simp
    ring
  rw [verticalRow, e]
  rfl

theorem chart_re (L t : ℝ) (w : ℂ) : (verticalChart L t w).re = 1 / 2 + w.re / L := by
  rw [verticalChart, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp [linePoint, div_eq_mul_inv, -Complex.ofReal_inv]

theorem chart_im (L t : ℝ) (w : ℂ) : (verticalChart L t w).im = t + w.im / L := by
  rw [verticalChart, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp [linePoint, div_eq_mul_inv, -Complex.ofReal_inv]

theorem row_axis {w : ℂ} (hw : w.re = 0) (X Y : ℕ) (L α z : ℝ) (j : ℤ) :
    verticalRow X Y L (node α z j) w =
      productError X Y ((j : ℝ) / α + (z / α + w.im / L)) := by
  have e : verticalChart L (node α z j) w = linePoint ((j : ℝ) / α + (z / α + w.im / L)) := by
    apply Complex.ext
    · rw [chart_re, hw]
      simp [linePoint]
    rw [chart_im]
    simp [linePoint, node, add_div, add_assoc]
  rw [verticalRow, e]
  rfl

def rowConstant (α : ℝ) := 40 * Real.exp 20 * (α + 1) ^ 2 + 1

def GoodRow (α T z H : ℝ) (j : ℤ) (f : ℂ → ℂ) : Prop :=
  Represents (Real.log T) (node α z j) f ∧
  AnalyticOnNhd ℂ f (slab (-Real.log T) (Real.log T) (H * Real.log T)) ∧
  ∀ w ∈ slab (-Real.log T) (Real.log T) (H * Real.log T), ‖f w‖ ≤ rowConstant α * T ^ 4

theorem row_good {α T z H : ℝ} (ha : 0 < α) (ht : 1 < T) (hh : H + 1 ≤ T)
    (hz : z ∈ Icc (0 : ℝ) 1) {j : ℤ} (hj : j ∈ nodes α T z) (hj' : α * (H + 2) ≤ j)
    {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) (hy' : (Y : ℝ) ≤ j) :
    GoodRow α T z H j (verticalRow X Y (Real.log T) (node α z j)) := by
  have hl := Real.log_pos ht
  have ht0 : 0 < T := by linarith
  have hn : H + 2 ≤ node α z j := (le_div_iff₀ ha).mpr (by linarith [hz.1])
  have hn' := (Finset.mem_filter.mp hj).2
  have hwi {w : ℂ} (hw : w ∈ slab (-Real.log T) (Real.log T) (H * Real.log T)) :
      2 ≤ |(verticalChart (Real.log T) (node α z j) w).im| ∧
      |(verticalChart (Real.log T) (node α z j) w).im| ≤ 2 * T := by
    rw [chart_im]
    have hi : |w.im / Real.log T| ≤ H := by
      rw [abs_div, abs_of_pos hl]
      exact (div_le_iff₀ hl).mpr hw.2.2
    constructor
    · exact le_trans (by linarith [(abs_le.mp hi).1]) (le_abs_self _)
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨row_represents hl _ _ _, ?_, ?_⟩
  · intro w hw
    let s := verticalChart (Real.log T) (node α z j) w
    have hne : s ≠ 1 := by
      have h : 2 ≤ |s.im| := (hwi hw).1
      intro h1
      norm_num [h1] at h
    have hζ : AnalyticAt ℂ riemannZeta s :=
      RvM.analyticOnNhd_riemannZeta (S := {s}) (by simpa using Ne.symm hne) s rfl
    have hflat : AnalyticAt ℂ (flatError X Y) s :=
      (hζ.mul (flat_analytic X Y s)).sub analyticAt_const
    have hf : AnalyticAt ℂ (flatError X Y) (verticalChart (Real.log T) (node α z j) w) := hflat
    exact hf.comp (show AnalyticAt ℂ (verticalChart (Real.log T) (node α z j)) w by
      unfold verticalChart; fun_prop)
  intro w hw
  have hs : -1 / 2 ≤ (verticalChart (Real.log T) (node α z j) w).re := by
    rw [chart_re]
    linarith [(le_div_iff₀ hl).mpr (show (-1) * Real.log T ≤ w.re by linarith [hw.1])]
  have hyT : (Y : ℝ) ≤ (α + 1) * T := by
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    have hu' : (j : ℝ) ≤ (⌊α * T⌋ : ℝ) + 1 := by exact_mod_cast hu
    linarith [Int.floor_le (α * T)]
  have h₁ := (wide_zeta_growth hs (hwi hw).1).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (hwi hw).2 2) (by positivity))
  have h₂ := (flat_left_growth hx hy hs).trans (pow_le_pow_left₀ (by positivity) hyT 2)
  unfold verticalRow flatError
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_one]
  unfold rowConstant
  linarith only [mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity), one_le_pow₀ ht.le (n := 4)]

def heightShell (R : ℝ) : Finset ℤ := Finset.Ico ⌈R⌉ ⌈(4 / 3 : ℝ) * R⌉

def shellRadius (n : ℕ) := (4 / 3 : ℝ) ^ n

def shellMoment (α R u : ℝ) (X Y : ℕ) :=
  ∑ j ∈ heightShell R, ‖productError X Y ((j : ℝ) / α + u)‖ ^ 2

def FlatSamples (α θ U : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∃ X Y : ℕ,
    1 ≤ X ∧ X < Y ∧ (Y : ℝ) ≤ shellRadius n ∧ shellRadius n ^ θ ≤ 2 * X ∧
    ∀ u : ℝ, |u| ≤ U → shellMoment α (shellRadius n) u X Y ≤ B * shellRadius n

def VerticalBlock (J : Finset ℤ) (α T z H A G : ℝ) : Prop :=
  ∃ f : ℤ → ℂ → ℂ, (∀ j ∈ J, GoodRow α T z H j (f j)) ∧
    Axis J f (Real.log T) H A ∧
    ∀ w : ℂ, w.re = Real.log T → |w.im| ≤ H * Real.log T → (∑ j ∈ J, ‖f j w‖ ^ 2) ≤ G

theorem below_card {J : Finset ℤ} {α T z R : ℝ} (hJ : J ⊆ nodes α T z)
    (hr : 1 ≤ R) (hu : ∀ j ∈ J, (j : ℝ) < 4 / 3 * R) : (J.card : ℝ) ≤ 4 * R := by
  have h : J ⊆ Finset.Icc (-1 : ℤ) ⌊4 / 3 * R⌋ := by
    intro j hj
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (hJ hj)).1).1,
      Int.le_floor.mpr (hu j hj).le⟩
  have h0 : 0 ≤ ⌊4 / 3 * R⌋ := Int.floor_nonneg.mpr (by linarith)
  refine (Nat.cast_le.mpr (Finset.card_le_card h)).trans ?_
  rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (4 / 3 * R)]

theorem block_shell {J : Finset ℤ} {α T z H R θ B : ℝ} (ha : 0 < α)
    (ht : 1 < T) (hh : H + 1 ≤ T) (hz : z ∈ Icc (0 : ℝ) 1)
    (hJ : J ⊆ nodes α T z) (hr : 1 ≤ R) (hr' : α * (H + 2) ≤ R)
    (hl : ∀ j ∈ J, R ≤ (j : ℝ)) (hu : ∀ j ∈ J, (j : ℝ) < 4 / 3 * R)
    {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) (hy' : (Y : ℝ) ≤ R)
    (hθ : R ^ θ ≤ 2 * X)
    (hs : ∀ u : ℝ, |u| ≤ H + 1 / α → shellMoment α R u X Y ≤ B * R) :
    VerticalBlock J α T z H (B * R) (288 * R ^ (1 - θ)) := by
  have hlog := Real.log_pos ht
  have hr0 : 0 < R := by linarith
  refine ⟨fun j => verticalRow X Y (Real.log T) (node α z j),
    fun j hj => row_good ha ht hh hz (hJ hj) (hr'.trans (hl j hj)) hx hy
      (hy'.trans (hl j hj)), ?_, ?_⟩
  · intro w hw hi
    simp_rw [row_axis hw]
    have hsub : J ⊆ heightShell R := fun j hj =>
      Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr (hl j hj), Int.lt_ceil.mpr (hu j hj)⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => sq_nonneg _)).trans (hs _ ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos ha, abs_of_pos hlog, abs_of_nonneg hz.1, add_comm H]
    exact add_le_add (div_le_div_of_nonneg_right hz.2 ha.le) ((div_le_iff₀ hlog).mpr hi)
  intro w hw _
  have hxe : 0 < (X : ℝ) := by exact_mod_cast hx
  have he (j : ℤ) : (verticalChart (Real.log T) (node α z j) w).re = 3 / 2 := by
    rw [chart_re, hw, div_self hlog.ne']
    norm_num
  refine (Finset.sum_le_sum (fun j _ => flat_right_square hx hy (he j))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (below_card hJ hr hu)
    (by positivity : 0 ≤ 36 / (X : ℝ))).trans ?_
  rw [Real.rpow_sub hr0, Real.rpow_one]
  field_simp
  nlinarith

end RiemannResearch.Analysis.FZInterval
