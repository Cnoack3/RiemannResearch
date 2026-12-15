import RiemannResearch.Analysis.HarmonicDensityNumbers
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Central weighted diagonal from pointwise zero density

The only arithmetic hypothesis is the published estimate at each fixed
abscissa strictly to the right of 1/2. Constants and height thresholds may
depend on that abscissa and the density epsilon. The mesh is chosen before
the height limit. Reflection and the Riemann–von Mangoldt upper count refer
to the repository's actual zeros, with analytic multiplicity.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.HorizontalTransferDensity
open ActualZeroOrdinate ZeroOrdinate

/-- Distance to the nearest vertical edge of the critical strip. -/
def radialCoordinate (ρ : ℂ) : ℝ := 1 / 2 - |ρ.re - 1 / 2|

def radialCount (X y : ℝ) : ℝ :=
  realSum X (fun ρ => if radialCoordinate ρ ≤ y then 1 else 0)

/-- The numerator of the central squared-weight diagonal. -/
def centralDiagonal (X V : ℝ) : ℝ :=
  realSum X (fun ρ => if 13 / 60 ≤ radialCoordinate ρ then
    Real.exp (2 * V * |ρ.re - 1 / 2|) else 0)

/-- The six fixed-abscissa `N(σ,X) ≪ X^(Q+ε)` inputs. The half-line
endpoint, simultaneous thresholds and weighted estimates are proved below. -/
def CentralFixedAbscissaDensity : Prop :=
  ∀ y ∈ Ico (13 / 60 : ℝ) (1 / 2), ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      rightInclusiveCount X (1-y) ≤ C * Real.exp ((centralDensityExponent y + η) * Real.log X)

/-- Inclusive reflection also covers the ordinate-axis endpoint where the
two right-side indicators can coincide. -/
theorem radialCount_le_twice_inclusive (X y : ℝ) :
    radialCount X y ≤ 2 * rightInclusiveCount X (1-y) := by
  let r := fun ρ : ℂ => if 1-y ≤ ρ.re then (1 : ℝ) else 0
  calc
    radialCount X y ≤ realSum X (fun ρ => r ρ + r (reflect ρ)) := by
      apply realSum_mono
      intro ρ hρ
      dsimp [r, radialCoordinate]
      rw [reflect_re]
      by_cases h : 0 ≤ ρ.re - 1/2
      · simp only [abs_of_nonneg h]
        split_ifs <;> linarith
      · simp only [abs_of_nonpos (le_of_not_ge h)]
        split_ifs <;> linarith
    _ = _ := by
      rw [realSum_add, realSum_reflect]
      change rightInclusiveCount X (1-y) + rightInclusiveCount X (1-y) = _
      ring

/-- Supply the endpoint from the unconditional total count and then reflect
at each other fixed node. -/
theorem fixed_radial_count (H : CentralFixedAbscissaDensity) {y η : ℝ}
    (hy : y ∈ Icc (13 / 60 : ℝ) (1 / 2)) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      radialCount X y ≤ C * Real.exp ((centralDensityExponent y + η) * Real.log X) := by
  rcases lt_or_eq_of_le hy.2 with h | rfl
  · obtain ⟨C, hC, hcount⟩ := H y ⟨hy.1,h⟩ η hη
    refine ⟨2*C, by positivity, ?_⟩
    filter_upwards [hcount] with X hX
    calc
      _ ≤ 2 * rightInclusiveCount X (1-y) := radialCount_le_twice_inclusive X y
      _ ≤ 2 * (C * _) := mul_le_mul_of_nonneg_left hX (by norm_num)
      _ = _ := by ring
  · obtain ⟨C, hC, hc⟩ := exists_count_le_height_log
    refine ⟨4*C, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (9:ℝ)] with X h9
    have hX : 0 < X := by linarith
    have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hscale : Real.log X ≤ 4 * Real.exp (Real.log X/4) := by
      linarith only [Real.add_one_le_exp (Real.log X/4)]
    have hQ : (5/4:ℝ) ≤ centralDensityExponent (1/2) + η := by
      norm_num [centralDensityExponent]
      linarith
    calc
      _ ≤ realSum X (fun _ => 1) := by
        apply realSum_mono
        intro ρ _
        split_ifs <;> norm_num
      _ = _ := realSum_one X
      _ ≤ C*X*Real.log X := hc X h9
      _ ≤ C*X*(4*Real.exp (Real.log X/4)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (4*C)*Real.exp ((5/4)*Real.log X) := by
        rw [show (5/4)*Real.log X = Real.log X + Real.log X/4 by ring,
          Real.exp_add, Real.exp_log hX]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hQ hL)) (by positivity)

/-- Closed right-ended cells of any prescribed positive width cover the
entire interval, and every counting abscissa lies inside it. -/
theorem right_mesh {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) :
    ∃ n : ℕ, ∃ p : Fin (n+1) → ℝ, (∀ i, p i ∈ Icc a b) ∧
      ∀ y ∈ Icc a b, ∃ i, y ≤ p i ∧ p i ≤ y+h := by
  let n := ⌈(b-a)/h⌉₊
  let p := fun (i : Fin (n+1)) => min b (a + (i.val : ℝ) * h)
  refine ⟨n,p,?_,?_⟩
  · intro i
    exact ⟨le_min hab (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  · intro y hy
    let k := ⌈(y-a)/h⌉₊
    have hk : k ≤ n := Nat.ceil_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 a) hh.le)
    let i : Fin (n+1) := ⟨k, by omega⟩
    have hl := (div_le_iff₀ hh).1 (Nat.le_ceil ((y-a)/h))
    have hu := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hy.1) hh.le)) hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hu
    change y-a ≤ (k:ℝ)*h at hl
    change (k:ℝ)*h < y-a+h at hu
    refine ⟨i, le_min hy.2 ?_, (min_le_right _ _).trans ?_⟩
    · change y ≤ a + (k:ℝ)*h
      linarith only [hl]
    · change a + (k:ℝ)*h ≤ y+h
      linarith only [hu]

/-- At one height, upper node counts and lower cell edges pay for every
central exponential weight. No spacing or distinct-ordinate restriction
enters this inequality. -/
theorem centralDiagonal_le_mesh {n : ℕ} (p : Fin (n+1) → ℝ) {X V h η : ℝ}
    (hL : 0 ≤ Real.log X) (hη : 0 ≤ η) (hV : V ≤ (2+η)*Real.log X)
    (hmesh : ∀ y ∈ Icc (13 / 60 : ℝ) (1/2), ∃ i, y ≤ p i ∧ p i ≤ y+h) :
    centralDiagonal X V ≤ ∑ i, radialCount X (p i) *
      Real.exp ((4*(1/2-p i) + 4*h + η)*Real.log X) := by
  classical
  let W (i : Fin (n+1)) := Real.exp ((4*(1/2-p i) + 4*h + η)*Real.log X)
  let indicator (ρ : ℂ) (i : Fin (n+1)) := if radialCoordinate ρ ≤ p i then (1:ℝ) else 0
  calc
    _ ≤ realSum X (fun ρ => ∑ i, indicator ρ i * W i) := by
      apply realSum_mono
      intro ρ hρ
      have hpos (i : Fin (n+1)) : 0 ≤ indicator ρ i * W i := by
        dsimp [indicator,W]
        split_ifs <;> positivity
      by_cases hc : 13/60 ≤ radialCoordinate ρ
      · rw [if_pos hc]
        have hd₀ := abs_nonneg (ρ.re-1/2)
        have hd := (displacement_lt_half hρ).le
        have hyl : radialCoordinate ρ ≤ 1/2 := sub_le_self _ hd₀
        obtain ⟨i, hy, hi⟩ := hmesh _ ⟨hc,hyl⟩
        have h₁ := mul_le_mul_of_nonneg_right hV hd₀
        have h₂ := mul_le_mul_of_nonneg_left hd hη
        have h₃ : 2*η*|ρ.re-1/2| ≤ η := by linarith only [h₂]
        have h₄ : 4*|ρ.re-1/2| ≤ 4*(1/2-p i)+4*h := by
          dsimp [radialCoordinate] at hi
          linarith only [hi]
        have h₅ := mul_le_mul_of_nonneg_right (add_le_add h₄ h₃) hL
        have he : 2 * V * |ρ.re-1/2| ≤ (4*(1/2-p i)+4*h+η)*Real.log X := by
          nlinarith only [h₁,h₅]
        calc
          _ ≤ W i := Real.exp_le_exp.mpr he
          _ = indicator ρ i * W i := by simp [indicator,hy]
          _ ≤ _ := Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
      · rw [if_neg hc]
        exact Finset.sum_nonneg (fun i _ => hpos i)
    _ = _ := by
      simp only [radialCount, realSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ρ _
      change _ * (indicator ρ i * W i) = (_ * indicator ρ i) * W i
      ring

/-- A fixed finite mesh promotes separate fixed-radius counts to a weighted
estimate with any strict saving. Constants may depend on each radius. -/
theorem central_diagonal_of_fixed_counts (Q : ℝ → ℝ) (D : ℝ)
    (hQ : ∀ y ∈ Icc (13/60 : ℝ) (1/2), D ≤ 4*y-Q y)
    (H : ∀ y ∈ Icc (13/60 : ℝ) (1/2), ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, radialCount X y ≤ C*Real.exp ((Q y+η)*Real.log X))
    (V : ℝ → ℝ) (hV : ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, V X ≤ (2+η)*Real.log X)
    {δ : ℝ} (hδ : δ < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      centralDiagonal X (V X) / X^2 ≤ C * X^(-δ) := by
  classical
  let h := (D-δ)/8
  have hh : 0 < h := by dsimp [h]; linarith only [hδ]
  obtain ⟨n,p,hp,hm⟩ := right_mesh (a:=13/60) (b:=1/2) (by norm_num) hh
  choose C hC hcnt using fun i => H (p i) (hp i) h hh
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  filter_upwards [eventually_all.mpr hcnt, hV h hh, eventually_ge_atTop (1:ℝ)] with X hc hv hX
  have hL := Real.log_nonneg hX
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  apply (div_le_iff₀ (sq_pos_of_pos hX₀)).2
  calc
    _ ≤ _ := centralDiagonal_le_mesh p hL hh.le hv hm
    _ ≤ ∑ i, C i * Real.exp ((2-δ)*Real.log X) := by
      apply Finset.sum_le_sum
      intro i _
      have hs := hQ (p i) (hp i)
      have hq : Q (p i) + h + (4*(1/2-p i)+4*h+h) ≤ 2-δ := by
        dsimp [h]
        linarith only [hs,hδ]
      calc
        _ ≤ (C i*Real.exp ((Q (p i)+h)*Real.log X)) *
              Real.exp ((4*(1/2-p i)+4*h+h)*Real.log X) :=
          mul_le_mul_of_nonneg_right (hc i) (Real.exp_pos _).le
        _ = C i*Real.exp ((Q (p i)+h+(4*(1/2-p i)+4*h+h))*Real.log X) := by
          rw [mul_assoc, ← Real.exp_add, ← add_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq hL)) (hC i)
    _ = _ := by
      rw [← Finset.sum_mul, Real.rpow_def_of_pos hX₀,
        show (2-δ)*Real.log X = Real.log X*(-δ)+(Real.log X+Real.log X) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log hX₀]
      ring

/-- The six published estimates are needed at finitely many fixed abscissas
for each δ. All real heights beyond one common threshold are allowed. -/
theorem eventually_central_diagonal (H : CentralFixedAbscissaDensity)
    (V : ℝ → ℝ) (hV : ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, V X ≤ (2+η)*Real.log X)
    {δ : ℝ} (hδ : δ < 24500/56947) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      centralDiagonal X (V X) / X^2 ≤ C * X^(-δ) :=
  central_diagonal_of_fixed_counts centralDensityExponent (24500/56947)
    (fun _ hy => central_density_saving hy.1 hy.2)
    (fun _ hy _ hη => fixed_radial_count H hy hη) V hV hδ

/-- The Bellotti-corrected vertical frequency ceiling is (2+o(1))log X. -/
private theorem central_bellotti_slope (A : ℝ) : ∀ η : ℝ, 0 < η →
    ∀ᶠ X : ℝ in atTop, 2*Real.log X+A*Real.log X*(1-bellottiAbscissa X)+2
        ≤ (2+η)*Real.log X := by
  intro η hη
  have hw : Tendsto (fun X : ℝ => A*(1-bellottiAbscissa X)) atTop (𝓝 0) := by
    have hz := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub tendsto_bellottiAbscissa
    simpa only [sub_self,mul_zero] using hz.const_mul A
  filter_upwards [hw.eventually_lt_const (show 0 < η/2 by linarith),
    Real.tendsto_log_atTop.eventually_ge_atTop (4/η),
    Real.tendsto_log_atTop.eventually_ge_atTop 0] with X hX hL hL₀
  have h₁ := (div_le_iff₀ hη).mp hL
  have h₂ := mul_le_mul_of_nonneg_right hX.le hL₀
  nlinarith only [h₁,h₂]

/-- Equation (5) of the horizontal transfer proof, for every fixed real A and
every strict saving. The logarithmic correction is absorbed by the actual
Bellotti width tending to zero. -/
theorem central_diagonal_bellotti (H : CentralFixedAbscissaDensity) (A : ℝ)
    {δ : ℝ} (hδ : δ < 24500/56947) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      centralDiagonal X (2*Real.log X+A*Real.log X*(1-bellottiAbscissa X)+2) / X^2
        ≤ C * X^(-δ) :=
  eventually_central_diagonal H _ (central_bellotti_slope A) hδ

/-- The uniform curved Ingham bound has its worst central exponent at 13/60. -/
theorem central_ingham_saving {y : ℝ} (hy : 13/60 ≤ y) :
    364/1095 ≤ 4*y-3*y/(1+y) := by
  have hd : 0 < 1+y := by linarith only [hy]
  have hm := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 4*y+112/73 by linarith only [hy])
  have hq : 3*y ≤ (4*y-364/1095)*(1+y) := by nlinarith only [hm]
  linarith only [(div_le_iff₀ hd).2 hq]

/-- Obtain pointwise radial counts for the curved Ingham exponent directly
from the repository's unconditional Gabriel–Littlewood theorem. -/
theorem fixed_radial_count_ingham_nonneg {y η : ℝ} (hy : y ∈ Icc (0 : ℝ) (1/2)) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      radialCount X y ≤ C*Real.exp ((3*y/(1+y)+η)*Real.log X) := by
  let q := 3*y/(1+y)
  obtain ⟨C, hC, hcount⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨2*C, by positivity, ?_⟩
  have hσ : 1-y ∈ Icc (1/2 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hq : 3*(1-(1-y))/(2-(1-y)) = q := by dsimp [q]; congr 1 <;> ring
  have hlog := (isLittleO_log_rpow_rpow_atTop (2+q) hη).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hlog,eventually_ge_atTop (2:ℝ)] with X hpoly h2
  have hX : 0 < X := by linarith
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  change ‖Real.log X ^ (2+q)‖ ≤ 1 * ‖X ^ η‖ at hpoly
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX.le _), one_mul] at hpoly
  have hc := hcount X h2 (1-y) hσ
  dsimp only at hc
  rw [hq] at hc
  have hcount' : rightInclusiveCount X (1-y) ≤ C * (X^q * (Real.log X)^(2+q)) :=
    hc.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hpow : 0 ≤ X^q := Real.rpow_nonneg hX.le _
  calc
    _ ≤ 2 * rightInclusiveCount X (1-y) := radialCount_le_twice_inclusive X y
    _ ≤ 2 * (C * (X^q * (Real.log X)^(2+q))) :=
      mul_le_mul_of_nonneg_left hcount' (by norm_num)
    _ ≤ 2 * (C * (X^q * X^η)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul_of_nonneg_left hpoly hpow
    _ = _ := by
      rw [← Real.rpow_add hX, Real.rpow_def_of_pos hX]
      change 2*(C*Real.exp (Real.log X*(q+η))) = (2*C)*Real.exp ((q+η)*Real.log X)
      rw [mul_comm (Real.log X)]
      ring

/-- Restriction to the original core, with the original domain. -/
theorem fixed_radial_count_ingham {y η : ℝ} (hy : y ∈ Icc (13/60 : ℝ) (1/2)) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      radialCount X y ≤ C*Real.exp ((3*y/(1+y)+η)*Real.log X) :=
  fixed_radial_count_ingham_nonneg ⟨by linarith only [hy.1],hy.2⟩ hη

/-- Unconditional central weighted diagonal for actual zeta zeros. The
curved Ingham law is already proved in Lean. Every δ<364/1095 is allowed. -/
theorem central_diagonal_ingham_unconditional (A : ℝ) {δ : ℝ} (hδ : δ < 364/1095) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      centralDiagonal X (2*Real.log X+A*Real.log X*(1-bellottiAbscissa X)+2) / X^2
        ≤ C * X^(-δ) :=
  central_diagonal_of_fixed_counts (fun y => 3*y/(1+y)) (364/1095)
    (fun _ hy => central_ingham_saving hy.1)
    (fun _ hy _ hη => fixed_radial_count_ingham hy hη) _ (central_bellotti_slope A) hδ

/-- info: 'RiemannResearch.Analysis.HorizontalTransferDensity.central_diagonal_ingham_unconditional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms central_diagonal_ingham_unconditional

end RiemannResearch.Analysis.HorizontalTransferDensity
