import RiemannResearch.RH.ParetoGramParity
import RiemannResearch.RH.MellinDyadicVandermonde
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Hardy.ZFunction
import Mathlib.Tactic

/-! # Signed dyadic Vandermonde minors

Source: the user's parity question and DyadicDysonConnection20260928.md.
Retaining the complex determinant permits the recovery of signs.
The squared Vandermonde density alone does not give those signs.
-/
noncomputable section
open Zeta23 Zeta23.RvM
open Zeta23.XiPrime (ephase hardyZ hardyZ_eq ZC)
namespace RiemannResearch.RH.Pareto.MellinFrequency
variable {m : ℕ}

def vandermondeFactor (t : Fin m → ℝ) : ℂ :=
  (∏ i, ((1 / 2 : ℂ) - dyadicPhase (t i))) *
    (Matrix.vandermonde (fun i => dyadicPhase (t i))).det

def phasedMinor (t : Fin m → ℝ) : ℂ :=
  (∏ i, ephase (t i) * criticalPoint (t i)) * (dyadicMellinMatrix m t).det

theorem phasedMinor_exact (t : Fin m → ℝ) :
    phasedMinor t = ((∏ i, hardyZ (t i) : ℝ) : ℂ) * vandermondeFactor t := by
  rw [phasedMinor, dyadicMellinMatrix_det_factorization, ← mul_assoc,
    dyadicSymbolMatrix_det_vandermonde, vandermondeFactor, ← Finset.prod_mul_distrib,
    Complex.ofReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hardyZ_eq, ZC, zetaEnvelope]
  change _ = ephase (t i) * riemannZeta (criticalPoint (t i))
  field_simp [criticalPoint_ne_zero (t i)]

def signedMinor (t : Fin m → ℝ) : ℝ :=
  (phasedMinor t / vandermondeFactor t).re

theorem signedMinor_eq (t : Fin m → ℝ) (ht : Function.Injective (dyadicPhase ∘ t)) :
    signedMinor t = ∏ i, hardyZ (t i) := by
  have hn : vandermondeFactor t ≠ 0 := by
    rw [vandermondeFactor, ← dyadicSymbolMatrix_det_vandermonde]
    exact (dyadicSymbolMatrix_det_ne_zero_iff m t).mpr ht
  rw [signedMinor, phasedMinor_exact, mul_div_cancel_right₀ _ hn, Complex.ofReal_re]

def minorParity (a b : Fin m → ℝ) : ℝ :=
  signedMinor a * signedMinor b / |signedMinor a * signedMinor b|

/-- The left and right endpoint lists are normalized separately. No
separation condition is imposed between a left and a right endpoint. -/
theorem minorParity_eq (a b : Fin m → ℝ)
    (ha : Function.Injective (dyadicPhase ∘ a))
    (hb : Function.Injective (dyadicPhase ∘ b)) :
    minorParity a b = ∏ i, twoSign (a i) (b i) := by
  rw [minorParity, signedMinor_eq a ha, signedMinor_eq b hb, abs_mul]
  simp only [twoSign_hardy, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.abs_prod, div_mul_div_comm]

theorem minorParity_count (a b : Fin m → ℝ)
    (ha : Function.Injective (dyadicPhase ∘ a))
    (hb : Function.Injective (dyadicPhase ∘ b))
    (hg : ∀ i, 1 ≤ a i ∧ a i < b i ∧ GoodHeight (a i) ∧ GoodHeight (b i)) :
    minorParity a b = (-1 : ℝ) ^ ∑ i, Ncount (a i) (b i) := by
  rw [minorParity_eq a b ha hb]
  exact twoSign_joint _ a b (fun i _ => hg i)

open Filter
open scoped Topology

theorem phase_inj_small {x y : ℝ} (h : |Real.log 2 * (x - y)| < Real.pi)
    (he : dyadicPhase x = dyadicPhase y) : x = y := by
  rw [dyadicPhase, dyadicPhase, Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)] at he
  let z := Complex.log 2 * (-criticalPoint x) - Complex.log 2 * (-criticalPoint y)
  have hz : Complex.exp z = Complex.exp 0 := by
    rw [Complex.exp_zero]
    dsimp only [z]
    rw [Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
  have him : z.im = -(Real.log 2 * (x - y)) := by
    have h2 : Complex.log 2 = ↑(Real.log 2) := by
      simp
    dsimp only [z]
    rw [h2]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, zero_mul, add_zero]
    simp only [criticalPoint, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hze : z = 0 := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by rw [him]; linarith [(abs_lt.mp h).2])
    (by rw [him]; linarith [(abs_lt.mp h).1])
    (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) hz
  rw [hze, Complex.zero_im, eq_comm, neg_eq_zero] at him
  exact sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_left
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne')

def shifted (a : Fin m → ℝ) (L t : ℝ) (i : Fin m) := t + a i / L

theorem shifted_injective (a : Fin m → ℝ) (ha : Function.Injective a) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, Function.Injective (dyadicPhase ∘ shifted a L t) := by
  have h : ∀ᶠ L : ℝ in atTop, ∀ i j,
      |Real.log 2 * ((a i-a j)/L)| < Real.pi := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht : Tendsto (fun L : ℝ => |Real.log 2 * ((a i-a j)/L)|) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := a i-a j)).div_atTop
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).const_mul (Real.log 2)).abs
    exact ht.eventually (gt_mem_nhds Real.pi_pos)
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with L hL hpos
  intro t i j he
  have he' : shifted a L t i = shifted a L t j :=
    phase_inj_small (by simpa [shifted, ← sub_div] using hL i j) he
  exact ha ((div_left_inj' hpos.ne').mp (add_left_cancel he'))

theorem shifted_minorParity (a b : Fin m → ℝ) (ha : Function.Injective a)
    (hb : Function.Injective b) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, minorParity (shifted a L t) (shifted b L t) =
      ∏ i, twoSign (t + a i / L) (t + b i / L) := by
  filter_upwards [shifted_injective a ha, shifted_injective b hb] with L h₁ h₂
  exact fun t => minorParity_eq _ _ (h₁ t) (h₂ t)

open MeasureTheory

/-- The two averages coincide identically for all large T. This is an
equivalence of convergence questions, with no claim about the limit. -/
theorem shifted_average_iff (a b : Fin m → ℝ) (ha : Function.Injective a)
    (hb : Function.Injective b) (y : ℝ) :
    let L := fun T : ℝ => Real.log T / (2 * Real.pi)
    Tendsto (fun T : ℝ => (∫ t in Set.Ioc T (2*T),
        minorParity (shifted a (L T) t) (shifted b (L T) t)) / T)
        atTop (𝓝 y) ↔
    Tendsto (fun T : ℝ => (∫ t in Set.Ioc T (2*T),
        ∏ i, twoSign (t + a i / L T) (t + b i / L T)) / T)
        atTop (𝓝 y) := by
  intro L
  have ht : Tendsto L atTop atTop := Real.tendsto_log_atTop.atTop_div_const
    (by positivity : 0 < 2 * Real.pi)
  apply tendsto_congr'
  filter_upwards [ht.eventually (shifted_minorParity a b ha hb)] with T hT
  simp only [hT]

end RiemannResearch.RH.Pareto.MellinFrequency
