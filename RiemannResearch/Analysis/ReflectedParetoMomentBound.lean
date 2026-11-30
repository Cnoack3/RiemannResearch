/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.CesaroDualTail

/-!
# Quartic control of the full reflected Pareto transport cost

The physical site 1 has zero radial cost. Indexing the remaining sites by
`k + 2` aligns the Pareto sum with the strict Dirichlet tail from site 1.
The density provider and the clearance from the edges are explicit. Their
published arithmetic realizations include Selberg's quarter-slope estimate
(Ford–Zaharescu, Lemma 2, arXiv:math/0405459) and the classical zero-free
region of Mossinghoff–Trudgian–Yang (doi:10.1007/s40993-023-00498-y).
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.ReflectedPareto
open ActualZeroOrdinate

/-- Squared radial distance at the positive physical coordinate `x`. -/
def radialSite (x d : ℝ) : ℝ :=
  (Real.cosh (Real.log x * d) - 1) ^ 2 / (x * (x + 1))

/-- The complete row cost on sites 2, 3, ... . The omitted site 1 has zero cost. -/
def radialCost (d : ℝ) : ℝ :=
  ∑' k : ℕ, radialSite ((k + 1 + 1 : ℕ) : ℝ) d

private theorem radialSite_le_power {x d v A : ℝ} (hx : 0 < x)
    (hb : Real.cosh (Real.log x * d) - 1 ≤ A * x ^ v) :
    radialSite x d ≤ A ^ 2 * x ^ (2*v-2) := by
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_cosh _)) hb 2
  have hp : x ^ (2*v-2) * x ^ (2 : ℕ) = (x^v)^2 := by
    rw [← Real.rpow_two x, ← Real.rpow_add hx,
      show 2*v-2+2 = v+v by ring, Real.rpow_add hx, pow_two]
  apply (div_le_iff₀ (mul_pos hx (by linarith : 0 < x+1))).mpr
  calc
    (Real.cosh (Real.log x * d) - 1)^2 ≤ (A * x^v)^2 := hs
    _ = (A^2 * x^(2*v-2)) * x^2 := by rw [mul_pow, mul_assoc, hp]
    _ ≤ (A^2 * x^(2*v-2)) * (x*(x+1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.le _))

private theorem cosh_log_sub_one_le {x d : ℝ} (hx : 1 ≤ x) (hd : 0 ≤ d) :
    Real.cosh (Real.log x * d) - 1 ≤ x ^ d := by
  have hx0 : 0 < x := by linarith
  have ht := mul_nonneg (Real.log_nonneg hx) hd
  have h := Real.exp_le_exp.mpr (neg_le_self ht)
  rw [Real.rpow_def_of_pos hx0, Real.cosh_eq]
  linarith

/-- The quadratic cost of each actual row is finite even before density estimates. -/
theorem radialSite_summable_of_lt_half {d : ℝ} (hd : 0 ≤ d) (he : d < 1/2) :
    Summable (fun k : ℕ => radialSite ((k+1+1 : ℕ) : ℝ) d) := by
  let x (k : ℕ) : ℝ := ((k+1+1 : ℕ) : ℝ)
  have hmaj : Summable (fun k : ℕ => (x k)^(2*d-2)) :=
    (Real.summable_nat_rpow.mpr (by linarith : 2*d-2 < -1)).comp_injective
      (fun _ _ h => Nat.add_right_cancel (Nat.add_right_cancel h))
  have hx (k : ℕ) : 1 ≤ x k := by dsimp [x]; norm_cast; omega
  apply hmaj.of_nonneg_of_le
  · intro k
    have hpos : 0 < x k := by linarith [hx k]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hpos.le (by linarith))
  · intro k
    have hpos : 0 < x k := by linarith [hx k]
    have h := radialSite_le_power hpos (by simpa using (cosh_log_sub_one_le (hx k) hd) :
      Real.cosh (Real.log (x k) * d)-1 ≤ 1 * (x k)^d)
    simpa only [one_pow, one_mul] using h

theorem radialCost_nonneg (d : ℝ) : 0 ≤ radialCost d := by
  apply tsum_nonneg
  intro k
  unfold radialSite
  positivity

private theorem radialSite_quarter {x d : ℝ} (hx : 1 ≤ x) (hd : 0 ≤ d)
    (hquarter : d ≤ 1/4) :
    radialSite x d ≤ (256*d^4) * x ^ (-(3/2 : ℝ)) := by
  have hs : (2*d)^2 ≤ 1/4 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd)
      (show 2*d ≤ 1/2 by linarith) 2
    nlinarith
  have h := Real.cosh_mul_sub_one_le_sharp (Real.log x / 2) (2*d) hs
  rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hx) (by norm_num))] at h
  rw [show Real.log x / 2 * (2*d) = Real.log x * d by ring,
    show Real.log x / 2 / 2 = Real.log x * (1/4) by ring] at h
  have he := cosh_log_sub_one_le (x := x) (d := 1/4) hx (by norm_num)
  have hb : Real.cosh (Real.log x * d)-1 ≤ (16*d^2) * x ^ (1/4 : ℝ) := by
    calc
      _ ≤ (4*(Real.cosh (Real.log x * (1/4))-1))*(2*d)^2 := h
      _ = (16*d^2)*(Real.cosh (Real.log x * (1/4))-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hrow := radialSite_le_power (show 0 < x by linarith) hb
  rwa [show (16*d^2)^2 = 256*d^4 by ring, show (2*(1/4)-2 : ℝ) = -(3/2) by norm_num] at hrow

private theorem radialCost_of_site_majorant {A p d : ℝ} (hA : 0 ≤ A) (hp : 1 < p)
    (h : ∀ x : ℝ, 1 ≤ x → radialSite x d ≤ A * x ^ (-p)) :
    radialCost d ≤ A * (1 / (p-1)) := by
  let x (k : ℕ) : ℝ := ((k+1+1 : ℕ) : ℝ)
  have hx (k : ℕ) : 1 ≤ x k := by dsimp [x]; norm_cast; omega
  have hmaj : Summable (fun k : ℕ => (x k)^(-p)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -p < -1)).comp_injective
      (fun _ _ he => Nat.add_right_cancel (Nat.add_right_cancel he))
  have hrow (k : ℕ) : 0 ≤ radialSite (x k) d := by
    have hx0 : 0 < x k := by linarith [hx k]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hx0.le (by linarith))
  have hsum := (hmaj.mul_left A).of_nonneg_of_le hrow (fun k => h _ (hx k))
  have hh := Summable.tsum_le_tsum (fun k => h _ (hx k)) hsum (hmaj.mul_left A)
  have htail := Cesaro.nat_rpow_tail_le p hp 1 (by decide)
  change radialCost d ≤ ∑' k : ℕ, A * (x k)^(-p) at hh
  rw [tsum_mul_left] at hh
  apply hh.trans (mul_le_mul_of_nonneg_left _ hA)
  simpa [x] using htail

/-- On the central quarter strip the full squared cost is quartic in displacement. -/
theorem radialCost_le_quartic {d : ℝ} (hd : 0 ≤ d) (hq : d ≤ 1/4) :
    radialCost d ≤ 512 * d^4 := by
  have h := radialCost_of_site_majorant (A := 256*d^4) (p := 3/2)
    (by positivity) (by norm_num) (fun x hx => radialSite_quarter hx hd hq)
  convert h using 1 <;> ring

/-- A positive clearance `g` from each outer edge gives the full row bound. -/
theorem radialCost_le_inverse_clearance {d g : ℝ} (hd : 0 ≤ d) (hg : 0 < g)
    (hedge : d ≤ 1/2-g) : radialCost d ≤ 1 / (2*g) := by
  have h := radialCost_of_site_majorant (d := d) (A := 1) (p := 1+2*g)
    (by norm_num) (by linarith) (by
      intro x hx
      have hb := (cosh_log_sub_one_le hx hd).trans (Real.rpow_le_rpow_of_exponent_le hx hedge)
      have hr := radialSite_le_power (show 0 < x by linarith) (by simpa using hb :
        Real.cosh (Real.log x*d)-1 ≤ 1 * x ^ (1/2-g))
      simpa only [one_pow, show 2*(1/2-g)-2 = -(1+2*g) by ring] using hr)
  simpa [show 1+2*g-1 = 2*g by ring] using h

/-- Fourth moment on the central strip and a separate absolute count of the outer rows. -/
theorem meanRadialCost_le_moment_and_tail {T g : ℝ} (hg : 0 < g)
    (hedge : ∀ c : Copies T, copyDisplacement T c ≤ 1/2-g) :
    (∑ c : Copies T, radialCost (copyDisplacement T c)) / (Ncount 0 T : ℝ) ≤
      512 * displacementMoment T 4 + (1/(2*g)) * (strictTail T (1/4) / (Ncount 0 T : ℝ)) := by
  have h (c : Copies T) : radialCost (copyDisplacement T c) ≤
      512 * copyDisplacement T c ^ 4 +
        (1/(2*g)) * (if 1/4 < copyDisplacement T c then 1 else 0) := by
    have hd : 0 ≤ copyDisplacement T c := abs_nonneg _
    split_ifs with hq
    · have hb := radialCost_le_inverse_clearance hd hg (hedge c)
      nlinarith [sq_nonneg ((copyDisplacement T c)^2)]
    · simpa using radialCost_le_quartic hd (le_of_not_gt hq)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hh := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))
  simpa only [displacementMoment, strictTail, FiniteStrictTail.tail, add_div, mul_div_assoc] using hh

/-- Actual conditional finite-height estimate, with no coordinate cutoff.
At fixed positive Selberg slope and clearance `g ≫ 1/log T`, the squared
cost has size `O((log T)⁻⁴)` after the standard zero-count normalization. -/
theorem meanRadialCost_le_selberg {T C a g c₀ : ℝ} (hT : 1 < T) (hC : 0 ≤ C)
    (ha : 0 < a) (hg : 0 < g) (hc : 0 < c₀) (hD : SelbergDensityBound T C a)
    (hN : c₀*T*Real.log T ≤ (Ncount 0 T : ℝ))
    (hedge : ∀ j : Copies T, copyDisplacement T j ≤ 1/2-g) :
    (∑ j : Copies T, radialCost (copyDisplacement T j)) / (Ncount 0 T : ℝ) ≤
      512 * ((2*C*T*Real.log T / (Ncount 0 T : ℝ)) * 24 / (a*Real.log T)^4) +
      (1/(2*g)) * ((2*C/c₀) * Real.exp (-(a*Real.log T) * (1/4))) := by
  have hpow : 0 < (a*Real.log T)^4 := pow_pos (mul_pos ha (Real.log_pos hT)) _
  have hm := displacementMoment_le_of_selberg 3 hT hC ha hD
  have hfour : displacementMoment T 4 ≤ (2*C*T*Real.log T/(Ncount 0 T : ℝ))*24 / (a*Real.log T)^4 := by
    apply (le_div_iff₀ hpow).mpr
    norm_num [Nat.factorial] at hm ⊢
    exact hm
  have ht := normalized_strictTail_of_selbergDensity T C a (1/4) c₀ hT hC hc
    (by constructor <;> norm_num) hD hN
  exact (meanRadialCost_le_moment_and_tail hg hedge).trans
    (add_le_add (mul_le_mul_of_nonneg_left hfour (by norm_num))
      (mul_le_mul_of_nonneg_left ht (by positivity)))

/-- Conditional quadratic-cost rate for the full two-sided law. The clearance
and the uniform inclusive density provider are the external arithmetic inputs. -/
theorem eventual_meanRadialCost_inverse_log_fourth {a κ : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2 - κ/Real.log T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      (∑ j : Copies T, radialCost (copyDisplacement T j)) / (Ncount 0 T : ℝ) ≤
        K / (Real.log T)^4 := by
  obtain ⟨M, hM, hmoment⟩ := exists_selberg_displacementMoment_bound ha hD
  obtain ⟨C, hC, htail⟩ := eventually_normalized_strictTail_of_uniformSelberg a hD
  let K := 512*(M*24)/a^4 + (120*C)/(2*κ*(a/4)^5)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hmoment, htail, hclear, eventually_gt_atTop (1 : ℝ)] with T hm ht he hT
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have hq : 0 < a*L*(1/4 : ℝ) := by positivity
  have hm' : displacementMoment T 4 ≤ M*24 / (a*L)^4 := by
    apply (le_div_iff₀ (pow_pos (mul_pos ha hL) 4)).mpr
    have h := hm 3
    norm_num [Nat.factorial, L] at h ⊢
    exact h
  have ht' := ht (1/4) (by constructor <;> norm_num)
  have hE : Real.exp (-(a*L)*(1/4)) ≤ 120 / (a*L*(1/4))^5 := by
    rw [show -(a*L)*(1/4) = -(a*L*(1/4)) by ring, Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hq 5)).mpr
    have hh := Real.pow_div_factorial_le_exp (a*L*(1/4)) hq.le 5
    norm_num [Nat.factorial] at hh
    linarith
  have htail' := ht'.trans (mul_le_mul_of_nonneg_left hE hC)
  have hbound := meanRadialCost_le_moment_and_tail (div_pos hκ hL) he
  apply hbound.trans
  calc
    _ ≤ 512*(M*24/(a*L)^4) + (1/(2*(κ/L)))*(C*(120/(a*L*(1/4))^5)) :=
      add_le_add (mul_le_mul_of_nonneg_left hm' (by norm_num))
        (mul_le_mul_of_nonneg_left htail' (by positivity))
    _ = K/L^4 := by dsimp [K]; field_simp [ha.ne', hκ.ne', hL.ne'] <;> ring

/-- Square-root rate matching the Wasserstein distance after optimal coupling. -/
theorem eventual_sqrt_meanRadialCost_inverse_log_sq {a κ : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hD : UniformSelbergDensity a)
    (hclear : ∀ᶠ T : ℝ in atTop, ∀ j : Copies T,
      copyDisplacement T j ≤ 1/2 - κ/Real.log T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      Real.sqrt ((∑ j : Copies T, radialCost (copyDisplacement T j)) / (Ncount 0 T : ℝ)) ≤
        K / (Real.log T)^2 := by
  obtain ⟨K, hK, h⟩ := eventual_meanRadialCost_inverse_log_fourth ha hκ hD hclear
  refine ⟨Real.sqrt K, Real.sqrt_nonneg K, ?_⟩
  filter_upwards [h] with T ht
  apply (Real.sqrt_le_sqrt ht).trans_eq
  rw [Real.sqrt_div hK, show (Real.log T)^4 = ((Real.log T)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

end RiemannResearch.Analysis.ReflectedPareto
