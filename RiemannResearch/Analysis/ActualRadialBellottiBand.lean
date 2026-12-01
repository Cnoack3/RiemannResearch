/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualRadialShortening
import RiemannResearch.Analysis.ActualInghamDensityBound
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Radial phase costs beyond twice log height

The positive radial cost retains analytic multiplicities. Bellotti's asymptotic
zero-free region (arXiv:2306.10680, Theorem 1.3) is the explicit hypothesis of the
final theorem. The actual Ingham estimate used for the shells is proved in
`ActualInghamDensityBound`. See Chourasiya--Simonič, arXiv:2507.15184, and
`RH/RadialOrdinateShortening.md` for the density estimate and the shell argument.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ActualRadialShortening
open ActualZeroOrdinate ZeroOrdinate

/-- A rational certificate for the strictly positive margin over 0.64/2 in
the scaled Ingham--Bellotti exponent. Here x is the cube root of the scaled
log height. The polynomial identity is the tangent bound at 1011/2000. -/
theorem radial_shell_margin {x : ℝ} (hx : 0 ≤ x) :
    (321 / 1000 : ℝ) * x ^ 2 ≤ (199 / 200 : ℝ) * x ^ 5 + 493 / 10000 := by
  let t : ℝ := 1011 / 2000
  have h : 0 ≤ (x - t) ^ 2 * (x ^ 3 + 2 * t * x ^ 2 + 3 * t ^ 2 * x + 3 * t ^ 3 / 2) := by
    dsimp [t]
    positivity
  dsimp [t] at h
  nlinarith [sq_nonneg x]

/-- The extra Bellotti term has sublinear size in log height. -/
theorem radial_band_slope_tendsto :
    Tendsto (fun T : ℝ => (2 * Real.log T + 0.64 *
        ((Real.log T) ^ (3 / 5 : ℝ) * (Real.log (Real.log T)) ^ (-1 / 5 : ℝ))) /
          Real.log T) atTop (nhds 2) := by
  have hL := Real.tendsto_log_atTop
  have hF : Tendsto (fun T : ℝ => (Real.log T) ^ (-2 / 5 : ℝ) *
      (Real.log (Real.log T)) ^ (-1 / 5 : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_apply, neg_div, zero_mul] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp hL).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp (hL.comp hL))
  have h := (tendsto_const_nhds (x := (2 : ℝ))).add
    ((tendsto_const_nhds (x := (0.64 : ℝ))).mul hF)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with T hT
  rw [add_div, mul_div_cancel_right₀ _ hT.ne']
  have hp : (Real.log T) ^ (3 / 5 : ℝ) / Real.log T = (Real.log T) ^ (-2 / 5 : ℝ) := by
    rw [show (-2 / 5 : ℝ) = 3 / 5 - 1 by norm_num, Real.rpow_sub hT, Real.rpow_one]
  rw [← hp]
  ring


/-- Bellotti in cubed form at log-height j, with F⁵ log L = L³.
The estimate uses log j ≤ (3/5) log L when j ≤ F. For j > F the
inverse-height term alone suffices. -/
theorem bellotti_scaled_height_margin {L F j y : ℝ}
    (hL : 0 < L) (hF : 0 < F) (hj : 0 < j) (hy : 0 ≤ y)
    (hscale : F ^ 5 * Real.log L = L ^ 3)
    (hlog : j ≤ F → Real.log j ≤ 3 / 5 * Real.log L)
    (hvk : 1 ≤ (48.0718 * y) ^ 3 * j ^ 2 * Real.log j) :
    0.321 * F ≤ 0.995 * j + 2 * L * y := by
  by_cases h : j ≤ F
  · let x := (j / F) ^ (1 / 3 : ℝ)
    have hx : 0 < x := Real.rpow_pos_of_pos (div_pos hj hF) _
    have hx3 : x ^ 3 = j / F := by
      dsimp [x]
      rw [← Real.rpow_mul_natCast (div_nonneg hj.le hF.le)]
      norm_num
    have hxF : x ^ 3 * F = j := (eq_div_iff hF.ne').mp hx3
    have hvk' := hvk.trans (mul_le_mul_of_nonneg_left (hlog h) (by positivity))
    have hraw : F ^ 3 ≤ (48.0718 ^ 3 * (3 / 5)) * (L * y * x ^ 2) ^ 3 := by
      calc
        F ^ 3 = F ^ 3 * 1 := by ring
        _ ≤ F ^ 3 * ((48.0718 * y) ^ 3 * j ^ 2 * (3 / 5 * Real.log L)) :=
          mul_le_mul_of_nonneg_left hvk' (by positivity)
        _ = (48.0718 ^ 3 * (3 / 5)) * (L * y * x ^ 2) ^ 3 := by
          rw [← hxF, show (48.0718 * y) ^ 3 * (x ^ 3 * F) ^ 2 * (3 / 5 * Real.log L) =
            (48.0718 ^ 3 * (3 / 5)) * y ^ 3 * x ^ 6 * (F ^ 2 * Real.log L) by ring]
          calc
            _ = (48.0718 ^ 3 * (3 / 5)) * y ^ 3 * x ^ 6 * (F ^ 5 * Real.log L) := by ring
            _ = _ := by rw [hscale]; ring
    have hcube : (0.0493 * F) ^ 3 ≤ (2 * L * y * x ^ 2) ^ 3 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤
        8 - 0.0493 ^ 3 * (48.0718 ^ 3 * (3 / 5)) by norm_num) (pow_nonneg
          (show 0 ≤ L * y * x ^ 2 by positivity) 3)]
    have hsmall : 0.0493 * F ≤ 2 * L * y * x ^ 2 :=
      le_of_not_gt (fun hh => (not_lt_of_ge hcube)
        (pow_lt_pow_left₀ hh (by positivity) (by norm_num : (3 : ℕ) ≠ 0)))
    have hpoly := mul_le_mul_of_nonneg_right (radial_shell_margin hx.le) hF.le
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hx)).mp
    rw [← hxF]
    nlinarith only [hsmall, hpoly]
  · linarith [mul_nonneg hL.le hy]


/-- The Vinogradov--Korobov radial frequency correction, as a function of L. -/
def radialBandScale (L : ℝ) := L ^ (3 / 5 : ℝ) * (Real.log L) ^ (-1 / 5 : ℝ)

theorem radialBandScale_pow_five {L : ℝ} (hL : 1 < L) :
    radialBandScale L ^ 5 * Real.log L = L ^ 3 := by
  have h := Real.log_pos hL
  have hl : 0 < L := by linarith
  rw [radialBandScale, mul_pow, ← Real.rpow_mul_natCast hl.le, ← Real.rpow_mul_natCast h.le]
  norm_num [Real.rpow_neg_one, h.ne']

theorem radialBandScale_log_le {L : ℝ} (hL' : 0 < L) (hL : 1 ≤ Real.log L) :
    ∀ j : ℝ, 0 < j → j ≤ radialBandScale L → Real.log j ≤ 3 / 5 * Real.log L := by
  intro j hj hj'
  have hscale : radialBandScale L ≤ L ^ (3 / 5 : ℝ) := by
    apply mul_le_of_le_one_right (Real.rpow_nonneg hL'.le _)
    exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  exact (Real.log_le_log hj (hj'.trans hscale)).trans_eq (Real.log_rpow hL' _)


/-- Remaining reciprocal-height sum after the Bellotti exponent has been
extracted. In the narrow edge strip the exponent 1/200 leaves room for the
fixed-abscissa Ingham estimate. -/
def radialBandMass (T F : ℝ) : ℝ := realSum T (fun ρ =>
  if 0.321 * F ≤ 2 * Real.log T * (1 / 2 - |ρ.re - 1 / 2|) then 1 / ρ.im
  else Real.exp (-0.005 * Real.log ρ.im))

/-- Uniform finite band estimate. Bellotti is needed only for occurrences
with insufficient bulk decay. The arithmetic count is isolated in radialBandMass. -/
theorem radialCost_bellotti_band_le {T F u : ℝ} (hT : 1 < T) (hF : 0 < F)
    (hscale : F ^ 5 * Real.log (Real.log T) = (Real.log T) ^ 3)
    (hlog : ∀ j : ℝ, 0 < j → j ≤ F → Real.log j ≤ 3 / 5 * Real.log (Real.log T))
    (hvk : ∀ ρ ∈ cutoff T, 2 * Real.log T * (1 / 2 - |ρ.re - 1 / 2|) < 0.321 * F →
      0 < Real.log ρ.im ∧ 1 ≤ (48.0718 * (1 / 2 - |ρ.re - 1 / 2|)) ^ 3 *
        (Real.log ρ.im) ^ 2 * Real.log (Real.log ρ.im))
    (hu : |u| ≤ 2 * Real.log T + 0.64 * F) :
    radialCost T u / T ≤ (2 * Real.log T + 0.64 * F) / 8 *
      Real.exp (-0.001 * F) * radialBandMass T F := by
  let L := Real.log T
  let U := 2 * L + 0.64 * F
  let g (ρ : ℂ) := if 0.321 * F ≤ 2 * L * (1 / 2 - |ρ.re - 1 / 2|) then 1 / ρ.im
    else Real.exp (-0.005 * Real.log ρ.im)
  have hL : 0 < L := Real.log_pos hT
  have ht : 0 < T := by linarith
  have hU : 0 ≤ U := by dsimp [U]; positivity
  apply (div_le_iff₀ ht).mpr
  apply (radialCost_le_weighted_inverse_height T u).trans
  change _ ≤ U / 8 * Real.exp (-0.001 * F) * realSum T g * T
  rw [show U / 8 * Real.exp (-0.001 * F) * realSum T g * T =
      realSum T g * (U / 8 * Real.exp (-0.001 * F) * T) by ring, ← realSum_mul_const]
  apply realSum_mono
  intro ρ hρ
  let d := |ρ.re - 1 / 2|
  let y := 1 / 2 - d
  let j := Real.log ρ.im
  have hg := (mem_cutoff.mp hρ).2.1
  have hd : 0 ≤ d := abs_nonneg _
  have hd' : d < 1 / 2 := displacement_lt_half hρ
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hs : (ρ.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have hh := mul_nonneg (sub_nonneg.mpr hd'.le) (show 0 ≤ 1 / 2 + d by linarith)
    dsimp [d] at hh
    nlinarith [sq_abs (ρ.re - 1 / 2)]
  have hx : Real.cosh (u * d) ≤ Real.exp (U * d) := by
    rw [Real.cosh_eq]
    have ha : u * d ≤ U * d := mul_le_mul_of_nonneg_right ((le_abs_self u).trans hu) hd
    have hb : -(u * d) ≤ U * d := by
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right ((neg_le_abs u).trans hu) hd
    linarith [Real.exp_le_exp.mpr ha, Real.exp_le_exp.mpr hb]
  have hUy : 2 * L * y ≤ U * y :=
    mul_le_mul_of_nonneg_right (by dsimp [U]; linarith) hy
  have hUd : U * d - L = 0.32 * F - U * y := by dsimp [U, y]; ring
  have hexp : Real.exp (U * d) / ρ.im ≤ T * Real.exp (-0.001 * F) * g ρ := by
    have hγ : Real.exp j = ρ.im := Real.exp_log hg
    have hTl : Real.exp L = T := Real.exp_log ht
    by_cases hbulk : 0.321 * F ≤ 2 * L * y
    · change _ ≤ T * Real.exp (-0.001 * F) * (if 0.321 * F ≤ 2 * L * y then 1 / ρ.im else _)
      rw [if_pos hbulk, ← hTl, ← Real.exp_add]
      have he := Real.exp_le_exp.mpr (show U * d ≤ L + -0.001 * F by linarith)
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hg.le)
    · obtain ⟨hj, hb⟩ := hvk ρ hρ (lt_of_not_ge hbulk)
      have hmar := bellotti_scaled_height_margin hL hF hj hy hscale (hlog j hj) hb
      change _ ≤ T * Real.exp (-0.001 * F) * (if 0.321 * F ≤ 2 * L * y then 1 / ρ.im else _)
      rw [if_neg hbulk, ← hγ, ← Real.exp_sub, ← hTl, Real.log_exp]
      change Real.exp (U * d - j) ≤ Real.exp L * Real.exp (-0.001 * F) * Real.exp (-0.005 * j)
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
  calc
    _ = (Real.cosh (u * d) / ρ.im) * (|u| * (ρ.re - 1 / 2) ^ 2 / 2) := by ring
    _ ≤ (T * Real.exp (-0.001 * F) * g ρ) * (U * (1 / 4) / 2) := by
      apply mul_le_mul ((div_le_div_of_nonneg_right hx hg.le).trans hexp) _
        (by positivity) (((div_nonneg (Real.cosh_pos _).le hg.le).trans
          ((div_le_div_of_nonneg_right hx hg.le).trans hexp)))
      exact div_le_div_of_nonneg_right
        (mul_le_mul hu hs (sq_nonneg _) hU) (by norm_num)
    _ = _ := by ring


/-- For every logarithmic height shell specify its full and near-edge
occurrence counts. These count bounds, before insertion of radial weights,
give a polynomial bound for radialBandMass, uniformly over the cutoff. -/
theorem radialBandMass_le_of_shell_counts {T F η K gmin : ℝ} {J : ℕ}
    (hT : 1 < T) (hgmin : 0 < gmin) (hsmall : gmin ≤ 1) (hK : 0 ≤ K)
    (hF : 0.321 * F ≤ 2 * Real.log T * η)
    (hmin : ∀ i : Copies T, gmin ≤ copyOrdinate T i)
    (hJ : Real.log T < J + 1)
    (hall : ∀ k : ℕ, k ≤ J →
      ((Finset.univ.filter (fun i : Copies T => ⌊Real.log (copyOrdinate T i)⌋₊ = k)).card : ℝ)
        ≤ K * Real.exp k * ((J : ℝ) + 1) ^ 5)
    (hedge : ∀ k : ℕ, k ≤ J →
      ((Finset.univ.filter (fun i : Copies T => ⌊Real.log (copyOrdinate T i)⌋₊ = k ∧
        1 / 2 - |i.1.1.re - 1 / 2| < η)).card : ℝ) ≤
        K * Real.exp (0.005 * k) * ((J : ℝ) + 1) ^ 5) :
    radialBandMass T F ≤ (2 * K / gmin) * ((J : ℝ) + 1) ^ 6 := by
  classical
  let j (i : Copies T) := ⌊Real.log (copyOrdinate T i)⌋₊
  let edge (i : Copies T) := 1 / 2 - |i.1.1.re - 1 / 2| < η
  let w (i : Copies T) := if 0.321 * F ≤ 2 * Real.log T * (1 / 2 - |i.1.1.re - 1 / 2|) then
    1 / copyOrdinate T i else Real.exp (-0.005 * Real.log (copyOrdinate T i))
  have hL := Real.log_pos hT
  have hj (i : Copies T) : j i ∈ Finset.range (J + 1) := by
    have hg := (mem_cutoff.mp i.1.2).2
    have hlt := (Real.log_le_log hg.1 hg.2).trans_lt hJ
    apply Finset.mem_range.mpr
    by_cases hn : 0 ≤ Real.log (copyOrdinate T i)
    · exact (Nat.floor_lt hn).mpr (by exact_mod_cast hlt)
    · have hh : j i = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hh]
      omega
  have hlow (i : Copies T) : (j i : ℝ) + Real.log gmin ≤ Real.log (copyOrdinate T i) := by
    have hgm := Real.log_nonpos hgmin.le hsmall
    by_cases h : 0 ≤ Real.log (copyOrdinate T i)
    · linarith [show (j i : ℝ) ≤ Real.log (copyOrdinate T i) from Nat.floor_le h]
    · have hj0 : j i = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hj0, Nat.cast_zero, zero_add]
      exact Real.log_le_log hgmin (hmin i)
  have hb (k : ℕ) (i : Copies T) (hi : j i = k) :
      w i ≤ Real.exp (-(k : ℝ)) / gmin +
        (if edge i then Real.exp (-0.005 * k) / gmin else 0) := by
    have hgt : 0 < copyOrdinate T i := hgmin.trans_le (hmin i)
    have hgj := hlow i
    rw [hi] at hgj
    have bulk : 1 / copyOrdinate T i ≤ Real.exp (-(k : ℝ)) / gmin := by
      rw [← Real.exp_log hgt, ← Real.exp_log hgmin, ← Real.exp_sub, one_div, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      simpa only [Real.log_exp] using (show - Real.log (copyOrdinate T i) ≤ -k - Real.log gmin by linarith)
    have hed : Real.exp (-0.005 * Real.log (copyOrdinate T i)) ≤ Real.exp (-0.005 * k) / gmin := by
      rw [← Real.exp_log hgmin, ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      linarith [Real.log_nonpos hgmin.le hsmall]
    by_cases h : 0.321 * F ≤ 2 * Real.log T * (1 / 2 - |i.1.1.re - 1 / 2|)
    · change (if _ then _ else _) ≤ _
      rw [if_pos h]
      split_ifs <;> linarith [div_pos (Real.exp_pos (-0.005 * k)) hgmin]
    · have he : edge i := by
        dsimp [edge]
        by_contra! hn
        exact h (hF.trans (mul_le_mul_of_nonneg_left hn (by positivity)))
      change (if _ then _ else _) ≤ _
      rw [if_neg h, if_pos he]
      linarith [div_pos (Real.exp_pos (-(k : ℝ))) hgmin]
  have hbin (k : ℕ) (hk : k ∈ Finset.range (J + 1)) :
      (∑ i ∈ Finset.univ.filter (fun i => j i = k), w i) ≤
        2 * K / gmin * ((J : ℝ) + 1) ^ 5 := by
    let S := Finset.univ.filter (fun i => j i = k)
    have hk' : k ≤ J := by simpa [Finset.mem_range] using hk
    let a := Real.exp (-(k : ℝ)) / gmin
    let b := Real.exp (-0.005 * k) / gmin
    have hA := mul_le_mul_of_nonneg_right (hall k hk') (show 0 ≤ a by dsimp [a]; positivity)
    have hB := mul_le_mul_of_nonneg_right (hedge k hk') (show 0 ≤ b by dsimp [b]; positivity)
    change (∑ i ∈ S, w i) ≤ _
    calc
      _ ≤ ∑ i ∈ S, (a + if edge i then b else 0) := Finset.sum_le_sum
        (fun i hi => hb k i (Finset.mem_filter.mp hi).2)
      _ = (S.card : ℝ) * a + ((S.filter edge).card : ℝ) * b := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp
      _ ≤ (K * Real.exp k * ((J : ℝ) + 1) ^ 5) * a + (K * Real.exp (0.005 * k) * ((J : ℝ) + 1) ^ 5) * b := by
        apply add_le_add hA
        simpa [S, j, edge, Finset.filter_filter] using hB
      _ = _ := by
        dsimp [a, b]
        rw [Real.exp_neg, show - 0.005 * (k : ℝ) = -(0.005 * k) by ring, Real.exp_neg]
        field_simp
        <;> ring
  rw [radialBandMass, realSum_eq_copies]
  change (∑ i, w i) ≤ _
  calc
    _ = ∑ k ∈ Finset.range (J + 1), ∑ i ∈ Finset.univ.filter (fun i => j i=k), w i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp [hj]
    _ ≤ ∑ _k ∈ Finset.range (J + 1), (2 * K / gmin) * ((J : ℝ) + 1) ^ 5 :=
      Finset.sum_le_sum hbin
    _ = _ := by simp; ring


/-- Changing the height cutoff for one logarithmic shell keeps every
multiplicity in that shell. -/
private theorem shell_count_le (T : ℝ) (k : ℕ) (P : ℂ → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun i : Copies T => ⌊Real.log (copyOrdinate T i)⌋₊ = k ∧
        P i.1.1)).card : ℝ) ≤
      realSum (Real.exp ((k : ℝ) + 1)) (fun ρ => if P ρ then 1 else 0) := by
  classical
  let test (ρ : ℂ) : Prop := ⌊Real.log ρ.im⌋₊ = k ∧ P ρ
  have hcnt : ((Finset.univ.filter (fun i : Copies T => test i.1.1)).card : ℝ) =
      realSum T (fun ρ => if test ρ then 1 else 0) := by
    rw [realSum_eq_copies]
    change _ = ∑ i : Copies T, (if test i.1.1 then (1 : ℝ) else 0)
    calc
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Copies T => test i.1.1), (1 : ℝ) := by simp
      _ = _ := Finset.sum_filter _ _
  change ((Finset.univ.filter (fun i : Copies T => test i.1.1)).card : ℝ) ≤ _
  rw [hcnt]
  have hsub : (cutoff T).filter test ⊆ (cutoff (Real.exp ((k : ℝ) + 1))).filter P := by
    intro ρ hρ
    obtain ⟨hc, hk, hp⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, hg, _⟩ := mem_cutoff.mp hc
    have hlog := Nat.lt_floor_add_one (Real.log ρ.im)
    rw [hk] at hlog
    exact Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, hg,
      (Real.exp_log hg ▸ Real.exp_le_exp.mpr hlog.le)⟩,hp⟩
  unfold realSum
  simp_rw [mul_ite, mul_one, mul_zero]
  simpa only [Finset.sum_filter] using Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun z : ℂ => (Zeta23.zeroMult z : ℝ)) hsub (fun _ _ _ => Nat.cast_nonneg _)

/-- Ingham supplies both shell counts for η=1/1000. The right-strip exponent
3η/(1+η) is smaller than the 1/200 inverse-height exponent. -/
theorem radial_ingham_shell_counts :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ) (J k : ℕ), k ≤ J →
      ((Finset.univ.filter (fun i : Copies T => ⌊Real.log (copyOrdinate T i)⌋₊ = k)).card : ℝ)
          ≤ K * Real.exp k * ((J : ℝ) + 1) ^ 5 ∧
      ((Finset.univ.filter (fun i : Copies T => ⌊Real.log (copyOrdinate T i)⌋₊ = k ∧
        1 / 2 - |i.1.1.re - 1 / 2| < 0.001)).card : ℝ) ≤
        K * Real.exp (0.005 * k) * ((J : ℝ) + 1) ^ 5 := by
  classical
  obtain ⟨C, hC, hcount⟩ := exists_ingham_density_all_heights
  refine ⟨2 * C * Real.exp 1, by positivity,?_⟩
  intro T J k hk
  let t := Real.exp ((k : ℝ) + 1)
  have hlt : 2 ≤ t := by
    apply (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
    apply Real.exp_le_exp.mpr
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hlog : Real.log t = (k : ℝ) + 1 := Real.log_exp _
  have hpow : (k : ℝ) + 1 ≤ ((J : ℝ) + 1) ^ 5 := by
    have hj : 1 ≤ (J : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg J)
    exact (show (k : ℝ) + 1 ≤ (J : ℝ) + 1 by exact_mod_cast Nat.succ_le_succ hk).trans
      (by simpa using pow_le_pow_right₀ hj (by norm_num : 1 ≤ 5))
  constructor
  · have htot : realSum t (fun _ => 1) ≤ 2 * rightInclusiveCount t (1 / 2) := by
      let f (ρ : ℂ) : ℝ := if 1 / 2 ≤ ρ.re then 1 else 0
      have hh : realSum t (fun _ => 1) ≤ realSum t (fun ρ => f ρ + f (reflect ρ)) := by
        apply realSum_mono
        intro ρ _
        dsimp only [f]
        rw [reflect_re]
        split_ifs <;> linarith
      rw [realSum_add, realSum_reflect] at hh
      change _ ≤ 2 * realSum t f
      linarith
    have hc := hcount t hlt (1 / 2) (by constructor <;> norm_num)
    have ha : rightInclusiveCount t (1 / 2) ≤ C * (t * Real.log t) :=
      hc.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)
    have hs := shell_count_le T k (fun _ => True)
    simp only [and_true, if_true] at hs
    apply hs.trans (htot.trans _)
    have hh := mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)
    apply hh.trans
    rw [hlog]
    dsimp [t]
    rw [Real.exp_add]
    calc
      _ = (2 * C * Real.exp 1 * Real.exp k) * ((k : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  · let q : ℝ := 3 * (1 - 0.999) / (2 - 0.999)
    have hq : 0 ≤ q ∧ q ≤ 0.005 := by norm_num [q]
    have hs := shell_count_le T k (fun ρ => 1 / 2 - |ρ.re - 1 / 2| < 0.001)
    have htail : realSum t (fun ρ => if 1 / 2 - |ρ.re - 1 / 2| < 0.001 then 1 else 0) =
        strictTail t 0.499 := by
      rw [strictTail_eq_realSum]
      congr 1
      funext ρ
      split_ifs <;> linarith
    change _ ≤ realSum t _ at hs
    rw [htail] at hs
    have htwo := strictTail_le_twice_inclusive t 0.499 (by norm_num)
    norm_num at htwo
    have hc := hcount t hlt 0.999 (by constructor <;> norm_num)
    have hmain : rightInclusiveCount t 0.999 ≤ C * (t ^ q * (Real.log t) ^ (5 - q)) :=
      hc.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
    have he : t ^ q ≤ Real.exp 1 * Real.exp (0.005 * k) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _) _, hlog, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) (Nat.cast_nonneg k)]
    have hp : (Real.log t) ^ (5 - q) ≤ ((J : ℝ) + 1) ^ 5 := by
      rw [hlog]
      calc
        _ ≤ ((k : ℝ) + 1) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact le_add_of_nonneg_left (Nat.cast_nonneg k))
          (by linarith [hq.1])
        _ = ((k : ℝ) + 1) ^ 5 := by norm_cast
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk) _
    have hf : t ^ q * (Real.log t) ^ (5 - q) ≤ (Real.exp 1 * Real.exp (0.005 * k)) * ((J : ℝ) + 1) ^ 5 :=
      mul_le_mul he hp (Real.rpow_nonneg (by rw [hlog]; positivity) _) (by positivity)
    calc
      _ ≤ strictTail t 0.499 := hs
      _ ≤ 2 * rightInclusiveCount t 0.999 := by convert htwo using 2 <;> norm_num
      _ ≤ 2 * (C * (t ^ q * (Real.log t) ^ (5 - q))) := by linarith
      _ ≤ 2 * (C * ((Real.exp 1 * Real.exp (0.005 * k)) * ((J : ℝ) + 1) ^ 5)) := by gcongr
      _ = _ := by ring


private theorem exists_ordinate_floor :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ T (i : Copies T), a ≤ copyOrdinate T i := by
  let S := ∑ ρ ∈ cutoff 1, 1 / ρ.im
  have hn : 0 ≤ S := Finset.sum_nonneg (fun ρ hr => one_div_nonneg.mpr (mem_cutoff.mp hr).2.1.le)
  refine ⟨1 / (1 + S),by positivity,(div_le_one (by positivity)).mpr (by linarith),?_⟩
  intro T i
  let ρ := i.1.1
  obtain ⟨hz, hg, _⟩ := mem_cutoff.mp i.1.2
  change 1 / (1 + S) ≤ ρ.im
  by_cases h : ρ.im ≤ 1
  · have hr : ρ ∈ cutoff 1 := mem_cutoff.mpr ⟨hz, hg, h⟩
    have hle : 1 / ρ.im ≤ S := Finset.single_le_sum
      (fun z hz => one_div_nonneg.mpr (mem_cutoff.mp hz).2.1.le) hr
    calc
      _ ≤ 1 / (1 / ρ.im) := one_div_le_one_div_of_le (one_div_pos.mpr hg) (by linarith)
      _ = _ := by simp
  · exact ((div_le_one (by positivity)).mpr (by linarith)).trans (le_of_not_ge h)

private theorem radial_scale_ratio :
    Tendsto (fun T : ℝ => radialBandScale (Real.log T) / Real.log T) atTop (𝓝 0) := by
  have h := (radial_band_slope_tendsto.sub (tendsto_const_nhds (x := (2 : ℝ)))).div_const 0.64
  norm_num at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hL
  unfold radialBandScale
  field_simp [show Real.log T ≠ 0 by linarith]
  <;> ring

/-- Bellotti's zero-free region is the only external analytic input in the
radial band theorem. Conjugate reflection treats the left edge. -/
theorem radial_band_decay_of_bellotti (hB : BellottiKorobovVinogradovNonvanishing) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      |u| ≤ 2 * Real.log T + 0.64 * radialBandScale (Real.log T) →
      radialCost T u / T ≤ C * Real.exp (-0.0005 * radialBandScale (Real.log T)) := by
  obtain ⟨H, hH⟩ := eventually_atTop.1 hB
  let A := max H (Real.exp (Real.exp 1))
  obtain ⟨g₀,hg₀,hg1, hg⟩ := exists_ordinate_floor
  obtain ⟨K, hK, hcounts⟩ := radial_ingham_shell_counts
  let C := 3 / 8 * (2 * K / g₀) * 2 ^ 6
  refine ⟨C, by dsimp [C]; positivity,?_⟩
  have hbulk {y : ℝ} (hy : 0 < y) : ∀ᶠ T : ℝ in atTop,
      0.321 * radialBandScale (Real.log T) ≤ 2 * Real.log T * y := by
    have ht := radial_scale_ratio.eventually_lt_const (show 0 < 2 * y / 0.321 by positivity)
    filter_upwards [ht, Real.tendsto_log_atTop.eventually_gt_atTop 1] with T ht hL
    have hh := (div_lt_iff₀ (by linarith : 0 < Real.log T)).mp ht
    calc
      _ ≤ 0.321 * ((2 * y / 0.321) * Real.log T) :=
        mul_le_mul_of_nonneg_left hh.le (by norm_num)
      _ = _ := by ring
  have hfinite : ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ cutoff A,
      0.321 * radialBandScale (Real.log T) ≤ 2 * Real.log T * (1 / 2 - |ρ.re - 1 / 2|) :=
    (Filter.eventually_all_finset _).mpr (fun ρ hr => hbulk (sub_pos.mpr (displacement_lt_half hr)))
  have hsmall := hbulk (by norm_num : (0 : ℝ) < 0.001)
  have hpow := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).bound
    (by norm_num : (0 : ℝ) < 0.0005 / 7)
  filter_upwards [hfinite, hsmall, Real.tendsto_log_atTop.eventually hpow,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℝ)]
    with T hfinite hsmall hpow hll hl ht
  let L := Real.log T
  let F := radialBandScale L
  let J := ⌊L⌋₊
  have hL : 1 < L := hl
  have hL' : 0 < L := by linarith
  have hll' : 0 < Real.log L := Real.log_pos hL
  have hF : 0 < F := mul_pos (Real.rpow_pos_of_pos hL' _) (Real.rpow_pos_of_pos hll' _)
  have hlarge : L ^ (2 / 5 : ℝ) ≤ F := by
    change _ ≤ L ^ (3 / 5 : ℝ) * (Real.log L) ^ (-1 / 5 : ℝ)
    rw [show (2 / 5 : ℝ)=3 / 5 + (-1 / 5) by norm_num, Real.rpow_add hL']
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL'.le _)
    exact Real.rpow_le_rpow_of_nonpos hll' (by linarith [Real.log_le_sub_one_of_pos hL']) (by norm_num)
  have hFL : F ≤ L := by
    calc
      _ ≤ L ^ (3 / 5 : ℝ) := mul_le_of_le_one_right (Real.rpow_nonneg hL'.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hll (by norm_num))
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
      _ = _ := Real.rpow_one _
  have hlogcost : 7 * Real.log L ≤ 0.0005 * F := by
    change ‖Real.log L‖ ≤ 0.0005 / 7 * ‖L ^ (2 / 5 : ℝ)‖ at hpow
    rw [Real.norm_eq_abs, abs_of_pos hll', Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hL' _)] at hpow
    calc
      _ ≤ 7 * (0.0005 / 7 * L ^ (2 / 5 : ℝ)) := by gcongr
      _ = 0.0005 * L ^ (2 / 5 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by norm_num)
  have hvk (ρ : ℂ) (hr : ρ ∈ cutoff T) (he : 2 * L * (1 / 2 - |ρ.re - 1 / 2|)<0.321 * F) :
      0 < Real.log ρ.im ∧ 1 ≤ (48.0718 * (1 / 2 - |ρ.re - 1 / 2|)) ^ 3 * (Real.log ρ.im) ^ 2 *
        Real.log (Real.log ρ.im) := by
    obtain ⟨hz, hi, _⟩ := mem_cutoff.mp hr
    have hat : A < ρ.im := by
      by_contra! h
      exact (not_lt_of_ge (hfinite ρ (mem_cutoff.mpr ⟨hz, hi, h⟩))) he
    have hj : Real.exp 1 < Real.log ρ.im := by
      simpa using Real.log_lt_log (Real.exp_pos _) ((le_max_right H _).trans_lt hat)
    have hj' : 0 < Real.log ρ.im := (Real.exp_pos 1).trans hj
    have hlj : 0 < Real.log (Real.log ρ.im) := Real.log_pos
      ((Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans_lt hj)
    have hright (z : ℂ) (hzz : z ∈ cutoff T) (hzi : z.im = ρ.im) :
        z.re < bellottiAbscissa ρ.im := by
      by_contra! h
      exact hH ρ.im ((le_max_left H _).trans hat.le) z hzi h
        ((mem_cutoff_iff_zeta.mp hzz).1)
    have hr' : 1 / 2 + |ρ.re - 1 / 2| < bellottiAbscissa ρ.im := by
      rcases le_total (1 / 2 : ℝ) ρ.re with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hright ρ hr rfl]
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        have hh := hright (reflect ρ) (reflect_mem hr) (reflect_im ρ)
        rw [reflect_re] at hh
        linarith
    let j := Real.log ρ.im
    let y := 1 / 2 - |ρ.re - 1 / 2|
    have hy : 0 < y := sub_pos.mpr (displacement_lt_half hr)
    have hd : 0 < 48.0718 * j ^ (2 / 3 : ℝ) * (Real.log j) ^ (1 / 3 : ℝ) := by positivity
    unfold bellottiAbscissa at hr'
    have hz' : 1 / (48.0718 * j ^ (2 / 3 : ℝ) * (Real.log j) ^ (1 / 3 : ℝ)) ≤ y := by
      change 1 / 2 + |ρ.re - 1 / 2| < 1 - 1 / ((240359 / 5000 : ℝ) * j ^ (2 / 3 : ℝ) * (Real.log j) ^ (1 / 3 : ℝ)) at hr'
      rw [show (240359 / 5000 : ℝ) = 48.0718 by norm_num] at hr'
      dsimp only [y]
      linarith only [hr']
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ((div_le_iff₀ hd).mp hz') 3
    have hjpow : (j ^ (2 / 3 : ℝ)) ^ 3 = j ^ 2 := by
      rw [← Real.rpow_mul_natCast (show 0 ≤ j from hj'.le)]
      norm_num
    have hlpow : ((Real.log j) ^ (1 / 3 : ℝ)) ^ 3 = Real.log j := by
      rw [← Real.rpow_mul_natCast (show 0 ≤ Real.log j from hlj.le)]
      norm_num
    simp only [one_pow, mul_pow, hjpow, hlpow] at hh
    exact ⟨hj',by change 1 ≤ (48.0718 * y) ^ 3 * j ^ 2 * Real.log j; nlinarith only [hh]⟩
  intro u hu
  have hr := radialCost_bellotti_band_le ht hF (radialBandScale_pow_five hL)
    (radialBandScale_log_le hL' hll) hvk hu
  have hm := radialBandMass_le_of_shell_counts ht hg₀ hg1 hK.le hsmall (hg T)
    (Nat.lt_floor_add_one L) (fun k hk => (hcounts T J k hk).1) (fun k hk => (hcounts T J k hk).2)
  have hJ : (J : ℝ) + 1 ≤ 2 * L := by linarith [show (J : ℝ) ≤ L from Nat.floor_le hL'.le]
  have hpoly : L ^ 7 ≤ Real.exp (0.0005 * F) := by
    rw [← Real.exp_log hL', ← Real.exp_nat_mul]
    simpa using Real.exp_le_exp.mpr hlogcost
  calc
    _ ≤ (2 * L + 0.64 * F) / 8 * Real.exp (-0.001 * F) * radialBandMass T F := hr
    _ ≤ (2 * L + 0.64 * F) / 8 * Real.exp (-0.001 * F) * (2 * K / g₀ * ((J : ℝ) + 1) ^ 6) := by gcongr
    _ ≤ (3 * L) / 8 * Real.exp (-0.001 * F) * (2 * K / g₀ * (2 * L) ^ 6) := by gcongr <;> linarith
    _ = C * (L ^ 7 * Real.exp (-0.001 * F)) := by dsimp [C]; ring
    _ ≤ C * (Real.exp (0.0005 * F) * Real.exp (-0.001 * F)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring


/-- Bellotti's published nonvanishing input gives the bound for the actual supremum. -/
theorem radialBandCost_decay_of_bellotti (hB : BellottiKorobovVinogradovNonvanishing) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      radialBandCost T (2 * Real.log T + 0.64 * radialBandScale (Real.log T)) ≤
        C * Real.exp (-0.0005 * radialBandScale (Real.log T)) := by
  obtain ⟨C, hC, hb⟩ := radial_band_decay_of_bellotti hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, Real.tendsto_log_atTop.eventually_gt_atTop 1] with T h hL
  apply radialBandCost_le _ h
  have hl := Real.log_pos hL
  unfold radialBandScale
  positivity

end RiemannResearch.Analysis.ActualRadialShortening
