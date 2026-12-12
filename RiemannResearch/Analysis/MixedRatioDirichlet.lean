/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CoprimeRatioPrimeWord
import RiemannResearch.Analysis.ActualZeroLoglogRate
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic

/-! # Dirichlet-weighted discrepancies on reduced mixed prime words

This specializes the repository's uniform rational FMZ bounds to every product
exponent greater than one. The explicit constant comes from reserving half of
the distance to one to absorb the logarithmic height, then applying the
one-variable integral test twice. Ford--Meng--Zaharescu
(https://arxiv.org/abs/1511.06814) supplies the finite-dimensional comparison
target. Ford--Zaharescu, Lemma 2 (https://arxiv.org/abs/math/0405459),
states the density input retained explicitly in the faster formal estimate.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate

def ratioProduct (i : MixedRatio) : ℝ := (i.val.1 : ℝ) * i.val.2

private theorem ratioProduct_one_le (i : MixedRatio) : 1 ≤ ratioProduct i := by
  have hn : (1 : ℝ) ≤ i.val.1 := by exact_mod_cast i.property.1.le
  have hm : (1 : ℝ) ≤ i.val.2 := by exact_mod_cast i.property.2.1.le
  exact hm.trans (le_mul_of_one_le_left (by positivity) hn)

private theorem ratio_weight (i : MixedRatio) :
    rationalModeWeight i.val.1 i.val.2 = 1 + Real.log (ratioProduct i) := by
  have hn : (1 : ℝ) ≤ i.val.1 := by exact_mod_cast i.property.1.le
  have hm : (1 : ℝ) ≤ i.val.2 := by exact_mod_cast i.property.2.1.le
  rw [rationalModeWeight, ratioProduct, Real.log_mul (by linarith) (by linarith),
    abs_of_nonneg (add_nonneg (Real.log_nonneg hn) (Real.log_nonneg hm))]

/-- Constant in the squared error, before multiplication by the squared FMZ rate. -/
def mixedDirichletConstant (σ : ℝ) : ℝ :=
  (max 1 (8 / (σ - 1))) ^ 4 * (2 / (σ - 1)) ^ 2

private theorem log_height_bound {x d : ℝ} (hx : 1 ≤ x) (hd : 0 < d) :
    (1 + Real.log x) ^ 4 ≤ (max 1 (4 / d)) ^ 4 * x ^ d := by
  let M : ℝ := max 1 (4 / d)
  have hM : 1 ≤ M := le_max_left _ _
  have hMd : 4 ≤ M * d := (div_le_iff₀ hd).mp (le_max_right _ _)
  have hl := Real.log_nonneg hx
  have h : 1 + Real.log x ≤ M * x ^ (d / 4) := by
    calc
      _ ≤ M * (Real.log x * (d/4) + 1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hMd) hl]
      _ ≤ M * x ^ (d/4) := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  calc
    _ ≤ (M * x ^ (d/4)) ^ (4:ℕ) := pow_le_pow_left₀ (by linarith) h 4
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (d/4)) 4, ← Real.rpow_mul (by linarith : 0 ≤ x)]
      norm_num [M]

private def tailTerm (d : ℝ) (j : ℕ) : ℝ := (((j+2 : ℕ) : ℝ)) ^ (-1-d)

private theorem tailTerm_mass {d : ℝ} (hd : 0 < d) :
    Summable (tailTerm d) ∧ ∑' j, tailTerm d j ≤ 1/d := by
  have he : -1-d < -1 := by linarith
  have hs := Real.summable_nat_rpow.mpr he
  constructor
  · exact hs.comp_injective (i := fun j : ℕ => j+2) (by intro i j hij; exact Nat.add_right_cancel hij)
  · have ha : AntitoneOn (fun x : ℝ => x ^ (-1-d)) (Ici (1:ℝ)) :=
      fun x hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) hxy (by linarith)
    have h := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-1-d)) 1
      (by simpa using ha) (by simpa using integrableOn_Ioi_rpow_of_lt he (zero_lt_one : (0:ℝ)<1))
      (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)
    have hI : (∫ x : ℝ in Ioi (1:ℝ), x ^ (-1-d)) = 1/d := by
      rw [integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow]
      have hd' : -1-d+1 = -d := by ring
      rw [hd']
      ring
    simp only [Nat.cast_one] at h
    rw [hI] at h
    exact h

private def ratioShift (i : MixedRatio) : ℕ × ℕ := (i.val.1-2, i.val.2-2)

private theorem ratioShift_injective : Function.Injective ratioShift := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  obtain ⟨hi₁, hi₂, _⟩ := i.property
  obtain ⟨hj₁, hj₂, _⟩ := j.property
  apply Subtype.ext
  apply Prod.ext <;> simp [ratioShift] at h₁ h₂ <;> omega

/-- The logarithmically weighted mass is finite on the full coprime ratio set. -/
theorem mixedRatio_height_dirichlet {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun i : MixedRatio => rationalModeWeight i.val.1 i.val.2 ^ 4 * ratioProduct i ^ (-σ)) ∧
    ∑' i : MixedRatio, rationalModeWeight i.val.1 i.val.2 ^ 4 * ratioProduct i ^ (-σ)
      ≤ mixedDirichletConstant σ := by
  let d := (σ-1)/2
  let M := max 1 (4/d)
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨hs, hsum⟩ := tailTerm_mass hd
  have hnn (j : ℕ) : 0 ≤ tailTerm d j := Real.rpow_nonneg (by positivity) _
  let g (p : ℕ × ℕ) := M ^ 4 * (tailTerm d p.1 * tailTerm d p.2)
  have hp := hs.mul_of_nonneg hs hnn hnn
  have hg : Summable g := hp.mul_left _
  have hle (i : MixedRatio) :
      rationalModeWeight i.val.1 i.val.2 ^ 4 * ratioProduct i ^ (-σ) ≤ g (ratioShift i) := by
    have hx := ratioProduct_one_le i
    have hx' : 0 < ratioProduct i := by linarith
    have he : d + -σ = -1-d := by dsimp [d]; ring
    have hi₁ : i.val.1-2+2 = i.val.1 := Nat.sub_add_cancel i.property.1
    have hi₂ : i.val.2-2+2 = i.val.2 := Nat.sub_add_cancel i.property.2.1
    calc
      _ ≤ (M ^ 4 * ratioProduct i ^ d) * ratioProduct i ^ (-σ) := by
        rw [ratio_weight]
        exact mul_le_mul_of_nonneg_right (log_height_bound hx hd) (Real.rpow_nonneg hx'.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hx', he, ratioProduct, Real.mul_rpow (by positivity) (by positivity)]
        dsimp only [g, tailTerm, ratioShift]
        rw [hi₁, hi₂]
  have h := Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity)
    (Real.rpow_nonneg (zero_le_one.trans (ratioProduct_one_le i)) _)) hle
    (hg.comp_injective ratioShift_injective)
  refine ⟨h, ?_⟩
  calc
    _ ≤ ∑' p, g p := Summable.tsum_le_tsum_of_inj ratioShift ratioShift_injective
      (fun p _ => mul_nonneg (by positivity) (mul_nonneg (hnn _) (hnn _))) hle h hg
    _ = M^4 * (∑' j, tailTerm d j)^2 := by
      rw [show (∑' p, g p) = M^4 * ∑' p : ℕ × ℕ, tailTerm d p.1 * tailTerm d p.2 from tsum_mul_left ..,
        ← hs.tsum_mul_tsum hs hp, pow_two]
    _ ≤ M^4 * (1/d)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tsum_nonneg hnn) hsum 2) (by positivity)
    _ = mixedDirichletConstant σ := by
      have h₄ : 4 / d = 8/(σ-1) := by dsimp [d]; rw [div_div_eq_mul_div]; ring
      have h₁ : 1 / d = 2/(σ-1) := by dsimp [d]; rw [div_div_eq_mul_div]; ring
      simp only [M, h₄, h₁, mixedDirichletConstant]

def mixedRemainder (T : ℝ) (i : MixedRatio) : ℂ :=
  centeredRationalOrdinate T i.val.1 i.val.2 / (T:ℂ) - rationalFMZMain i.val.1 i.val.2

def mixedDirichletEnergy (T σ : ℝ) : ℝ :=
  ∑' i : MixedRatio, ‖mixedRemainder T i‖ ^ 2 * ratioProduct i ^ (-σ)

private theorem mixedDirichletEnergy_le {T B σ : ℝ} (hσ : 1 < σ)
    (hB : ∀ i, ‖mixedRemainder T i‖ ≤ B * rationalModeWeight i.val.1 i.val.2 ^ 2) :
    Summable (fun i : MixedRatio => ‖mixedRemainder T i‖ ^ 2 * ratioProduct i ^ (-σ)) ∧
    mixedDirichletEnergy T σ ≤ B ^ 2 * mixedDirichletConstant σ := by
  obtain ⟨hs, hsum⟩ := mixedRatio_height_dirichlet hσ
  have hpos (i : MixedRatio) : 0 ≤ ratioProduct i ^ (-σ) :=
    Real.rpow_nonneg (zero_le_one.trans (ratioProduct_one_le i)) _
  have hle (i : MixedRatio) : ‖mixedRemainder T i‖ ^ 2 * ratioProduct i ^ (-σ) ≤
      B ^ 2 * (rationalModeWeight i.val.1 i.val.2 ^ 4 * ratioProduct i ^ (-σ)) := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB i) 2) (hpos i)
    exact h.trans_eq (by ring)
  have hm := hs.mul_left (B ^ 2)
  have he := Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (hpos i)) hle hm
  refine ⟨he, (he.tsum_le_tsum hle hm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

/-- One FMZ constant and one height threshold work for every Dirichlet exponent. -/
theorem eventually_mixedRatio_dirichlet_loglog :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 < σ →
      Summable (fun i : MixedRatio => ‖mixedRemainder T i‖ ^ 2 * ratioProduct i ^ (-σ)) ∧
      mixedDirichletEnergy T σ ≤ (K * horizontalLogRate T) ^ 2 * mixedDirichletConstant σ := by
  obtain ⟨K,hK,h⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T hT
  exact fun σ hσ => mixedDirichletEnergy_le hσ fun i => hT _ _ i.property.1.le i.property.2.1.le

/-- The classical uniform Selberg provider sharpens the squared rate to one over log² T. -/
theorem eventually_mixedRatio_dirichlet_selberg {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 < σ →
      Summable (fun i : MixedRatio => ‖mixedRemainder T i‖ ^ 2 * ratioProduct i ^ (-σ)) ∧
      mixedDirichletEnergy T σ ≤ (K / Real.log T) ^ 2 * mixedDirichletConstant σ := by
  obtain ⟨K,hK,h⟩ := eventually_centeredRationalOrdinate_remainder_rate hslope hD
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T hT
  exact fun σ hσ => mixedDirichletEnergy_le hσ fun i => hT _ _ i.property.1.le i.property.2.1.le

/-- The Hilbert-space expression in the handoff has exactly the scalar Dirichlet energy. -/
theorem mixedRatio_dirichlet_parseval (T σ : ℝ)
    (hs : Summable (fun i : MixedRatio => ‖mixedRemainder T i‖ ^ 2 * ratioProduct i ^ (-σ))) :
    let c := fun i : MixedRatio =>
      ((Real.sqrt (ratioProduct i ^ (-σ)) : ℝ) : ℂ) * wordRemainder T (mixedRatioWord i)
    Summable (fun i => c i • pairWordL2 (mixedRatioWord i) []) ∧
      ‖∑' i, c i • pairWordL2 (mixedRatioWord i) []‖ ^ 2 = mixedDirichletEnergy T σ := by
  dsimp only
  let c := fun i : MixedRatio =>
    ((Real.sqrt (ratioProduct i ^ (-σ)) : ℝ) : ℂ) * wordRemainder T (mixedRatioWord i)
  have h (i : MixedRatio) : ‖c i‖ ^ 2 = ‖mixedRemainder T i‖ ^ 2 * ratioProduct i ^ (-σ) := by
    have hp : 0 ≤ ratioProduct i ^ (-σ) := Real.rpow_nonneg (zero_le_one.trans (ratioProduct_one_le i)) _
    have hr : wordRemainder T (mixedRatioWord i) = mixedRemainder T i := by
      simp only [wordRemainder, mixedRatioWord_numerator, mixedRatioWord_denominator, mixedRemainder]
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hp, hr, mul_comm]
  have hsum : Summable (fun i => ‖c i‖ ^ 2) := hs.congr (fun i => (h i).symm)
  obtain ⟨hc, he⟩ := diagonalHaar_parseval mixedRatioWord (fun _ => [])
    (by simpa only [List.append_nil] using mixedRatioWord_frequency_injective) c hsum
  exact ⟨hc, he.trans (tsum_congr h)⟩

#print axioms mixedRatio_dirichlet_parseval

#print axioms mixedRatio_height_dirichlet
#print axioms eventually_mixedRatio_dirichlet_loglog
#print axioms eventually_mixedRatio_dirichlet_selberg

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
