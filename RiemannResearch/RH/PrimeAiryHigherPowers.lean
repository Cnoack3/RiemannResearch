/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeXiResolventReadings
import RiemannResearch.RH.DigammaAsymptotic
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.RH.LegalTailPrimeMoments
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A geometric majorant for the contributions of all higher prime powers

For The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/deficit.html#stride.
These estimates use the repository’s multiplicity conventions for the signed expansion.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open RiemannResearch.RH.DigammaAsymptotic
open RiemannResearch.Analysis.XiPrimeDividedDifferences
open RiemannResearch.Analysis.PurePrimeFactorialHeads
open RiemannResearch.RH.Burnol.PrimeMomentCapacity

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

/-- On the interval needed for the square correction, the complete
von Mangoldt series is bounded by the simple pole alone. -/
theorem airy_mangoldt_pole {v : ℝ} (hv : 1 < v) (hv' : v ≤ 4 / 3) :
    (∑' n : ℕ, realPrimeCoeff v n) ≤ 1 / (v-1) := by
  have hv0 : 0 < v := by linarith
  have hvc : 1 < (v : ℂ).re := by simpa only [Complex.ofReal_re] using hv
  have hc : 0 < (v : ℂ).re := by simpa only [Complex.ofReal_re] using hv0
  have hne : (v : ℂ) ≠ 1 := by
    intro h
    rw [h] at hvc
    norm_num at hvc
  have he : Lfn (v : ℂ) =
      ((-Real.log Real.pi / 2 + (1/2) * (Complex.digamma ((v/2 : ℝ) : ℂ)).re +
        1 / v + 1 / (v - 1) : ℝ) : ℂ) := by
    have hd := digamma_ofReal_eq_re (v/2)
    push_cast at hd
    rw [Lfn_eq_digamma hc]
    push_cast
    rw [← hd]
  have hxi := re_logDeriv_xi_pos hvc.le
  rw [logDeriv_xi_eq hc hne (riemannZeta_ne_zero_of_one_lt_re hvc), he,
    Complex.add_re, Complex.ofReal_re] at hxi
  have hhalf : 0 < v / 2 := by linarith
  have hd := (re_digamma_bernoulli_bounds hhalf).2
  rw [show 2 * (v / 2) = v by ring] at hd
  have hs : 1 / 4 ≤ (v / 2)^2 := by nlinarith
  have hh : 12 * (v / 2)^2 ≤ 120 * (v / 2)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (v/2)), sq_nonneg (v/2)]
  have hu := one_div_le_one_div_of_le (by positivity : 0 < 12 * (v / 2)^2) hh
  have hp := Real.log_le_sub_one_of_pos (inv_pos.mpr Real.pi_pos)
  rw [Real.log_inv] at hp
  have hl := inv_anti₀ (by norm_num : (0:ℝ) < 3) Real.pi_gt_three.le
  have hv1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hv.le
  rw [(realPrimeCoeff_hasSum hv).tsum_eq]
  linarith only [hxi, hd, hu, hp, hl, hv1, Real.log_le_sub_one_of_pos hhalf, hv']

private def airyPowerIndex (pj : Nat.Primes × ℕ) : ℕ := (pj.1:ℕ)^(pj.2+2)

private theorem airyPowerIndex_injective : Function.Injective airyPowerIndex := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have hh := p.property.pow_inj' q.property (by omega : i+2 ≠ 0) (by omega : j+2 ≠ 0) h
  exact Prod.ext (Subtype.ext hh.1) (by omega)

private theorem airy_power_zero_outside (u : ℝ) (n : ℕ) (hn : n ∉ Set.range airyPowerIndex) :
    nonprimeWeight u n = 0 := by
  by_cases hp : n.Prime
  · simp [nonprimeWeight,hp]
  · have hn' : ¬IsPrimePow n := by
      intro h
      obtain ⟨p,e,hp',he,hpe⟩ := (isPrimePow_nat_iff n).mp h
      have hne : e ≠ 1 := by
        rintro rfl
        rw [pow_one] at hpe
        exact hp (hpe ▸ hp')
      have hex : e-2+2 = e := by omega
      apply hn
      exact ⟨(⟨p,hp'⟩,e-2),by simpa only [airyPowerIndex,hex] using hpe⟩
    simp [nonprimeWeight,hp,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn']


private theorem airy_prime_ratio {u : ℝ} (hu : 1 / 2 < u) (p : Nat.Primes) :
    (p:ℝ)^(-u) ≤ 5 / 7 := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hb : ((p:ℝ)^(-u))^2 ≤ (2:ℝ)^(-1:ℝ) := by
    rw [← Real.rpow_natCast ((p:ℝ)^(-u)) 2, ← Real.rpow_mul hp0.le, Nat.cast_ofNat]
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 2) hp
      (by linarith : -u*2 ≤ 0)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_neg_one] at hb
  apply (sq_le_sq₀ (Real.rpow_nonneg hp0.le _) (by norm_num : (0:ℝ) ≤ 5/7)).mp
  exact hb.trans (by norm_num)

private theorem airy_power_term_le {u : ℝ} (hu : 1 / 2 < u) (p : Nat.Primes) (j : ℕ) :
    nonprimeWeight u (airyPowerIndex (p,j)) ≤
      realPrimeCoeff (2*u) p * (5 / 7 : ℝ)^j := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr p.property.pos
  have hw : nonprimeWeight u (airyPowerIndex (p,j)) = Real.log (p:ℝ)*((p:ℝ)^(-u))^(j+2) := by
    have hnp : ¬((p:ℕ)^(j+2)).Prime := Nat.Prime.not_prime_pow (by omega)
    rw [airyPowerIndex,nonprimeWeight,if_neg hnp,
      ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime p.property,Nat.cast_pow]
    rw [←Real.rpow_natCast (p:ℝ) (j+2),←Real.rpow_mul hp.le,
      ←Real.rpow_natCast ((p:ℝ)^(-u)) (j+2),←Real.rpow_mul hp.le,mul_comm ((j+2:ℕ):ℝ)]
  have hf : realPrimeCoeff (2*u) p = Real.log (p:ℝ) * ((p:ℝ)^(-u))^2 := by
    rw [realPrimeCoeff, ArithmeticFunction.vonMangoldt_apply_prime p.property,
      ←Real.rpow_natCast ((p:ℝ)^(-u)) 2, ←Real.rpow_mul hp.le, Nat.cast_ofNat,
      show -u*2 = -(2*u) by ring, Real.rpow_neg hp.le, div_eq_mul_inv]
  have hf0 : 0 ≤ realPrimeCoeff (2*u) p :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hw, pow_add]
  calc
    _ = realPrimeCoeff (2*u) p * ((p:ℝ)^(-u))^j := by rw [hf]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) (airy_prime_ratio hu p) j) hf0

/-- Geometric summation over all powers of each prime, with an explicit
bound at the doubled exponent, valid as the exponent approaches one. -/
theorem airy_nonprime_weight_le {u : ℝ} (hu : 1 / 2 < u) (hu' : u ≤ 2 / 3) :
    (∑' n : ℕ, nonprimeWeight u n) ≤ (1 / (2*u-1)) * (7/2) := by
  let a := realPrimeCoeff (2*u)
  let g : ℝ := 5/7
  have hg₀ : 0 ≤ g := by norm_num [g]
  have hg₁ : g < 1 := by norm_num [g]
  have ha₀ (n : ℕ) : 0 ≤ a n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsa : Summable a := (realPrimeCoeff_hasSum (by linarith : 1 < 2*u)).summable
  have hmajor : Summable (fun nj : ℕ × ℕ => a nj.1*g^nj.2) := by
    apply (summable_prod_of_nonneg (fun nj => mul_nonneg (ha₀ _) (pow_nonneg hg₀ _))).mpr
    constructor
    · intro n
      change Summable (fun j : ℕ => a n * g ^ j)
      exact (summable_geometric_of_lt_one hg₀ hg₁).mul_left (a n)
    · change Summable (fun n : ℕ => ∑' j : ℕ, a n * g ^ j)
      simpa only [tsum_mul_left,tsum_geometric_of_lt_one hg₀ hg₁] using hsa.mul_right (1-g)⁻¹
  let f : Nat.Primes × ℕ → ℕ × ℕ := fun pj => (pj.1, pj.2)
  have hi : Function.Injective f := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2
  have hs := (summable_nonprimeWeight hu).comp_injective airyPowerIndex_injective
  have hc : Function.support (nonprimeWeight u) ⊆ Set.range airyPowerIndex := by
    intro n hn
    by_contra h
    exact hn (airy_power_zero_outside u n h)
  rw [← airyPowerIndex_injective.tsum_eq hc]
  refine (hs.tsum_le_tsum_of_inj f hi (fun nj _ =>
    mul_nonneg (ha₀ nj.1) (pow_nonneg hg₀ nj.2))
    (fun pj => airy_power_term_le hu pj.1 pj.2) hmajor).trans ?_
  rw [hmajor.tsum_prod]
  change (∑' n : ℕ, ∑' j : ℕ, a n * g^j) ≤ _
  simp_rw [tsum_mul_left, tsum_geometric_of_lt_one hg₀ hg₁]
  rw [tsum_mul_right, show (1 - g)⁻¹ = 7 / 2 by norm_num [g]]
  exact mul_le_mul_of_nonneg_right
    (airy_mangoldt_pole (by linarith : 1 < 2*u) (by linarith)) (by norm_num)

/-- At the actual test radius the residue of the square pole has an exact
rationalized form, since (2s−1)²−4R²=1. -/
theorem airy_higher_power_bound {s : ℕ} (hs : 3 ≤ s) :
    (∑' n : ℕ, nonprimeWeight ((s:ℝ)-testRadius s) n) ≤ 14*(s:ℝ) := by
  have h : 3 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₀ : 0 ≤ (s:ℝ)^2-s := by nlinarith
  have hr : 0 ≤ testRadius s := Real.sqrt_nonneg _
  have he : testRadius s ^ 2 = (s:ℝ)^2-s := Real.sq_sqrt h₀
  have hlo : 1/2 < (s:ℝ)-testRadius s := by
    have := (Real.sqrt_lt h₀ (by linarith : 0 ≤ (s:ℝ) - 1/2)).mpr (by nlinarith)
    unfold testRadius
    linarith
  have hhi : (s:ℝ)-testRadius s ≤ 2/3 := by
    by_contra! hh
    have hh' := pow_le_pow_left₀ hr (by linarith : testRadius s ≤ (s:ℝ)-2/3) 2
    nlinarith
  have hid : 1 / (2*((s:ℝ)-testRadius s)-1) = 2*(s:ℝ)-1+2*testRadius s := by
    rw [div_eq_iff (by linarith : 2*((s:ℝ)-testRadius s)-1 ≠ 0)]
    nlinarith only [he]
  refine (airy_nonprime_weight_le hlo hhi).trans ?_
  rw [hid]
  linarith only [hlo]

end RiemannResearch.RH.Burnol.PrimeAiryGrid
