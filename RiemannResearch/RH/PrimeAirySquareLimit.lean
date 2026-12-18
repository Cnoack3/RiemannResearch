/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryStrideThreshold
import RiemannResearch.RH.PrimeAiryStride
import RiemannResearch.Analysis.FinitePrimeMomentCriterion
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
import RiemannResearch.Analysis.PrimeMomentBlocks
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# The actual square-pole asymptotic

Source: https://critical-line-kpz.dreamymeter1.chatgpt.site/deficit.html#squares.
The perfect squares account for the full von Mangoldt series at twice the
center. All remaining higher powers are summable at exponent 2/5, giving
a geometric error after normalization at s−1/2. This separation and the
cutoff estimate hold unconditionally. RH is used for the full coefficients.
-/
noncomputable section
open Filter
open scoped Topology ArithmeticFunction Classical
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.Analysis.FactorialPrimeMomentTail
open RiemannResearch.Analysis.PurePrimeFactorialHeads
open RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
open RiemannResearch.Analysis.FinitePrimeMomentCriterion

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

private def largePower (pj : Nat.Primes × ℕ) : ℕ := (pj.1:ℕ)^(pj.2+3)

private theorem largePower_injective : Function.Injective largePower := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have hh := p.property.pow_inj' q.property (by omega : i+3 ≠ 0) (by omega : j+3 ≠ 0) h
  exact Prod.ext (Subtype.ext hh.1) (by omega)

private def oddWeight (n : ℕ) : ℝ :=
  if n.Prime ∨ n ∈ Set.range (fun m : ℕ => m^2) then 0
  else (Λ n : ℝ) * (n:ℝ)^(-(2/5:ℝ))

private theorem oddWeight_nonneg (n : ℕ) : 0 ≤ oddWeight n := by
  unfold oddWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem oddWeight_off (n : ℕ) (hn : n ∉ Set.range largePower) :
    oddWeight n = 0 := by
  unfold oddWeight
  split_ifs with h
  · rfl
  have hnp : ¬ IsPrimePow n := by
    intro hp
    obtain ⟨p,e,hp',he,hpe⟩ := (isPrimePow_nat_iff n).mp hp
    have hne : e ≠ 1 := by
      rintro rfl
      rw [pow_one] at hpe
      exact h (Or.inl (hpe ▸ hp'))
    have hne' : e ≠ 2 := by
      rintro rfl
      exact h (Or.inr ⟨p,hpe⟩)
    have heq : e-3+3 = e := by omega
    exact hn ⟨(⟨p,hp'⟩,e-3),by simpa only [largePower, heq] using hpe⟩
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_mul]

private theorem oddWeight_summable : Summable oddWeight := by
  let g : ℝ := (2:ℝ)^(-(2/5:ℝ))
  let a := fun p : Nat.Primes => nonprimeWeight (3/5) ((p:ℕ)^2)
  have hg₀ : 0 ≤ g := Real.rpow_nonneg (by norm_num) _
  have hg₁ : g < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have ha₀ (p : Nat.Primes) : 0 ≤ a p := nonprimeWeight_nonneg _ _
  have hi : Function.Injective (fun p : Nat.Primes => (p:ℕ)^2) := by
    intro p q he
    exact Subtype.ext ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp he)
  have hsa : Summable a := (summable_nonprimeWeight (by norm_num : (1:ℝ)/2 < 3/5)).comp_injective hi
  have hmajor : Summable (fun pj : Nat.Primes × ℕ => a pj.1*g^pj.2) := by
    apply (summable_prod_of_nonneg (fun pj => mul_nonneg (ha₀ _) (pow_nonneg hg₀ _))).mpr
    constructor
    · intro p
      change Summable (fun j : ℕ => a p * g ^ j)
      exact (summable_geometric_of_lt_one hg₀ hg₁).mul_left (a p)
    · change Summable (fun p : Nat.Primes => ∑' j : ℕ, a p * g ^ j)
      simpa only [tsum_mul_left,tsum_geometric_of_lt_one hg₀ hg₁] using hsa.mul_right (1-g)⁻¹
  apply (largePower_injective.summable_iff oddWeight_off).mp
  apply Summable.of_nonneg_of_le (fun _ => oddWeight_nonneg _) _ hmajor
  rintro ⟨p,j⟩
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr p.property.pos
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have hw : oddWeight (largePower (p,j)) ≤
      Real.log (p:ℝ)*((p:ℝ)^(-(2/5:ℝ)))^(j+3) := by
    unfold oddWeight
    split_ifs
    · exact mul_nonneg (Real.log_nonneg (by linarith : (1:ℝ) ≤ p))
        (pow_nonneg (Real.rpow_nonneg hp.le _) _)
    · apply le_of_eq
      rw [largePower, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime p.property, Nat.cast_pow,
        ← Real.rpow_natCast (p:ℝ) (j+3), ← Real.rpow_mul hp.le,
        ← Real.rpow_natCast ((p:ℝ)^(-(2/5:ℝ))) (j+3), ← Real.rpow_mul hp.le,
        mul_comm ((j+3:ℕ):ℝ)]
  have he : Real.log (p:ℝ) * ((p:ℝ)^(-(2/5:ℝ)))^3 = a p := by
    unfold a
    rw [nonprimeWeight, if_neg (Nat.Prime.not_prime_pow (by norm_num : 2 ≤ 2)),
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime p.property, Nat.cast_pow,
      ← Real.rpow_natCast (p:ℝ) 2, ← Real.rpow_mul hp.le,
      ← Real.rpow_natCast ((p:ℝ)^(-(2/5:ℝ))) 3, ← Real.rpow_mul hp.le]
    push_cast
    ring_nf
  have hb : (p:ℝ)^(-(2/5:ℝ)) ≤ g :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp₂ (by norm_num)
  change oddWeight (largePower (p,j)) ≤ a p * g ^ j
  refine hw.trans ?_
  rw [pow_add, mul_comm (((p:ℝ)^(-(2/5:ℝ))) ^ j), ← mul_assoc, he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hb j) (ha₀ p)

private def squarePart (s k n : ℕ) : ℝ :=
  if n ∈ Set.range (fun m : ℕ => m^2) then term s k n else 0

private theorem squarePart_nonneg (s k n : ℕ) : 0 ≤ squarePart s k n := by
  unfold squarePart
  split_ifs
  · exact term_nonneg _ _ _
  · exact le_rfl

private theorem squarePart_summable {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    Summable (squarePart s k) := by
  apply Summable.of_nonneg_of_le (squarePart_nonneg s k) _ (term_summable hs k)
  intro n
  unfold squarePart
  split_ifs
  · exact le_rfl
  · exact term_nonneg _ _ _

private theorem squarePart_sum (s k : ℕ) :
    (∑' n : ℕ, squarePart s k n) =
      2^k * (1 / (((2*s:ℕ):ℝ)-1)^(k+1) - fullCoefficient (2*s) k) := by
  have hi : Function.Injective (fun m : ℕ => m^2) :=
    fun _ _ h => (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h
  have hc : Function.support (squarePart s k) ⊆ Set.range (fun m : ℕ => m^2) := by
    intro n hn
    by_contra h
    exact hn (by simp [squarePart,h])
  rw [← hi.tsum_eq hc, fullCoefficient, sub_sub_cancel, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [squarePart, if_pos (show n^2 ∈ Set.range (fun m : ℕ => m^2) from ⟨n,rfl⟩),
    term, term, ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2 ≠ 0),
    Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, mul_pow, pow_mul]
  ring

private theorem odd_term_majorant (s k n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (he : r - s = -(2 / 5 : ℝ)) :
    (term s k n - (if n.Prime then term s k n else 0)) * r^k ≤
      squarePart s k n * r^k + oddWeight n := by
  by_cases hp : n.Prime
  · rw [if_pos hp, sub_self, zero_mul]
    exact add_nonneg (mul_nonneg (squarePart_nonneg s k n) (pow_nonneg hr _))
      (oddWeight_nonneg _)
  rw [if_neg hp, sub_zero]
  by_cases hn : n ∈ Set.range (fun m : ℕ => m^2)
  · rw [squarePart, if_pos hn]
    exact le_add_of_nonneg_right (oddWeight_nonneg _)
  rw [squarePart, if_neg hn, zero_mul, zero_add, oddWeight, if_neg (not_or.mpr ⟨hp, hn⟩)]
  simpa only [he] using term_mul_pow_le_rpow s k n hr

/-- The square extraction leaves an absolutely bounded family after scaling
at a radius strictly larger than the square radius. The bound includes the
adapted cutoff error and is independent of the center and order. -/
theorem prime_square_residual :
    ∃ C : ℝ, ∀ s : ℕ, 3 ≤ s → ∀ k : ℕ,
      |pureCoefficient s k (ratioCutoff s k) - fullCoefficient s k -
        2^k * (1 / (((2*s:ℕ):ℝ)-1)^(k+1) - fullCoefficient (2*s) k)| *
          ((s:ℝ)-2/5)^k ≤ C := by
  refine ⟨(∑' n : ℕ, oddWeight n) + 1, ?_⟩
  intro s hs k
  let X := ratioCutoff s k
  let r := (s:ℝ)-2/5
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 ≤ r := by unfold r; linarith
  have he : r - s = -(2 / 5 : ℝ) := by unfold r; ring
  have hb : (pureCoefficient s k X - headCoefficient s k X) * r^k ≤
      (∑' n : ℕ, squarePart s k n) * r^k + ∑' n : ℕ, oddWeight n := by
    let F := Finset.range (X+1)
    have hh : pureCoefficient s k X - headCoefficient s k X =
        ∑ n ∈ F, (term s k n - if n.Prime then term s k n else 0) := by
      rw [pureCoefficient, headCoefficient, Finset.sum_filter, Finset.sum_sub_distrib]
      unfold F
      ring
    rw [hh, Finset.sum_mul]
    refine (Finset.sum_le_sum (fun n _ => odd_term_majorant s k n hr he)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        ((squarePart_summable hs k).sum_le_tsum F (fun n _ => squarePart_nonneg s k n))
        (pow_nonneg hr _))
      (oddWeight_summable.sum_le_tsum F (fun n _ => oddWeight_nonneg _))
  have ht : (headCoefficient s k X - fullCoefficient s k) * r^k ≤ 1 := by
    refine (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hr
      (by unfold r; linarith : r ≤ (s:ℝ)) k) (pow_nonneg hr _) (abs_nonneg _)).trans ?_
    exact prescribed_error_at_radius (s := s) (R := s) hs (by omega) k
  rw [abs_of_nonneg (sub_nonneg.mpr (prime_square_lower hs k (ratioCutoff s k)))]
  rw [squarePart_sum] at hb
  change (pureCoefficient s k X - fullCoefficient s k -
    2^k * (1 / (((2*s:ℕ):ℝ)-1)^(k+1) - fullCoefficient (2*s) k)) * r^k ≤ _
  linarith only [hb,ht]

/-- Every fixed threshold above one half is eventually respected. -/
theorem deficit_square_upper_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s)
    {c : ℝ} (hc : 1 / 2 < c) :
    ∀ᶠ k : ℕ in atTop, deficit s ((s:ℝ)-1/2) k < c := by
  let b := (s:ℝ)-1/2
  let r := (s:ℝ)-2/5
  let ε := (c-1/2)/3
  have he : 0 < ε := by unfold ε; linarith
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < b := by unfold b; linarith
  have hbr : b < r := by unfold b r; linarith
  have hr := hb.trans hbr
  have heq : ((2*s : ℕ):ℝ)-1 = 2*b := by unfold b; push_cast; ring
  obtain ⟨C,hC⟩ := prime_square_residual
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hb hr).le
    ((div_lt_one hr).mpr hbr)).const_mul (C*b)
  rw [mul_zero] at ht
  have hh := full_small_at_square_RH hRH (show 3 ≤ 2*s by omega)
    (mul_pos (by norm_num : (0:ℝ) < 2) hb) (by linarith only [heq]) he
  filter_upwards [hh, full_small_at_square_RH hRH hs hb le_rfl he,
    ht.eventually (gt_mem_nhds he)] with k hk hk' hq
  let E := pureCoefficient s k (ratioCutoff s k) - fullCoefficient s k -
    2^k * (1 / (((2*s:ℕ):ℝ)-1)^(k+1) - fullCoefficient (2*s) k)
  have hu : E * b^(k+1) < ε := by
    calc
      _ ≤ |E| * b^(k+1) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hb.le _)
      _ = |E| * r^k * b * (b/r)^k := by
        rw [div_pow, pow_succ]
        field_simp
      _ ≤ C * b * (b/r)^k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC s hs k) hb.le) (by positivity)
      _ < ε := hq
  unfold E at hu
  rw [heq] at hu
  have hhalf : (2:ℝ)^k * (1 / (2*b)^(k+1)) * b^(k+1) = 1/2 := by
    rw [mul_pow, pow_succ (2:ℝ)]
    field_simp
  have ha := (mul_le_mul_of_nonneg_right (neg_le_abs (fullCoefficient (2*s) k))
    (pow_nonneg (by positivity : 0 ≤ 2*b) (k+1))).trans_lt hk
  rw [mul_pow, pow_succ (2:ℝ)] at ha
  have hl := (mul_le_mul_of_nonneg_right (le_abs_self (fullCoefficient s k))
    (pow_nonneg hb.le (k+1))).trans_lt hk'
  change pureCoefficient s k (ratioCutoff s k) * b^(k+1) < c
  unfold ε at ha hl hu
  linarith only [ha,hl,hu,hhalf,hc]

/-- The residue of the square term is exactly one half for each fixed
integer center. The statement concerns the actual adapted prime head. -/
theorem deficit_square_limit_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) :
    Tendsto (deficit s ((s:ℝ)-1/2)) atTop (𝓝 (1/2:ℝ)) :=
  tendsto_order.2 ⟨fun _ h => deficit_square_lower_RH hRH hs h,
    fun _ h => deficit_square_upper_RH hRH hs h⟩

theorem stride_shortfall_limit_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) :
    Tendsto (fun j : ℕ => (1 - strideMass s j) /
      (((s:ℝ)-1)/((s:ℝ)-1/2))^j) atTop (𝓝 (1/2:ℝ)) := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < (s:ℝ)-1/2 := by linarith
  have hq : 0 < ((s:ℝ)-1)/((s:ℝ)-1/2) := div_pos (by linarith) hb
  have ht : Tendsto (fun j : ℕ => j-1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_gt_atTop n] with j hj
    exact Nat.le_sub_one_of_lt hj
  refine ((deficit_square_limit_RH hRH hs).comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  have he := strideMass_identity hs hb (j-1)
  rw [Nat.sub_add_cancel hj] at he
  change deficit s ((s:ℝ)-1/2) (j-1) = (1 - strideMass s j) / _
  rw [he, mul_div_cancel_right₀ _ (pow_pos hq j).ne']

/-- In asymptotic-equivalence notation, with the geometric factor included. -/
theorem stride_shortfall_asymptotic_RH (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) :
    Asymptotics.IsEquivalent atTop (fun j : ℕ => 1 - strideMass s j)
      (fun j : ℕ => (1/2:ℝ) * (((s:ℝ)-1)/((s:ℝ)-1/2))^j) := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hq : 0 < ((s:ℝ)-1)/((s:ℝ)-1/2) := div_pos (by linarith) (by linarith)
  have hn : ∀ᶠ j : ℕ in atTop, (1/2:ℝ) * (((s:ℝ)-1)/((s:ℝ)-1/2))^j ≠ 0 :=
    Eventually.of_forall fun _ => by positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one hn).mpr
  have ht := (stride_shortfall_limit_RH hRH hs).div_const (1/2:ℝ)
  rw [div_self (by norm_num : (1/2:ℝ) ≠ 0)] at ht
  refine ht.congr fun j => ?_
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, mul_assoc]

#print axioms stride_shortfall_asymptotic_RH

end RiemannResearch.RH.Burnol.PrimeAiryGrid
