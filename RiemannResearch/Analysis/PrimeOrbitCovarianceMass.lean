import RiemannResearch.Analysis.PrimeOrbitCovarianceBlocks
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Absolute mass of the infinite compact-orbit logarithmic response -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open PrimeTorusHaar PoissonHaar CompactGaugeOrbitLaw CompactGaugeOrbit SquareSummableSynthesis

private def gKernel (r : ℝ) (z : ℤ) := if z=0 then 0 else r^z.natAbs

private theorem gKernel_nonneg {r : ℝ} (hr : 0 ≤ r) (z : ℤ) : 0 ≤ gKernel r z := by
  unfold gKernel; split_ifs <;> positivity

private theorem gKernel_sum {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (gKernel r) (2*r/(1-r)) := by
  have h := hasSum_geometric_of_lt_one hr hr1
  have h₁ : HasSum (fun n : ℕ => gKernel r n) ((1-r)⁻¹-1) := by
    apply (h.sub (hasSum_ite_eq (0:ℕ) (1:ℝ))).congr_fun
    intro n
    by_cases hn : n=0 <;> simp [gKernel,hn]
  have h₂ : HasSum (fun n : ℕ => gKernel r (-(n+1))) (r*(1-r)⁻¹) := by
    apply (h.mul_left r).congr_fun
    intro n
    unfold gKernel
    rw [if_neg (by omega),Int.natAbs_neg]
    change r^(n+1) = r*r^n
    rw [pow_succ']
  convert h₁.of_nat_of_neg_add_one h₂ using 1 <;> field_simp [sub_ne_zero.mpr hr1.ne'] <;> ring

private theorem block_norm (i j : Index) :
    ‖blockResponse i.1 j.1 i.2 j.2‖ =
      if i.1=j.1 then Real.log (i.1:ℝ)*gKernel (primeRadius i.1) ((i.2:ℤ)-j.2) else 0 := by
  have hp := Real.log_nonneg (show (1:ℝ) ≤ i.1 by exact_mod_cast i.1.property.one_le)
  by_cases he : i.1=j.1
  · simp only [blockResponse,if_pos he,norm_mul,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hp]
    by_cases hz : (i.2:ℤ)-j.2 = 0 <;>
      simp [gKernel,centeredPoissonMultiplier,hz,Complex.norm_real,
        abs_of_nonneg (primeRadius_nonneg _),Real.norm_eq_abs]
  · simp [blockResponse,he]

private theorem block_norm_symm (i j : Index) :
    ‖blockResponse i.1 j.1 i.2 j.2‖ = ‖blockResponse j.1 i.1 j.2 i.2‖ := by
  rw [block_norm,block_norm]
  by_cases he : i.1=j.1
  · rw [if_pos he,if_pos he.symm,he]
    have hneg (z : ℤ) : gKernel (primeRadius j.1) (-z) = gKernel (primeRadius j.1) z := by
      simp only [gKernel,neg_eq_zero,Int.natAbs_neg]
    rw [show (i.2:ℤ)-j.2 = -((j.2:ℤ)-i.2) by ring,hneg]
  · simp [he,Ne.symm he]

/-- Every prime block has absolute row sum at most four, uniformly in both
the prime and the power. -/
theorem finite_block_row_le_four (i : Index) (t : Finset Index) :
    ∑ j ∈ t, ‖blockResponse i.1 j.1 i.2 j.2‖ ≤ 4 := by
  classical
  let p := i.1
  let r := primeRadius p
  let F := t.filter (fun j => i.1=j.1)
  let f := fun j : Index => (i.2:ℤ)-j.2
  have hr := primeRadius_nonneg (p:ℕ)
  have hp : (1:ℝ) < p := by exact_mod_cast p.property.one_lt
  have hr1 : r < 1 := primeRadius_lt_one p.property
  have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg hp.le
  have hi : Set.InjOn f (F:Set Index) := by
    intro j hj k hk h
    apply Prod.ext
    · exact (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2
    · dsimp [f] at h; omega
  have hsum : (∑ j ∈ t, ‖blockResponse i.1 j.1 i.2 j.2‖) =
      Real.log (p:ℝ)* ∑ z ∈ F.image f, gKernel r z := by
    simp_rw [block_norm]
    rw [Finset.sum_image (fun _ hx _ hy h => hi hx hy h),Finset.mul_sum]
    exact (Finset.sum_filter ..).symm
  rw [hsum]
  have hs := gKernel_sum hr hr1
  have ht := hs.summable.sum_le_tsum (F.image f) (fun z _ => gKernel_nonneg hr z)
  rw [hs.tsum_eq] at ht
  apply (mul_le_mul_of_nonneg_left ht hlog).trans
  let y := Real.sqrt (p:ℝ)
  have hy : 1 < y := by
    have hys : y^2 = (p:ℝ) := Real.sq_sqrt (by linarith)
    have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
    nlinarith
  have hsqr : y*y = (p:ℝ) := Real.mul_self_sqrt (by linarith)
  have hy0 : 0 < y := by linarith
  have hl : Real.log (p:ℝ) ≤ 2*(y-1) := by
    rw [← hsqr,Real.log_mul hy0.ne' hy0.ne']
    linarith only [Real.log_le_sub_one_of_pos hy0]
  have he : 2*r/(1-r) = 2/(y-1) := by
    change 2*y⁻¹/(1-y⁻¹) = 2/(y-1)
    field_simp [hy0.ne',sub_ne_zero.mpr hy.ne'] <;> ring
  rw [he,mul_div_assoc']
  exact (div_le_iff₀ (by linarith : 0 < y-1)).mpr (by linarith only [hl])

/-- Absolute mass of every finite submatrix of the limiting logarithmic
correction, with no weighted regularity assumption on the profile. -/
theorem finite_correction_mass_le (h : HilbertSpace) (s t : Finset Index) :
    ∑ i ∈ s, ∑ j ∈ t, ‖h i * star (h j) * blockResponse i.1 j.1 i.2 j.2‖ ≤ 4*‖h‖^2 := by
  let b := fun i j : Index => ‖blockResponse i.1 j.1 i.2 j.2‖
  have row (s t : Finset Index) :
      (∑ i ∈ s, ∑ j ∈ t, ‖h i‖^2 * b i j) ≤ 4*‖h‖^2 := by
    have ht := (SampledGauge.summable_norm_sq h).sum_le_tsum s (fun i _ => sq_nonneg _)
    rw [← SampledGauge.norm_sq_eq_tsum h] at ht
    calc
      _ ≤ ∑ i ∈ s, ‖h i‖^2*4 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (finite_block_row_le_four i t) (sq_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul,mul_comm]; exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have sym (i j) : b i j = b j i := block_norm_symm i j
  have col : (∑ i ∈ s, ∑ j ∈ t, ‖h j‖^2*b i j) ≤ 4*‖h‖^2 := by
    rw [Finset.sum_comm]
    have hb : (∑ j ∈ t, ∑ i ∈ s, ‖h j‖^2*b i j) = ∑ j ∈ t, ∑ i ∈ s, ‖h j‖^2*b j i := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [sym i j]
    rw [hb]
    exact row t s
  have lePair (i j : Index) : ‖h i*star (h j)*blockResponse i.1 j.1 i.2 j.2‖ ≤
      (‖h i‖^2*b i j + ‖h j‖^2*b i j)/2 := by
    rw [norm_mul,norm_mul,norm_star]
    have hb : 0 ≤ b i j := norm_nonneg _
    have hprod := mul_nonneg (sq_nonneg (‖h i‖-‖h j‖)) hb
    change ‖h i‖*‖h j‖*b i j ≤ _
    linarith only [hprod]
  have hs := Finset.sum_le_sum (s:=s) (fun i _ =>
    Finset.sum_le_sum (s:=t) (fun j _ => lePair i j))
  simp only [← Finset.sum_div,Finset.sum_add_distrib] at hs
  linarith only [hs,row s t,col]

def responseEntry (h : HilbertSpace) (ij : Index × Index) : ℂ :=
  h ij.1 * star (h ij.2) * blockResponse ij.1.1 ij.2.1 ij.1.2 ij.2.2

theorem responseEntry_absolute_mass (h : HilbertSpace) :
    Summable (fun ij => ‖responseEntry h ij‖) ∧
    ∑' ij, ‖responseEntry h ij‖ ≤ 4*‖h‖^2 := by
  classical
  have hb (s : Finset (Index × Index)) : ∑ ij ∈ s, ‖responseEntry h ij‖ ≤ 4*‖h‖^2 := by
    let a := s.image Prod.fst
    let b := s.image Prod.snd
    have hsub : s ⊆ a ×ˢ b := fun ij hij =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hij,Finset.mem_image_of_mem _ hij⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans
    rw [Finset.sum_product]
    exact finite_correction_mass_le h a b
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hb⟩

open HilbertNuclear

private def sourceAxis (ij : Index × Index) : HilbertSpace := lp.single 2 ij.2 1
private def responseAxis (c : Index × Index → ℂ) (ij : Index × Index) : HilbertSpace :=
  lp.single 2 ij.1 (c ij)

private theorem axisMass (c : Index × Index → ℂ) (ij : Index × Index) :
    ‖responseAxis c ij‖*‖sourceAxis ij‖ = ‖c ij‖ := by
  have h₁ : ‖sourceAxis ij‖ = ‖(1:ℂ)‖ := lp.norm_single (by norm_num) _ _
  have h₂ : ‖responseAxis c ij‖ = ‖c ij‖ := lp.norm_single (by norm_num) _ _
  rw [h₁,h₂,norm_one,mul_one]

private def assembleEntries (c : Index × Index → ℂ) : Operator :=
  ∑' ij, rankOne (responseAxis c ij) (sourceAxis ij)

private theorem assembledSummable (c : Index × Index → ℂ) (hc : Summable fun ij => ‖c ij‖) :
    Summable fun ij => rankOne (responseAxis c ij) (sourceAxis ij) := by
  apply hc.of_norm_bounded
  intro ij
  simpa only [axisMass] using rankOne_norm_le (responseAxis c ij) (sourceAxis ij)

private theorem assembledNorm (c : Index × Index → ℂ) (hc : Summable fun ij => ‖c ij‖) :
    traceNorm (assembleEntries c) ≤ ENNReal.ofReal (∑' ij, ‖c ij‖) :=
  traceNorm_le_rep (responseAxis c) sourceAxis
    (by simpa only [axisMass] using hc.hasSum) (assembledSummable c hc).hasSum

private theorem assembledEntry (c : Index × Index → ℂ) (hc : Summable fun ij => ‖c ij‖) (i j : Index) :
    assembleEntries c (lp.single 2 j 1) i = c (i,j) := by
  classical
  let L : Operator →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : Index => ℂ) 2 i).comp
    (ContinuousLinearMap.apply ℂ HilbertSpace (lp.single 2 j 1))
  change L (∑' ij, rankOne (responseAxis c ij) (sourceAxis ij)) = _
  rw [L.map_tsum (assembledSummable c hc), tsum_eq_single (i,j)]
  · change (inner ℂ (sourceAxis (i,j)) (lp.single 2 j 1) • responseAxis c (i,j)) i = _
    rw [lp.inner_single_right, RCLike.inner_apply]
    simp [sourceAxis,responseAxis,lp.coeFn_single]
  · rintro ⟨k,l⟩ hne
    change (inner ℂ (sourceAxis (k,l)) (lp.single 2 j 1) • responseAxis c (k,l)) i = 0
    rw [lp.inner_single_right, RCLike.inner_apply]
    by_cases hl : j=l
    · subst l
      have hk : i ≠ k := fun he => hne (by rw [he])
      simp [sourceAxis,responseAxis,lp.coeFn_single,Pi.single_eq_of_ne hk]
    · simp [sourceAxis,lp.coeFn_single,Pi.single_eq_of_ne hl]


/-- An absolute entrywise majorant controls the nuclear norm of the actual operator. -/
theorem traceNorm_le_absolute_entries (B : Operator) (g : Index × Index → ℝ)
    (hg : Summable g) (he : ∀ ij : Index × Index, ‖B (lp.single 2 ij.2 1) ij.1‖ ≤ g ij) :
    traceNorm B ≤ ENNReal.ofReal (∑' ij, g ij) := by
  let c := fun ij : Index × Index => B (lp.single 2 ij.2 1) ij.1
  have hc : Summable (fun ij => ‖c ij‖) := hg.of_nonneg_of_le (fun _ => norm_nonneg _) he
  have hB : B = assembleEntries c := by
    apply ext_single
    intro j
    ext i
    exact (assembledEntry c hc i j).symm
  rw [hB]
  exact (assembledNorm c hc).trans (ENNReal.ofReal_le_ofReal (hc.tsum_le_tsum he hg))

/-- The exact logarithmic coefficients define a nuclear operator for every
square-summable profile. -/
def responseOperator (h : HilbertSpace) : Operator := assembleEntries (responseEntry h)

theorem responseOperator_traceNorm_le (h : HilbertSpace) :
    traceNorm (responseOperator h) ≤ ENNReal.ofReal (4*‖h‖^2) :=
  (assembledNorm _ (responseEntry_absolute_mass h).1).trans
    (ENNReal.ofReal_le_ofReal (responseEntry_absolute_mass h).2)

theorem responseOperator_entry (h : HilbertSpace) (i j : Index) :
    responseOperator h (lp.single 2 j 1) i = responseEntry h (i,j) :=
  assembledEntry _ (responseEntry_absolute_mass h).1 i j

end RiemannResearch.Analysis.PrimeOrbitCovariance
