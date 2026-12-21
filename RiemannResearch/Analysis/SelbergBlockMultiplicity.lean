import RiemannResearch.Analysis.MellinWindows

/-!
# A quantitative multiplicity bound from translated Selberg blocks

Source: user-provided "Twin primes and zeta-zero simplicity through Mellin windows",
§3.3, equations (11)–(13). The contour expansion remains an explicit input.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HankelWindow.MobiusGrid
open ActualZeroOrdinate

def blockMeans (F : ℕ → ℝ) (J : ℕ) : Set ℝ :=
  {r | ∃ s N : ℕ, J ≤ s ∧ J ≤ N ∧ r = blockCost F s N / N}

def blockDelta (F : ℕ → ℝ) : ℝ := ⨆ J : ℕ, sInf (blockMeans F J)

theorem blockMeans_nonempty (F : ℕ → ℝ) (J : ℕ) : (blockMeans F J).Nonempty :=
  ⟨_,J,J,le_rfl,le_rfl,rfl⟩

theorem blockMeans_bddBelow (F : ℕ → ℝ) (J : ℕ) : BddBelow (blockMeans F J) := by
  refine ⟨0,?_⟩
  rintro _ ⟨s,N,_,_,rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) (Nat.cast_nonneg _)

theorem blockInf_mono (F : ℕ → ℝ) : Monotone (fun J => sInf (blockMeans F J)) := by
  intro i j hij
  refine le_csInf (blockMeans_nonempty F j) ?_
  rintro r ⟨s,N,hs,hN,hr⟩
  exact csInf_le (blockMeans_bddBelow F i) ⟨s,N,hij.trans hs,hij.trans hN,hr⟩

/-- One fixed approximation suffices for boundedness of the tail infima. -/
theorem blockInf_bounded {F : ℕ → ℝ} (hp : DyadicApprox F) :
    BddAbove (Set.range fun J => sInf (blockMeans F J)) := by
  obtain ⟨T,_,he⟩ := hp 1 zero_lt_one 0
  obtain ⟨K,hK⟩ := eventually_atTop.1 he
  let B := ∑ w ∈ cutoff T, dyadicCoeff w
  have hb : 0 ≤ B := Finset.sum_nonneg fun w _ => dyadicCoeff_nonneg w
  have hu (n : ℕ) (hn : K ≤ n) : max (F n) 0 ≤ B + 1 := by
    have ht : dyadicSeries T n ≤ B := Finset.sum_le_sum fun w _ =>
      mul_le_of_le_one_right (dyadicCoeff_nonneg w) (Real.cos_le_one _)
    exact max_le (by linarith [(abs_le.mp (hK n hn)).2]) (by linarith)
  refine ⟨B+1,?_⟩
  rintro _ ⟨J,rfl⟩
  let s := max J K
  have hm : blockCost F s (J+1) / (↑(J+1 : ℕ) : ℝ) ∈ blockMeans F J :=
    ⟨s,J+1,le_max_left _ _,Nat.le_succ _,rfl⟩
  refine (csInf_le (blockMeans_bddBelow F J) hm).trans ?_
  rw [div_le_iff₀ (by positivity : (0:ℝ) < ↑(J+1 : ℕ))]
  have ht : blockCost F s (J+1) ≤ ∑ _j ∈ Finset.range (J+1), (B+1) :=
    Finset.sum_le_sum fun j _ => hu (s+j) ((le_max_right J K).trans (Nat.le_add_right _ _))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using ht

theorem blockDelta_limit {F : ℕ → ℝ} (hp : DyadicApprox F) :
    Tendsto (fun J => sInf (blockMeans F J)) atTop (𝓝 (blockDelta F)) :=
  tendsto_atTop_ciSup (blockInf_mono F) (blockInf_bounded hp)

theorem coeff_le_blockDelta {F : ℕ → ℝ} (hp : DyadicApprox F) {H : ℝ} {z : ℂ}
    (hz : z ∈ cutoff H) : dyadicCoeff z / 4 ≤ blockDelta F := by
  by_contra! h
  let ε := (dyadicCoeff z / 4 - blockDelta F) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨J,C,hC⟩ := block_floor hp hz (half_pos hε)
  obtain ⟨M,hM⟩ := exists_nat_gt (C / (ε/2))
  let K := max J (M+1)
  have hl : dyadicCoeff z / 4 - ε ≤ sInf (blockMeans F K) := by
    refine le_csInf (blockMeans_nonempty F K) ?_
    rintro _ ⟨s,N,hs,hN,rfl⟩
    have hn := (le_max_right J (M+1)).trans hN
    have hn' : (M : ℝ) < N := by exact_mod_cast (show M < N from hn)
    have hc := (div_lt_iff₀ (half_pos hε)).mp (hM.trans hn')
    rw [le_div_iff₀ ((Nat.cast_nonneg M).trans_lt hn')]
    linarith [hC s N ((le_max_left _ _).trans hs)]
  have hu : sInf (blockMeans F K) ≤ blockDelta F := le_ciSup (blockInf_bounded hp) K
  unfold ε at hl
  linarith

/-- The natural subtraction also makes this true for order zero. -/
theorem multiplicity_block_bound {F : ℕ → ℝ} (hp : DyadicApprox F) {H : ℝ} {z : ℂ}
    (hz : z ∈ cutoff H) :
    (zeroMult z : ℝ) * ((zeroMult z - 1 : ℕ) : ℝ) ≤ 18 * (1 + z.im ^ 2) * blockDelta F := by
  let m := (zeroMult z : ℝ) * ((zeroMult z - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  have hd : 0 < 1 + z.im ^ 2 := by positivity
  have hu : m * ((2/9) / (1 + z.im ^ 2)) ≤ dyadicCoeff z := by
    have ha := Real.cos_le_one (z.im * Real.log (4/3))
    have hb := Real.cos_le_one (z.im * Real.log 4)
    have hf : 1 ≤ (5 - 4 * Real.cos (z.im * Real.log 4)) ^ 2 := by nlinarith
    unfold dyadicCoeff
    calc
      _ = m * ((2/9) / (1 + z.im ^ 2)) * 1 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hd.le) hm)
        hf zero_le_one (by have := sub_nonneg.mpr ha; positivity)
  have h := coeff_le_blockDelta hp hz
  rw [← mul_div_assoc] at hu
  have hh := (div_le_iff₀ hd).mp hu
  change m ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_right h hd.le]

/-- A strict bound for the limiting block cost excludes multiple zeros up to H. -/
theorem simple_through_height {F : ℕ → ℝ} (hp : DyadicApprox F) {H : ℝ}
    (hd : blockDelta F < 1 / (9 * (1 + H ^ 2))) {z : ℂ} (hz : z ∈ cutoff H) :
    zeroMult z = 1 := by
  have hm := multiplicity_pos hz
  by_contra hn
  have h₁ : (2:ℝ) ≤ (zeroMult z : ℝ) := by exact_mod_cast (show 2 ≤ zeroMult z by omega)
  have h₂ : (1:ℝ) ≤ ((zeroMult z - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ zeroMult z - 1 by omega)
  have ht := (mul_le_mul h₁ h₂ zero_le_one (Nat.cast_nonneg _)).trans
    (multiplicity_block_bound hp hz)
  obtain ⟨_,ha,hb⟩ := mem_cutoff.mp hz
  have hsq := pow_le_pow_left₀ ha.le hb 2
  have hδ := (div_nonneg (dyadicCoeff_nonneg z) (by norm_num : (0:ℝ) ≤ 4)).trans
    (coeff_le_blockDelta hp hz)
  have hu := (lt_div_iff₀ (by positivity : (0:ℝ) < 9 * (1 + H ^ 2))).mp hd
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hsq hδ]

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.blockDelta_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blockDelta_limit

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.multiplicity_block_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplicity_block_bound

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.simple_through_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_through_height

end RiemannResearch.Analysis.HankelWindow.MobiusGrid

end
