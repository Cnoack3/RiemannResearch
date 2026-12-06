import RiemannResearch.Analysis.DyadicConsecutiveIsolation
import RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs

/-! # From a published cumulative row moment to short consecutive gaps
The external number-theoretic input is the order-two case of Lemma 2.3 of
Y. Lamzouri, https://arxiv.org/abs/2611.14486. We keep this input explicit.
The statement uses all positive zero occurrences, with analytic multiplicities.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open DyadicPrimeGapZeroMode
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualMontgomeryExceptionalPairs
open MontgomeryExceptionalPairs MontgomeryPositiveGap Zeta23

/-- The previous prefix has at most twice the mass of the current dyadic
block, eventually. Both mass estimates use the same positive unfolding. -/
private theorem eventually_full_card_le_three_blocks :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 (2*T) : ℝ) ≤ 3 * ((ranks T).card : ℝ) := by
  have hi : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T))
      atTop (𝓝 1) := by
    simpa only [unfoldingScale,mul_div_assoc] using tendsto_count_div_mainTerm
  have ha := DyadicAnchoredSinePairs.anchor_intensity_one
  have hl := hi.div ha one_ne_zero
  rw [div_one] at hl
  filter_upwards [hl.eventually_lt_const (by norm_num : (1:ℝ)<2),
    eventually_gt_atTop (1 : ℝ),DyadicAnchoredSinePairs.block_mass_pos] with T h ht hm
  have hpos := mul_pos (zero_lt_one.trans ht) (DyadicAnchoredSinePairs.scale_pos ht)
  have hratio : (Ncount 0 T : ℝ) / DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T) < 2 := by
    change ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) /
      (DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T) / (T * unfoldingScale T)) < 2 at h
    have eq : ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) /
        (DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T) / (T * unfoldingScale T)) =
        (Ncount 0 T : ℝ) / DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T) := by
      field_simp [hpos.ne',hm.ne',(DyadicAnchoredSinePairs.scale_pos ht).ne',(zero_lt_one.trans ht).ne'] <;> ring
    rwa [eq] at h
  have ht0 := (zero_lt_one.trans ht).le
  rw [blockCard_eq ht0,Ncount_add (a:=0) (b:=T) ht0 (by linarith : T ≤ 2*T),Nat.cast_add,
    ← DyadicAnchoredSinePairs.block_mass ht0]
  linarith only [(div_lt_iff₀ hm).mp hratio]

/-- Exactly the second-moment instance of the external row estimate. -/
def CumulativeSecondRowBound : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ U : ℝ in atTop,
    (∑ i : Copies U, (Ncount 0 U : ℝ)⁻¹ * (rowMass Finset.univ (gapWeight U) i) ^ 2) ≤ A

/-- The cumulative Cauchy row moment of order two from Lamzouri's Lemma 2.3
bounds the second moment of closed dyadic neighbor counts. Only the external
row estimate is assumed. The dyadic normalization and the change from
log(2T) to the signed contour unfolding are handled here. -/
theorem eventually_boxRowSecond_le_of_cumulative (hf : CumulativeSecondRowBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, boxRowSecond T 1 ≤ C := by
  classical
  obtain ⟨A,hA,hrow⟩ := hf
  let K := 2 * Real.pi + 1
  let F := 1 + K ^ 2
  have hk0 : 0 ≤ K := by dsimp [K]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hg : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
    tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b/2)).mono fun T h => by linarith)
  refine ⟨3 * F ^ 2 * A + 1, by positivity, ?_⟩
  filter_upwards [hg.eventually hrow, eventually_full_card_le_three_blocks,
    scale_atTop.eventually_ge_atTop (Real.log (4*Real.pi)),
    eventually_gt_atTop (2*Real.pi),eventually_anchor_nonempty] with T hR hcard hlarge ht hne
  have ht0 : 0 < T := by linarith [Real.pi_pos]
  have hL := scale_pos ht
  have hn : 0 < ((ranks T).card : ℝ) := by
    have hne' : (ranks T).Nonempty := signedRanks_eq T ▸ hne
    exact_mod_cast hne'.card_pos
  have hnU : 0 < (Ncount 0 (2 * T) : ℝ) := by
    have hne' : (ranks T).Nonempty := signedRanks_eq T ▸ hne
    obtain ⟨i,hi⟩ := hne'
    exact_mod_cast (Nat.zero_le i).trans_lt (Finset.mem_Ico.mp hi).2
  have hlog0 : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlog : Real.log (2*T) ≤ K * scale T := by
    have hlog' : Real.log (2*T) = Real.log (4*Real.pi) + (2*Real.pi)*scale T := by
      calc
        _ = Real.log ((4*Real.pi)*(T/(2*Real.pi))) := by
          congr 1
          field_simp [Real.pi_ne_zero] <;> ring
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity)]
          unfold scale
          field_simp [Real.pi_ne_zero] <;> ring
    dsimp only [K]
    linarith only [hlarge,hlog']
  let U := 2*T
  let y := cutoffOrdinate U
  let S := Finset.range (Ncount 0 U)
  let W (a b : ℝ) := 1 / (1+((a-b)*Real.log U)^2)
  let G (a : ℝ) := ∑ j : Copies U, W a (copyOrdinate U j)
  have W0 (a b : ℝ) : 0 ≤ W a b := by dsimp [W]; positivity
  have fullRow (a : ℝ) : ∑ j ∈ S, W a (y j) = G a := cutoffOrdinate_sum U (W a)
  have sub : ranks T ⊆ S := fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have point (i j : ℕ) : weight T (-1) 1 i j ≤ F * W (y i) (y j) := by
    unfold weight
    split_ifs with h
    · have hgap : scale T * |y j - y i| ≤ 1 := by
        simpa only [abs_mul,abs_of_pos hL,y,U] using (abs_le.mpr h)
      have hbound : |(y i-y j)*Real.log U| ≤ K := by
        rw [abs_mul,abs_of_nonneg hlog0,abs_sub_comm]
        calc
          _ ≤ |y j-y i| * (K*scale T) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
          _ = K * (scale T * |y j-y i|) := by ring
          _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap hk0
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
      rw [sq_abs] at hsq
      dsimp only [W,F]
      rw [mul_one_div,one_le_div (by positivity)]
      linarith only [hsq]
    · exact mul_nonneg hF (W0 _ _)
  have hbox (i : ℕ) : boxRow T 1 i ≤ F * G (y i) := by
    rw [← fullRow,Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j _ => point i j)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset i (ranks T)).trans sub)
        (fun j _ _ => mul_nonneg hF (W0 _ _)))
  have intRows : (∑ i ∈ S, G (y i) ^ 2) =
      ∑ i : Copies U, (rowMass Finset.univ (gapWeight U) i) ^ 2 :=
    cutoffOrdinate_sum U (fun a => G a ^ 2)
  have hs : (∑ i : Copies U, rowMass Finset.univ (gapWeight U) i ^ 2) ≤ A * (Ncount 0 U : ℝ) := by
    apply (div_le_iff₀ hnU).mp
    simpa only [div_eq_inv_mul,Finset.mul_sum,U] using hR
  have hnum : (∑ i ∈ ranks T, boxRow T 1 i ^ 2) ≤ F ^ 2 * (A * (Ncount 0 U : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ ranks T, (F * G (y i)) ^ 2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (boxRow_nonneg _ _ _) (hbox i) 2)
      _ ≤ ∑ i ∈ S, (F * G (y i)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
      _ = F ^ 2 * (∑ i ∈ S, G (y i) ^ 2) := by simp only [mul_pow,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (intRows.trans_le hs) (sq_nonneg _)
  unfold boxRowSecond
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ F ^ 2 * (A * (Ncount 0 U : ℝ)) := hnum
    _ ≤ F ^ 2 * (A * (3 * ((ranks T).card : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard hA) (sq_nonneg _)
    _ ≤ _ := by nlinarith only [hn.le]


theorem horizontal_upper_iff_short_gaps_of_second_moment (hf : CumulativeSecondRowBound) :
    (∀ η : ℝ, 0 < η → ∀ J : ℕ, ∃ j ≥ J, ∀ᶠ T : ℝ in atTop,
      horizontalMean T (-((1/2:ℝ)^j)) ((1/2:ℝ)^j) ≤ 1 + η) ↔
    ∀ c : ℝ, 0 < c → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ᶠ T : ℝ in atTop, shortGapFraction T r ≤ c := by
  obtain ⟨C,hC,hm⟩ := eventually_boxRowSecond_le_of_cumulative hf
  exact horizontal_upper_iff_shortGapFraction hC hm

theorem cumulativeSecondRowBound_of_fujii (h : FujiiMicroscopicRowMoments) :
    CumulativeSecondRowBound := h 2 (by decide)

/-- With the external second moment, one single height threshold works for
every unfolded radius in the unit interval at some finite tolerance. -/
theorem horizontal_uniform_bounded_of_second_moment (hf : CumulativeSecondRowBound) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      horizontalMean T (-r) r ≤ 1 + M := by
  obtain ⟨C,hC,hm⟩ := eventually_boxRowSecond_le_of_cumulative hf
  exact ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, eventually_horizontal_le_one_add_sqrt hC.le hm⟩

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.horizontal_upper_iff_short_gaps_of_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontal_upper_iff_short_gaps_of_second_moment

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.horizontal_uniform_bounded_of_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontal_uniform_bounded_of_second_moment

end RiemannResearch.Analysis.DyadicGapVarianceDuality
