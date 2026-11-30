import RiemannResearch.Analysis.ActualBellottiNearUnityEdge

/-!
# Extending the Bellotti edge estimate through the compact shoulder

Tao, Trudgian and Yang, *New exponent pairs, zero density estimates, and
zero additive energy estimates: a systematic approach*, Theorem 50,
https://arxiv.org/pdf/2501.16779 and DOI 10.1090/mcom/4138, prove
A(σ) ≤ 3 / (10σ − 7) for 7/10 < σ ≤ 1. The source convention allows
an exponent loss at each fixed abscissa. Definition 37 counts Re(ρ) ≥ σ
and |Im(ρ)| ≤ T; retain positive heights and use count monotonicity to
pass from the source's shifted abscissa σ − δ to σ. Its consequence
is used below at finitely many fixed abscissae, all separated from 1.
The moving part comes from the independent near-unity density estimate.
-/

noncomputable section
open Filter Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The positive-height fixed-abscissa consequence of TTY Theorem 50. -/
def TaoTrudgianYangShoulderDensity : Prop :=
  ∀ σ ∈ Ioo (7 / 10 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      rightInclusiveCount T σ ≤ D * T ^ ((3 / (10 * σ - 7)) * (1 - σ) + ε)

/-- Extend a uniform moving-edge count down over a fixed compact shoulder.
The height threshold synchronizes only finitely many TTY estimates. -/
theorem rightInclusiveCount_tty_full_bellotti_width {b h c : ℝ}
    (hb : 7 / 10 < b) (hh : h < 1) (hc : 3 / (10 * b - 7) < c)
    (hTTY : TaoTrudgianYangShoulderDensity)
    (hnear : ∃ J : ℝ, 0 < J ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc h 1,
      rightInclusiveCount T σ ≤ J * T ^ (c * (bellottiAbscissa T - σ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ (c * (bellottiAbscissa T - σ)) := by
  classical
  obtain ⟨J, hJ, hnJ⟩ := hnear
  by_cases hbh : b ≤ h
  · let q := 3 / (10 * b - 7)
    have hden : 0 < 10 * b - 7 := by linarith only [hb]
    have hq : 0 < q := div_pos (by norm_num) hden
    have hqc : q < c := hc
    have hcp := hq.trans hqc
    let ε := (c - q) * (1 - h) / 4
    have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hqc) (sub_pos.mpr hh)) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt (q / ε)
    have hn₀ : 0 < (n : ℝ) := (div_pos hq hε).trans hn
    have hmesh : q * (1 / (n : ℝ)) < ε := by
      rw [show q * (1 / (n : ℝ)) = q / (n : ℝ) by ring]
      apply (div_lt_iff₀ hn₀).mpr
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn
    let grid (i : Fin (n + 1)) : ℝ := min h (b + (i.val : ℝ) / n)
    have hg (i : Fin (n + 1)) : grid i ∈ Icc b h :=
      ⟨le_min hbh (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
    have hsource (i : Fin (n + 1)) :
        ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, rightInclusiveCount T (grid i) ≤
          D * T ^ (q * (1 - grid i) + ε) := by
      obtain ⟨D, hD, hd⟩ := hTTY (grid i) ⟨hb.trans_le (hg i).1, (hg i).2.trans_lt hh⟩ ε hε
      refine ⟨D, hD, ?_⟩
      filter_upwards [hd, eventually_ge_atTop (1 : ℝ)] with T hdT hT
      apply hdT.trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      apply Real.rpow_le_rpow_of_exponent_le hT
      apply add_le_add _ (le_refl ε)
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ((hg i).2.trans hh.le))
      exact div_le_div_of_nonneg_left (by norm_num) hden (by linarith only [(hg i).1])
    choose D hD hbound using hsource
    let C := J + ∑ i : Fin (n + 1), D i
    have hsum : 0 ≤ ∑ i : Fin (n + 1), D i := Finset.sum_nonneg (fun i _ => (hD i).le)
    have hJC : J ≤ C := le_add_of_nonneg_right hsum
    have hC := hJ.trans_le hJC
    have hDC (i : Fin (n + 1)) : D i ≤ C := by
      have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hD j).le) (Finset.mem_univ i)
      dsimp [C]
      linarith only [hs, hJ]
    have hall : ∀ᶠ T : ℝ in atTop, ∀ i : Fin (n + 1), rightInclusiveCount T (grid i) ≤
        D i * T ^ (q * (1 - grid i) + ε) := Filter.eventually_all.mpr hbound
    have hlim := tendsto_bellottiAbscissa.eventually
      (Ioi_mem_nhds (show 1 - ε / c < 1 by linarith only [div_pos hε hcp]))
    refine ⟨C, hC, ?_⟩
    filter_upwards [hnJ, hall, hlim, eventually_ge_atTop (1 : ℝ)] with T hnearT hT hA hT₁
    have hTp := zero_le_one.trans hT₁
    intro σ hσ
    by_cases hm : h ≤ σ
    · exact (hnearT σ ⟨hm, hσ.2⟩).trans
        (mul_le_mul_of_nonneg_right hJC (Real.rpow_nonneg hTp _))
    have hσh := (lt_of_not_ge hm).le
    let z := (σ - b) * (n : ℝ)
    have hz : 0 ≤ z := mul_nonneg (sub_nonneg.mpr hσ.1) hn₀.le
    have hzn : z ≤ (n : ℝ) := by
      change (σ - b) * n ≤ n
      nlinarith only [mul_nonneg (show 0 ≤ 1 - (σ - b) by linarith only [hb, hσ.2]) hn₀.le]
    have hk := Nat.floor_le hz
    have hk' := Nat.lt_floor_add_one z
    have hkn : ⌊z⌋₊ ≤ n := by exact_mod_cast hk.trans hzn
    let i : Fin (n + 1) := ⟨⌊z⌋₊, Nat.lt_succ_of_le hkn⟩
    have hgσ : b + (i.val : ℝ) / n ≤ σ := by
      have hi : (i.val : ℝ) / n ≤ σ - b := (div_le_iff₀ hn₀).mpr hk
      linarith only [hi]
    have heq : grid i = b + (i.val : ℝ) / n := min_eq_right (hgσ.trans hσh)
    have hdist : σ - grid i < 1 / n := by
      rw [heq]
      have hi : σ - b < ((i.val : ℝ) + 1) / n := (lt_div_iff₀ hn₀).mpr hk'
      rw [add_div] at hi
      linarith only [hi]
    have hcost := (mul_lt_mul_of_pos_left hdist hq).trans hmesh
    have hpay := mul_le_mul_of_nonneg_left (sub_le_sub_left hσh 1) (sub_nonneg.mpr hqc.le)
    have hedge : (1 - bellottiAbscissa T) * c < ε := by
      apply (lt_div_iff₀ hcp).mp
      change 1 - ε / c < bellottiAbscissa T at hA
      linarith only [hA]
    have hpow : q * (1 - grid i) + ε ≤ c * (bellottiAbscissa T - σ) := by
      have hfour : 4 * ε = (c-q) * (1-h) := by dsimp [ε]; ring
      linarith only [hpay, hfour, hcost, hedge, hε]
    exact ((rightInclusiveCount_antitone T (heq.trans_le hgσ)).trans (hT i)).trans
      (mul_le_mul (hDC i) (Real.rpow_le_rpow_of_exponent_le hT₁ hpow)
        (Real.rpow_nonneg hTp _) hC.le)
  · refine ⟨J, hJ, ?_⟩
    filter_upwards [hnJ] with T hT
    intro σ hσ
    exact hT σ ⟨(lt_of_not_ge hbh).le.trans hσ.1, hσ.2⟩

/-- The TTY coefficient works on a fixed strip above 7/10, with Ford
supplying the uniform input on the moving edge. -/
theorem rightInclusiveCount_tty_ford_full_bellotti_width {b c : ℝ}
    (hb : b ∈ Ioo (7 / 10 : ℝ) 1) (hc : 3 / (10 * b - 7) < c)
    (hTTY : TaoTrudgianYangShoulderDensity)
    (hN : NearUnityDensityHypothesis (9 / 10) (5805 / 100) 15)
    (hw : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ (c * (bellottiAbscissa T - σ)) := by
  have hd : 0 < 10 * b - 7 := by linarith only [hb.1]
  have hone : 1 < c := ((lt_div_iff₀ hd).mpr (by linarith only [hb.2])).trans hc
  apply rightInclusiveCount_tty_full_bellotti_width
    (h := (9999 / 10000 : ℝ)) hb.1 (by norm_num) hc hTTY
  apply rightInclusiveCount_nearUnity_full_bellotti_width (by norm_num) (by norm_num)
    (by constructor <;> norm_num) _ hN hw hv
  rw [show 1 - (9999 / 10000 : ℝ) = (1 / 100 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (1 / 100 : ℝ))]
  exact lt_trans (by norm_num) hone

end RiemannResearch.Analysis.ActualZeroOrdinate
