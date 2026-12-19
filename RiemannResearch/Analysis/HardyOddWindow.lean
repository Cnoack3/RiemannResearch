import RiemannResearch.Analysis.SingletonWindowCongruence
import RiemannResearch.Analysis.HardyZSignStopLoss
import RiemannResearch.Analysis.ActualZeroDiscrepancy

/-! Hardy Z sign reversals in moving windows. No restriction on how small
the positive width may be. The two boundary strips cost at most two units
after division by width, even if the cutoff is itself a zero. -/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (hardyZ)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SingletonWindowDensity
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroDiscrepancy
open RiemannResearch.RH.ParetoHorizontalZeroBridge
open MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate ActualZeroHorizontalEnergy
open MontgomeryPositiveGap FixedRankContour CriticalSignDetector

private def pre (T a : ℝ) : Finset (Copies T) :=
  Finset.univ.filter (fun c => copyOrdinate T c ≤ a)

private theorem pre_card {T a : ℝ} (ha : a ≤ T) :
    (pre T a).card = Ncount 0 a := by
  classical
  have he : cutoff a = (cutoff T).filter (fun z => z.im ≤ a) := by
    ext z
    simp only [Finset.mem_filter, mem_cutoff]
    grind
  rw [count_eq_sum, he, Finset.sum_filter]
  unfold pre
  have hc (s : Finset (Copies T)) : s.card = ∑ _c ∈ s, (1:ℕ) := by simp
  rw [hc, Finset.sum_filter, Fintype.sum_sigma]
  rw [← Finset.sum_attach (cutoff T) (fun z => if z.im ≤ a then zeroMult z else 0)]
  apply Finset.sum_congr rfl
  intro z _
  change (∑ _i : Fin (zeroMult z.val), if z.val.im ≤ a then (1:ℕ) else 0) = _
  by_cases hz : z.val.im ≤ a <;> simp [hz]

theorem hits_count {T h t : ℝ} (hh : 0 ≤ h) (ht : t + h ≤ T) :
    (hits T h t).card + Ncount 0 t = Ncount 0 (t + h) := by
  classical
  have hs : pre T t ⊆ pre T (t + h) := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hc).2.trans (by linarith)⟩
  have he : hits T h t = pre T (t + h) \ pre T t := by
    ext c
    simp [hits, pre]
  rw [he, ← pre_card (show t ≤ T by linarith), ← pre_card ht,
    Finset.card_sdiff_add_card_eq_card hs]

def flip (h t : ℝ) : ℝ :=
  (1 - hardyZ t / |hardyZ t| * (hardyZ (t + h) / |hardyZ (t + h)|)) / 2

def signScan (T h : ℝ) : ℝ := (∫ t in Ioc 1 (T-h), flip h t) / h

theorem parity_flip {T h t : ℝ} (hh : 0 < h) (ht : 1 ≤ t) (hu : t + h ≤ T)
    (ha : GoodHeight t) (hb : GoodHeight (t + h)) :
    classOne 2 (hits T h t).card = flip h t := by
  have hs (x : ℝ) : (-1:ℝ)^Ncount 0 x = criticalSign x := by
    rw [prefix_split, pow_add, pow_mul]
    norm_num [criticalSign]
  rw [flip, hardyZ_joint ht (by linarith : t < t + h) ha hb, ← hs, ← hs,
    ← pow_add, ← hits_count hh.le hu]
  let n := (hits T h t).card
  rw [show Ncount 0 t + ((hits T h t).card + Ncount 0 t) =
    2 * (Ncount 0 t + n/2) + n%2 by dsimp [n]; omega, pow_add, pow_mul]
  change classOne 2 n = _
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with he|he <;> norm_num [classOne,he]

theorem sign_edges (T : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ classScan T h 2 - signScan T h ∧ classScan T h 2 - signScan T h ≤ 2 := by
  classical
  let B := Ioc 1 (T-h)
  let f := fun t => classOne 2 (hits T h t).card
  have hi : Integrable f := class_integrable T h 2
  have hm : MeasurableSet B := measurableSet_Ioc
  have he : (∫ t in B, flip h t) = ∫ t in B, f t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae ae_goodHeight,
      ae_restrict_of_ae (ae_goodHeight_shift h)] with t ht ha hb
    exact (parity_flip hh ht.1.le (le_sub_iff_add_le.mp ht.2) ha hb).symm
  let g := fun a : ℝ => (Ioc (a-h) a).indicator (fun _ => (1:ℝ))
  have hg (a : ℝ) : Integrable (g a) :=
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (1:ℝ))
      (Ioc (a-h) a)).integrable_indicator measurableSet_Ioc
  have hv (a : ℝ) : (∫ t, g a t) = h := by
    unfold g
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hz (t : ℝ) (hx : t ≤ 1-h ∨ T < t) : f t = 0 := by
    have hem : hits T h t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hc).2
      have hu := mem_cutoff.mp c.1.2
      change c.1.1.im - h ≤ t at ha
      change t < c.1.1.im at hb
      rcases hx with hx|hx
      · have hc1 : c.1.1 ∈ cutoff 1 := mem_cutoff.mpr ⟨hu.1,hu.2.1,by linarith⟩
        rw [ActualZeroReciprocalConstant.cutoff_one_empty] at hc1
        exact Finset.notMem_empty _ hc1
      · linarith [hu.2.2]
    simp [f,hem,classOne]
  have hd : classScan T h 2 - signScan T h = (∫ t, f t - B.indicator f t) / h := by
    change (∫ t, f t) / h - (∫ t in B, flip h t) / h = _
    rw [he, ← integral_indicator hm, ← sub_div, integral_sub hi (hi.indicator hm)]
  rw [hd]
  constructor
  · apply div_nonneg _ hh.le
    apply integral_nonneg
    intro t
    simp only [Set.indicator_apply,f,classOne]
    split_ifs <;> norm_num
  · apply (div_le_iff₀ hh).mpr
    refine (integral_mono (hi.sub (hi.indicator hm)) ((hg 1).add (hg T)) ?_).trans_eq ?_
    · intro t
      have hu : f t ≤ 1 := by unfold f classOne; split <;> norm_num
      simp only [Pi.sub_apply, Pi.add_apply, g, B, Set.indicator_apply, Set.mem_Ioc]
      split_ifs <;> first | linarith | (rw [hz t (by grind)]; norm_num)
    · change (∫ t, g 1 t + g T t) = 2*h
      rw [integral_add (hg 1) (hg T), hv, hv]
      ring

private theorem grow : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)) atTop atTop := by
  have hi : Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/(T*unfoldingScale T))
      atTop (𝓝 1) := by
    simpa only [unfoldingScale,mul_div_assoc] using tendsto_count_div_mainTerm
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hi.eventually_const_lt (show (1/2:ℝ)<1 by norm_num),
    DyadicAnchoredSinePairs.scale_grow.eventually_ge_atTop 2, eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop b] with T hn hl ht hb
  have hp : 0 < unfoldingScale T := by linarith
  have hx := (lt_div_iff₀ (mul_pos ht hp)).mp hn
  nlinarith

theorem odd_iff_sign (w : ℝ → ℝ) (hw : ∀ T, 0 < w T) :
    Tendsto (fun T => classScan T (w T) 2 / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    Tendsto (fun T => signScan T (w T) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have hd : Tendsto (fun T => classScan T (w T) 2 / (Ncount 0 T : ℝ) -
      signScan T (w T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun T => (2:ℝ) / (Ncount 0 T:ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop grow) ?_ ?_
    · filter_upwards with T
      rw [← sub_div]
      exact div_nonneg (sign_edges T (hw T)).1 (by positivity)
    · filter_upwards with T
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (sign_edges T (hw T)).2 (by positivity)
  constructor
  · intro h
    simpa using h.sub hd
  · intro h
    simpa using hd.add h

theorem sign_iff_reversals_RH (rh : RiemannHypothesis) :
    (∃ w : ℝ → ℝ, (∀ T, 0 < w T) ∧
      Tendsto (fun T => signScan T (w T) / (Ncount 0 T : ℝ)) atTop (𝓝 1)) ↔
      ReversalDensity := by
  rw [← simple_iff_reversals, SimpleDensity, density_iff_parity_RH rh]
  exact exists_congr fun w => and_congr_right fun hw => (odd_iff_sign w hw).symm

/-- Under RH the irrecoverable loss in counting only odd orders is exactly
two occurrences per pair within each analytic multiplicity. -/
theorem count_split_RH (rh : RiemannHypothesis) (T : ℝ) :
    Ncount 0 T = reversals T + 2 * criticalPairs T := by
  have hall := cofinal_fejer_critical_line_iff.mp (cofinal_fejer_critical_line_iff_RH.mpr rh)
  rw [← prefix_pairs, count_eq_sum, criticalPrefix]
  exact Finset.sum_congr rfl fun z hz => (if_pos (hall T z hz)).symm

theorem odd_iff_pairs_RH (rh : RiemannHypothesis) :
    (∃ w : ℝ → ℝ, (∀ T, 0 < w T) ∧
      Tendsto (fun T => classScan T (w T) 2 / (Ncount 0 T : ℝ)) atTop (𝓝 1)) ↔
      Tendsto (fun T : ℝ => (criticalPairs T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have he (T : ℝ) (ht : 0 < Ncount 0 T) :
      (reversals T : ℝ) / (Ncount 0 T : ℝ) =
        1 - 2 * ((criticalPairs T : ℝ) / (Ncount 0 T : ℝ)) := by
    have hp : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast ht
    have h : (Ncount 0 T : ℝ) = reversals T + 2 * (criticalPairs T : ℝ) := by
      exact_mod_cast count_split_RH rh T
    field_simp
    linarith
  rw [← density_iff_parity_RH rh]
  change SimpleDensity ↔ _
  rw [simple_iff_reversals, ReversalDensity]
  constructor
  · intro hl
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hl).div_const 2
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_count_pos] with T ht
    rw [he T ht]
    ring
  · intro hl
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hl.const_mul 2)
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_count_pos] with T ht
    exact (he T ht).symm

#print axioms sign_edges
#print axioms odd_iff_sign
#print axioms odd_iff_pairs_RH

end RiemannResearch.Analysis.SingletonWindowDensity
