import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.FZCappedSubunit
import RiemannResearch.Analysis.PositiveGapFourierTruncation
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.MicroscopicPairDeletion
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.SineGaussianMoment
import Mathlib.Tactic

/-!
# Band energy lost on a small set of labels

Integrate the marked transform over the full line against a squared
sinc, keeping the exact signed pair product. Then use the actual
microscopic rank bound. Coincident labels contribute in both orders.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open MarkedFourierTail TentFourierIntegral TentFourierInversion OrdinateCollisionCertificate
open MicroscopicSelbergPrimeTrace MicroscopicRankDeletion DyadicAnchoredSinePairs

open scoped ComplexConjugate

def markedWave (s : Finset ℕ) (y w : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ s, (w i : ℂ)*ZeroOrdinate.phase x (y i)

theorem marked_cont (s : Finset ℕ) (y w : ℕ → ℝ) : Continuous (markedWave s y w) := by
  unfold markedWave ZeroOrdinate.phase
  fun_prop

theorem marked_tent (s : Finset ℕ) (y w : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun a : ℝ => tentTransform q a * ‖markedWave s y w a‖ ^ 2) ∧
    (∫ a : ℝ, tentTransform q a * ‖markedWave s y w a‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * tent q ((y i - y j) / (2 * Real.pi)) := by
  let F := fun (i j : ℕ) (a : ℝ) =>
    ZeroOrdinate.phase a (y i - y j) * (tentTransform q a : ℂ)
  have hfi (i j : ℕ) : Integrable (F i j) := by
    apply (tentTransform_integrable_complex q).norm.mono'
    · have hc : Continuous (fun a => ZeroOrdinate.phase a (y i-y j)) := by
        unfold ZeroOrdinate.phase
        fun_prop
      have hw := Complex.measurable_ofReal.comp (tentTransform_measurable q)
      exact (hc.measurable.mul hw).aestronglyMeasurable
    · filter_upwards with a
      simp only [F,norm_mul,ZeroOrdinate.phase_norm,one_mul,le_refl]
  have hs (a : ℝ) : ((tentTransform q a * ‖markedWave s y w a‖^2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ((w i*w j:ℝ):ℂ) * F i j a := by
    have he : ((‖markedWave s y w a‖^2 : ℝ) : ℂ) =
        markedWave s y w a * conj (markedWave s y w a) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul,he]
    simp only [markedWave,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hm : ZeroOrdinate.phase a (y i) * conj (ZeroOrdinate.phase a (y j)) =
        ZeroOrdinate.phase a (y i-y j) := occurrencePhase_mul_conj a (y i) (y j)
    simp only [F,← hm,Complex.ofReal_mul]
    ring
  have hint (i j : ℕ) : (∫ a : ℝ, F i j a) = (tent q ((y i - y j)/(2*Real.pi)) : ℂ) := by
    convert integral_tentTransform_phase q hq ((y i-y j)/(2*Real.pi)) using 1
    apply integral_congr_ae
    filter_upwards with a
    have he : a*(y i-y j) = 2*Real.pi*a*((y i-y j)/(2*Real.pi)) := by
      field_simp [Real.pi_ne_zero]
    simp only [F,ZeroOrdinate.phase,he]
  have hi (i j) : Integrable (fun a => ((w i*w j:ℝ):ℂ) * F i j a) :=
    (hfi i j).const_mul _
  constructor
  · have hi' : Integrable (fun a => ((tentTransform q a * ‖markedWave s y w a‖^2 : ℝ):ℂ)) := by
      simp_rw [hs]
      exact integrable_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hi i j))
    have hr : Integrable (fun a => ((tentTransform q a * ‖markedWave s y w a‖^2 : ℝ):ℂ).re) :=
      hi'.re
    simpa only [Complex.ofReal_re] using hr
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (μ := volume)
    (f := fun a : ℝ => tentTransform q a * ‖markedWave s y w a‖^2)]
  simp_rw [hs]
  rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hi i j))]
  simp_rw [integral_finsetSum s (fun j _ => hi _ j),integral_const_mul,hint]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]

theorem marked_band {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (s : Finset ℕ) (y w : ℕ → ℝ) :
    (∫ x in a..b, ‖markedWave s y w x‖ ^ 2) ≤
      512 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * tent (1 / 16) ((y i - y j) / (2 * Real.pi)) := by
  obtain ⟨hi,he⟩ := marked_tent s y w (by norm_num : (0:ℝ) ≤ 1/16)
  rw [← he,← integral_const_mul,intervalIntegral.integral_of_le hab]
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc a b) (hi.const_mul 512)
    (ae_of_all _ fun x => mul_nonneg (by norm_num)
      (mul_nonneg (tentTransform_nonneg _ _) (sq_nonneg _))))
  apply setIntegral_mono_on (((marked_cont s y w).norm.pow 2).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) (hi.const_mul _).integrableOn measurableSet_Ioc
  intro x hx
  have hx₀ := ha.trans hx.1.le
  have hx₁ := hx.2.trans hb
  have hp : Real.pi*(1/16)*x ≤ 1 := by nlinarith [Real.pi_lt_four]
  have h₂ : (Real.pi*(1/16)*x)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity) hp 2
  have h₃ : 1 ≤ 512 * tentTransform (1/16) x := by
    rw [flatTent_eq_sinc]
    linarith only [h₂, GaussianGapTests.one_sub_sinc_sq_le (Real.pi*(1/16)*x)]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) h₃

private theorem weighted_tent_le {w z x y : ℝ} (hw : |w| ≤ 1) (hz : |z| ≤ 1) :
    w * z * tent (1 / 16) ((x - y) / (2 * Real.pi)) ≤ 1 := by
  have ht : 0 ≤ tent (1/16) ((x-y)/(2*Real.pi)) := le_max_right _ _
  have ht' : tent (1/16) ((x-y)/(2*Real.pi)) ≤ 1 :=
    max_le (by linarith [abs_nonneg ((x-y)/(2*Real.pi))]) zero_le_one
  have hwz : w*z ≤ 1 := by
    have h := mul_le_mul hw hz (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at h
    exact (le_abs_self _).trans h
  exact (mul_le_of_le_one_left ht hwz).trans ht'

theorem marked_rank {T : ℝ} (ht : 2 ≤ T) (D : Finset ℕ)
    (hd : D ⊆ Finset.range (Ncount 0 (2 * T))) (w : ℕ → ℝ)
    (hw : ∀ i, |w i| ≤ 1)
    (hs : ∀ i ∈ Finset.range (Ncount 0 (2 * T)), w i ≠ 0 → i ∈ D)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (∫ x in a..b, ‖markedWave (Finset.range (Ncount 0 (2 * T)))
        (fun i => Real.log T * cutoffOrdinate (2 * T) i) w x‖ ^ 2) ≤
      512 * ((D.card:ℝ) + 2 * deletedPairCount (Ncount 0 (2 * T)) D
        (cutoffOrdinate (2 * T)) (1 / unfoldingScale (2 * T))) := by
  let y := cutoffOrdinate (2*T)
  let S := Finset.range (Ncount 0 (2*T))
  let v := fun i j : ℕ => if i < j ∧ y j - y i ≤ 1 / unfoldingScale (2*T) ∧
    (i ∈ D ∨ j ∈ D) then (1:ℝ) else 0
  let d := fun i j : ℕ => if i = j ∧ i ∈ D then (1:ℝ) else 0
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hl' : Real.log (2*T) ≤ 2*Real.log T := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) ht]
  have hle (i j : ℕ) (h : tent (1/16)
      ((Real.log T*y i-Real.log T*y j)/(2*Real.pi)) ≠ 0) :
      y j - y i ≤ 1 / unfoldingScale (2*T) := by
    have h₁ : |(Real.log T*y i-Real.log T*y j)/(2*Real.pi)| < 1/16 := by
      by_contra! h'
      exact h (max_eq_right (sub_nonpos.mpr h'))
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),
      div_lt_iff₀ (by positivity)] at h₁
    rw [le_div_iff₀ (scale_pos (by linarith : 1 < 2*T)),unfoldingScale,
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    rcases le_total (y j) (y i) with h'|h'
    · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h')
        (Real.log_nonneg (by linarith : 1 ≤ 2*T)),Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr h'),
      (abs_lt.mp h₁).1,Real.pi_pos]
  have hpair (i : ℕ) (hi : i ∈ S) (j : ℕ) (_ : j ∈ S) :
      w i * w j * tent (1/16) ((Real.log T*y i-Real.log T*y j)/(2*Real.pi)) ≤
        d i j + (v i j + v j i) := by
    have hn : 0 ≤ d i j + (v i j + v j i) := by unfold d v; split_ifs <;> norm_num
    by_cases hw₀ : w i = 0
    · rw [hw₀,zero_mul,zero_mul]
      exact hn
    have hi' := hs i hi hw₀
    by_cases h : tent (1/16) ((Real.log T*y i-Real.log T*y j)/(2*Real.pi)) = 0
    · rw [h,mul_zero]
      exact hn
    apply (weighted_tent_le (hw i) (hw j)).trans
    have hv (i j) : 0 ≤ v i j := by unfold v; split <;> norm_num
    have hd₀ : 0 ≤ d i j := by unfold d; split <;> norm_num
    rcases lt_trichotomy i j with hij|hij|hij
    · have he : v i j = 1 := if_pos ⟨hij,hle i j h,Or.inl hi'⟩
      linarith only [he,hd₀,hv j i]
    · have he : d i j = 1 := if_pos ⟨hij,hi'⟩
      linarith only [he,hv i j,hv j i]
    · have h' : tent (1/16) ((Real.log T*y j-Real.log T*y i)/(2*Real.pi)) ≠ 0 := by
        rw [← neg_sub (Real.log T*y i),neg_div,tent,abs_neg]
        exact h
      have he : v j i = 1 := if_pos ⟨hij,hle j i h',Or.inr hi'⟩
      linarith only [he,hd₀,hv i j]
  have hdiag : (∑ i ∈ S, ∑ j ∈ S, d i j) = D.card := by
    have hh (i : ℕ) (hi : i ∈ S) : (∑ j ∈ S, d i j) = if i ∈ D then 1 else 0 := by
      by_cases h : i ∈ D <;> simp [d,h,hi]
    rw [Finset.sum_congr rfl hh,← Finset.sum_filter,
      show S.filter (· ∈ D) = D by
        ext i
        rw [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨hd h,h⟩⟩]
    simp
  apply (marked_band ha hab hb S (fun i => Real.log T*y i) w).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 512)
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    hpair i hi j hj).trans_eq ?_
  simp only [Finset.sum_add_distrib,hdiag]
  rw [show (∑ i ∈ S, ∑ j ∈ S, v j i) = ∑ i ∈ S, ∑ j ∈ S, v i j from Finset.sum_comm,
    ← two_mul]
  rfl

/-- info: 'RiemannResearch.Analysis.AnnularPairs.marked_tent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marked_tent

/-- info: 'RiemannResearch.Analysis.AnnularPairs.marked_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marked_rank

end RiemannResearch.Analysis.AnnularPairs
