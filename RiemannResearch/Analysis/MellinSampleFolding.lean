import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.RH.RealZetaNonvanishing
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import RiemannResearch.RH.WeilExplicitFormula.RvM.CompletedZeta
import RiemannResearch.RH.WeilZeroSumConvergence
import Mathlib.Tactic.Linarith

/-!
# Folding the actual Weil sum onto the positive labelled ordinates

Source: *Mellin sampling at zeta ordinates*, page 5. We transport the
analytic multiplicities through conjugation and the sorted list, avoiding
any simplicity assumption.
-/
noncomputable section
open Filter Set Complex Zeta23
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.MellinSampleGaussian
open ActualZeroOrdinate ThreePrimeFirstGap AriasRodgersHeight

theorem zero_im_ne {z : ℂ} (hz : IsNontrivialZero z) : z.im ≠ 0 := by
  intro h
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [h]
  have hn := RH.riemannZeta_ofReal_ne_zero z.re hz.2.1 hz.2.2.ne
  rw [he] at hn
  exact hn hz.1

theorem nontrivial_conj {z : ℂ} (hz : IsNontrivialZero z) :
    IsNontrivialZero (conj z) ∧ zeroMult (conj z) = zeroMult z := by
  have h : z ≠ 1 := fun he => hz.2.2.ne (by rw [he]; rfl)
  refine ⟨⟨?_,hz.2⟩,?_⟩
  · rw [Zeta23.riemannZeta_conj h, hz.1, map_zero]
  · unfold zeroMult
    rw [analyticOrderAt_zeta_conj h]

theorem gamma_real (rh : RiemannHypothesis) {z : ℂ} (hz : IsNontrivialZero z) :
    gammaOf z = (z.im:ℂ) := by
  rw [gammaOf, div_eq_iff I_ne_zero]
  apply Complex.ext <;> simp [RH_implies_on_line rh hz]

def foldedCut (T : ℝ) : Finset ℂ :=
  open Classical in cutoff T ∪ (cutoff T).image (fun z => conj z)

theorem folded_mem {z : ℂ} {T : ℝ} :
    z ∈ foldedCut T ↔ IsNontrivialZero z ∧ |z.im| ≤ T := by
  classical
  rw [foldedCut, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h|⟨w,hw,rfl⟩)
    · obtain ⟨hz,hp,ht⟩ := mem_cutoff.mp h
      exact ⟨hz, by rwa [abs_of_pos hp]⟩
    · obtain ⟨hw,hp,ht⟩ := mem_cutoff.mp hw
      exact ⟨(nontrivial_conj hw).1, by rwa [conj_im, abs_neg, abs_of_pos hp]⟩
  · rintro ⟨hz,ht⟩
    rcases (zero_im_ne hz).lt_or_gt with hn|hp
    · right
      refine ⟨conj z, mem_cutoff.mpr ⟨(nontrivial_conj hz).1, ?_, ?_⟩, conj_conj z⟩
      · rw [conj_im]; exact neg_pos.mpr hn
      · rw [conj_im]; exact (neg_le_abs z.im).trans ht
    · exact Or.inl (mem_cutoff.mpr ⟨hz,hp,(le_abs_self _).trans ht⟩)


theorem folded_finite (T : ℝ) (F : ℂ → ℂ) :
    (∑ z ∈ foldedCut T, (zeroMult z : ℂ) * F z) =
      ActualZeroOrdinate.sum T (fun z => F z + F (conj z)) := by
  classical
  have hdis : Disjoint (cutoff T) ((cutoff T).image (fun z => conj z)) := by
    rw [Finset.disjoint_left]
    intro z h hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have hh := (mem_cutoff.mp h).2.1
    rw [conj_im] at hh
    linarith [(mem_cutoff.mp hw).2.1]
  rw [foldedCut, Finset.sum_union hdis, Finset.sum_image (by
    intro x _ y _ h; simpa using congrArg (fun z : ℂ => conj z) h), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [(nontrivial_conj (mem_cutoff.mp hz).1).2, mul_add]

theorem folded_limit (F : ℂ → ℂ)
    (hF : Summable (fun z : zetaZeroConfig.carrier => (zeroMult z : ℂ) * F z)) :
    Tendsto (fun T => ActualZeroOrdinate.sum T (fun z => F z + F (conj z))) atTop
      (𝓝 (∑' z : zetaZeroConfig.carrier, (zeroMult z : ℂ) * F z)) := by
  classical
  let s (T : ℝ) := (foldedCut T).subtype (· ∈ zetaZeroConfig.carrier)
  have hm : Monotone s := by
    intro T U h z hz
    simp only [s,Finset.mem_subtype,folded_mem] at hz ⊢
    exact ⟨hz.1,hz.2.trans h⟩
  have ht : Tendsto s atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hm ?_
    intro b
    refine ⟨∑ z ∈ b, |(z:ℂ).im|, ?_⟩
    intro z hz
    simp only [s,Finset.mem_subtype,folded_mem]
    exact ⟨z.property, Finset.single_le_sum (f := fun z : zetaZeroConfig.carrier =>
      |(z:ℂ).im|) (fun _ _ => abs_nonneg _) hz⟩
  have hx : Tendsto (fun b : Finset zetaZeroConfig.carrier =>
      ∑ z ∈ b, (zeroMult z : ℂ) * F z) atTop
      (𝓝 (∑' z : zetaZeroConfig.carrier, (zeroMult z : ℂ) * F z)) := hF.hasSum
  refine (hx.comp ht).congr fun T => ?_
  have he := Finset.sum_subtype_eq_sum_filter (s := foldedCut T)
    (p := (· ∈ zetaZeroConfig.carrier)) (fun z : ℂ => (zeroMult z : ℂ) * F z)
  have he' : (foldedCut T).filter (· ∈ zetaZeroConfig.carrier) = foldedCut T :=
    Finset.filter_true_of_mem (fun _ h => (folded_mem.mp h).1)
  rw [he', folded_finite T F] at he
  exact he

theorem folded_zeros (rh : RiemannHypothesis) (k : ℝ → ℂ)
    (hk : SmoothSuperexponentialDecay k) :
    Tendsto (fun T => ∑ j ∈ Finset.range (Ncount 0 T),
      (paperFT k (ordinate j) + paperFT k (-(ordinate j : ℂ)))) atTop
      (𝓝 (∑' z : zetaZeroConfig.carrier, (zeroMult z : ℂ) * paperFT k (gammaOf z))) := by
  refine (folded_limit (fun z => paperFT k (gammaOf z))
    (RH.WeilExplicitFormula.summable_actual_zero_terms hk)).congr fun T => ?_
  let g (t : ℝ) := paperFT k t + paperFT k (-(t:ℂ))
  calc
    _ = ∑ c : Copies T, g (copyOrdinate T c) := by
      rw [sum_eq_copies]
      apply Finset.sum_congr rfl
      intro c _
      have hz := (mem_cutoff.mp c.1.property).1
      rw [gamma_real rh hz, gamma_real rh (nontrivial_conj hz).1, conj_im, ofReal_neg]
      rfl
    _ = _ := by
      rw [← cutoffOrdinate_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ordinate_eq_cutoff (Finset.mem_range.mp hj)]

end RiemannResearch.Analysis.MellinSampleGaussian
