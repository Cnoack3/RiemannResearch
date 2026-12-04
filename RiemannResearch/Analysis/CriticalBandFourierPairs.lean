/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CentralStripWindowCrowding
import RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs
import Mathlib.Data.Set.Finite.Basic

/-!
# From a complex Fourier pair test to distinct critical-band ordinates

Lamzouri, arXiv:2611.14486, Lemmas 2.1, 2.3 and Proposition 3.2,
supplies the setting for the exponential envelope and sparse deletion.
The test below keeps the Cauchy factor and uses the actual zero occurrences.
With horizontal multiplicity density one, the complex and projected terms
agree exactly on simple critical pairs. Sparse deletion then transfers
the full complex test limit to a single representative at each retained
height. Both the test envelope and the complex limit are explicit inputs.
-/
noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.CriticalBandFourierPairs
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs PrimeCountingWindow

/-- Count-normalized analytic gap test, including the corrected BGSTB Cauchy weight. -/
def gapTerm (T : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (Complex.I * z * (Real.log T : ℂ) / (2 * Real.pi)) *
    (4 / (4 - z ^ 2)) / (Ncount 0 T : ℂ)

def complexTerm (T : ℝ) (f : ℂ → ℂ) (p : Copies T × Copies T) : ℂ :=
  gapTerm T f (p.1.1.1 - p.2.1.1)

def ordinateTerm (T : ℝ) (f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  gapTerm T f (Complex.I * ((p.1-p.2 : ℝ) : ℂ))

def projectedTerm (T : ℝ) (f : ℂ → ℂ) (p : Copies T × Copies T) : ℂ :=
  ordinateTerm T f (copyOrdinate T p.1, copyOrdinate T p.2)

/-- For a test of Fourier radius θ the input is pointwise on the actual pairs.
The functions being bounded already contain their occurrence-count denominator. -/
def FourierEnvelope (θ : ℝ) (K : (T : ℝ) → Copies T × Copies T → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ p : Copies T × Copies T, ‖K T p‖ ≤
    A * (((Ncount 0 T : ℝ)⁻¹ * gapWeight T p.1 p.2) *
        Real.exp (θ * (mark T p.1 + mark T p.2)))

private theorem agree_on_critical {T : ℝ} (f : ℂ → ℂ) {i j : Copies T}
    (hi : i ∈ simpleCriticalCopies T) (hj : j ∈ simpleCriticalCopies T) :
    complexTerm T f (i,j) = projectedTerm T f (i,j) := by
  have hi' : i.1.1.re = 1/2 := (Finset.mem_filter.mp hi).2.1
  have hj' : j.1.1.re = 1/2 := (Finset.mem_filter.mp hj).2.1
  apply congrArg (gapTerm T f)
  apply Complex.ext <;> simp [copyOrdinate, hi', hj', Complex.mul_re, Complex.mul_im]

private theorem sparse_deletion {θ : ℝ} (hθ : 0 < θ) (hmax : θ < 4 / 7)
    (hd : ConreyBaluyotDensityHypothesis) (hr : FujiiMicroscopicRowMoments)
    (K : (T : ℝ) → Copies T × Copies T → ℂ) (hK : FourierEnvelope θ K)
    (G : (T : ℝ) → Finset (Copies T))
    (hG : Tendsto (fun T : ℝ => (((Finset.univ : Finset (Copies T)) \ G T).card : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (∑ e ∈ (Finset.univ : Finset (Copies T)) ×ˢ Finset.univ, K T e) -
      ∑ e ∈ G T ×ˢ G T, K T e) atTop (𝓝 0) := by
  obtain ⟨A, hA, he⟩ := hK
  let κ := (1 - 7*θ/4)/2
  have hk : 0 < κ := by dsimp [κ]; linarith
  have hk' : κ < 1-7*θ/4 := by dsimp [κ]; linarith
  obtain ⟨B, _, hB⟩ := eventually_signed_deletion_le hd hr hθ hk.le hk' hA
  have hlim : Tendsto (fun T : ℝ => B *
      ((((Finset.univ : Finset (Copies T)) \ G T).card : ℝ) / (Ncount 0 T : ℝ)) ^ κ)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using (hG.rpow_const_nhds_zero hk).const_mul B
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hB, he] with T hb he
  have hh := hb (Finset.univ \ G T) (K T) (fun p _ => he p)
  have heq : Finset.univ \ (Finset.univ \ G T) = G T := by ext i; simp
  simpa only [heq] using hh

private theorem omitted_fraction (G : (T : ℝ) → Finset (Copies T))
    (hG : Tendsto (fun T : ℝ => ((G T).card : ℝ)/(Ncount 0 T : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => (((Finset.univ : Finset (Copies T)) \ G T).card : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => 1 - ((G T).card : ℝ)/(Ncount 0 T : ℝ))
      atTop (𝓝 0) := by simpa only [sub_self] using (tendsto_const_nhds (x := 1)).sub hG
  refine hlim.congr' ?_
  filter_upwards [eventually_count_pos] with T hN
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (G T))
  rw [Finset.card_univ, card_copies] at hc
  have hreal : ((((Finset.univ : Finset (Copies T)) \ G T).card : ℝ) + (G T).card)
      = (Ncount 0 T : ℝ) := by exact_mod_cast hc
  field_simp [hn]
  linarith

/-- Under HMH the full complex contour sum and the projected sum on any
retained set of occurrence density one agree up to o(1).
There is no Taylor-error premise and no pair-correlation-limit premise. -/
theorem complex_sub_projected_tendsto_of_hmh {θ : ℝ} (hθ : 0 < θ) (hmax : θ < 4 / 7)
    (hD : ConreyBaluyotDensityHypothesis) (hRows : FujiiMicroscopicRowMoments)
    (hHMH : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (f : ℂ → ℂ) (hc : FourierEnvelope θ (fun T => complexTerm T f))
    (ho : FourierEnvelope θ (fun T => projectedTerm T f))
    (G : (T : ℝ) → Finset (Copies T))
    (hG : Tendsto (fun T : ℝ => ((G T).card : ℝ)/(Ncount 0 T : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun T : ℝ =>
      (∑ e ∈ (Finset.univ : Finset (Copies T)) ×ˢ Finset.univ, complexTerm T f e) -
      ∑ e ∈ G T ×ˢ G T, projectedTerm T f e) atTop (𝓝 0) := by
  have hden := simpleCritical_density_one_of_hmh hHMH
  have hsmall := omitted_fraction simpleCriticalCopies hden
  have h₁ := sparse_deletion hθ hmax hD hRows _ hc simpleCriticalCopies hsmall
  have h₂ := sparse_deletion hθ hmax hD hRows _ ho simpleCriticalCopies hsmall
  have h₃ := sparse_deletion hθ hmax hD hRows _ ho G (omitted_fraction G hG)
  have hlim := (h₁.sub h₂).add h₃
  simp only [sub_zero, add_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun T => ?_)
  have heq : (∑ e ∈ simpleCriticalCopies T ×ˢ simpleCriticalCopies T, complexTerm T f e) =
      ∑ e ∈ simpleCriticalCopies T ×ˢ simpleCriticalCopies T, projectedTerm T f e := by
    apply Finset.sum_congr rfl
    intro e he
    exact agree_on_critical f (Finset.mem_product.mp he).1 (Finset.mem_product.mp he).2
  dsimp only
  rw [heq]
  abel

/-- A projected statistic sums once per retained ordinate when the chosen
occurrence representatives have distinct heights. It includes the self-pairs,
as does the input complex trace. -/
theorem retained_sum_eq_height_sum {T : ℝ} (f : ℂ → ℂ) (G : Finset (Copies T))
    (hG : Set.InjOn (copyOrdinate T) G) :
    (∑ e ∈ G ×ˢ G, projectedTerm T f e) =
      ∑ e ∈ G.image (copyOrdinate T) ×ˢ G.image (copyOrdinate T), ordinateTerm T f e := by
  rw [Finset.sum_product, Finset.sum_product]
  symm
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image]
    · rfl
    · exact fun j hj k hk h => hG hj hk h
  · exact fun i hi j hj h => hG hi hj h

/-- Transfer a supplied restricted complex limit to an ordinary distinct-height
sum. The representative set can vary with the height cutoff. -/
theorem distinct_height_limit_of_hmh {θ : ℝ} (hθ : 0 < θ) (hmax : θ < 4 / 7)
    (hD : ConreyBaluyotDensityHypothesis) (hRows : FujiiMicroscopicRowMoments)
    (hHMH : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (f : ℂ → ℂ) (hc : FourierEnvelope θ (fun T => complexTerm T f))
    (ho : FourierEnvelope θ (fun T => projectedTerm T f))
    (G : (T : ℝ) → Finset (Copies T))
    (hG : Tendsto (fun T : ℝ => ((G T).card : ℝ)/(Ncount 0 T : ℝ)) atTop (𝓝 1))
    (hinj : ∀ᶠ T : ℝ in atTop, Set.InjOn (copyOrdinate T) (G T)) {z : ℂ}
    (hz : Tendsto (fun T : ℝ => ∑ e ∈ (Finset.univ : Finset (Copies T)) ×ˢ Finset.univ,
      complexTerm T f e) atTop (𝓝 z)) :
    Tendsto (fun T : ℝ => ∑ e ∈ (G T).image (copyOrdinate T) ×ˢ (G T).image (copyOrdinate T),
        ordinateTerm T f e) atTop (𝓝 z) := by
  have h := hz.sub (complex_sub_projected_tendsto_of_hmh hθ hmax hD hRows hHMH f hc ho G hG)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hinj] with T ht
  rw [sub_sub_cancel, retained_sum_eq_height_sum f (G T) ht]

private theorem simpleCritical_ordinate_injOn (T : ℝ) :
    Set.InjOn (copyOrdinate T) (simpleCriticalCopies T) := by
  rintro ⟨ρ, a⟩ ha ⟨σ, b⟩ hb hab
  have hr := (Finset.mem_filter.mp ha).2
  have hs := (Finset.mem_filter.mp hb).2
  have he : ρ = σ := Subtype.ext (Complex.ext (hr.1.trans hs.1.symm) hab)
  subst σ
  have hm : zeroMult ρ.1 = 1 := hr.2
  have hab' : a = b := by
    apply Fin.ext
    have ha' := a.isLt
    have hb' := b.isLt
    omega
  subst b
  rfl

/-- Any eventually nonnegative strip captures density one of distinct ordinates
under HMH, even when the strip collapses to the critical line. -/
theorem central_strip_height_density_of_hmh (width : ℝ → ℝ)
    (hw : ∀ᶠ T : ℝ in atTop, 0 ≤ width T)
    (hHMH : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (((centralStrip T (width T)).image (copyOrdinate T)).card : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  have hden := simpleCritical_density_one_of_hmh hHMH
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hden tendsto_const_nhds
  · filter_upwards [hw] with T ht
    have hs : simpleCriticalCopies T ⊆ centralStrip T (width T) := by
      intro i hi
      have hline : i.1.1.re = 1/2 := (Finset.mem_filter.mp hi).2.1
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by
        change Real.log T * |i.1.1.re - 1/2| ≤ width T
        simpa [hline] using ht⟩
    have hle := Finset.card_le_card (Finset.image_subset_image (f := copyOrdinate T) hs)
    rw [Finset.card_image_of_injOn (simpleCritical_ordinate_injOn T)] at hle
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
  · filter_upwards [eventually_count_pos] with T hN
    apply (div_le_one (Nat.cast_pos.mpr hN)).mpr
    rw [← card_copies]
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_le_univ (centralStrip T (width T))))

/-- The retained height set is literally the image of the horizontal strip.
Its scaled half-width is arbitrary and may be zero. Under HMH every simple
critical label is retained, which forces unit density of the distinct heights.
All pairs, including each retained self-pair once, enter the conclusion. -/
theorem distinct_central_strip_limit_of_hmh {θ : ℝ} (hθ : 0 < θ) (hmax : θ < 4 / 7)
    (hD : ConreyBaluyotDensityHypothesis) (hRows : FujiiMicroscopicRowMoments)
    (hHMH : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (f : ℂ → ℂ) (hc : FourierEnvelope θ (fun T => complexTerm T f))
    (ho : FourierEnvelope θ (fun T => projectedTerm T f))
    (width : ℝ → ℝ) (hw : ∀ᶠ T : ℝ in atTop, 0 ≤ width T) {z : ℂ}
    (hz : Tendsto (fun T : ℝ => ∑ e ∈ (Finset.univ : Finset (Copies T)) ×ˢ Finset.univ,
      complexTerm T f e) atTop (𝓝 z)) :
    Tendsto (fun T : ℝ =>
      let H := (centralStrip T (width T)).image (copyOrdinate T)
      ∑ e ∈ H ×ˢ H, ordinateTerm T f e) atTop (𝓝 z) := by
  let H := fun T : ℝ => (centralStrip T (width T)).image (copyOrdinate T)
  have hex (T : ℝ) : ∃ G : Finset (Copies T),
      Set.InjOn (copyOrdinate T) G ∧ G.image (copyOrdinate T) = H T := by
    have hsur : Set.SurjOn (copyOrdinate T) (centralStrip T (width T)) (H T) := by
      intro y hy
      exact Finset.mem_image.mp hy
    obtain ⟨G, _, hi, he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsur
    exact ⟨G,hi,he⟩
  choose G hinj himg using hex
  have hcard : Tendsto (fun T : ℝ => ((G T).card : ℝ)/(Ncount 0 T : ℝ)) atTop (𝓝 1) :=
    (central_strip_height_density_of_hmh width hw hHMH).congr'
      (Eventually.of_forall fun T => by
        change ((H T).card : ℝ) / _ = _
        rw [← himg T, Finset.card_image_of_injOn (hinj T)])
  have hlim := distinct_height_limit_of_hmh hθ hmax hD hRows hHMH f hc ho G hcard
    (Eventually.of_forall hinj) hz
  exact hlim.congr' (Eventually.of_forall fun T => by dsimp only; rw [himg T])

/-- Removing the equal-height terms from a distinct-height test subtracts one
copy of f(0) per occupied height, with the original occurrence denominator. -/
theorem height_factorial_split (T : ℝ) (f : ℂ → ℂ) (H : Finset ℝ) :
    (∑ e ∈ H ×ˢ H, if e.1 = e.2 then 0 else ordinateTerm T f e) =
      (∑ e ∈ H ×ˢ H, ordinateTerm T f e) - (H.card : ℂ) / (Ncount 0 T : ℂ) * f 0 := by
  have hself (v : ℝ) : ordinateTerm T f (v,v) = f 0 / (Ncount 0 T : ℂ) := by
    norm_num [ordinateTerm, gapTerm]
  apply eq_sub_of_add_eq
  rw [Finset.sum_product, Finset.sum_product]
  have hconst : (H.card : ℂ) / (Ncount 0 T : ℂ) * f 0 =
      ∑ _i ∈ H, f 0 / (Ncount 0 T : ℂ) := by
    simp [nsmul_eq_mul]
    ring
  rw [hconst, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hdiag : (∑ j ∈ H, if i = j then ordinateTerm T f (i,j) else 0) =
      f 0 / (Ncount 0 T : ℂ) := by
    simpa [hi] using hself i
  rw [← hdiag, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The off-diagonal statistic on distinct retained heights has limit z−f(0)
when the full inclusive complex contour test has limit z. -/
theorem distinct_central_strip_factorial_limit_of_hmh {θ : ℝ} (hθ : 0 < θ) (hmax : θ < 4 / 7)
    (hD : ConreyBaluyotDensityHypothesis) (hRows : FujiiMicroscopicRowMoments)
    (hHMH : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0))
    (f : ℂ → ℂ) (hc : FourierEnvelope θ (fun T => complexTerm T f))
    (ho : FourierEnvelope θ (fun T => projectedTerm T f))
    (width : ℝ → ℝ) (hw : ∀ᶠ T : ℝ in atTop, 0 ≤ width T) {z : ℂ}
    (hz : Tendsto (fun T : ℝ => ∑ e ∈ (Finset.univ : Finset (Copies T)) ×ˢ Finset.univ,
      complexTerm T f e) atTop (𝓝 z)) :
    Tendsto (fun T : ℝ =>
      let H := (centralStrip T (width T)).image (copyOrdinate T)
      ∑ e ∈ H ×ˢ H, if e.1 = e.2 then 0 else ordinateTerm T f e) atTop (𝓝 (z-f 0)) := by
  let H := fun T : ℝ => (centralStrip T (width T)).image (copyOrdinate T)
  have hfull := distinct_central_strip_limit_of_hmh hθ hmax hD hRows hHMH f hc ho width hw hz
  have hd := central_strip_height_density_of_hmh width hw hHMH
  have hd' : Tendsto (fun T : ℝ => ((H T).card : ℂ)/(Ncount 0 T : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def, H] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hd
  have hlim := hfull.sub (hd'.mul_const (f 0))
  rw [one_mul] at hlim
  exact hlim.congr' (Eventually.of_forall fun T => (height_factorial_split T f (H T)).symm)

/-- info: 'RiemannResearch.Analysis.CriticalBandFourierPairs.complex_sub_projected_tendsto_of_hmh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complex_sub_projected_tendsto_of_hmh

/-- info: 'RiemannResearch.Analysis.CriticalBandFourierPairs.distinct_height_limit_of_hmh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_height_limit_of_hmh

/-- info: 'RiemannResearch.Analysis.CriticalBandFourierPairs.distinct_central_strip_limit_of_hmh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_central_strip_limit_of_hmh

/-- info: 'RiemannResearch.Analysis.CriticalBandFourierPairs.distinct_central_strip_factorial_limit_of_hmh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_central_strip_factorial_limit_of_hmh

end RiemannResearch.Analysis.CriticalBandFourierPairs
