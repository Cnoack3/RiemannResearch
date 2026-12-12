/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OrdinateDifferenceDetector
import RiemannResearch.Analysis.ActualZeroInghamHorizontalEnergy
import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.RH.HorizontalEnergyCriterion
import RiemannResearch.RH.RiemannHypothesisStrip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact prediction cost for ordinate observables

The predictor can be chosen separately at each height after seeing
the entire data set. Its two arguments are ordinates only. Thus the
bound includes predictors made from last-passage features at the
two ordinates, with arbitrary postprocessing. A statistic using the
horizontal marks themselves is outside this restriction.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate.OrdinateAverager

variable {T : ℝ}

/-- Simultaneous reflection preserves the joint, multiplicity-weighted law. -/
theorem pair_reflect_both (K : OrdinateAverager T) (f : ℂ → ℂ → ℝ) :
    K.pair (fun ρ σ => f (reflect ρ) (reflect σ)) = K.pair f := by
  calc
    _ = K.pair (fun ρ σ => f (reflect ρ) σ) := K.pair_reflection (fun ρ σ => f (reflect ρ) σ)
    _ = K.pair (fun ρ σ => f (reflect σ) ρ) := (K.pair_swap (fun ρ σ => f (reflect ρ) σ)).symm
    _ = K.pair (fun ρ σ => f σ ρ) := K.pair_reflection (fun ρ σ => f σ ρ)
    _ = K.pair f := K.pair_swap f

/-- Total squared prediction loss for the real-part difference. -/
def predictionLoss (K : OrdinateAverager T) (G : ℝ → ℝ → ℝ) : ℝ :=
  K.pair (fun ρ σ => ((ρ.re - σ.re) - G ρ.im σ.im)^2)

/-- Pythagoras with the entire nonnegative excess term retained. -/
theorem predictionLoss_eq (K : OrdinateAverager T) (G : ℝ → ℝ → ℝ) :
    K.predictionLoss G = 2 * horizontalEnergy T + K.pair (fun ρ σ => (G ρ.im σ.im)^2) := by
  let f := fun ρ σ : ℂ => ((ρ.re - σ.re) - G ρ.im σ.im)^2
  let F := fun ρ σ : ℂ => (ρ.re - σ.re)^2 + (G ρ.im σ.im)^2
  have h : (fun ρ σ => f ρ σ + f (reflect ρ) (reflect σ)) =
      (fun ρ σ => F ρ σ + F ρ σ) := by
    funext ρ σ
    simp only [f,F,reflect_im,reflect_re]
    ring
  have he := congrArg K.pair h
  rw [K.pair_add f (fun ρ σ => f (reflect ρ) (reflect σ)),K.pair_reflect_both,
    K.pair_add F F] at he
  have hf : K.pair f = K.pair F := by linarith only [he]
  exact hf.trans ((K.pair_add (fun ρ σ => (ρ.re - σ.re)^2)
    (fun ρ σ => (G ρ.im σ.im)^2)).trans (congrArg (fun x => x + K.pair
      (fun ρ σ => (G ρ.im σ.im)^2)) K.pair_horizontal_square))

/-- The optimum is attained by the zero predictor, at every cutoff. -/
theorem predictionLoss_min (K : OrdinateAverager T) :
    K.predictionLoss (fun _ _ => 0) = 2 * horizontalEnergy T ∧
      ∀ G : ℝ → ℝ → ℝ, 2 * horizontalEnergy T ≤ K.predictionLoss G := by
  constructor
  · simpa only [predictionLoss,sub_zero] using K.pair_horizontal_square
  · intro G
    rw [K.predictionLoss_eq]
    apply le_add_of_nonneg_right
    exact realSum_nonneg T _ fun ρ _ => realSum_nonneg T _ fun σ _ =>
      mul_nonneg (K.nonneg _ _) (sq_nonneg _)

/-- Even an adaptive predictor and an adaptive averaging kernel cannot
improve the absolute criterion. -/
theorem predictionLoss_small_iff_RH {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
      ∃ (K : OrdinateAverager (t j)) (G : ℝ → ℝ → ℝ), K.predictionLoss G < ε) ↔
        RiemannHypothesis := by
  constructor
  · intro h
    apply RH.riemannHypothesis_iff_cofinal_horizontalEnergy_small.mpr
    intro ε hε B
    obtain ⟨j,⟨K,G,hg⟩,hj⟩ := ((h (2 * ε) (by linarith)).and_eventually
      (ht.eventually_ge_atTop B)).exists
    refine ⟨t j,hj,?_⟩
    linarith only [hg,K.predictionLoss_min.2 G]
  · intro hRH ε hε
    apply Eventually.frequently
    apply Eventually.of_forall
    intro j
    let K := sameHeight (t j)
    refine ⟨K,fun _ _ => 0,?_⟩
    have he : horizontalEnergy (t j) = 0 := (horizontalEnergy_eq_zero_iff _).mpr (by
      intro ρ hρ
      have hz := (mem_cutoff.mp hρ).1
      exact RH.riemannHypothesis_iff_strip_zeros_on_line.mp hRH ρ hz.1 hz.2.1 hz.2.2)
    rw [K.predictionLoss_min.1,he,mul_zero]
    exact hε

/-- The optimized normalized risk satisfies the Ingham bound
unconditionally and uniformly over the choice of averaging kernel. -/
theorem predictionLoss_ingham {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ K : OrdinateAverager T,
      K.predictionLoss (fun _ _ => 0) / (T * horizontalLogRate T) ≤
        9 / (4 * Real.pi) + ε := by
  filter_upwards [eventually_horizontalEnergy_ratio_le_ingham (half_pos hε)] with T ht K
  rw [K.predictionLoss_min.1,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  field_simp [Real.pi_ne_zero]
  ring

#print axioms predictionLoss_eq
#print axioms predictionLoss_small_iff_RH
#print axioms predictionLoss_ingham

end RiemannResearch.Analysis.ActualZeroOrdinate.OrdinateAverager
