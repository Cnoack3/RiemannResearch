import RiemannResearch.Analysis.PrimeWindowCollisionStrip
import RiemannResearch.Analysis.OrdinateNeighborhoodMoments

/-!
# Horizontal localization from a single cubic row moment

Hölder's inequality bounds the normalized ties incident to a fraction p
of occurrence labels by twice the cubic row norm times p^(2/3). One Selberg
density slope a therefore gives strip exponent 2a/3. Conrey–Baluyot and the
unshifted Selberg fourth moment give every fixed exponent below 16/21.
The global density and the Selberg approximation are explicit analytic premises.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs
open OrdinateCollisionCertificate MontgomeryPositiveGap

/-- The normalized third moment of the actual Cauchy rows. -/
def CubicMicroscopicRowBound : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ T : ℝ in atTop,
    (∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ * (rowMass Finset.univ (gapWeight T) i)^3) ≤ R

/-- Finite Hölder bound for all ties with at least one deleted endpoint. -/
theorem normalized_tie_deletion_le_cubic (T : ℝ) (s : Finset (Copies T)) {p R : ℝ}
    (hp : ((Finset.univ \ s).card : ℝ) / (Ncount 0 T : ℝ) ≤ p)
    (hR : (∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ *
      (rowMass Finset.univ (gapWeight T) i)^3) ≤ R) :
    |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) - normalizedTiesOn T s| ≤
      2 * p^(2/3 : ℝ) * R^(1/3 : ℝ) := by
  classical
  let E := Finset.univ \ s
  let m := (Ncount 0 T : ℝ)⁻¹
  have hm : 0 ≤ m := by positivity
  have hE : Finset.univ \ E = s := by ext i; simp [E]
  have hpos (e : Copies T × Copies T) : 0 ≤ tieWeight T e := by
    unfold tieWeight
    split_ifs <;> positivity
  have hdom (e : Copies T × Copies T) : tieWeight T e ≤ m * gapWeight T e.1 e.2 := by
    by_cases he : e.1 ≠ e.2 ∧ copyOrdinate T e.1 = copyOrdinate T e.2
    · have hz : e.1.1.1.im = e.2.1.1.im := he.2
      simp [tieWeight, he, gapWeight, hz, m]
    · simpa [tieWeight, he] using mul_nonneg hm (gapWeight_nonneg T e.1 e.2)
  have hdel := signed_deletion_identity Finset.univ E (Finset.subset_univ _) (tieWeight T)
  rw [hE] at hdel
  rw [← normalizedTiesOn_univ, normalizedTiesOn, normalizedTiesOn, hdel,
    abs_of_nonneg (Finset.sum_nonneg (fun e _ => hpos e))]
  have hw : (∑ _i ∈ E, m) ≤ p := by simpa [E, m, div_eq_mul_inv] using hp
  have hrr (u : ℝ) : u^(3 : ℝ) = u^3 := Real.rpow_natCast u 3
  have hrows : (∑ i : Copies T, m * rowMass Finset.univ (gapWeight T) i ^ (3 : ℝ)) ≤ R := by
    simpa only [m, hrr] using hR
  apply (Finset.sum_le_sum (fun e _ => hdom e)).trans
  have H := incident_mass_le Finset.univ E (Finset.subset_univ _) (gapWeight T)
    (gapWeight_nonneg T) (gapWeight_symm T) hm (by norm_num : (1 : ℝ) ≤ 3) hw hrows
  rw [show 1-(3 : ℝ)⁻¹ = 2/3 by norm_num, show (3 : ℝ)⁻¹ = 1/3 by norm_num] at H
  exact H

private theorem strip_deletion_of_fraction {a K : ℝ} (hd : UniformSelbergDensity a)
    (hK : 0 ≤ K) (hdel : ∀ᶠ T : ℝ in atTop, ∀ (s : Finset (Copies T)) (p : ℝ),
      ((Finset.univ \ s).card : ℝ) / (Ncount 0 T : ℝ) ≤ p →
      |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) - normalizedTiesOn T s| ≤
        2 * p^(2/3 : ℝ) * K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
        normalizedTiesOn T (centralStrip T x)| ≤ B * Real.exp (-((2*a/3)*x)) := by
  obtain ⟨C, hC, hD⟩ := eventually_normalized_strictTail_of_uniformSelberg a hd
  let B := 2*C^(2/3 : ℝ)*K
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  filter_upwards [hD, hdel, eventually_gt_atTop (1 : ℝ)] with T hdT hdelT ht x hx
  let L := Real.log T
  let d := x/L
  have hL : 0 < L := Real.log_pos ht
  have hxid : L*d = x := by dsimp only [d]; field_simp
  have hd0 : 0 ≤ d := div_nonneg hx hL.le
  have hp : strictTail T d / (Ncount 0 T : ℝ) ≤ C*Real.exp (-(a*x)) := by
    by_cases hh : d ≤ 1/2
    · have H := hdT d ⟨hd0, hh⟩
      have harg : -(a * Real.log T)*d = -(a*x) := by
        rw [← hxid]
        dsimp only [L]
        ring
      simpa only [harg] using H
    · have hz : strictTail T d = 0 := by
        unfold strictTail FiniteStrictTail.tail
        apply Finset.sum_eq_zero
        intro i _
        have hdisp : copyDisplacement T i < 1/2 := displacement_lt_half i.1.2
        simp [not_lt_of_ge (hdisp.le.trans (le_of_not_ge hh))]
      rw [hz, zero_div]
      exact mul_nonneg hC (Real.exp_pos _).le
  have hcard := horizontal_strip_outside_card ht d
  change ((Finset.univ \ centralStrip T (L*d)).card : ℝ) = strictTail T d at hcard
  rw [hxid] at hcard
  have hbad : ((Finset.univ \ centralStrip T x).card : ℝ) / (Ncount 0 T : ℝ) ≤ C*Real.exp (-(a*x)) := by
    rwa [hcard]
  apply (hdelT (centralStrip T x) _ hbad).trans_eq
  rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
  rw [show -(a*x)*(2/3) = -((2*a/3)*x) by ring]
  dsimp only [B]
  ring

/-- Transfer a strict horizontal density slope to the normalized excess
uniformly in the scaled width. The only row estimate used is cubic. -/
theorem eventually_ties_outside_strip_le_cubic {a : ℝ} (hd : UniformSelbergDensity a)
    (hr : CubicMicroscopicRowBound) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
        normalizedTiesOn T (centralStrip T x)| ≤ B * Real.exp (-((2*a/3)*x)) := by
  obtain ⟨R,hR,hrow⟩ := hr
  apply strip_deletion_of_fraction hd (Real.rpow_nonneg hR (1/3 : ℝ))
  filter_upwards [hrow] with T hT s p hp
  exact normalized_tie_deletion_le_cubic T s hp hT

/-- Every exponent below 16/21 follows from Conrey–Baluyot and the single
Selberg fourth approximation moment, via same-height multiplicity. -/
theorem eventually_ties_outside_strip_le_selberg_cubic (hd : ConreyBaluyotDensityHypothesis)
    (hs : UnshiftedSelbergFourthMoment) {c : ℝ} (hc : 0 < c) (hc' : c < 16/21) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
        normalizedTiesOn T (centralStrip T x)| ≤ B * Real.exp (-(c*x)) := by
  let a := 3*c/2
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha' : a < 8/7 := by dsimp only [a]; linarith only [hc']
  obtain ⟨C,hC,hm⟩ := eventually_ordinateMultiplicity_cube_of_selberg hs
  have H := strip_deletion_of_fraction (hd a ha ha') (Real.rpow_nonneg hC (1/3 : ℝ)) (by
    filter_upwards [hm] with T hmT s p hp
    apply (tie_deletion_le_multiplicity_cube T s).trans
    have hp0 : 0 ≤ p := le_trans (by positivity) hp
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hp (by norm_num)) (by norm_num))
      (Real.rpow_le_rpow (by positivity) hmT (by norm_num))
      (Real.rpow_nonneg (by positivity) _) (by positivity))
  rwa [show 2*a/3 = c by dsimp only [a]; ring] at H

/-- Under these two moment and density inputs, for any scaled width tending to
infinity the remaining ES1 question is exactly the mass of ties inside it. -/
theorem collision_density_iff_central_strip_of_selberg_cubic
    (hd : ConreyBaluyotDensityHypothesis) (hs : UnshiftedSelbergFourthMoment)
    {x : ℝ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) ↔ Tendsto (fun T => normalizedTiesOn T (centralStrip T (x T))) atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := eventually_ties_outside_strip_le_selberg_cubic hd hs
    (c := 1/2) (by norm_num) (by norm_num)
  have hscaled : Tendsto (fun T : ℝ => (1/2 : ℝ)*x T) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [hx.eventually_ge_atTop (2*b)] with T ht
    linarith only [ht]
  have hzero : Tendsto (fun T : ℝ => B*Real.exp (-((1/2 : ℝ)*x T))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscaled)).const_mul B
  have hdiff : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ) /
      (Ncount 0 T : ℝ) - normalizedTiesOn T (centralStrip T (x T))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hzero
    filter_upwards [hB, hx.eventually_ge_atTop 0] with T hb ht
    simpa only [Real.norm_eq_abs] using hb (x T) ht
  constructor
  · intro h
    simpa using h.sub hdiff
  · intro h
    simpa using hdiff.add h

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.eventually_ties_outside_strip_le_selberg_cubic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_ties_outside_strip_le_selberg_cubic

end RiemannResearch.Analysis.PrimeCountingWindow
