import RiemannResearch.Analysis.PrimeGramContour

/-!
# The unclipped signed detector on counting scales

Section 4 of `PRIME_ORDINATE_GRAM_CURVATURE.md` compares the strict dyadic
pair count with the prime hole. The half-pair spacing of the integer count
also bounds the magnitude of the actual signed detector from below.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace MontgomeryPositiveGap DyadicAnchoredSinePairs

/-- The normalized count minus the two unclipped signed terms has a universal limit. -/
theorem count_sub_unclipped_tendsto {q : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T)
    (hf : ∀ᶠ T in atTop, δ ≤ mass (block T) * (q T)^3) :
    Tendsto (fun T ↦ forwardMean T (q T)/(q T)^3 -
      (centeredForwardIncrement T (q T) + primeOnlyHole T (q T))/(q T)^3)
      atTop (𝓝 (Real.pi^2/9)) := by
  have h := (normalized_integrated_curvature hq hp).sub
    (clipped_loss_div_cube hq hp (endpoint_scale_of_count_floor hδ hp hf))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hp,eventually_gt_atTop (1:ℝ),block_mass_pos] with T ht hT hm
  rw [forwardMean_centered_identity hT ht.le hm]
  ring

theorem sharp_upper_iff_unclipped_of_count_floor {q : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T)
    (hf : ∀ᶠ T in atTop, δ ≤ mass (block T) * (q T)^3) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, forwardMean T (q T)/(q T)^3 ≤ Real.pi^2/9 + ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      (centeredForwardIncrement T (q T) + primeOnlyHole T (q T))/(q T)^3 ≤ ε) := by
  have h := count_sub_unclipped_tendsto hδ hq hp hf
  constructor
  · intro H ε hε
    filter_upwards [H (ε/2) (by positivity), h.eventually_const_lt
      (show Real.pi^2/9-ε/2 < Real.pi^2/9 by linarith)] with T h₁ h₂
    linarith
  · intro H ε hε
    filter_upwards [H (ε/2) (by positivity), h.eventually_lt_const
      (show Real.pi^2/9 < Real.pi^2/9+ε/2 by linarith)] with T h₁ h₂
    linarith

theorem cubic_upper_iff_unclipped_of_count_floor {q : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T)
    (hf : ∀ᶠ T in atTop, δ ≤ mass (block T) * (q T)^3) :
    (∃ C : ℝ, ∀ᶠ T in atTop, forwardMean T (q T)/(q T)^3 ≤ C) ↔
    (∃ C : ℝ, ∀ᶠ T in atTop,
      (centeredForwardIncrement T (q T) + primeOnlyHole T (q T))/(q T)^3 ≤ C) := by
  have h := count_sub_unclipped_tendsto hδ hq hp hf
  constructor
  · rintro ⟨C,H⟩
    refine ⟨C-Real.pi^2/9+1, ?_⟩
    filter_upwards [H,h.eventually_const_lt (show Real.pi^2/9-1 < Real.pi^2/9 by linarith)] with T h₁ h₂
    linarith
  · rintro ⟨C,H⟩
    refine ⟨C+Real.pi^2/9+1, ?_⟩
    filter_upwards [H,h.eventually_lt_const (show Real.pi^2/9 < Real.pi^2/9+1 by linarith)] with T h₁ h₂
    linarith

/-- At a finite positive counting scale every possible limiting signed
correction is determined by an eventually constant integer pair count. -/
theorem finite_scale_signed_limit_iff {q : ℝ → ℝ} {s r : ℝ} (hs : 0 < s)
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T)
    (hscale : Tendsto (fun T ↦ mass (block T)*(q T)^3) atTop (𝓝 s)) :
    Tendsto (fun T ↦ (centeredForwardIncrement T (q T)+primeOnlyHole T (q T))/(q T)^3)
      atTop (𝓝 r) ↔
      ∃ m : ℕ, (r+Real.pi^2/9)*s = m ∧ ∀ᶠ T in atTop, strictOccurrencePairs T (q T) = m := by
  have hf := (hscale.eventually_const_lt (show s/2 < s by linarith)).mono fun _ H ↦ H.le
  have H := count_sub_unclipped_tendsto (show 0 < s/2 by positivity) hq hp hf
  rw [← finite_positive_scale_pair_law_iff hp hs hscale]
  constructor
  · intro hz
    convert hz.add H using 1
    funext T
    ring
  · intro ha
    simpa only [Pi.sub_apply, sub_sub_cancel, add_sub_cancel_right] using ha.sub H


/-- The entire finite-scale lattice obstructs a proposed signed limit r.
This also gives a lower bound when the empirical counts oscillate. -/
theorem finite_scale_signed_separation {q : ℝ → ℝ} {s r ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T)
    (hscale : Tendsto (fun T ↦ mass (block T)*(q T)^3) atTop (𝓝 s)) :
    ∀ᶠ T in atTop,
      Metric.infDist ((Real.pi^2/9+r)*s) (Set.range (Nat.cast : ℕ → ℝ))/s-ε ≤
      |(centeredForwardIncrement T (q T)+primeOnlyHole T (q T))/(q T)^3-r| := by
  let w T := mass (block T)*(q T)^3
  let z T := (centeredForwardIncrement T (q T)+primeOnlyHole T (q T))/(q T)^3
  let a T := forwardMean T (q T)/(q T)^3
  let x T := (a T-z T+r)*w T
  let N := Set.range (Nat.cast : ℕ → ℝ)
  have hf := (hscale.eventually_const_lt (show s/2 < s by linarith)).mono fun _ H ↦ H.le
  have hc := count_sub_unclipped_tendsto (show 0 < s/2 by positivity) hq hp hf
  have hx : Tendsto x atTop (𝓝 ((Real.pi^2/9+r)*s)) := (hc.add_const r).mul hscale
  have hdist := ((Metric.continuous_infDist_pt N).continuousAt.tendsto.comp hx).div hscale hs.ne'
  let d := Metric.infDist ((Real.pi^2/9+r)*s) N / s
  filter_upwards [hdist.eventually_const_lt (show d-ε < d by linarith), block_mass_pos, hp]
    with T hT hm ht
  change d-ε ≤ |z T-r|
  apply hT.le.trans
  have hw : 0 < w T := mul_pos hm (pow_pos ht _)
  apply (div_le_iff₀ hw).mpr
  have hcount : a T*w T = (strictOccurrencePairs T (q T) : ℝ) := by
    dsimp [a,w]
    rw [forwardMean_eq_nat_count]
    field_simp [hm.ne',ht.ne']
  calc
    Metric.infDist (x T) N ≤ dist (x T) (strictOccurrencePairs T (q T) : ℝ) :=
      Metric.infDist_le_dist_of_mem ⟨_,rfl⟩
    _ = |z T-r| * w T := by
      rw [Real.dist_eq, ← hcount, show x T - a T*w T = (r-z T)*w T by dsimp [x]; ring,
        abs_mul, abs_of_pos hw, abs_sub_comm r]

/-- At the prescribed half-pair scale the signed cancellation itself fails by
at least the cubic coefficient in the limit inferior. -/
theorem halfPairWidth_signed_separation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, Real.pi^2/9-ε ≤
      |(centeredForwardIncrement T (halfPairWidth T) + primeOnlyHole T (halfPairWidth T))/
        (halfPairWidth T)^3| := by
  have hf : ∀ᶠ T in atTop, 9/(2*Real.pi^2) ≤ mass (block T)*(halfPairWidth T)^3 := by
    filter_upwards [block_mass_pos] with T hm
    rw [halfPairWidth_cube hm]
    exact le_of_eq (by field_simp [hm.ne', Real.pi_ne_zero])
  have h := count_sub_unclipped_tendsto (by positivity : 0 < 9/(2*Real.pi^2)) halfPairWidth_shrinks
    (halfPairWidth_discrepancy.mono fun _ H ↦ H.1) hf
  filter_upwards [Metric.tendsto_nhds.mp h ε hε, halfPairWidth_discrepancy] with T ht hT
  rw [Real.dist_eq] at ht
  let A := forwardMean T (halfPairWidth T)/(halfPairWidth T)^3
  let Z := (centeredForwardIncrement T (halfPairWidth T)+primeOnlyHole T (halfPairWidth T))/(halfPairWidth T)^3
  change |A-Z-Real.pi^2/9| < ε at ht
  have htri : |A-Real.pi^2/9| ≤ |A-Z-Real.pi^2/9| + |Z| := by
    calc
      _ = |(A-Z-Real.pi^2/9)+Z| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  change Real.pi^2/9-ε ≤ |Z|
  linarith [hT.2]

end RiemannResearch.Analysis.PrimeGramCurvature
