import RiemannResearch.Analysis.ConreyBaluyotEffectiveCutoff

/-! # Moment transport from a uniformly small omitted polynomial

For Baluyot's mollifier (Theorem 1.2.2 and §3.6 of his 2017 dissertation),
this file compares cutoffs when one of the two actual moments is already bounded
on the requested diagonal scale. Young's inequality then estimates the cross term
without imposing the coarse absolute bound on that known moment. -/

noncomputable section
open Complex MeasureTheory Set
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- A prescribed integer clip of the canonical polynomial on the entire grid. -/
def GridMomentAtCutoff (θ ε A : ℝ) (cap : ℝ → ℝ → ℕ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ j : ℕ, let U := (2 : ℝ) ^ j;
    2 * H ≤ U → ∀ k : ℕ, A < (k : ℝ) → (4 / 3 - 2 * θ) * (k : ℝ) < 2 * Real.log (Real.log U) →
    (k : ℝ) ≤ Real.log U / 2 →
    let σ := 1 / 2 + (k : ℝ) / Real.log U
    let S := U / 2
    effectiveCutoffMoment σ (S ^ θ) ε σ S (cap S σ) ≤ S + C * S ^ (1 - 2 * θ * (σ - 1 / 2))

/-- Scale at which pointwise polynomial clipping costs only a multiple of the
admissible excess, after using the available zeta bound on the block. -/
def GridOmittedPolynomialBound (θ ε : ℝ) (cap : ℝ → ℝ → ℕ) : Prop :=
  ∃ Q H : ℝ, 0 ≤ Q ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ σ ∈ Ioc (1 / 2 : ℝ) 1,
    ∀ t ∈ Icc S (2 * S),
    ‖integerMollifier σ (S ^ θ) ⌊(S ^ θ) ^ (1 + ε)⌋₊ ((σ : ℂ) + (t : ℂ) * I) -
      integerMollifier σ (S ^ θ) (min ⌊(S ^ θ) ^ (1 + ε)⌋₊ (cap S σ)) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Q * S ^ (-(1 + 2 * θ * (σ - 1 / 2)))

/-- Exact signed cross term and squared remainder before applying Young's
inequality. This identity also holds when the omitted polynomial is empty. -/
theorem mollifiedSecondMoment_eq_clipped_expansion (σ y ε l S : ℝ) (N : ℕ) :
    mollifiedSecondMoment σ y ε l S (2 * S) = ∫ t in S..2 * S,
      let z := (l : ℂ) + (t : ℂ) * I
      let b := riemannZeta z * integerMollifier σ y (min ⌊y ^ (1 + ε)⌋₊ N) z
      let e := mollifiedZeta σ y ε z - b
      ‖b‖^2 + 2 * (e * star b).re + ‖e‖^2 := by
  unfold mollifiedSecondMoment
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem square_le_of_perturbation {a b δ Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hQ : 0 ≤ Q) (h : a ≤ b + Q * δ) :
    a ^ 2 ≤ (1 + δ) * b ^ 2 + 2 * Q ^ 2 * δ := by
  have h1 := pow_le_pow_left₀ ha h 2
  have h2 := mul_nonneg hδ.le (sq_nonneg (b - Q))
  have h3 := mul_nonneg (mul_nonneg (sq_nonneg Q) hδ.le) (sub_nonneg.mpr hδ1)
  nlinarith only [h1, h2, h3]

/-- A uniform absolute perturbation by Qδ in the actual zeta–mollifier product
costs a relative factor 1 + δ in the measured moment and an explicit diagonal
error, for either direction of clipping. -/
theorem effectiveCutoffMoment_compare_of_sup {σ y ε l S δ Q : ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hQ : 0 ≤ Q) (N : ℕ)
    (h : ∀ t ∈ Icc S (2 * S), let z := (l : ℂ) + (t : ℂ) * I;
      ‖mollifiedZeta σ y ε z - riemannZeta z * integerMollifier σ y (min ⌊y ^ (1 + ε)⌋₊ N) z‖ ≤ Q * δ) :
    mollifiedSecondMoment σ y ε l S (2 * S) ≤ (1 + δ) * effectiveCutoffMoment σ y ε l S N + 2 * Q ^ 2 * S * δ ∧
    effectiveCutoffMoment σ y ε l S N ≤ (1 + δ) * mollifiedSecondMoment σ y ε l S (2 * S) + 2 * Q ^ 2 * S * δ := by
  let z := fun t : ℝ => (l : ℂ) + (t : ℂ) * I
  let a := fun t : ℝ => mollifiedZeta σ y ε (z t)
  let b := fun t : ℝ => riemannZeta (z t) * integerMollifier σ y (min ⌊y ^ (1 + ε)⌋₊ N) (z t)
  have hst : S ≤ 2 * S := by linarith
  have hca : ContinuousOn a (uIcc S (2 * S)) := continuousOn_mollifiedZeta_vertical σ y ε l hS hst
  have hcb : ContinuousOn b (uIcc S (2 * S)) := by
    have hz : Continuous z := by dsimp [z]; fun_prop
    intro t ht
    rw [uIcc_of_le hst] at ht
    have hn : z t ≠ 1 := by
      intro e
      have he := congrArg Complex.im e
      simp [z] at he
      linarith only [ht.1, hS, he]
    exact (((analyticAt_riemannZeta hn).mul (analyticAt_integerMollifier σ y _ (z t))).continuousAt.comp
      hz.continuousAt).continuousWithinAt
  have one_side (f g : ℝ → ℂ) (hf : ContinuousOn f (uIcc S (2 * S)))
      (hg : ContinuousOn g (uIcc S (2 * S)))
      (hd : ∀ t ∈ Icc S (2 * S), ‖f t - g t‖ ≤ Q * δ) :
      (∫ t in S..2 * S, ‖f t‖^2) ≤ (1 + δ) * (∫ t in S..2 * S, ‖g t‖^2) + 2 * Q ^ 2 * S * δ := calc
    _ ≤ ∫ t in S..2 * S, ((1 + δ) * ‖g t‖^2 + 2 * Q ^ 2 * δ) :=
      intervalIntegral.integral_mono_on hst (hf.norm.pow 2).intervalIntegrable
        ((continuousOn_const.mul (hg.norm.pow 2)).add continuousOn_const).intervalIntegrable
        (fun t ht => square_le_of_perturbation (norm_nonneg _) (norm_nonneg _) hδ hδ1 hQ (by
          have hv := (abs_le.mp ((abs_norm_sub_norm_le (f t) (g t)).trans (hd t ht))).2
          linarith only [hv]))
    _ = _ := by
      have hi₁ : IntervalIntegrable (fun t => (1 + δ) * ‖g t‖ ^ 2) volume S (2 * S) :=
        (continuousOn_const.mul (hg.norm.pow 2)).intervalIntegrable
      have hi₂ : IntervalIntegrable (fun _ : ℝ => 2 * Q ^ 2 * δ) volume S (2 * S) :=
        continuousOn_const.intervalIntegrable
      rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
  have had : ∀ t ∈ Icc S (2 * S), ‖a t - b t‖≤Q * δ := h
  exact ⟨one_side a b hca hcb had, one_side b a hcb hca (fun t ht => by rw [norm_sub_rev]; exact had t ht)⟩

private theorem compare_grid_moments {θ ε σ S Q : ℝ} {N : ℕ} (hθ : 0 ≤ θ)
    (hσ : 1 / 2 < σ) (hS : 1 ≤ S) (hQ : 0 ≤ Q)
    (htail : ∀ t ∈ Icc S (2 * S),
      ‖integerMollifier σ (S ^ θ) ⌊(S ^ θ) ^ (1 + ε)⌋₊ ((σ : ℂ) + (t : ℂ) * I) -
        integerMollifier σ (S ^ θ) (min ⌊(S ^ θ) ^ (1 + ε)⌋₊ N) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          Q * S ^ (-(1 + 2 * θ * (σ - 1 / 2)))) :
    let w := 2 * θ * (σ - 1 / 2)
    let δ := S ^ (-w)
    mollifiedSecondMoment σ (S ^ θ) ε σ S (2 * S) ≤ (1 + δ) * effectiveCutoffMoment σ (S ^ θ) ε σ S N + 2 * (9 * Q) ^ 2 * S * δ ∧
    effectiveCutoffMoment σ (S ^ θ) ε σ S N ≤ (1 + δ) * mollifiedSecondMoment σ (S ^ θ) ε σ S (2 * S) + 2 * (9 * Q) ^ 2 * S * δ := by
  let w := 2 * θ * (σ - 1 / 2)
  have hSp : 0 < S := by linarith
  have hw : 0 ≤ w := mul_nonneg (by positivity) (sub_nonneg.mpr hσ.le)
  have hδ := Real.rpow_pos_of_pos hSp (-w)
  have hδ1 : S ^ (-w) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (neg_nonpos.mpr hw)
  apply effectiveCutoffMoment_compare_of_sup hSp hδ hδ1 (by positivity) N
  intro t ht
  let z := (σ : ℂ) + (t : ℂ) * I
  have ht0 : 1 ≤ t := hS.trans ht.1
  have hz : ‖riemannZeta z‖≤9 * S := by
    have h := Zeta23.RvM.riemannZeta_linear_growth (δ := (1 / 2 : ℝ)) (by norm_num) (s := z)
      (by simpa [z] using hσ.le) (by simpa [z, abs_of_nonneg (by linarith : 0 ≤ t)] using ht0)
    norm_num [z, abs_of_nonneg (by linarith : 0 ≤ t)] at h
    linarith only [ht.2, h]
  change ‖mollifiedZeta σ (S ^ θ) ε z - riemannZeta z * _‖ ≤ (9 * Q) * S ^ (-w)
  rw [mollifiedZeta, nonstandardMollifier_eq_integerMollifier,← mul_sub, norm_mul]
  apply (mul_le_mul hz (htail t ht) (norm_nonneg _) (by positivity)).trans_eq
  have hpow : S * S ^ (-(1 + w)) = S ^ (-w) := by
    nth_rw 1 [← Real.rpow_one S]
    rw [← Real.rpow_add hSp]
    ring_nf
  change (9 * S) * (Q * S ^ (-(1 + w))) = _
  calc
    _ = (9 * Q) * (S * S ^ (-(1 + w))) := by ring
    _ = _ := by rw [hpow]

/-- A suitable polynomial tail preserves the tested moment and its main
term in both directions; it need only be uniform on the indicated blocks. -/
theorem gridTransitionMoment_iff_gridMomentAtCutoff_of_tail {θ ε A : ℝ} (hθ : 0 ≤ θ)
    (hA : 0 ≤ A) (cap : ℝ → ℝ → ℕ) (htail : GridOmittedPolynomialBound θ ε cap) :
    GridTransitionMoment θ ε A ↔ GridMomentAtCutoff θ ε A cap := by
  obtain ⟨Q, H₀, hQ, hH₀, htail⟩ := htail
  constructor <;> rintro ⟨C, H, hC, hH, hm⟩
  all_goals
    refine ⟨2 * C + 1 + 2 * (9 * Q) ^ 2, max H H₀, by positivity, hH.trans_le (le_max_left _ _),?_⟩
    intro j
    dsimp only
    intro hU k hk hw hkU
    let U := (2 : ℝ) ^ j
    let S := U / 2
    let σ := 1 / 2 + (k : ℝ) / Real.log U
    let w := 2 * θ * (σ - 1 / 2)
    let δ := S ^ (-w)
    have hSH : H ≤ S := by dsimp [S, U]; linarith only [hU, le_max_left H H₀]
    have hSH₀ : H₀ ≤ S := by dsimp [S, U]; linarith only [hU, le_max_right H H₀]
    have hS := hH.le.trans hSH
    have hSp : 0 < S := by linarith
    have hlog : 0 < Real.log U := Real.log_pos (by dsimp [S, U] at hS ⊢; linarith only [hS])
    have hσ : 1 / 2 < σ := by dsimp [σ]; linarith only [div_pos (hA.trans_lt hk) hlog]
    have hσ' : σ ≤ 1 := by
      have hv := (div_le_iff₀ hlog).mpr (show (k : ℝ) ≤ (1 / 2) * Real.log U by linarith only [hkU])
      dsimp [σ]; linarith only [hv]
    have hδ : 0 < δ := Real.rpow_pos_of_pos hSp _
    have hδ1 : δ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hS
        (neg_nonpos.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hσ.le)))
    have he : 2 * S = U := by dsimp [S]; ring
    have hsrc := hm j (by dsimp [S, U] at hSH ⊢; linarith only [hSH]) k hk hw hkU
    have hcmp := compare_grid_moments hθ hσ hS hQ (htail S hSH₀ σ ⟨hσ, hσ'⟩)
    dsimp only at hcmp
    rw [he] at hcmp
    have hpow : S ^ (1 - w) = S * δ := by
      rw [sub_eq_add_neg, Real.rpow_add hSp, Real.rpow_one]
    have hstep {x z : ℝ} (hx : x ≤ S + C * S ^ (1 - w))
        (hz : z ≤ (1 + δ) * x + 2 * (9 * Q) ^ 2 * S * δ) :
        z ≤ S + (2 * C + 1 + 2 * (9 * Q) ^ 2) * S ^ (1 - w) := by
      rw [hpow] at hx ⊢
      have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1 + δ)
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hC hSp.le) hδ.le) (sub_nonneg.mpr hδ1)
      nlinarith only [hz, h1, h2]
  · exact hstep hsrc hcmp.2
  · exact hstep hsrc hcmp.1

/-- A clipped polynomial tailored to the relative moment transfer. -/
def momentPerturbationCap (θ σ S : ℝ) : ℕ :=
  let y := S ^ θ
  let w := 2 * θ * (σ - 1 / 2)
  max ⌈y⌉₊ ⌈2 * y * ((1 + w) * Real.log S + (1 - σ) * Real.log y)⌉₊

theorem omittedPolynomialBound_momentPerturbationCap {θ : ℝ} (hθ : 0 ≤ θ) (ε : ℝ) :
    GridOmittedPolynomialBound θ ε (fun S σ => momentPerturbationCap θ σ S) := by
  refine ⟨3, 2, by norm_num, by norm_num,?_⟩
  intro S hS σ hσ t _
  let y := S ^ θ
  let w := 2 * θ * (σ - 1 / 2)
  let N := momentPerturbationCap θ σ S
  have hSp : 0 < S := by linarith
  have hy : 1 ≤ y := Real.one_le_rpow (by linarith) hθ
  have hyp : 0 < y := by linarith
  have hn : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hsre : (((σ : ℂ) + (t : ℂ) * I) : ℂ).re = σ := by simp
  have hb := norm_integerMollifier_sub_min_le hσ.1 hyp (s := (σ : ℂ) + (t : ℂ) * I)
    (by rw [hsre]; linarith only [hσ.1]) ⌊y ^ (1 + ε)⌋₊ N
  rw [hsre] at hb
  apply hb.trans
  have hyN : y ≤ (N : ℝ) := (Nat.le_ceil y).trans (by dsimp [N, momentPerturbationCap, y]; exact_mod_cast le_max_left _ _)
  have hN : 2 * y * ((1 + w) * Real.log S + (1 - σ) * Real.log y) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    dsimp [N, momentPerturbationCap, y, w]; exact_mod_cast le_max_right _ _)
  have hcap := (le_div_iff₀ (show 0 < 2 * y by positivity)).2 (show
    ((1 + w) * Real.log S + (1 - σ) * Real.log y) * (2 * y) ≤ (N : ℝ) by linarith only [hN])
  have hlog := Real.log_le_log hyp (show y ≤ ((N + 1 : ℕ) : ℝ) by push_cast; linarith only [hyN])
  have hll := mul_le_mul_of_nonneg_left hlog (show 0 ≤ σ by linarith only [hσ.1])
  have hp := Real.rpow_pos_of_pos hn σ
  unfold coeffTailBudget
  rw [div_eq_mul_inv (Real.exp _) (1 - Real.exp _)]
  have hle := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geometric_denominator_inv_le hy)
      (Real.exp_pos (-(N : ℝ) / (2 * y))).le) hp.le
  apply hle.trans
  rw [Real.rpow_def_of_pos hn, Real.rpow_def_of_pos hSp]
  change Real.exp (-(N : ℝ) / (2 * y)) * (3 * y) / Real.exp (Real.log ((N + 1 : ℕ) : ℝ) * σ) ≤ 3 * Real.exp (Real.log S * (-(1 + w)))
  rw [show Real.exp (-(N : ℝ) / (2 * y)) * (3 * y) / Real.exp (Real.log ((N + 1 : ℕ) : ℝ) * σ) = 3 * ((Real.exp (-(N : ℝ) / (2 * y)) * Real.exp (Real.log y)) / Real.exp (Real.log ((N + 1 : ℕ) : ℝ) * σ)) by
    rw [Real.exp_log hyp]; ring]
  rw [← Real.exp_add,← Real.exp_sub]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  linarith only [hcap, hll]

/-- At θ = 4 / 7 the logarithmic cap has leading coefficient 18 / 7 in y log S;
the transition-dependent addition is of order y log log S. -/
theorem uniformSelbergDensity_eightSevenths_of_perturbationCap {ε A : ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hm : GridMomentAtCutoff (4 / 7) ε A (fun S σ => momentPerturbationCap (4 / 7) σ S)) :
    UniformSelbergDensity (8 / 7) := by
  have hgrid := (gridTransitionMoment_iff_gridMomentAtCutoff_of_tail
    (by norm_num : 0 ≤ (4 / 7 : ℝ)) hA _ (omittedPolynomialBound_momentPerturbationCap (by norm_num) ε)).2 hm
  convert uniformSelbergDensity_of_gridTransitionMoment (θ := 4 / 7)
    (by norm_num) (by norm_num) hε hgrid using 1 <;> norm_num

#print axioms effectiveCutoffMoment_compare_of_sup
#print axioms uniformSelbergDensity_eightSevenths_of_perturbationCap
end RiemannResearch.Analysis.ConreyBaluyot
