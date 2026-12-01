import RiemannResearch.Analysis.ConreyBaluyotLambertGridCutoff

/-! # Lambert clipping using the unweighted zeta mean square

The uniform dyadic zeta bound used here follows in the published literature from
Donà, Helfgott and Zúñiga Alterman, *Explicit L² bounds for the Riemann ζ function*,
JTNB 34 (2022), §4.1, equations (4.2)–(4.3). Set X = 2S and bound the two
Dirichlet sums by 1 + log X and X throughout 1/2 ≤ σ ≤ 1. Lemma 2.10
bounds the remainder uniformly on [S,2S]. The unweighted mean is an explicit
input here. The clipped mollified moment remains the endpoint obligation. -/

noncomputable section
open Complex MeasureTheory Set
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- A single constant and height throughout the closed half-strip. -/
def PlainDyadicZetaMeanSquare : Prop :=
  ∃ B H : ℝ, 0 ≤ B ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
    (∫ t in S..2 * S, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤ B * S * Real.log S

private theorem young_square {a b d δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (h : a ≤ b + d) : a ^ 2 ≤ (1 + δ) * b ^ 2 + (2 / δ) * d ^ 2 := by
  have hs := pow_le_pow_left₀ ha h 2
  have hc := sq_nonneg (δ * b - d)
  have he := mul_nonneg (sub_nonneg.mpr hδ1) (sq_nonneg d)
  apply (mul_le_mul_iff_right₀ hδ).mp
  have hx : δ * ((1 + δ) * b ^ 2 + (2 / δ) * d ^ 2) = (1 + δ) * b ^ 2 * δ + 2 * d ^ 2 := by
    field_simp <;> ring
  rw [hx]
  nlinarith only [mul_le_mul_of_nonneg_right hs hδ.le, hc, he]

/-- Both directions of moment transport from a bound on the omitted polynomial
and the integral of plain |ζ|², with no pointwise growth bound on ζ. -/
theorem effectiveCutoffMoment_compare_of_plainMean {σ y ε l S δ m Z : ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 ≤ m) (N : ℕ)
    (hzMean : (∫ t in S..2 * S, ‖riemannZeta ((l : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤ Z)
    (h : ∀ t ∈ Icc S (2 * S), let z := (l : ℂ) + (t : ℂ) * I;
      ‖integerMollifier σ y ⌊y ^ (1 + ε)⌋₊ z - integerMollifier σ y (min ⌊y ^ (1 + ε)⌋₊ N) z‖ ≤ m) :
    mollifiedSecondMoment σ y ε l S (2 * S) ≤ (1 + δ) * effectiveCutoffMoment σ y ε l S N + (2 / δ) * m ^ 2 * Z ∧
    effectiveCutoffMoment σ y ε l S N ≤ (1 + δ) * mollifiedSecondMoment σ y ε l S (2 * S) + (2 / δ) * m ^ 2 * Z := by
  let z := fun t : ℝ => (l : ℂ) + (t : ℂ) * I
  let ζ := fun t : ℝ => riemannZeta (z t)
  let a := fun t : ℝ => mollifiedZeta σ y ε (z t)
  let b := fun t : ℝ => ζ t * integerMollifier σ y (min ⌊y ^ (1 + ε)⌋₊ N) (z t)
  have hst : S ≤ 2 * S := by linarith
  have hca : ContinuousOn a (uIcc S (2 * S)) := continuousOn_mollifiedZeta_vertical σ y ε l hS hst
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hcz : ContinuousOn ζ (uIcc S (2 * S)) := by
    intro t ht
    rw [uIcc_of_le hst] at ht
    have hn : z t ≠ 1 := by
      intro e
      have he := congrArg Complex.im e
      simp [z] at he
      linarith only [ht.1, hS, he]
    exact ((analyticAt_riemannZeta hn).continuousAt.comp hz.continuousAt).continuousWithinAt
  have hc : Continuous (fun t => integerMollifier σ y (min ⌊y ^ (1 + ε)⌋₊ N) (z t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (analyticAt_integerMollifier σ y _ (z t)).continuousAt.comp hz.continuousAt
  have hcb : ContinuousOn b (uIcc S (2 * S)) := hcz.mul hc.continuousOn
  have had : ∀ t ∈ Icc S (2 * S), ‖a t - b t‖ ≤ m * ‖ζ t‖ := by
    intro t ht
    dsimp only [a, b, ζ]
    rw [mollifiedZeta, nonstandardMollifier_eq_integerMollifier,← mul_sub, norm_mul, mul_comm m]
    exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)
  have one_side (f g : ℝ → ℂ) (hf : ContinuousOn f (uIcc S (2 * S)))
      (hg : ContinuousOn g (uIcc S (2 * S)))
      (hd : ∀ t ∈ Icc S (2 * S), ‖f t - g t‖ ≤ m * ‖ζ t‖) :
      (∫ t in S..2 * S, ‖f t‖ ^ 2) ≤ (1 + δ) * (∫ t in S..2 * S, ‖g t‖ ^ 2) + (2 / δ) * m ^ 2 * Z := calc
    _ ≤ ∫ t in S..2 * S, ((1 + δ) * ‖g t‖ ^ 2 + (2 / δ) * m ^ 2 * ‖ζ t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hst (hf.norm.pow 2).intervalIntegrable
        ((continuousOn_const.mul (hg.norm.pow 2)).add (continuousOn_const.mul (hcz.norm.pow 2))).intervalIntegrable
        (fun t ht => by
          have hv := (abs_le.mp ((abs_norm_sub_norm_le (f t) (g t)).trans (hd t ht))).2
          have hs := young_square (norm_nonneg (f t)) hδ hδ1 (by linarith only [hv] : ‖f t‖ ≤ ‖g t‖ + m * ‖ζ t‖)
          simp only [Pi.pow_apply]
          simpa only [mul_pow,← mul_assoc] using hs)
    _ = (1 + δ) * (∫ t in S..2 * S, ‖g t‖ ^ 2) + (2 / δ) * m ^ 2 * (∫ t in S..2 * S, ‖ζ t‖ ^ 2) := by
      have hi₁ : IntervalIntegrable (fun t => (1 + δ) * ‖g t‖ ^ 2) volume S (2 * S) :=
        (continuousOn_const.mul (hg.norm.pow 2)).intervalIntegrable
      have hi₂ : IntervalIntegrable (fun t => (2 / δ) * m ^ 2 * ‖ζ t‖ ^ 2) volume S (2 * S) :=
        (continuousOn_const.mul (hcz.norm.pow 2)).intervalIntegrable
      rw [intervalIntegral.integral_add hi₁ hi₂]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hzMean (by positivity))
  exact ⟨one_side a b hca hcb had, one_side b a hcb hca (fun t ht => by rw [norm_sub_rev]; exact had t ht)⟩

/-- The integer cutoff used with the plain mean. -/
def plainMeanLambertCap (θ σ S : ℝ) : ℕ :=
  ⌈S ^ θ * (θ * σ * Real.log S + (3 / 2) * Real.log (Real.log S) + 4)⌉₊

/-- The clipped tail saves the inverse square root of log S as well as the
entire density-excess scale. -/
theorem omittedPolynomial_le_plainMeanLambert {θ σ S : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hS : Real.exp 4 ≤ S) (hσ : σ∈Ioc (1 / 2 : ℝ) 1) (ε t : ℝ) :
    let y := S ^ θ
    let z := (σ : ℂ) + (t : ℂ) * I
    let δ := S ^ (-(2 * θ * (σ - 1 / 2)))
    let N := plainMeanLambertCap θ σ S
    ‖integerMollifier σ y ⌊y ^ (1 + ε)⌋₊ z - integerMollifier σ y (min ⌊y ^ (1 + ε)⌋₊ N) z‖ ≤
      (6 * Real.exp 1) * δ / Real.exp (Real.log (Real.log S) / 2) := by
  let L := Real.log S
  let y := S ^ θ
  let B := θ * σ * L
  let N := plainMeanLambertCap θ σ S
  have hSp := (Real.exp_pos 4).trans_le hS
  have hL4 : 4 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 4) hS
  have hLp : 0 < L := by linarith
  have hS1 : 1 ≤ S := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 4)).trans hS
  have hy : 1 ≤ y := Real.one_le_rpow hS1 hθ
  have hyp : 0 < y := by linarith
  have hspos : 0 ≤ σ := by linarith only [hσ.1]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hbL : 0 ≤ B := mul_nonneg (mul_nonneg hθ hspos) hLp.le
  have hbU : B ≤ L := by
    have hb := mul_le_mul hθ' hσ.2 hspos zero_le_one
    dsimp [B]; linarith only [mul_le_mul_of_nonneg_right hb hLp.le]
  have hcap : y * (B + (3 / 2) * Real.log L + 4) ≤ (N : ℝ) := Nat.le_ceil _
  have hN : y ≤ (N : ℝ) := (show y ≤ y * (B + (3 / 2) * Real.log L + 4) by
    exact (mul_one y).symm.le.trans (mul_le_mul_of_nonneg_left (by linarith) hyp.le)).trans hcap
  have hcap' : B + (3 / 2) * Real.log L + 4 ≤ (N : ℝ) / y := (le_div_iff₀ hyp).2 (by linarith only [hcap])
  have hη' : 1 / L ≤ 1 / 2 := (div_le_div_iff₀ hLp (by norm_num)).2 (by linarith)
  have hfour : B + (3 / 2) * Real.log L + 4 ≤ 4 * L := by linarith only [hbU, Real.log_le_sub_one_of_pos hLp, hL4]
  have hcost : B + (3 / 2) * Real.log L ≤ (1 - 1 / L) * ((N : ℝ) / y) := by
    have hpart : (B + (3 / 2) * Real.log L + 4) * L⁻¹ ≤ 4 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hLp).mpr hfour
    calc
      B + (3 / 2) * Real.log L ≤ (1 - 1 / L) * (B + (3 / 2) * Real.log L + 4) := by
        rw [one_div]
        linarith only [hpart]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap' (show 0 ≤ 1 - 1 / L by linarith only [hη'])
  have hsre : (((σ : ℂ) + (t : ℂ) * I) : ℂ).re = σ := by simp
  have hb := norm_integerMollifier_sub_min_lambert hσ.1 hy (one_div_pos.mpr hLp) hη'
    (s := (σ : ℂ) + (t : ℂ) * I) (by rwa [hsre]) ⌊y ^ (1 + ε)⌋₊ N hN
  rw [hsre] at hb
  apply hb.trans
  have he := Real.exp_le_exp.mpr (show -(1 - 1 / L) * (N : ℝ) / y ≤ -B - (3 / 2) * Real.log L by
    rw [show -(1 - 1 / L) * (N : ℝ) / y = -((1 - 1 / L) * ((N : ℝ) / y)) by ring]
    simpa only [neg_add, sub_eq_add_neg] using neg_le_neg hcost)
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ 6 * Real.exp 1 / (1 / L) * y ^ (1 - σ) by positivity)).trans_eq
  rw [Real.rpow_def_of_pos hyp, Real.rpow_def_of_pos hSp,
    show Real.log y = L * θ by dsimp [y, L]; rw [Real.log_rpow hSp, mul_comm]]
  change (6 * Real.exp 1 / (1 / L)) * Real.exp (L * θ * (1 - σ)) * Real.exp (-B - 3 / 2 * Real.log L)=
    6 * Real.exp 1 * Real.exp (L * (-(2 * θ * (σ - 1 / 2)))) / Real.exp (Real.log L / 2)
  rw [show 6 * Real.exp 1 / (1 / L) = (6 * Real.exp 1) * Real.exp (Real.log L) by rw [Real.exp_log hLp, one_div, div_inv_eq_mul]]
  have e : Real.log L + L * θ * (1 - σ) + (-B - 3 / 2 * Real.log L)=
      L * (-(2 * θ * (σ - 1 / 2))) - Real.log L / 2 := by dsimp [B]; ring
  calc
    _ = (6 * Real.exp 1) * Real.exp (Real.log L + L * θ * (1 - σ) + (-B - 3 / 2 * Real.log L)) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ = _ := by rw [e, Real.exp_sub]; ring

/-- Assuming just the uniform plain zeta mean square, the complete grid bound
is equivalent to the same sharp excess bound with the shorter Lambert cutoff. -/
theorem gridTransitionMoment_iff_plainMeanLambertCutoff {θ ε A : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hA : 0 ≤ A) (hp : PlainDyadicZetaMeanSquare) :
    GridTransitionMoment θ ε A ↔ GridMomentAtCutoff θ ε A (fun S σ => plainMeanLambertCap θ σ S) := by
  obtain ⟨B, H₀, hB, hH₀, hz⟩ := hp
  let Q := 6 * Real.exp 1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  constructor <;> rintro ⟨C, H, hC, hH, hm⟩
  all_goals
    refine ⟨2 * C + 1 + 2 * Q ^ 2 * B, max H (max H₀ (Real.exp 4)), by positivity, hH.trans_le (le_max_left _ _),?_⟩
    intro j
    dsimp only
    intro hU k hk hw hkU
    let U := (2 : ℝ) ^ j
    let S := U / 2
    let σ := 1 / 2 + (k : ℝ) / Real.log U
    let w := 2 * θ * (σ - 1 / 2)
    let δ := S ^ (-w)
    have hSH : H ≤ S := by dsimp [S, U]; linarith only [hU, le_max_left H (max H₀ (Real.exp 4))]
    have hSH₀ : H₀ ≤ S := by dsimp [S, U]; linarith only [hU, (le_max_left H₀ (Real.exp 4)).trans (le_max_right H (max H₀ (Real.exp 4)))]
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
    have hS₄ : Real.exp 4 ≤ S := by
      dsimp [S, U]; linarith only [hU, (le_max_right H₀ (Real.exp 4)).trans (le_max_right H (max H₀ (Real.exp 4)))]
    let D := Real.exp (Real.log (Real.log S) / 2)
    have hD : 0 < D := Real.exp_pos _
    have hL : 0 < Real.log S := Real.log_pos (hH.trans_le hSH)
    have hD2 : D ^ 2 = Real.log S := by
      dsimp [D]
      rw [sq,← Real.exp_add, show Real.log (Real.log S) / 2 + Real.log (Real.log S) / 2 = Real.log (Real.log S) by ring, Real.exp_log hL]
    have hcmp := effectiveCutoffMoment_compare_of_plainMean (ε := ε) hSp hδ hδ1
      (show 0 ≤ Q * δ / D by positivity) (plainMeanLambertCap θ σ S)
      (hz S hSH₀ σ ⟨hσ.le, hσ'⟩) (fun t _ => omittedPolynomial_le_plainMeanLambert hθ hθ' hS₄ ⟨hσ, hσ'⟩ ε t)
    have hcost : 2 / δ * (Q * δ / D) ^ 2 * (B * S * Real.log S) = 2 * Q ^ 2 * B * S * δ := by
      rw [← hD2]; field_simp <;> ring
    rw [hcost] at hcmp
    rw [he] at hcmp
    have hpow : S ^ (1 - w) = S * δ := by
      rw [sub_eq_add_neg, Real.rpow_add hSp, Real.rpow_one]
    have hstep {x z : ℝ} (hx : x ≤ S + C * S ^ (1 - w))
        (hz : z ≤ (1 + δ) * x + 2 * Q ^ 2 * B * S * δ) :
        z ≤ S + (2 * C + 1 + 2 * Q ^ 2 * B) * S ^ (1 - w) := by
      rw [hpow] at hx ⊢
      have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1 + δ)
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hC hSp.le) hδ.le) (sub_nonneg.mpr hδ1)
      nlinarith only [hz, h1, h2]
  · exact hstep hsrc hcmp.2
  · exact hstep hsrc hcmp.1

/-- The short clipped grid still asks for the main term S with density-scale
excess. The plain mean square alone does not furnish this mollified estimate. -/
theorem uniformSelbergDensity_eightSevenths_of_plainMeanLambertCutoff {ε A : ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A) (hp : PlainDyadicZetaMeanSquare)
    (hm : GridMomentAtCutoff (4 / 7) ε A (fun S σ => plainMeanLambertCap (4 / 7) σ S)) :
    UniformSelbergDensity (8 / 7) := by
  have hgrid := (gridTransitionMoment_iff_plainMeanLambertCutoff (by norm_num) (by norm_num) hA hp).2 hm
  convert uniformSelbergDensity_of_gridTransitionMoment (θ := 4 / 7)
    (by norm_num) (by norm_num) hε hgrid using 1 <;> norm_num

/-- Explicit endpoint-grid length including rounding, on U=2S. -/
theorem plainMeanLambertCap_endpoint_le {S σ : ℝ} (hS : Real.exp 4 ≤ S) (hσ : 1 / 2 ≤ σ)
    (hwin : (σ - 1 / 2) * Real.log (2 * S) ≤ (21 / 2) * Real.log (Real.log (2 * S))) :
    (plainMeanLambertCap (4 / 7) σ S : ℝ) ≤
      S ^ (4 / 7 : ℝ) * ((2 / 7) * Real.log S + (15 / 2) * Real.log (Real.log (2 * S)) + 4) + 1 := by
  have hSp := (Real.exp_pos 4).trans_le hS
  have hL : 4 ≤ Real.log S := by simpa using Real.log_le_log (Real.exp_pos 4) hS
  have hL' := Real.log_le_log hSp (show S ≤ 2 * S by linarith)
  have hl2 := Real.log_le_log (by linarith : 0 < Real.log S) hL'
  have hd := (mul_le_mul_of_nonneg_left hL' (sub_nonneg.mpr hσ)).trans hwin
  have hx : 0 ≤ S ^ (4 / 7 : ℝ) * (4 / 7 * σ * Real.log S + (3 / 2) * Real.log (Real.log S) + 4) := by
    have hs : 0 ≤ σ := by linarith
    have hlog := Real.log_nonneg (show 1 ≤ Real.log S by linarith)
    have hL₀ : 0 ≤ Real.log S := by linarith
    positivity
  have hb : 4 / 7 * σ * Real.log S + (3 / 2) * Real.log (Real.log S) + 4 ≤
      (2 / 7) * Real.log S + (15 / 2) * Real.log (Real.log (2 * S)) + 4 := by
    linarith only [hd, hl2]
  exact (Nat.ceil_lt_add_one hx).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hSp _).le) (le_refl 1))

#print axioms effectiveCutoffMoment_compare_of_plainMean
#print axioms gridTransitionMoment_iff_plainMeanLambertCutoff
#print axioms uniformSelbergDensity_eightSevenths_of_plainMeanLambertCutoff
#print axioms plainMeanLambertCap_endpoint_le
end RiemannResearch.Analysis.ConreyBaluyot
