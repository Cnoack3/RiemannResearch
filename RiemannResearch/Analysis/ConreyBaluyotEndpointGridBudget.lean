import RiemannResearch.Analysis.ConreyBaluyotAdaptivePadding
import RiemannResearch.Analysis.ConreyBaluyotDyadicGrid
import RiemannResearch.Analysis.ConreyBaluyotTransitionErrorFloor

/-!
# The signed short Gaussian budget on the transition grid

Baluyot, *On the Zeros of Riemann's Zeta-function* (2017), §§3.3, 3.6,
provides the Gaussian transfer and rational-twist identities. Here only one
width per integer strike at a power-of-two height enters. A power-log
integrated remainder at the critical exponent is absorbed on that grid.
The required center-average inequality is an arithmetic input.
https://hdl.handle.net/1802/32855
-/

noncomputable section
open Set
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- At each grid strike the center integral extends only by the
strike-adapted number of Gaussian widths on each side. -/
def GridTransitionShortPaddedCore (θ ε A : ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ j : ℕ, let U := (2:ℝ)^j;
    2*H ≤ U → ∀ k : ℕ, A < (k:ℝ) →
      (4/3 - 2*θ) * (k:ℝ) < 2*Real.log (Real.log U) →
      (k:ℝ) ≤ Real.log U / 2 →
      let σ := 1/2 + (k:ℝ) / Real.log U;
      ∃ Δ : ℝ, 0 < Δ ∧
        shortPaddedGaussianCore σ ((U/2)^θ) ε σ Δ (U/2) (strikePadding θ σ (U/2)) ≤
          U/2 + C*(U/2)^(1-2*θ*(σ-1/2))

theorem gridTransitionMoment_iff_shortPadded {θ ε A : ℝ} (hθ : 0 ≤ θ) :
    GridTransitionMoment θ ε A ↔ GridTransitionShortPaddedCore θ ε A := by
  constructor
  · rintro ⟨C,H,hC,hH,hm⟩
    refine ⟨C,H,hC,hH,?_⟩
    intro j
    dsimp only
    intro hU k hk hl hhalf
    let U := (2:ℝ)^j
    let S := U/2
    let σ := 1/2+(k:ℝ)/Real.log U
    have hS : 1 ≤ S := by dsimp only [S,U]; linarith only [hU,hH]
    have hr : 0 ≤ strikePadding θ σ S := Real.sqrt_nonneg _
    have hc := (shortPaddedGaussianCore_bounds σ (S^θ) ε σ zero_lt_one
      (zero_lt_one.trans_le hS) hr).2
    rw [show 2*S = U by dsimp only [S]; ring] at hc
    exact ⟨1,zero_lt_one,hc.trans (hm j hU k hk hl hhalf)⟩
  · rintro ⟨C,H,hC,hH,hm⟩
    refine ⟨2*C+1,H,by positivity,hH,?_⟩
    intro j
    dsimp only
    intro hU k hk hl hhalf
    let U := (2:ℝ)^j
    let S := U/2
    let σ := 1/2+(k:ℝ)/Real.log U
    have hS : 1 ≤ S := by dsimp only [S,U]; linarith only [hU,hH]
    have hlogU : 0 < Real.log U := Real.log_pos (by dsimp only [U]; linarith only [hU,hH])
    have hd : 0 ≤ σ-1/2 := by
      dsimp only [σ]
      linarith only [div_nonneg (Nat.cast_nonneg k) hlogU.le]
    have hw := mul_nonneg (show 0 ≤ 2*θ by positivity) hd
    have hp := add_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
      (mul_nonneg hw (Real.log_nonneg hS))
    have hr : 0 ≤ strikePadding θ σ S := Real.sqrt_nonneg _
    have hsq : Real.log 4 + 2*θ*(σ-1/2)*Real.log S ≤ (strikePadding θ σ S)^2 :=
      (Real.sq_sqrt hp).ge
    obtain ⟨Δ,hΔ,hc⟩ := hm j hU k hk hl hhalf
    have hb := mollifiedSecondMoment_le_of_shortPaddedGaussianCore σ (S^θ) ε σ
      hΔ hS hr hw hC hsq hc
    simpa only [show 2*S=U by dsimp only [S]; ring] using hb

theorem uniformSelbergDensity_of_gridShortPaddedCore {θ ε A : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2/3) (hε : 0 ≤ ε)
    (hg : GridTransitionShortPaddedCore θ ε A) : UniformSelbergDensity (2*θ) :=
  uniformSelbergDensity_of_gridTransitionMoment hθ hθhi hε
    ((gridTransitionMoment_iff_shortPadded hθ.le).2 hg)

/-- The endpoint strip uses only integer strikes and the shorter Gaussian window. -/
theorem uniformSelbergDensity_eightSevenths_of_gridShortPaddedCore {ε A : ℝ}
    (hε : 0 ≤ ε) (hg : GridTransitionShortPaddedCore (4/7) ε A) :
    UniformSelbergDensity (8/7) := by
  convert uniformSelbergDensity_of_gridShortPaddedCore (θ:=4/7)
    (by norm_num) (by norm_num) hε hg using 1 <;> norm_num

/-- Two independent constants bound the diagonal and the power of the
logarithm. The same chosen width controls their sum. -/
def GridShortPaddedBudget (θ ε A p : ℝ) : Prop :=
  ∃ B K H : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < H ∧ ∀ j : ℕ, let U := (2:ℝ)^j;
    2*H ≤ U → ∀ k : ℕ, A < (k:ℝ) →
      (4/3 - 2*θ) * (k:ℝ) < 2*Real.log (Real.log U) →
      (k:ℝ) ≤ Real.log U / 2 →
      let σ := 1/2 + (k:ℝ) / Real.log U;
      ∃ Δ : ℝ, 0 < Δ ∧
        shortPaddedGaussianCore σ ((U/2)^θ) ε σ Δ (U/2) (strikePadding θ σ (U/2)) ≤
          U/2 + B*(U/2)^(1-2*θ*(σ-1/2)) + K*(U/2)*(Real.log U)^(-p)

/-- A power-log error of exponent p at or above the exact transition
threshold gives an equivalent finite-strike condition. -/
theorem gridShortPaddedBudget_iff_shortPadded {θ ε A p : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2/3) (hp : transitionLogExponent (2*θ) ≤ p) :
    GridShortPaddedBudget θ ε A p ↔ GridTransitionShortPaddedCore θ ε A := by
  constructor
  · rintro ⟨B,K,H,hB,hK,hH,hm⟩
    refine ⟨B+K,max H (Real.exp 1),add_nonneg hB hK,hH.trans_le (le_max_left _ _),?_⟩
    intro j
    dsimp only
    intro hU k hk hl hhalf
    let U := (2:ℝ)^j
    let S := U/2
    let σ := 1/2 + (k:ℝ)/Real.log U
    let w := 2*θ*(σ-1/2)
    have hUH : 2*H ≤ U := by dsimp only [U]; linarith only [hU,le_max_left H (Real.exp 1)]
    have hS : 0 < S := by dsimp only [S]; linarith only [hUH,hH]
    have hUpos : 0 < U := by linarith only [hUH,hH]
    have hLU : 1 ≤ Real.log U := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos _)
      dsimp only [U]
      linarith only [hU,Real.exp_pos 1,le_max_right H (Real.exp 1)]
    have hlog := zero_lt_one.trans_le hLU
    have hd : 0 ≤ σ-1/2 := by
      dsimp only [σ]
      linarith only [div_nonneg (Nat.cast_nonneg k) hlog.le]
    have hstrike : (σ-1/2)*Real.log U = k := by
      dsimp only [σ]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hlog.ne']
    have hstrip : (4/3-2*θ)*((σ-1/2)*Real.log U) ≤ 2*Real.log (Real.log U) := by
      rw [hstrike]
      exact hl.le
    have hfloor : (Real.log U)^(-p) ≤ S^(-w) :=
      logFloor_le_transition_diagonal (by linarith only [hθ]) (by linarith only [hθhi])
        hLU hUpos hd hstrip hp
    have hscale : S^(1-w) = S*S^(-w) := by
      rw [sub_eq_add_neg,Real.rpow_add hS,Real.rpow_one]
    obtain ⟨Δ,hΔ,hc⟩ := hm j hUH k hk hl hhalf
    refine ⟨Δ,hΔ,hc.trans ?_⟩
    change S + B*S^(1-w) + K*S*(Real.log U)^(-p) ≤ S+(B+K)*S^(1-w)
    rw [hscale]
    linarith only [mul_le_mul_of_nonneg_left hfloor (mul_nonneg hK hS.le)]
  · rintro ⟨B,H,hB,hH,hm⟩
    refine ⟨B,0,H,hB,le_refl (0:ℝ),hH,?_⟩
    intro j
    dsimp only
    intro hU k hk hl hhalf
    simpa only [zero_mul,add_zero] using hm j hU k hk hl hhalf

theorem gridTransitionMoment_iff_shortPaddedBudget {θ ε A p : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2/3) (hp : transitionLogExponent (2*θ) ≤ p) :
    GridTransitionMoment θ ε A ↔ GridShortPaddedBudget θ ε A p :=
  (gridTransitionMoment_iff_shortPadded hθ.le).trans
    (gridShortPaddedBudget_iff_shortPadded hθ hθhi hp).symm

theorem uniformSelbergDensity_of_gridShortPaddedBudget {θ ε A p : ℝ}
    (hθ : 0 < θ) (hθhi : θ < 2/3) (hε : 0 ≤ ε) (hp : transitionLogExponent (2*θ) ≤ p)
    (hg : GridShortPaddedBudget θ ε A p) : UniformSelbergDensity (2*θ) :=
  uniformSelbergDensity_of_gridTransitionMoment hθ hθhi hε
    ((gridTransitionMoment_iff_shortPaddedBudget hθ hθhi hp).2 hg)

/-- At the endpoint the one-sided signed grid budget allows an additive
K S / (log U)^12 after choosing a width and the short padding. -/
theorem uniformSelbergDensity_eightSevenths_of_gridShortPaddedLogTwelve {ε A : ℝ}
    (hε : 0 ≤ ε) (hg : GridShortPaddedBudget (4/7) ε A 12) : UniformSelbergDensity (8/7) := by
  convert uniformSelbergDensity_of_gridShortPaddedBudget (θ:=4/7) (by norm_num) (by norm_num)
    hε (p:=12) (by norm_num [transitionLogExponent]) hg using 1 <;> norm_num

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_eightSevenths_of_gridShortPaddedLogTwelve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_eightSevenths_of_gridShortPaddedLogTwelve

end RiemannResearch.Analysis.ConreyBaluyot
