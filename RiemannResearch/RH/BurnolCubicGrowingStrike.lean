import RiemannResearch.RH.BurnolCubicSubpowerWindow

/-!
# Cubic stop-loss with a moving strike
For R = N + 1 the physical strike is B(N) √R. A right zero forces the
retained squared excess above every constant smaller than one times its
Mellin floor when both B(N)² and the narrowing factor have subpower growth.
The cofinal cutoffs may depend on the exponent in the resulting RH criterion.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow

def rightZeroFloor (s : ℂ) (N : ℕ) : ℝ :=
  (2*s.re-1)/‖s‖^2 * ((N:ℝ)+1)^(2*s.re-1)

def upperSubpower (u : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ N : ℕ in atTop, u N ≤ ((N:ℝ)+1)^a

private theorem cast_succ_atTop : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop

private theorem physical_strike_square (B : ℝ) (N : ℕ) :
    (B*Real.sqrt ((N:ℝ)+1))^2/((N:ℝ)+1) = B^2 := by
  have hp : 0 < (N:ℝ)+1 := by positivity
  rw [mul_pow,Real.sq_sqrt hp.le]
  field_simp [hp.ne']

/-- Optimizing the existing quadratic split recovers the weighted norm triangle. -/
theorem moving_strike_square_floor (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (max (Real.sqrt (interior N)-B) 0)^2 ≤ interiorStopLoss N (B*Real.sqrt ((N:ℝ)+1)) := by
  let A := interior N
  let S := interiorStopLoss N (B*Real.sqrt ((N:ℝ)+1))
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ =>
    mul_nonneg (RiemannResearch.RH.Pareto.positiveWeight_nonneg j) (sq_nonneg _)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    mul_nonneg (RiemannResearch.RH.Pareto.positiveWeight_nonneg j) (sq_nonneg _)
  change (max (Real.sqrt A-B) 0)^2 ≤ S
  rcases eq_or_lt_of_le hB with h0 | hp
  · subst B
    have hz : interiorStopLoss N 0 = interior N := by
      unfold interiorStopLoss interior
      apply Finset.sum_congr rfl
      intro j _
      simp only [sub_zero,max_eq_left (abs_nonneg (1-value N j)),sq_abs,loss]
    simp only [sub_zero,max_eq_left (Real.sqrt_nonneg A),Real.sq_sqrt hA,S,zero_mul,hz,A,le_refl]
  by_cases h : Real.sqrt A ≤ B
  · simpa only [max_eq_right (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0)] using hS
  have hr : B < Real.sqrt A := lt_of_not_ge h
  let u := Real.sqrt A
  have hu : 0 < u := hp.trans hr
  have hsq : u^2 = A := Real.sq_sqrt hA
  let t := B/u
  have ht : 0 < t := div_pos hp hu
  have ht' : t ≤ 1 := (div_le_one hu).mpr hr.le
  have he := interior_stopLoss_split N (B*Real.sqrt ((N:ℝ)+1)) t
    (mul_nonneg hB (Real.sqrt_nonneg _)) ht.le ht'
  rw [physical_strike_square] at he
  change t*(1-t)*A ≤ (1-t)*B^2+t*S at he
  rw [←hsq] at he
  have e : t*(1-t)*u^2 - (1-t)*B^2 = t*(u-B)^2 := by
    dsimp only [t]
    field_simp [hu.ne'] <;> ring
  rw [max_eq_left (sub_nonneg.mpr hr.le)]
  apply le_of_mul_le_mul_left (a := t) _ ht
  change t*(u-B)^2 ≤ t*S
  linarith only [he,e]

/-- Finite-cutoff lower bound with the sharp positive-part square. -/
theorem moving_strike_local_floor {N : ℕ} (hN : 2 ≤ N) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 1 ≤ L) {s : ℂ} (hs : (1/2:ℝ) < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    (max (Real.sqrt (rightZeroFloor s N-16/(N:ℝ))-B) 0)^2-16*L+16/(N:ℝ) ≤
      subpowerWindowStopLoss N L (B*Real.sqrt ((N:ℝ)+1)) := by
  have hf := localized_mellin_floor (N := N) (by omega) hs hs1 hz
  have hm := max_le_max_right (0:ℝ) (sub_le_sub_right (Real.sqrt_le_sqrt hf) B)
  have hsquare := pow_le_pow_left₀ (le_max_right _ 0) hm 2
  have he := moving_strike_square_floor N hB
  have htail := subpowerWindow_omitted_le (H := B*Real.sqrt ((N:ℝ)+1)) hN hL
    (mul_nonneg hB (Real.sqrt_nonneg _))
  unfold rightZeroFloor
  linarith only [hsquare,he,htail]

/-- A tunable lower bound retaining the leading coefficient from the right zero. -/
theorem moving_strike_tilted_floor {N : ℕ} (hN : 2 ≤ N) {B L t : ℝ}
    (hB : 0 ≤ B) (hL : 1 ≤ L) (ht : 0 < t) (ht1 : t ≤ 1)
    {s : ℂ} (hs : (1/2:ℝ) < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    (1-t)*rightZeroFloor s N - (1-t)/t*B^2 - 16*L + t*(16/(N:ℝ)) ≤
      subpowerWindowStopLoss N L (B*Real.sqrt ((N:ℝ)+1)) := by
  let H := B*Real.sqrt ((N:ℝ)+1)
  have hH : 0 ≤ H := mul_nonneg hB (Real.sqrt_nonneg _)
  have hf := localized_mellin_floor (N := N) (by omega) hs hs1 hz
  change rightZeroFloor s N-16/(N:ℝ) ≤ interior N at hf
  have he := (mul_le_mul_of_nonneg_left hf (mul_nonneg ht.le (sub_nonneg.mpr ht1))).trans
    (interior_stopLoss_split N H t hH ht.le ht1)
  change t*(1-t)*(rightZeroFloor s N-16/(N:ℝ)) ≤
    (1-t)*((B*Real.sqrt ((N:ℝ)+1))^2/((N:ℝ)+1))+t*interiorStopLoss N H at he
  rw [physical_strike_square] at he
  have htail := mul_le_mul_of_nonneg_left (subpowerWindow_omitted_le hN hL hH) ht.le
  have hcancel : t*((1-t)/t) = 1-t := by field_simp [ht.ne']
  have hx := congrArg (fun x : ℝ => x*B^2) hcancel
  apply le_of_mul_le_mul_left (a := t) _ ht
  change _ ≤ t*subpowerWindowStopLoss N L H
  nlinarith only [he,htail,hx]

/-- Quantified liminf at least one, with a moving strike and moving upper endpoint. -/
theorem moving_strike_relative_floor (B L : ℕ → ℝ) (hB : ∀ᶠ N in atTop, 0 ≤ B N)
    (hL : ∀ᶠ N in atTop, 1 ≤ L N) (hBs : upperSubpower (fun N => (B N)^2))
    (hLs : upperSubpower L) {s : ℂ} (hs : (1/2:ℝ) < s.re) (hs1 : s ≠ 1)
    (hz : riemannZeta s = 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ N in atTop, 1-ε ≤ subpowerWindowStopLoss N (L N)
      (B N*Real.sqrt ((N:ℝ)+1))/rightZeroFloor s N := by
  let a := 2*s.re-1
  let c := a/‖s‖^2
  let t := ε/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hc : 0 < c := div_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hs0))
  have ht : 0 < t := half_pos hε
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  let D := (1-t)/t+16
  have hxlim := (tendsto_rpow_atTop (half_pos ha)).comp cast_succ_atTop
  filter_upwards [hB,hL,hBs (a/2) (half_pos ha),hLs (a/2) (half_pos ha),
    hxlim.eventually_ge_atTop (D/(t*c)),eventually_ge_atTop (2:ℕ)] with N hB0 hL1 hBx hLx hbig hN
  let X := ((N:ℝ)+1)^(a/2)
  have hX : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have heq : rightZeroFloor s N = c*(X*X) := by
    change c*((N:ℝ)+1)^a = _
    dsimp only [X]
    rw [←Real.rpow_add (by positivity : 0 < (N:ℝ)+1)]
    congr 2 <;> ring
  have hF : 0 < rightZeroFloor s N := heq.symm ▸ mul_pos hc (mul_pos hX hX)
  have hD : D ≤ X*(t*c) := (div_le_iff₀ (mul_pos ht hc)).mp hbig
  have hcost := mul_le_mul_of_nonneg_right hD hX.le
  have h₁ := mul_le_mul_of_nonneg_left hBx (div_nonneg (sub_nonneg.mpr ht1) ht.le)
  have h₂ := mul_le_mul_of_nonneg_left hLx (by norm_num : 0 ≤ (16:ℝ))
  have hfloor := moving_strike_tilted_floor hN hB0 hL1 ht ht1 hs hs1 hz
  have hn : 0 ≤ t*(16/(N:ℝ)) := mul_nonneg ht.le (by positivity)
  apply (le_div_iff₀ hF).mpr
  rw [heq] at hfloor ⊢
  change ((1-t)/t+16)*X ≤ (X*(t*c))*X at hcost
  change (1-t)/t*(B N)^2 ≤ (1-t)/t*X at h₁
  change 16*L N ≤ 16*X at h₂
  have hεeq : ε = t+t := by dsimp [t]; ring
  rw [hεeq]
  nlinarith only [hfloor,h₁,h₂,hcost,hn]

theorem riemannHypothesis_of_cofinal_moving_strike (B L : ℕ → ℝ)
    (hB : ∀ᶠ N in atTop, 0 ≤ B N) (hL : ∀ᶠ N in atTop, 1 ≤ L N)
    (hBs : upperSubpower (fun N => (B N)^2)) (hLs : upperSubpower L)
    (hsmall : ∀ a : ℝ, 0 < a → ∃ᶠ N in atTop,
      subpowerWindowStopLoss N (L N) (B N*Real.sqrt ((N:ℝ)+1)) ≤ ((N:ℝ)+1)^a) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_cofinal_subpower
  intro a ha
  have hh := half_pos ha
  have hbig := ((tendsto_rpow_atTop hh).comp cast_succ_atTop).eventually_ge_atTop (36:ℝ)
  apply ((hsmall (a/2) hh).and_eventually
    (hB.and (hL.and ((hBs (a/2) hh).and ((hLs (a/2) hh).and
      (hbig.and (eventually_ge_atTop (2:ℕ)))))))).mono
  rintro N ⟨hS,hB0,hL1,hBx,hLx,hX,hN⟩
  let X := ((N:ℝ)+1)^(a/2)
  have hp : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hm := mul_le_mul_of_nonneg_right hX hp.le
  have hi := interior_le_subpowerWindow hN hB0 hL1
  have hR : ((N:ℝ)+1)^a = X*X := by
    dsimp only [X]
    rw [←Real.rpow_add (by positivity : 0 < (N:ℝ)+1)]
    congr 1 <;> ring
  rw [hR]
  change 36*X ≤ X*X at hm
  change _ ≤ X at hS hBx hLx
  linarith only [hi,hS,hBx,hLx,hm,show 0 ≤ 32/(N:ℝ) by positivity]

end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
