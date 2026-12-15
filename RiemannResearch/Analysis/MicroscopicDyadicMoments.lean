import RiemannResearch.Analysis.MicroscopicMomentEnvelope
import Mathlib.Tactic

/-! # Unconditional fixed moments of zeta counts at microscopic scale

This proves the dyadic moment statement used in DyadicOrdinateFourthMoment
(compare Arias de Reyna and Rodgers, arXiv:2311.13441v2, Corollary 35).
Here the analytic input comes from the square-root mollifier and disk
propagation. Every height counts with its full analytic multiplicity.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
namespace RiemannResearch.Analysis.VerticalDisk
open ActualZeroOrdinate ActualZeroWindowVariance MicroscopicCountTail MicroscopicRankCover

theorem fullCount_integrable (p : ℕ) {a b h : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t => (Ncount t (t + h) : ℝ) ^ (p + 2)) volume a b := by
  apply (actual_window_pow_add_two_integrable (b+h) h p).intervalIntegrable.congr_ae
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [ae_actualWindowCount_eq_count_min (b+h) h] with t he ht
  rw [uIoc_of_le hab] at ht
  have hm : t ∈ Ioc 0 (b+h) := ⟨ha.trans_lt ht.1, by linarith [ht.2]⟩
  change (actualWindowCount (b+h) h t) ^ (p + 2) = _
  rw [he hm, min_eq_right (by linarith [ht.2])]

private theorem oneUnit {T h t C : ℝ} (ht : 8 ≤ T) (hh : h ≤ 1)
    (hit : t ∈ Icc (T/2) T) (hC : 1 ≤ C)
    (hc : ∀ u : ℝ, (Ncount u (u+1):ℝ) ≤ C * Real.log (|u|+3)) :
    (Ncount t (t+h):ℝ) ≤ (2*C)*Real.log T := by
  have ht0 : 0 < T := by linarith
  have ht' : 0 ≤ t := by linarith [hit.1]
  have hw : (Ncount t (t+h):ℝ) ≤ (Ncount t (t+1):ℝ) := by
    exact_mod_cast Ncount_mono (a:=t) (c:=t) le_rfl (add_le_add_right hh t)
  apply (hw.trans (hc t)).trans
  rw [abs_of_nonneg ht']
  have hl := Real.log_le_log (show 0 < t+3 by linarith)
    (show t+3 ≤ T^2 by nlinarith [hit.2])
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  linarith only [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ C)]

private theorem end_integral (p : ℕ) {a b T h C : ℝ} (ht : 8 ≤ T) (hh0 : 0 ≤ h) (hh : h ≤ 1)
    (ha : T/2 ≤ a) (hb : b ≤ T) (he : b-a = 1) (hC : 1 ≤ C)
    (hc : ∀ u : ℝ, (Ncount u (u+1):ℝ) ≤ C * Real.log (|u|+3))
    (hpow : Real.log T ^ (p+2) ≤ T) :
    (∫ t in a..b, (Ncount t (t+h):ℝ) ^ (p+2)) ≤ (2*C)^(p+2) * T := by
  have hab : a ≤ b := by linarith
  have hi : IntervalIntegrable (fun _ => (2*C*Real.log T)^(p+2)) volume a b :=
    intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on hab
    (fullCount_integrable p (by linarith) hab hh0) hi (fun t h' =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (oneUnit ht hh ⟨ha.trans h'.1,h'.2.trans hb⟩ hC hc) _)).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, he, one_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg (by linarith) _)

/-- With a constant independent of the starting level m, all widths
through m/log T are allowed once T is sufficiently large in terms of m. -/
theorem dyadic_block_moments (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, 2 ≤ m → ∀ᶠ T : ℝ in atTop,
      ∀ h : ℝ, 0 ≤ h → h ≤ m/Real.log T →
        (∫ t in T/2..T, (Ncount t (t+h):ℝ)^(p+2)) ≤ (weight (p+2) m + D)*T := by
  let n := p+2
  let B : ℝ := 2*(n:ℝ)+1
  obtain ⟨D,hD,hcost⟩ := microscopic_crowding (B:=B) (by unfold B; positivity)
  obtain ⟨C,hC,hc⟩ := local_zero_count
  have hc0 : 0 < C := by linarith
  refine ⟨weightTotal n * D + (2*C)^n * D + 2*(2*C)^n,
    by have := weightTotal_nonneg n; positivity,?_⟩
  intro m hm
  have hp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    Real.tendsto_log_atTop).eventually_le_const (by norm_num : (0:ℝ) < 1)
  filter_upwards [hcost,eventually_ge_atTop (8:ℝ),hp,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (m:ℝ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (m:ℝ))] with T hcost ht hp hl hll
  change (m:ℝ) ≤ Real.log (Real.log T) at hll
  have ht0 : 0 < T := by linarith
  have hl0 := Real.log_pos (by linarith : 1 < T)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by unfold n; omega)
  have hpow : Real.log T ^ n ≤ T := by
    change Real.log T ^ n * Real.exp (-Real.log T) ≤ 1 at hp
    rw [Real.exp_neg, Real.exp_log ht0, ← div_eq_mul_inv, div_le_iff₀ ht0,one_mul] at hp
    exact hp
  let K := ⌊B * Real.log (Real.log T)⌋₊
  have hK : (K:ℝ) ≤ B*Real.log (Real.log T) :=
    Nat.floor_le (mul_nonneg (by unfold B; positivity) (by linarith))
  have hK' : B*Real.log (Real.log T) < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hlK : 2*(n:ℝ)*Real.log (Real.log T) ≤ K := by unfold B at hK'; linarith
  have hmK : m ≤ K := by
    have hb : (m:ℝ) ≤ K := by
      nlinarith only [hlK, hll, hm', mul_nonneg (sub_nonneg.mpr hn)
        (show 0 ≤ Real.log (Real.log T) by linarith)]
    exact_mod_cast hb
  have hlast : (2*C*Real.log T)^n * Real.exp (-(K:ℝ)/2) ≤ (2*C)^n := by
    have hu : Real.log T ^ n ≤ Real.exp ((K:ℝ)/2) := by
      have he := Real.exp_le_exp.mpr
        (show (n:ℝ)*Real.log (Real.log T) ≤ (K:ℝ)/2 by linarith)
      rwa [Real.exp_nat_mul,Real.exp_log hl0] at he
    rw [mul_pow, mul_assoc, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (Real.exp_pos _)).mpr
      (by rw [one_mul]; exact hu))
  intro h hh0 hh
  have hh' : h ≤ 1 := hh.trans ((div_le_one hl0).mpr hl)
  have hi := fullCount_integrable p (h:=h) (by linarith : 0 ≤ T/2+1)
    (by linarith : T/2+1 ≤ T-1) hh0
  have hw := integrated_envelope (n:=n) (T:=T) hm hmK
    (by linarith : T/2+1 ≤ T-1) (by linarith) hD.le hlast
    (fun t => (Ncount t (t+h):ℝ)) (cost T) hi
    (fun t h' => ⟨Nat.cast_nonneg _,oneUnit ht hh'
      ⟨by linarith [h'.1],by linarith [h'.2]⟩ hC hc⟩)
    (cost_nonneg T) (by
      intro k hk
      obtain ⟨hmk,hkK⟩ := Finset.mem_Icc.mp hk
      obtain ⟨h1,h2,h3⟩ := hcost k (hm.trans hmk)
        (le_trans (by exact_mod_cast hkK : (k:ℝ) ≤ K) hK)
      exact ⟨h1,h2,fun t h' => h3 t h' h (hh.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hmk) hl0.le))⟩)
  have hx := end_integral p ht hh0 hh' le_rfl (by linarith : T/2+1 ≤ T) (by ring) hC hc hpow
  have hz := end_integral p ht hh0 hh' (by linarith : T/2 ≤ T-1) le_rfl (by ring) hC hc hpow
  have hi' := fullCount_integrable p (h:=h) (by linarith : 0 ≤ T/2)
    (by linarith : T/2 ≤ T-1) hh0
  rw [← intervalIntegral.integral_add_adjacent_intervals hi'
    (fullCount_integrable p (by linarith) (by linarith) hh0),
    ← intervalIntegral.integral_add_adjacent_intervals
      (fullCount_integrable p (by linarith) (by linarith) hh0) hi]
  dsimp only [n] at hw ⊢
  linarith only [hx,hw,hz]

/-- All dyadic heights, with a separate finite initial segment. -/
theorem dyadic_count_moments (p : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ DyadicOrdinateCountMoment p A C := by
  obtain ⟨D,hD,h⟩ := dyadic_block_moments p
  let m := ⌈2*A⌉₊ + 2
  have hm : 2 ≤ m := by unfold m; omega
  have hm' : 2*A ≤ (m:ℝ) := by
    unfold m
    push_cast
    linarith [Nat.le_ceil (2*A)]
  obtain ⟨H,hh⟩ := eventually_atTop.mp (h m hm)
  let M := (Ncount 0 (H + A/Real.log 3):ℝ)^(p+2)
  let C := weight (p+2) m + D
  have hM : 0 ≤ M := by unfold M; positivity
  have hC : 0 ≤ C := add_nonneg (weight_nonneg _ _) hD
  refine ⟨2*C+M,by positivity,?_⟩
  intro U hu
  have hu0 : 0 < U := by linarith
  have hl := Real.log_pos (show 1 < U by linarith)
  have hl3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have h0 : 0 ≤ A/Real.log U := by positivity
  by_cases hbig : H ≤ 2*U
  · have hU := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ U)
    have hle : A/Real.log U ≤ m/Real.log (2*U) := by
      apply (div_le_div_iff₀ hl (Real.log_pos (by linarith : 1<2*U))).mpr
      rw [Real.log_mul (by norm_num) hu0.ne']
      linarith only [mul_le_mul_of_nonneg_left hU ha,mul_le_mul_of_nonneg_right hm' hl.le]
    have hi := hh (2*U) hbig _ h0 hle
    rw [show 2*U/2=U by ring] at hi
    apply hi.trans
    change C*(2*U) ≤ _
    linarith only [mul_nonneg hM hu0.le]
  · have hh3 := div_le_div_of_nonneg_left ha hl3 (Real.log_le_log (by norm_num) hu)
    have hab : U ≤ 2*U := by linarith
    have hi : IntervalIntegrable (fun _ => M) volume U (2*U) := intervalIntegrable_const
    refine (intervalIntegral.integral_mono_on hab
      (fullCount_integrable p hu0.le hab h0) hi ?_).trans ?_
    · intro t ht
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast Ncount_mono (a:=t) (b:=t+A/Real.log U) (c:=0) (d:=H+A/Real.log 3)
        (hu0.le.trans ht.1) (by linarith [ht.2])
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith only [mul_nonneg hC hu0.le]

theorem rank_window_moments {r : ℝ} (hr : 0 ≤ r) (p : ℕ) :
    BoundedRankWindowMoment r p := by
  obtain ⟨C,hC,hd⟩ := dyadic_count_moments p (A:=2*Real.pi*r) (by positivity)
  exact boundedRankWindowMoment_of_dyadic p hr hC hd

/-- info: 'RiemannResearch.Analysis.VerticalDisk.dyadic_count_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_count_moments

end RiemannResearch.Analysis.VerticalDisk
