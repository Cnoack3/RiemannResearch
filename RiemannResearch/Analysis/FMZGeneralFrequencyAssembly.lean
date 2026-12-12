import RiemannResearch.Analysis.ActualZeroLoglogRate
import RiemannResearch.Analysis.ActualFixedFrequencyLandau
import RiemannResearch.Analysis.ActualRationalFMZDomination
import RiemannResearch.Analysis.ActualConreyBaluyotConsequences
import RiemannResearch.Analysis.FourierWeakTail
import RiemannResearch.Analysis.ArithmeticWeightedFourierRemainder

/-!
# General real frequencies for the signed ordinate Fourier law

Ford–Meng–Zaharescu, *Simultaneous distribution of the fractional parts of
Riemann zeta zeros*, arXiv:1511.06814, Lemma 1, gives the bounded real
Landau band used here. After division by T sqrt(x) the nearest-prime-power
term is bounded and the error is
O(sqrt(x) log²(2xT)/T + log(2T)/(T sqrt(x) log(x))).
At x = exp u, exp(-log T/4) ≤ u ≤ log T/8, these errors vanish uniformly.
The other analytic input is any positive one-log Selberg density slope.
-/
noncomputable section
open Filter Set Zeta23 RiemannResearch.Fourier
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate

/-- The narrow, uniform consequence of the published real-base Landau formula.
There is no center, vector, Fourier coefficient or proposed limiting law in this input. -/
def RealLandauBand : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ v : ℝ,
    Real.exp (-(Real.log T)/4) ≤ v → v ≤ Real.log T/8 →
    ‖landauSum T v / (T : ℂ)‖ ≤ C

/-- For positive u the contribution is supported on integer logarithms, with
the actual von Mangoldt coefficient given by rationalLandauMain n 1. -/
noncomputable def positiveMain (u : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ n : ℕ, u = Real.log (n : ℝ) then -(rationalLandauMain h.choose 1) else 0

/-- The ordinate coefficient at each fixed positive frequency follows from the
unconditional horizontal comparison. -/
theorem positiveMain_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun T : ℝ => ordinateSum T u / (T : ℂ)) atTop (𝓝 (positiveMain u : ℂ)) := by
  classical
  have hl : Tendsto (fun T : ℝ => landauSum T u / (T : ℂ)) atTop (𝓝 (positiveMain u : ℂ)) := by
    unfold positiveMain
    split_ifs with h
    · let n := h.choose
      have he : u = Real.log (n : ℝ) := h.choose_spec
      have hn : 1 < n := by
        by_contra! hle
        interval_cases n <;> norm_num at he <;> linarith
      simpa [n, ← he] using
        (tendsto_rational_landau_div (n := n) (m := 1) (by decide) hn)
    · simpa using tendsto_landau_div_of_nonresonance hu (fun n he => h ⟨n, he⟩)
  have herr := tendsto_ordinate_landau_of_moving_loglog (fun _ => u)
    (by simpa using horizontalLogRate_tendsto_zero.const_mul (u ^ 2))
  simpa only [sub_div, sub_add_cancel, zero_add] using herr.add hl

/-- Orient the real-frequency test using conjugation at negative frequencies.
The zero-frequency character cancels against its orbit Haar mean. -/
def orient (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  if u = 0 then 0 else if 0 < u then f |u| else star (f |u|)

def ordinateMode (T u : ℝ) : ℂ := orient (fun v => ordinateSum T v / (T : ℂ)) u
def mainMode (u : ℝ) : ℂ := orient (fun v => (positiveMain v : ℂ)) u

theorem ordinateMode_eq (T u : ℝ) :
    ordinateMode T u = (ordinateSum T u - if u = 0 then (Ncount 0 T : ℂ) else 0) / (T : ℂ) := by
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · simp [ordinateMode, orient, hn.ne, not_lt_of_gt hn, abs_of_neg hn, ordinateSum_neg]
  · simp [ordinateMode, orient]
  · simp [ordinateMode, orient, hp.ne', hp, abs_of_pos hp]

theorem ordinateMode_limit (u : ℝ) :
    Tendsto (fun T : ℝ => ordinateMode T u) atTop (𝓝 (mainMode u)) := by
  by_cases hz : u = 0
  · subst u; simp [ordinateMode, mainMode, orient, tendsto_const_nhds]
  have H := positiveMain_limit (abs_pos.mpr hz)
  by_cases hp : 0 < u
  · simpa only [ordinateMode,mainMode,orient,if_neg hz,if_pos hp] using H
  · simpa only [ordinateMode,mainMode,orient,if_neg hz,if_neg hp] using H.star

private theorem norm_orient (f : ℝ → ℂ) (u : ℝ) :
    ‖orient f u‖ ≤ ‖f |u|‖ := by
  unfold orient
  split_ifs <;> simp

/-- The endpoint weak first moment makes the whole capped quadratic mass sublinear. -/
theorem capped_second_weak_tail {ι : Type*} (a : ι → ℂ) (w : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (hw : ∀ i, 0 ≤ w i)
    (ht : Tendsto (fun x : ℝ => x * modeTail a w x) atTop (𝓝 0)) :
    Tendsto (fun J : ℝ => (∑' i, ‖a i‖ * (min (w i) J)^2)/J) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually_lt_const (show 0 < ε/32 by linarith))
  let r := max 0 R
  let M := ∑' i, ‖a i‖
  have hconst : Tendsto (fun J : ℝ => (16*r^2*M)/J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop r, eventually_gt_atTop (0 : ℝ),
    hconst.eventually_lt_const (show 0 < ε/2 by linarith)] with J hrJ hJ hsmall
  have H := capped_second_le a w ha hw (le_max_left 0 R) hrJ
    (show 0 ≤ ε/32 by linarith) (fun t ht => (hR t ((le_max_right 0 R).trans ht.1)).le)
  change (∑' i, ‖a i‖ * (min (w i) J)^2) ≤ 16*r^2*M + 16*J*(ε/32) at H
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (tsum_nonneg (fun i => by positivity)) hJ.le)]
  apply (div_lt_iff₀ hJ).2
  have hs := (div_lt_iff₀ hJ).1 hsmall
  linarith

/-- Truncating the *test* before passing to its signed limit: near the origin
the quadratic envelope is bounded; the two discarded pieces have vanishing
total mass. The height parameter and mode set can be arbitrary. -/
theorem synthesis_of_quadratic_band {ι : Type*} (a : ι → ℂ) (w : ι → ℝ)
    (z : ℝ → ι → ℂ) (b : ι → ℂ) (J : ℝ → ℝ) {K : ℝ}
    (ha : Summable fun i => ‖a i‖) (hw : ∀ i, 0 ≤ w i)
    (hweak : Tendsto (fun x : ℝ => x * modeTail a w x) atTop (𝓝 0))
    (hJ : Tendsto J atTop atTop) (hK : 0 ≤ K)
    (hfix : ∀ i, Tendsto (fun T => z T i) atTop (𝓝 (b i)))
    (hband : ∀ᶠ T : ℝ in atTop, ∀ i, (w i ≤ J T →
       ‖z T i‖ ≤ K * (1 + (w i)^2 / J T)) ∧ ‖z T i‖ ≤ K * J T) :
    Tendsto (fun T => ∑' i, a i * z T i) atTop (𝓝 (∑' i, a i * b i)) := by
  classical
  let keep (T : ℝ) (i : ι) := w i ≤ J T ∧ (w i)^2 ≤ J T
  let v (T : ℝ) (i : ι) := if keep T i then z T i else 0
  have hv : Tendsto (fun T => ∑' i, a i * v T i) atTop (𝓝 (∑' i, a i * b i)) := by
    apply tendsto_tsum_of_dominated_convergence (ha.mul_right (2*K))
    · intro i
      apply ((hfix i).const_mul (a i)).congr'
      filter_upwards [hJ.eventually_ge_atTop (w i),hJ.eventually_ge_atTop ((w i)^2)] with T h₁ h₂
      simp [v,keep,h₁,h₂]
    · filter_upwards [hband,hJ.eventually_gt_atTop 0] with T hT hpos
      intro i
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases hk : keep T i
      · have hh := (hT i).1 hk.1
        have hr := (div_le_one hpos).2 hk.2
        simpa [v,hk] using hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hr hK] :
          K*(1+(w i)^2/J T) ≤ 2*K)
      · simp [v,hk,hK]
  have hcap := (capped_second_weak_tail a w ha hw hweak).comp hJ
  have htail := hweak.comp hJ
  have hbudget : Tendsto (fun T => 2*K*((∑' i, ‖a i‖*(min (w i) (J T))^2)/(J T)) +
      K*(J T * modeTail a w (J T))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,add_zero] using (hcap.const_mul (2*K)).add (htail.const_mul K)
  have he : Tendsto (fun T => (∑' i, a i * z T i) - ∑' i, a i * v T i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hbudget
    filter_upwards [hband,hJ.eventually_gt_atTop 0] with T hT hpos
    let Q := J T
    let m := fun i => ‖a i‖ * (min (w i) Q)^2
    let t := fun i => if Q < w i then ‖a i‖ else 0
    have hm := capped_second_summable ha hw hpos.le
    have ht := modeTail_summable ha w Q
    have hz : Summable (fun i => a i * z T i) := by
      apply (ha.mul_right (K*Q)).of_norm_bounded
      intro i; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hT i).2 (norm_nonneg _)
    have hv' : Summable (fun i => a i * v T i) := by
      apply (ha.mul_right (K*Q)).of_norm_bounded
      intro i; rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases hk : keep T i
      · simpa [v,hk] using (hT i).2
      · simp only [v,if_neg hk,norm_zero]
        exact mul_nonneg hK (show 0 ≤ Q from hpos.le)
    rw [←hz.tsum_sub hv']
    have hnorm : ‖∑' i, (a i*z T i - a i*v T i)‖ ≤
        (2*K/Q)*(∑' i,m i) + (K*Q)*(∑' i,t i) := by
      apply tsum_of_norm_bounded
        (((hm.hasSum.mul_left (2*K/Q)).add (ht.hasSum.mul_left (K*Q))))
      intro i
      change ‖a i*z T i - a i*v T i‖ ≤ (2*K/Q)*m i + (K*Q)*t i
      by_cases hk : keep T i
      · simp [v,hk,m,t]; split_ifs <;> positivity
      · simp only [v,if_neg hk,mul_zero,sub_zero,norm_mul]
        by_cases hlow : w i ≤ Q
        · have hsq : Q < (w i)^2 := lt_of_not_ge (fun h => hk ⟨hlow,h⟩)
          have hone : 1 ≤ (w i)^2/Q := (one_le_div hpos).2 hsq.le
          have hh := (hT i).1 hlow
          have h' : ‖z T i‖ ≤ (2*K/Q)*(w i)^2 := by
            calc
              _ ≤ K*(1+(w i)^2/Q) := hh
              _ ≤ K*((w i)^2/Q+(w i)^2/Q) :=
                mul_le_mul_of_nonneg_left (add_le_add hone (le_refl _)) hK
              _ = _ := by ring
          have h'' := mul_le_mul_of_nonneg_left h' (norm_nonneg (a i))
          simpa only [t,m,if_neg (not_lt_of_ge hlow),min_eq_left hlow,mul_zero,add_zero] using
            (show ‖a i‖*‖z T i‖ ≤ (2*K/Q)*(‖a i‖*(w i)^2) by nlinarith only [h''])
        · have hr := mul_le_mul_of_nonneg_left (hT i).2 (norm_nonneg (a i))
          simp only [t, if_pos (lt_of_not_ge hlow),m]
          have hnon : 0 ≤ (2*K/Q)*(‖a i‖*(min (w i) Q)^2) :=
            mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) hpos.le)
              (mul_nonneg (norm_nonneg (a i)) (sq_nonneg _))
          calc
            _ ≤ ‖a i‖*(K*Q) := hr
            _ = (K*Q)*‖a i‖ := by ring
            _ ≤ _ := le_add_of_nonneg_left hnon
    calc
      _ ≤ _ := hnorm
      _ = _ := by simp only [m,t,modeTail,Q]; ring
  simpa only [zero_add] using (he.add hv).congr' (Eventually.of_forall (fun T => sub_add_cancel _ _))

/-- Actual signed Fourier law for any countable family of real frequencies.
The frequency growth and nonzero lower bound are imposed only on active
coefficients. The general-vector choice is u(k)=2π k·α and w(k)=‖k‖∞. -/
theorem actual_FMZ_of_weak_tail {ι : Type*} (a : ι → ℂ) (w u : ι → ℝ)
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i)
    (ha : Summable fun i => ‖a i‖)
    (hweak : Tendsto (fun x : ℝ => x * modeTail a w x) atTop (𝓝 0))
    (hu : ∀ i, a i ≠ 0 → |u i| ≤ M*w i)
    (hfloor : ∀ i, a i ≠ 0 → u i ≠ 0 → Real.exp (-(A*(1+w i))) ≤ |u i|)
    (hlandau : RealLandauBand) {slope : ℝ} (hslope : 0 < slope) (hD : UniformSelbergDensity slope) :
    Tendsto (fun T : ℝ => ∑' i, a i * ordinateMode T (u i)) atTop
      (𝓝 (∑' i, a i * mainMode (u i))) := by
  classical
  let v (i : ι) := if a i = 0 then (0 : ℝ) else u i
  let B := 8 * (1 + A + M) + 2 * M / slope
  have hextra : 0 ≤ 2 * M / slope := by positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  obtain ⟨C,hC,hland⟩ := hlandau
  obtain ⟨D,hD₀,hdense⟩ := eventually_ordinate_landau_error_of_uniform_density_width
    slope (slope / 2) (by positivity) (by linarith) hD
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  let K := C+D*M^2+N*B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKC : C ≤ K := by
    dsimp [K]
    linarith [mul_nonneg hD₀ (sq_nonneg M), mul_nonneg hN.le hB.le]
  have hKD : D*M^2 ≤ K := by dsimp [K]; linarith [mul_nonneg hN.le hB.le]
  have hKN : N*B ≤ K := by dsimp [K]; linarith [mul_nonneg hD₀ (sq_nonneg M)]
  let J (T : ℝ) := Real.log T / B
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.atTop_div_const hB
  have hband : ∀ᶠ T : ℝ in atTop, ∀ i, (w i ≤ J T →
      ‖ordinateMode T (v i)‖ ≤ K * (1+(w i)^2/J T)) ∧ ‖ordinateMode T (v i)‖ ≤ K * J T := by
    filter_upwards [hland,hdense,eventually_ge_atTop (9:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (8*A),
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hl hd h₉ hLA hL
    have hJp : 0 < J T := div_pos hL hB
    have hJL : J T * B = Real.log T := div_mul_cancel₀ _ hB.ne'
    have hJle : J T ≤ Real.log T := by nlinarith [mul_nonneg (sub_nonneg.mpr hB1) hJp.le]
    intro i
    constructor
    · intro hi
      by_cases hv : v i = 0
      · simp [ordinateMode,orient,hv]; positivity
      have hact : a i ≠ 0 := fun hh => hv (by simp [v,hh])
      have hvu : v i = u i := if_neg hact
      have hupper := hu i hact
      have hlower := hfloor i hact (hvu ▸ hv)
      have hmJ : M*w i ≤ Real.log T/8 := by
        have t := mul_le_mul_of_nonneg_left hi hM
        have t' := mul_le_mul_of_nonneg_right (show M ≤ B/8 by dsimp [B]; linarith) hJp.le
        nlinarith only [t,t',hJL]
      have hAJ : A*w i ≤ Real.log T/8 := by
        have t := mul_le_mul_of_nonneg_left hi hA
        have t' := mul_le_mul_of_nonneg_right (show A ≤ B/8 by dsimp [B]; linarith) hJp.le
        nlinarith only [t,t',hJL]
      have huhi : |u i| ≤ Real.log T/8 := hupper.trans hmJ
      have hulo : Real.exp (-(Real.log T)/4) ≤ |u i| :=
        (Real.exp_le_exp.mpr (by nlinarith only [hAJ,hLA])).trans hlower
      have hwidth : M ≤ slope / 2 * B := by
        have he : 2 * M / slope * slope = 2 * M := div_mul_cancel₀ _ hslope.ne'
        dsimp [B]
        linarith only [he, mul_nonneg hslope.le (show 0 ≤ 1 + A + M by positivity)]
      have herr := hd |u i| (by
        rw [abs_abs, ← hJL, mul_comm (J T), ← mul_assoc]
        exact hupper.trans ((mul_le_mul_of_nonneg_left hi hM).trans
          (mul_le_mul_of_nonneg_right hwidth hJp.le)))
      have hsq : |u i|^2 ≤ (M*w i)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) hupper 2
      have hdiv : |u i|^2/Real.log T ≤ (M*w i)^2/J T :=
        div_le_div₀ (sq_nonneg _) hsq hJp hJle
      have hraw : ‖ordinateSum T |u i| / (T:ℂ)‖ ≤ D * |u i|^2/Real.log T + C := by
        calc
          _ = ‖(ordinateSum T |u i| - landauSum T |u i|)/(T:ℂ) + landauSum T |u i|/(T:ℂ)‖ := by
            congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add herr (hl _ hulo huhi))
      calc
        ‖ordinateMode T (v i)‖ ≤ ‖ordinateSum T |u i|/(T:ℂ)‖ := by
          rw [hvu]; exact norm_orient _ _
        _ ≤ D * |u i|^2/Real.log T + C := hraw
        _ ≤ D*((M*w i)^2/J T)+C := by
          calc
            _ = D*(|u i|^2/Real.log T)+C := by ring
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdiv hD₀) (le_refl C)
        _ ≤ K*(1+(w i)^2/J T) := by
          have hh := mul_le_mul_of_nonneg_right hKD (div_nonneg (sq_nonneg (w i)) hJp.le)
          calc
            _ = C + D*M^2*((w i)^2/J T) := by ring
            _ ≤ K + K*((w i)^2/J T) := add_le_add hKC hh
            _ = _ := by ring
    · calc
        _ ≤ ‖ordinateSum T |v i|/(T:ℂ)‖ := norm_orient _ _
        _ ≤ N*Real.log T := hcount T _ h₉
        _ = (N*B)*J T := by rw [←hJL]; ring
        _ ≤ K*J T := mul_le_mul_of_nonneg_right hKN hJp.le
  have H := synthesis_of_quadratic_band a w (fun T i => ordinateMode T (v i))
    (fun i => mainMode (v i)) J ha hw hweak hJ hK (fun i => ordinateMode_limit _) hband
  have eqz (T : ℝ) : (∑' i, a i * ordinateMode T (v i)) = ∑' i, a i * ordinateMode T (u i) := by
    apply tsum_congr; intro i
    by_cases hh : a i = 0 <;> simp [v,hh]
  have eqb : (∑' i, a i * mainMode (v i)) = ∑' i, a i * mainMode (u i) := by
    apply tsum_congr; intro i
    by_cases hh : a i = 0 <;> simp [v,hh]
  simpa only [eqz,eqb] using H

end RiemannResearch.Analysis.GeneralFrequencyFMZ
