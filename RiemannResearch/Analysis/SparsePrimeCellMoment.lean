import RiemannResearch.Analysis.SparsePrimeCellPassage
import RiemannResearch.Analysis.ActualZeroLoglogRate

/-!
# Cumulative first moments of the four-prime passage

The sampling law counts actual positive-height zeta zeros with their
analytic multiplicities. A fixed occurrence to the right of the critical
line gives a diverging first moment for either marked field. The estimates
below use a coarse bound for the background primes. This suffices because
the log of a substituted prime grows faster than every constant times log T.
-/
noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate

/-- Expectation under uniform sampling of zero occurrences up to T. -/
def prefixMean (T : ℝ) (f : ℂ → ℝ) : ℝ := realSum T f / (Ncount 0 T : ℝ)

theorem mean_mono (T : ℝ) {f g : ℂ → ℝ}
    (h : ∀ ρ ∈ ActualZeroOrdinate.cutoff T, f ρ ≤ g ρ) :
    prefixMean T f ≤ prefixMean T g :=
  div_le_div_of_nonneg_right (realSum_mono T f g h) (Nat.cast_nonneg _)

theorem mean_zero_on_cutoff (T : ℝ) {f : ℂ → ℝ}
    (h : ∀ ρ ∈ ActualZeroOrdinate.cutoff T, f ρ = 0) : prefixMean T f = 0 := by
  have hz : realSum T f = 0 :=
    Finset.sum_eq_zero (fun ρ hρ => by rw [h ρ hρ, mul_zero])
  simp [prefixMean, hz]

theorem mean_add_const (T a : ℝ) (f : ℂ → ℝ) (hN : (Ncount 0 T : ℝ) ≠ 0) :
    prefixMean T (fun ρ => f ρ + a) = prefixMean T f + a := by
  unfold prefixMean
  rw [realSum_eq_copies, realSum_eq_copies, Finset.sum_add_distrib, add_div]
  simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul]
  field_simp

theorem zero_line_iff :
    (∀ T : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff T, ρ.re = 1/2) ↔ RiemannHypothesis :=
  MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH

private theorem fixed_right_zero (h : ¬RiemannHypothesis) :
    ∃ S : ℝ, ∃ ρ ∈ ActualZeroOrdinate.cutoff S, 1/2 < ρ.re := by
  by_contra! hn
  apply h (zero_line_iff.mp ?_)
  intro T ρ hρ
  have a := hn T ρ hρ
  have b := hn T (reflect ρ) (reflect_mem hρ)
  rw [reflect_re] at b
  linarith

private theorem dimension_le_log :
    ∀ᶠ T : ℝ in atTop, (dimension (rows T) (mesh T) : ℝ) ≤ Real.log T := by
  have hs := (loglog_power_over_log 4).const_mul 3
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    hs.eventually_le_const (by norm_num : (3:ℝ)*0 < 1)] with T hX hL hsmall
  let X := Real.log (Real.log T)
  have hx : 1 ≤ X := hX
  have hfloor : (rows T : ℝ) ≤ X ^ (1/5 : ℝ) := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hx) _)
  have hpow : X ^ (1/5 : ℝ) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show (1/5:ℝ) ≤ 1 by norm_num)
  have hn : (rows T : ℝ) ≤ X := hfloor.trans hpow
  have hD : (dimension (rows T) (mesh T) : ℝ) ≤ 3 * X ^ 4 := by
    simp only [dimension, mesh, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 3 * X * X ^ 3 := by gcongr
      _ = _ := by ring
  apply hD.trans
  have hq : 3 * X^4 / Real.log T ≤ 1 := by simpa only [mul_div_assoc] using hsmall
  simpa only [one_mul] using (div_le_iff₀ hL).mp hq

private theorem count_le_square :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) ≤ T^2 := by
  obtain ⟨C,hC,hb⟩ := exists_count_le_height_log
  have hz : Tendsto (fun T : ℝ => C * (Real.log (T+3)/T)) atTop (𝓝 0) := by
    simpa using (shifted_log_pow_div_self_tendsto_zero 1).const_mul C
  filter_upwards [eventually_ge_atTop (9:ℝ), hz.eventually_le_const (by norm_num : (0:ℝ)<1)]
    with T hT hsmall
  have hp : 0 < T := by linarith
  have h1 : C * Real.log (T+3) ≤ T := by
    have := (div_le_iff₀ hp).mp (show C * Real.log (T+3) / T ≤ 1 by
      simpa only [mul_div_assoc] using hsmall)
    linarith
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_log hp (show T ≤ T+3 by linarith)) hC.le
  have h3 := mul_le_mul_of_nonneg_right (h2.trans h1) hp.le
  calc
    _ ≤ C * T * Real.log T := hb T hT
    _ ≤ _ := by nlinarith only [h3]

theorem eventual_dimensions :
    ∀ᶠ T : ℝ in atTop, 5 ≤ rows T ∧ 0 < mesh T ∧
      (rows T : ℝ) ≤ T ∧ (mesh T : ℝ) ≤ T ∧
      (dimension (rows T) (mesh T):ℝ) ≤ T ∧ Real.exp (dimension (rows T) (mesh T) : ℝ) ≤ T := by
  filter_upwards [dimension_le_log, (rowCount_tendsto (by norm_num : (0:ℝ)<1/5)).eventually_ge_atTop 5,
    eventually_ge_atTop (64:ℝ)] with T hD hn hT
  change 5 ≤ rows T at hn
  have hn1 : 1 ≤ rows T := by omega
  have hm : 0 < mesh T := pow_pos (by omega : 0 < rows T) _
  have hr := Nat.le_mul_of_pos_right (3*rows T) hm
  have hs := Nat.le_mul_of_pos_left (mesh T) (by omega : 0 < 3*rows T)
  have hnD : rows T ≤ dimension (rows T) (mesh T) := by unfold dimension; omega
  have hmD : mesh T ≤ dimension (rows T) (mesh T) := hs
  have hp : 0 < T := by linarith
  have hDT := hD.trans (by linarith [Real.log_le_sub_one_of_pos hp] : Real.log T ≤ T)
  exact ⟨hn, hm, (by exact_mod_cast hnD : (rows T:ℝ) ≤ (dimension (rows T) (mesh T):ℝ)).trans hDT,
    (by exact_mod_cast hmD : (mesh T:ℝ) ≤ (dimension (rows T) (mesh T):ℝ)).trans hDT,
    hDT, (Real.exp_le_exp.mpr hD).trans_eq (Real.exp_log hp)⟩

private theorem spike_reward_power (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop, ∀ j : Fin 4, T^k ≤ Real.exp (d * spikeLog T j) / 64 := by
  have hr : Tendsto (fun T : ℝ => (rows T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (rowCount_tendsto (by norm_num : (0:ℝ)<1/5))
  have hh := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hr)).eventually_ge_atTop
    (((k:ℝ)+1)/d)
  filter_upwards [hh, eventually_ge_atTop (64:ℝ)] with T h hT j
  have hp : 0 < T := by linarith
  have hL := Real.log_nonneg (show 1 ≤ T by linarith)
  have hs : 0 ≤ spikeScale T := mul_nonneg hL (Real.sqrt_nonneg _)
  have hk : (k:ℝ)+1 ≤ Real.sqrt (Real.log (rows T:ℝ)) * d := (div_le_iff₀ hd).mp h
  have e1 : spikeScale T ≤ ((j.val+1 : ℕ) : ℝ) * spikeScale T := by
    have hj : (1:ℝ) ≤ ((j.val+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j.val)
    simpa using mul_le_mul_of_nonneg_right hj hs
  have e2 := mul_le_mul_of_nonneg_left (e1.trans (le_spikeLog T j)) hd.le
  have he : T^(k+1) ≤ Real.exp (d*spikeLog T j) := by
    calc
      T^(k+1) = Real.exp (((k+1:ℕ):ℝ)*Real.log T) := by rw [Real.exp_nat_mul, Real.exp_log hp]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        push_cast
        have e3 := mul_le_mul_of_nonneg_right hk hL
        unfold spikeScale at e2
        nlinarith only [e2, e3])
  have h64 : 64 * T^k ≤ T^(k+1) := by
    rw [pow_succ, mul_comm (64:ℝ)]
    exact mul_le_mul_of_nonneg_left hT (pow_nonneg hp.le _)
  linarith

/-- A fixed zero to the right gives excess above every fixed power of height.
The row realizing the lower estimate may change with the height. -/
theorem fixed_excess_large (v : View) (hv : v ≠ .orbit) (order : RowOrder)
    {S : ℝ} {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff S) (hδ : 1/2 < ρ.re)
    (k : ℕ := 8) : ∀ᶠ T : ℝ in atTop, T^k ≤ excess v order T ρ := by
  let d := ρ.re-1/2
  have hd : 0 < d := sub_pos.mpr hδ
  have hd1 : |d| ≤ 1 := (displacement_lt_half hρ).le.trans (by norm_num)
  filter_upwards [eventual_dimensions, spike_reward_power (k+3) hd, eventually_exists_spike_cos ρ.im,
    eventually_ge_atTop (64:ℝ)] with T hdim hpow hc hT
  obtain ⟨hn, hm, hnT, hmT, hDT, heD⟩ := hdim
  obtain ⟨j,hj⟩ := hc
  let n := rows T
  let m := mesh T
  let D := (dimension n m : ℝ)
  change 5 ≤ n at hn
  change 0 < m at hm
  change (m : ℝ) ≤ T at hmT
  change D ≤ T at hDT
  change Real.exp D ≤ T at heD
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have hs0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hsT : Real.sqrt m ≤ T := (Real.sqrt_le_iff).mpr ⟨h0, hmT.trans
    (by nlinarith only [mul_le_mul_of_nonneg_left h1 h0] : T ≤ T^2)⟩
  have hmarked := favorable_passage_lower v hv order T d ρ.im (n:=n) (m:=m)
    (by omega : 4 ≤ n) hm hd1 j hj
  have horbit := orbit_passage_upper order T d ρ.im (n:=n) (m:=m) (by omega : 0 < n)
  have hbg : ((3*m : ℕ):ℝ) * (2*Real.exp D) ≤ 6 * T^2 := by
    have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg _
    have h := mul_le_mul hmT heD (Real.exp_pos _).le h0
    push_cast
    nlinarith only [h]
  have hmesh : T^k * Real.sqrt m ≤ T^(k+2) := calc
    _ ≤ T^k*T := mul_le_mul_of_nonneg_left hsT (pow_nonneg h0 _)
    _ = T^(k+1) := (pow_succ T k).symm
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  have hbgpow : T^2 ≤ T^(k+2) := pow_le_pow_right₀ h1 (by omega)
  have hTpow : T ≤ T^(k+2) := by
    simpa only [pow_one] using (pow_le_pow_right₀ h1 (show 1 ≤ k+2 by omega))
  have hbudget : 9*T^(k+2) ≤ T^(k+3) := calc
    _ ≤ T*T^(k+2) := mul_le_mul_of_nonneg_right (by linarith : 9 ≤ T) (pow_nonneg h0 _)
    _ = T^(k+3) := by rw [pow_succ T (k+2), mul_comm]
  have gap : T^k * Real.sqrt m + ((3*m:ℕ):ℝ)*(2*Real.exp D) + 2*D ≤
      Real.exp (d*spikeLog T j)/64 := by
    apply le_trans _ (hbudget.trans (hpow j))
    linarith only [hmesh, hbg, hbgpow, hTpow, hDT]
  have hraw : T^k ≤ rawOrigin v order T ρ - rawOrigin .orbit order T ρ := by
    apply le_trans _ (sub_le_sub hmarked horbit)
    rw [← sub_div]
    apply (le_div_iff₀ hs0).mpr
    linarith only [gap]
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hscale : 1 ≤ (n:ℝ)^(1/6:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  apply le_trans _ (le_max_right _ _)
  simpa only [one_mul] using mul_le_mul hscale hraw (pow_nonneg h0 k)
    ((zero_le_one.trans hscale))

/-- A single off-line zero forces the actual cumulative first moment above every fixed power. -/
theorem mean_excess_large (v : View) (hv : v ≠ .orbit) (order : RowOrder)
    (h : ¬RiemannHypothesis) (k : ℕ := 6) :
    ∀ᶠ T : ℝ in atTop, T^k ≤ prefixMean T (excess v order T) := by
  obtain ⟨S, ρ, hρ, hδ⟩ := fixed_right_zero h
  filter_upwards [fixed_excess_large v hv order hρ hδ (k+2), count_le_square,
    eventually_ge_atTop S, eventually_ge_atTop (64:ℝ)] with T hZ hN hST hT
  have hρT : ρ ∈ ActualZeroOrdinate.cutoff T := by
    obtain ⟨hz, him, hS⟩ := mem_cutoff.mp hρ
    exact mem_cutoff.mpr ⟨hz, him, hS.trans hST⟩
  have hm : (1:ℝ) ≤ (zeroMult ρ:ℝ) := by exact_mod_cast multiplicity_pos hρT
  have hs := Finset.single_le_sum (fun σ (_ : σ ∈ ActualZeroOrdinate.cutoff T) =>
    mul_nonneg (Nat.cast_nonneg (zeroMult σ) : (0:ℝ) ≤ (zeroMult σ:ℝ))
      (excess_nonneg v order T σ)) hρT
  have hmz : excess v order T ρ ≤ (zeroMult ρ : ℝ) * excess v order T ρ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (excess_nonneg v order T ρ)
  have hsz : excess v order T ρ ≤ realSum T (excess v order T) := hmz.trans hs
  have hc := Finset.single_le_sum (fun σ (_ : σ ∈ ActualZeroOrdinate.cutoff T) =>
    Nat.zero_le (zeroMult σ)) hρT
  rw [← count_eq_sum] at hc
  have hnp : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast (multiplicity_pos hρT).trans_le hc
  apply (le_div_iff₀ hnp).mpr
  have ht : 0 ≤ T := by linarith
  calc
    T^k * (Ncount 0 T : ℝ) ≤ T^k*T^2 := mul_le_mul_of_nonneg_left hN (pow_nonneg ht _)
    _ = T^(k+2) := (pow_add T k 2).symm
    _ ≤ _ := hZ.trans hsz

theorem excess_mean_tendsto_of_not_RH (v : View) (hv : v ≠ .orbit) (order : RowOrder)
    (h : ¬RiemannHypothesis) : Tendsto (fun T => prefixMean T (excess v order T)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [mean_excess_large v hv order h, eventually_ge_atTop (max 1 b)] with T hT hb
  have h1 := (le_max_left 1 b).trans hb
  have hpow : T ≤ T^6 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h1 (show 1 ≤ 6 by decide))
  exact ((le_max_right 1 b).trans hb).trans (hpow.trans hT)

theorem excess_zero_of_RH (v : View) (order : RowOrder) (h : RiemannHypothesis)
    (T : ℝ) (ρ : ℂ) (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) : excess v order T ρ = 0 :=
  excess_zero_on_line v order T ρ (zero_line_iff.mpr h T ρ hρ)

/-- An eventual family is uniformly integrable when its indicator tails can
be made uniformly small by increasing the truncation level. -/
def PrefixUI (Z : ℝ → ℂ → ℝ) : Prop :=
  ∃ T₀ : ℝ, ∀ ε > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ b ≥ A, ∀ T ≥ T₀,
    prefixMean T (fun ρ => if b < Z T ρ then Z T ρ else 0) ≤ ε

def CofinalMeanBound (Z : ℝ → ℂ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ H : ℝ, ∃ T ≥ H, prefixMean T (Z T) ≤ B

theorem excess_cofinalMeanBound_iff_RH (v : View) (hv : v ≠ .orbit) (order : RowOrder) :
    CofinalMeanBound (excess v order) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra h
    obtain ⟨H,hH⟩ := eventually_atTop.1
      ((excess_mean_tendsto_of_not_RH v hv order h).eventually_gt_atTop B)
    obtain ⟨T,hT,h⟩ := hB H
    exact (hH T hT).not_ge h
  · intro h
    refine ⟨0, fun H => ⟨H, le_rfl, le_of_eq ?_⟩⟩
    exact mean_zero_on_cutoff _ (excess_zero_of_RH v order h H)

/-- A polynomial envelope on arbitrarily large heights suffices for a constant envelope. -/
theorem excess_cofinalMeanBound_iff_polynomial (v : View) (hv : v ≠ .orbit) (order : RowOrder) :
    CofinalMeanBound (excess v order) ↔
      ∃ k : ℕ, ∃ C : ℝ, ∃ᶠ T : ℝ in atTop, prefixMean T (excess v order T) ≤ C*T^k := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨0,B,frequently_atTop.2 ?_⟩
    simpa using hB
  · rintro ⟨k,C,h⟩
    apply (excess_cofinalMeanBound_iff_RH v hv order).mpr
    by_contra hr
    obtain ⟨T,hupper,hlower,hT⟩ :=
      (h.and_eventually ((mean_excess_large v hv order hr (k+1)).and
        (eventually_gt_atTop (max C 0)))).exists
    have hp : 0 < T^k := pow_pos ((le_max_right C 0).trans_lt hT) _
    have hstrict := mul_lt_mul_of_pos_right ((le_max_left C 0).trans_lt hT) hp
    rw [pow_succ] at hlower
    linarith only [hstrict,hupper,hlower,mul_comm T (T^k)]

/-- Removing any fixed nonnegative cutoff can reduce a normalized first
moment by at most that cutoff. Empty prefixes obey the same inequality. -/
theorem mean_excess_above (Z : ℂ → ℝ) (T A : ℝ) (hA : 0 ≤ A) :
    prefixMean T Z - A ≤ prefixMean T (fun ρ => max 0 (Z ρ - A)) := by
  by_cases hN : (Ncount 0 T : ℝ) = 0
  · simp [prefixMean, hN, hA]
  · have h := mean_mono T (f := Z) (g := fun ρ => max 0 (Z ρ - A) + A)
      (fun ρ _ => by linarith [le_max_right 0 (Z ρ-A)])
    rw [mean_add_const T A (fun ρ => max 0 (Z ρ-A)) hN] at h
    linarith

theorem excess_truncated_mean_tendsto (v : View) (hv : v ≠ .orbit) (order : RowOrder)
    (h : ¬RiemannHypothesis) (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun T => prefixMean T (fun ρ => max 0 (excess v order T ρ - A))) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(excess_mean_tendsto_of_not_RH v hv order h).eventually_ge_atTop (b+A)]
    with T hb
  linarith [mean_excess_above (excess v order T) T A hA]

theorem excess_prefixUI_iff_RH (v : View) (hv : v ≠ .orbit) (order : RowOrder) :
    PrefixUI (excess v order) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨T₀,hUI⟩
    by_contra h
    obtain ⟨A,hA,hbound⟩ := hUI 1 zero_lt_one
    have hlim := excess_truncated_mean_tendsto v hv order h A hA
    obtain ⟨T, hlarge, hT⟩ := ((hlim.eventually_gt_atTop 1).and (eventually_ge_atTop T₀)).exists
    have hle := mean_mono T (f := fun ρ => max 0 (excess v order T ρ-A))
      (g := fun ρ => if A < excess v order T ρ then excess v order T ρ else 0)
      (fun ρ _ => by split_ifs with hh <;> grind [excess_nonneg v order T ρ])
    exact hlarge.not_ge (hle.trans (hbound A le_rfl T hT))
  · intro h
    refine ⟨0, fun ε hε => ⟨0, le_rfl, fun b hb T _ => ?_⟩⟩
    have hz : prefixMean T (fun ρ => if b < excess v order T ρ then excess v order T ρ else 0) = 0 :=
      mean_zero_on_cutoff T (fun ρ hρ => by simp [excess_zero_of_RH v order h T ρ hρ])
    exact hz.le.trans hε.le

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
