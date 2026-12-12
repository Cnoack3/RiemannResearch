import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.FMZRealLandauProof
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement
import RiemannResearch.RH.WeilExplicitFormula.Chebyshev

/-! # Concentration of the full Selberg Landau error at the edge of the band

For the Landau estimate see `FMZRealLandauProof`. For the signed covariance
normalization see `RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md`. The
bound from the real-frequency formula leaves room for a signed scalar
at frequency one. We retain it explicitly at every fixed width.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ZeroOrdinate GeneralFrequencyFMZ

/-- Real part of the centered Landau error at one prime. -/
def modeError (T : ℝ) (p : ℕ) : ℝ :=
  (landauSum T (Real.log p) + (T * rationalLandauMain p 1 : ℝ)).re

/-- The sign in the complete-window formula is minus this error. -/
def landauError (T q : ℝ) : ℝ :=
  ∑ p ∈ primeCutoff (2*T), traceWeight T (shift T q) p * modeError T p

private theorem mode_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ p ∈ primeCutoff (2*T),
      |modeError T p| ≤ C * Real.sqrt p * (Real.log T)^2 := by
  obtain ⟨n, hn, C, hC, h⟩ := fmzRealLandauFormula_unconditional
  refine ⟨20*C+1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hl
  intro p hp
  obtain ⟨hm, hp'⟩ := Finset.mem_filter.mp hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) < p := by linarith
  have hv := Real.log_pos hp1
  have ht : (0 : ℝ) < T := by linarith
  have hpT := (Nat.le_floor_iff (by positivity : 0 ≤ 2*T)).mp (Finset.mem_Ioc.mp hm).2
  have hn' : n (Real.log p) = p := by
    have hd := (hn _ hv).2 p ⟨p, 1, hp', by decide, by simp⟩
    rw [Real.exp_log hp0, sub_self, abs_zero] at hd
    exact_mod_cast (sub_eq_zero.mp (abs_nonpos_iff.mp hd)).symm
  have hs := Real.sqrt_pos.mpr hp0
  have he : Real.exp (Real.log p / 2) = Real.sqrt p := by
    rw [← Real.log_sqrt hp0.le, Real.exp_log hs]
  have hx := h T (by linarith) _ hv
  rw [hn', sub_self, finitePhaseKernel_zero, sub_zero, he, Real.exp_log hp0] at hx
  have hmain : ((Real.sqrt p : ℝ) : ℂ) *
      ((T * rationalLandauMain p 1 : ℝ) : ℂ) =
      (((ArithmeticFunction.vonMangoldt p : ℝ) / (2 * Real.pi) : ℝ) : ℂ) * (T : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [rationalLandauMain_eq_vonMangoldt_div_sqrt (by decide) hp'.one_lt]
    simp only [one_dvd, if_true, Nat.div_one, Nat.cast_one, div_one]
    field_simp [Real.pi_ne_zero, hs.ne']
  rw [← hmain, ← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hx
  have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    linarith
  have h2T := Real.log_le_log (by norm_num) hT.le
  have hlp := Real.log_le_log hp0 hpT
  rw [Real.log_mul (by norm_num) ht.ne'] at hlp
  have h1 : (p : ℝ) * (Real.log 2 + Real.log p + Real.log T)^2 ≤
      (p : ℝ) * (4 * Real.log T)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hp0.le
  have h2 : (Real.log 2 + Real.log T) / Real.log p ≤ 4 * Real.log T := by
    apply (div_le_iff₀ hv).mpr
    nlinarith only [hl2.trans (Real.log_le_log (by norm_num) hp2), h2T, hl]
  have h3 : Real.log T ≤ (p : ℝ) * (Real.log T)^2 :=
    (show Real.log T ≤ (Real.log T)^2 by nlinarith).trans
      (le_mul_of_one_le_left (sq_nonneg _) hp1.le)
  apply (Complex.abs_re_le_norm _).trans
  apply (mul_le_mul_iff_right₀ hs).mp
  apply hx.trans
  calc
    _ ≤ C * (20 * (p : ℝ) * (Real.log T)^2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) hC
    _ ≤ _ := by
      rw [show Real.sqrt p * ((20*C+1) * Real.sqrt p * Real.log T ^ 2) =
        (20*C+1) * (Real.sqrt p)^2 * Real.log T ^ 2 by ring, Real.sq_sqrt hp0.le]
      nlinarith only [mul_nonneg hp0.le (sq_nonneg (Real.log T))]

/-- Signed amplitude, independent of the test width. -/
def edgeWeight (T : ℝ) (p : ℕ) : ℝ :=
  (Real.log p / (T * Real.sqrt p * (Real.log T)^2)) * modeError T p

/-- The single edge value retained by the Landau estimate. -/
def edgeMass (T : ℝ) : ℝ := ∑ p ∈ primeCutoff (2*T), edgeWeight T p

/-- Response of a forward increment at logarithmic frequency v. -/
def response (q v : ℝ) : ℝ :=
  4 * Real.pi * q^2 * Real.sinc (Real.pi * q * v)^2

theorem response_one (q : ℝ) :
    response q 1 = 2 * (1 - Real.cos (2 * Real.pi * q)) / Real.pi := by
  by_cases h : q = 0
  · simp [h, response]
  rw [response, mul_one, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h),
    show 2 * Real.pi * q = 2 * (Real.pi * q) by ring, Real.cos_two_mul_eq_one_sub]
  field_simp [h, Real.pi_ne_zero]
  ring

theorem traceWeight_mul_modeError {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p.Prime) (q : ℝ) :
    traceWeight T (shift T q) p * modeError T p =
      response q (Real.log p / Real.log T) * edgeWeight T p := by
  by_cases hq : q = 0
  · simp [hq, traceWeight, shift, response]
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hlp := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  have hs := Real.sqrt_pos.mpr (show 0 < (p : ℝ) by exact_mod_cast hp.pos)
  have he : shift T q * Real.log p = 2 * (Real.pi * q * (Real.log p / Real.log T)) := by
    unfold shift
    field_simp [Real.pi_ne_zero, hl.ne']
  rw [traceWeight, he, Real.cos_two_mul_eq_one_sub, response, edgeWeight,
    Real.sinc_of_ne_zero (by positivity)]
  field_simp [ht.ne', hs.ne', hlp.ne', Real.pi_ne_zero, hq, hl.ne']
  ring

private theorem edge_sum_le {T C : ℝ} (hT : 1 < T) (hC : 0 ≤ C)
    (hb : ∀ p ∈ primeCutoff (2*T), |modeError T p| ≤ C * Real.sqrt p * (Real.log T)^2)
    (s : Finset ℕ) (hsub : s ⊆ primeCutoff (2*T)) (Y : ℝ) (hY : 0 ≤ Y)
    (hs : ∀ p ∈ s, (p : ℝ) ≤ Y) :
    ∑ p ∈ s, |edgeWeight T p| ≤ C * (Real.log 4 + 4) * Y / T := by
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hp (p : ℕ) (hmem : p ∈ s) : p.Prime := (Finset.mem_filter.mp (hsub hmem)).2
  calc
    _ ≤ ∑ p ∈ s, C / T * ArithmeticFunction.vonMangoldt p := by
      apply Finset.sum_le_sum
      intro p hmem
      have hlp := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast (hp p hmem).one_lt)
      have hr := Real.sqrt_pos.mpr (show 0 < (p : ℝ) by exact_mod_cast (hp p hmem).pos)
      rw [edgeWeight, abs_mul, abs_of_pos (by positivity :
        0 < Real.log p / (T * Real.sqrt p * (Real.log T)^2)),
        ArithmeticFunction.vonMangoldt_apply_prime (hp p hmem)]
      apply (mul_le_mul_of_nonneg_left (hb p (hsub hmem)) (by positivity :
        0 ≤ Real.log p / (T * Real.sqrt p * (Real.log T)^2))).trans_eq
      field_simp [hr.ne', hl.ne', ht.ne']
    _ = C / T * ∑ p ∈ s, ArithmeticFunction.vonMangoldt p := (Finset.mul_sum ..).symm
    _ ≤ C / T * ((Real.log 4 + 4) * Y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (Zeta23.Cheb.sum_vonMangoldt_le hY)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hmem
        exact Finset.mem_Ioc.mpr ⟨(hp p hmem).pos, Nat.le_floor (hs p hmem)⟩
      · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by ring

/-- Uniform total variation on each prime prefix, in proportion to its
unscaled length. This uses the actual real-frequency Landau theorem. -/
theorem edge_mass_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (s : Finset ℕ), s ⊆ primeCutoff (2*T) →
      ∀ Y : ℝ, 0 ≤ Y → (∀ p ∈ s, (p : ℝ) ≤ Y) →
        ∑ p ∈ s, |edgeWeight T p| ≤ K * Y / T := by
  obtain ⟨C, hC, h⟩ := mode_bound
  refine ⟨C * (Real.log 4 + 4), by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T hb hT
  exact edge_sum_le hT hC.le hb

/-- A sufficient uniform error bound at primes. At the primes up to 2T
this follows on paper from S. M. Gonek, *A Formula of Landau and Mean
Values of ζ(s)*, Theorem 1 (3), after division by √p. The imported
real-frequency estimate has a larger error. -/
def PrimeLandauSaving : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ᶠ T : ℝ in atTop, 0 ≤ e T) ∧
    ∀ᶠ T : ℝ in atTop, ∀ p ∈ primeCutoff (2*T),
      |modeError T p| ≤ e T * Real.sqrt p * (Real.log T)^2

theorem edge_tendsto_of_saving (hh : PrimeLandauSaving) :
    Tendsto edgeMass atTop (𝓝 0) := by
  obtain ⟨e, he, hp, hb⟩ := hh
  have hz := he.mul_const ((Real.log 4 + 4) * 2)
  rw [zero_mul] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [hp, hb, eventually_gt_atTop (1 : ℝ)] with T h0 h hT
  have ht := zero_lt_one.trans hT
  rw [Real.norm_eq_abs, edgeMass]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hup (p : ℕ) (hp : p ∈ primeCutoff (2*T)) : (p : ℝ) ≤ 2*T :=
    (Nat.le_floor_iff (by positivity : 0 ≤ 2*T)).mp
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  apply (edge_sum_le hT h0 h _ (Finset.Subset.refl _) _ (by positivity : 0 ≤ 2*T) hup).trans_eq
  field_simp [ht.ne']

private theorem response_tail {q η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop, ∀ p ∈ primeCutoff (2*T), d*T < (p : ℝ) →
      |response q (Real.log p / Real.log T) - response q 1| ≤ η := by
  have hc : Continuous (response q) := by unfold response; fun_prop
  obtain ⟨δ, hδ, hv⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 1)) η hη
  have hlo := (Real.tendsto_log_atTop.const_div_atTop (Real.log d)).eventually
    (lt_mem_nhds (neg_lt_zero.mpr hδ))
  have hhi := (Real.tendsto_log_atTop.const_div_atTop (Real.log 2)).eventually
    (gt_mem_nhds hδ)
  filter_upwards [hlo, hhi, eventually_gt_atTop (1 : ℝ)] with T hl hu ht
  intro p hp hdp
  have hT := zero_lt_one.trans ht
  have hpT := (Nat.le_floor_iff (by positivity : 0 ≤ 2*T)).mp
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hpos := mul_pos hd hT
  have hl' := div_le_div_of_nonneg_right (Real.log_le_log hpos hdp.le) (Real.log_pos ht).le
  have hu' := div_le_div_of_nonneg_right (Real.log_le_log (hpos.trans hdp) hpT) (Real.log_pos ht).le
  rw [Real.log_mul hd.ne' hT.ne', add_div, div_self (Real.log_pos ht).ne'] at hl'
  rw [Real.log_mul (by norm_num) hT.ne', add_div, div_self (Real.log_pos ht).ne'] at hu'
  rw [← Real.dist_eq]
  apply le_of_lt
  apply hv
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The whole signed error at any fixed width is determined, up to a
vanishing term, by one width-independent scalar. No hypothesis on zeros. -/
theorem landauError_sub_edge_tendsto (q : ℝ) :
    Tendsto (fun T => landauError T q - response q 1 * edgeMass T) atTop (𝓝 0) := by
  obtain ⟨K, hK, hk⟩ := edge_mass_bound
  let M := 4 * Real.pi * q^2 + 1
  have hm : 0 < M := by dsimp [M]; positivity
  have hM (v : ℝ) : |response q v - response q 1| ≤ M := by
    have h (w : ℝ) : 0 ≤ response q w ∧ response q w ≤ M := by
      have hs : Real.sinc (Real.pi*q*w)^2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
          (Real.abs_sinc_le_one (Real.pi*q*w)) 2
      dsimp [response, M]
      exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) hs).trans (by linarith)⟩
    exact abs_le.mpr ⟨by linarith [(h v).1, (h 1).2], by linarith [(h v).2, (h 1).1]⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε / (4*M*K)
  let η := ε / (8*K)
  have hd : 0 < d := by dsimp [d]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [hk, response_tail (q := q) hη hd, eventually_gt_atTop (1 : ℝ)]
    with T hb htail hT
  have ht := zero_lt_one.trans hT
  let s := primeCutoff (2*T)
  let a := s.filter (fun p : ℕ => (p : ℝ) ≤ d*T)
  let b := s.filter (fun p : ℕ => ¬ (p : ℝ) ≤ d*T)
  let f := fun p : ℕ => (response q (Real.log p / Real.log T) - response q 1) * edgeWeight T p
  have e : landauError T q - response q 1 * edgeMass T = (∑ p ∈ a, f p) + ∑ p ∈ b, f p := by
    rw [landauError, edgeMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    dsimp only [a, b]
    rw [Finset.sum_filter_add_sum_filter_not]
    apply Finset.sum_congr rfl
    intro p hp
    rw [traceWeight_mul_modeError hT (Finset.mem_filter.mp hp).2]
    exact (sub_mul _ _ _).symm
  have ha : |∑ p ∈ a, f p| ≤ M * (K * (d*T) / T) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hb a (Finset.filter_subset _ _) (d*T) (by positivity)
        (fun _ hp => (Finset.mem_filter.mp hp).2)) hm.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    dsimp [f]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have hb' : |∑ p ∈ b, f p| ≤ η * (K * (2*T) / T) := by
    have hup (p : ℕ) (hp : p ∈ b) : (p : ℝ) ≤ 2*T :=
      (Nat.le_floor_iff (by positivity : 0 ≤ 2*T)).mp
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hb b (Finset.filter_subset _ _) (2*T) (by positivity) hup) hη.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
    dsimp [f]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (htail p hps (lt_of_not_ge hpd)) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, e]
  apply lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add ha hb'))
  dsimp [d, η]
  field_simp [ht.ne', hK.ne', hm.ne']
  linarith

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
