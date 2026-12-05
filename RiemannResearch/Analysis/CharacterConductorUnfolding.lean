import RiemannResearch.Analysis.ImprimitiveCharacterSums
import RiemannResearch.RH.WeilExplicitFormula.ThmE.RvMChi
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.Analytic.Order

/-!
# Conductor normalization and one-sided dyadic zero counts

Uses the actual character argument-principle theorem in
`Zeta23.ThmE.MainTermChi` and the zeta theorem at conductor one.
The count includes analytic multiplicity and all zeros in the open critical strip.
The unfolding uses the conductor of the primitive inducing character.
-/

noncomputable section
open Filter Set Zeta23 Zeta23.ThmE
open scoped Topology
namespace RiemannResearch.ImprimitiveEuler

/-- Leading angular density, measured per unit of imaginary height. -/
def intensity (q : ℕ) (T : ℝ) := Real.log (q * T / (2 * Real.pi)) / (2 * Real.pi)

/-- Antiderivative used to unfold heights. -/
def smoothCount (q : ℕ) (T : ℝ) := T * (Real.log (q * T / (2*Real.pi)) - 1) / (2*Real.pi)

theorem smoothCount_hasDerivAt (q : ℕ) [NeZero q] {T : ℝ} (hT : 0 < T) :
    HasDerivAt (smoothCount q) (intensity q T) T := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hπ := Real.pi_pos
  have hc := (((hasDerivAt_id T).const_mul (q:ℝ)).div_const (2*Real.pi))
  have hd := (Real.hasDerivAt_log (by positivity : (q:ℝ)*T/(2*Real.pi) ≠ 0)).comp T hc
  apply (((hasDerivAt_id T).mul (hd.sub_const 1)).div_const (2*Real.pi)).congr_deriv
  dsimp [intensity]
  field_simp <;> ring

theorem gamma_intensity_error {a q : ℕ} (ha : a ≤ 1) (hq : 1 ≤ q) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → |muq a q T - intensity q T| ≤ C / T^2 := by
  obtain ⟨C,hC⟩ := (GammaChi.gammaFactsChi ha hq).stirling
  exact ⟨C, fun T hT => by
    have h := hC T (by rwa [abs_of_nonneg (by linarith : 0 ≤ T)])
    simpa only [intensity, abs_of_nonneg (by linarith : 0 ≤ T), one_div, div_eq_inv_mul, mul_one] using h⟩

theorem intensity_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (χ : DirichletCharacter ℂ M) (T : ℝ) :
    intensity (χ.changeLevel h).conductor T = intensity χ.conductor T := by
  rw [χ.conductor_changeLevel h]

private theorem multiplier_analytic {M N : ℕ} (χ : DirichletCharacter ℂ M) (s : ℂ) :
    AnalyticAt ℂ (multiplier χ (exceptionalPrimes M N)) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards with w
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have : NeZero p := ⟨(Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne'⟩
  fun_prop

theorem zeroMultL_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    zeroMultL (χ.changeLevel hMN) s = zeroMultL χ s := by
  have he : (χ.changeLevel hMN).LFunction =ᶠ[𝓝 s]
      fun z => χ.LFunction z * multiplier χ (exceptionalPrimes M N) z := by
    filter_upwards [eventually_ne_nhds h1] with z hz
    exact euler_factor_formula hMN χ (Or.inr hz)
  have ha : AnalyticAt ℂ χ.LFunction s := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [eventually_ne_nhds h1] with z hz
    exact χ.differentiableAt_LFunction z (Or.inl hz)
  have hf := multiplier_analytic (N := N) χ s
  unfold zeroMultL
  rw [analyticOrderAt_congr he]
  change (analyticOrderAt (χ.LFunction * multiplier χ (exceptionalPrimes M N)) s).toNat = _
  rw [analyticOrderAt_mul ha hf,
    hf.analyticOrderAt_eq_zero.mpr (multiplier_ne_zero χ hs), add_zero]

theorem NcountL_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (a b : ℝ) :
    NcountL (χ.changeLevel hMN) a b = NcountL χ a b := by
  apply finsum_mem_congr
  · ext z
    change (_ ∧ 0 < z.re ∧ z.re < 1) ∧ _ ↔ (_ ∧ 0 < z.re ∧ z.re < 1) ∧ _
    by_cases h : 0 < z.re ∧ z.re < 1
    · have h1 : z ≠ 1 := fun he => by rw [he] at h; simpa using h.2
      rw [zero_changeLevel_iff hMN χ h.1 (Or.inr h1)]
    · tauto
  · intro z hz
    have h1 : z ≠ 1 := fun he => by rw [he] at hz; simpa using hz.1.2.2
    exact zeroMultL_changeLevel hMN χ hz.1.2.1 h1

private theorem log_expand (q : ℕ) [NeZero q] {T : ℝ} (hT : 0 < T) :
    Real.log (q*T/(2*Real.pi)) = Real.log T + Real.log ((q:ℝ)/(2*Real.pi)) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  rw [show (q:ℝ)*T/(2*Real.pi) = T*((q:ℝ)/(2*Real.pi)) by ring,
    Real.log_mul hT.ne' (div_ne_zero hq (by positivity))]

theorem mean_spacing_eventually {q : ℕ} [NeZero q] :
    ∀ᶠ T : ℝ in atTop, 0 < intensity q T ∧
      (intensity q T)⁻¹ = (2*Real.pi)/Real.log (q*T/(2*Real.pi)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (-Real.log ((q:ℝ)/(2*Real.pi)))]
    with T hT hl
  unfold intensity
  rw [log_expand q hT]
  exact ⟨div_pos (by linarith) (by positivity), inv_div ..⟩

/-- A finite error bound comparing the nonlinear unfolding with its tangent. -/
theorem smoothCount_remainder {q : ℕ} [NeZero q] {T h : ℝ} (hT : 0 < T) (hh : 0 < T+h) :
    0 ≤ smoothCount q (T+h) - smoothCount q T - h*intensity q T ∧
    smoothCount q (T+h) - smoothCount q T - h*intensity q T ≤ h^2/(2*Real.pi*T) := by
  let u := (T+h)/T
  have hu : 0 < u := div_pos hh hT
  have hlo := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hu) hh.le
  have hhi := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hh.le
  have e1 : (T+h)*(1-u⁻¹) = h := by dsimp [u]; field_simp; ring
  have e2 : (T+h)*(u-1) = h+h^2/T := by dsimp [u]; field_simp; ring
  rw [e1] at hlo
  rw [e2] at hhi
  have eq : smoothCount q (T+h) - smoothCount q T - h*intensity q T =
      ((T+h)*Real.log u-h)/(2*Real.pi) := by
    simp only [smoothCount, intensity, log_expand q hh, log_expand q hT, u,
      Real.log_div hh.ne' hT.ne']
    ring
  rw [eq]
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) (by positivity),?_⟩
  rw [show h^2/(2*Real.pi*T) = (h^2/T)/(2*Real.pi) by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem intensity_tendsto_atTop (q : ℕ) [NeZero q] : Tendsto (intensity q) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (b*(2*Real.pi)-Real.log ((q:ℝ)/(2*Real.pi)))]
    with T hT hl
  rw [intensity, log_expand q hT, le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)]
  linarith

/-- Every fixed signed microscopic displacement has the prescribed unfolded length. -/
theorem microscopic_unfolding {q : ℕ} [NeZero q] (x : ℝ) :
    Tendsto (fun T => smoothCount q (T+x/intensity q T) - smoothCount q T) atTop (𝓝 x) := by
  let h := fun T : ℝ => x/intensity q T
  have hz : Tendsto h atTop (𝓝 0) := by
    simpa [h, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (intensity_tendsto_atTop q)).const_mul x
  have upper : Tendsto (fun T : ℝ => (h T)^2/(2*Real.pi*T)) atTop (𝓝 0) := by
    have H := ((hz.pow 2).div_const (2*Real.pi)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have he : (fun T : ℝ => h T^2/(2*Real.pi*T)) = fun T => (h T^2/(2*Real.pi))*T⁻¹ :=
      funext fun T => by ring
    rw [he]
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul] using H
  let delta := fun T : ℝ => smoothCount q (T+h T) - smoothCount q T - x
  have hr : ∀ᶠ T : ℝ in atTop, 0 ≤ delta T ∧ delta T ≤ (h T)^2/(2*Real.pi*T) := by
    filter_upwards [eventually_gt_atTop (1:ℝ), hz.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)),
      mean_spacing_eventually (q := q)] with T hT hh hq
    have H := smoothCount_remainder (q := q) (h := h T) (zero_lt_one.trans hT) (by linarith)
    have e : h T*intensity q T = x := div_mul_cancel₀ _ hq.1.ne'
    simpa only [delta, e] using H
  have H := squeeze_zero' (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2) upper
  simpa [delta, h] using H.add_const x

private theorem normalized_of_RvM (q : ℕ) [NeZero q] (N : ℝ → ℝ)
    (h : ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → |N T - T/(2*Real.pi)*ell1q q T| ≤ C * Real.log T) :
    Tendsto (fun T => N T / (T * intensity q T)) atTop (𝓝 1) := by
  obtain ⟨C,T₀,hC⟩ := h
  let L := fun T : ℝ => Real.log T
  let a := Real.log ((q:ℝ)/(2*Real.pi))
  let d := 2*Real.log 2 - 1
  have hinv := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hfrac (c : ℝ) : Tendsto (fun T : ℝ => (L T+c)/L T) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).add (hinv.const_mul c)
    apply (show Tendsto (fun T : ℝ => 1+c*(Real.log T)⁻¹) atTop (𝓝 1) by simpa using hh).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    dsimp [L]; field_simp [(Real.log_pos hT).ne']
  let E := fun T : ℝ => (N T - T/(2*Real.pi)*ell1q q T)/(T*L T)
  have hE : Tendsto E atTop (𝓝 0) := by
    have hb : ∀ᶠ T : ℝ in atTop, ‖E T‖ ≤ |C| * T⁻¹ := by
      filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop (1:ℝ)] with T ht hT
      have hT0 := zero_lt_one.trans hT
      have hl := Real.log_pos hT
      dsimp only [E,L]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hT0 hl), div_le_iff₀ (mul_pos hT0 hl)]
      calc
        _ ≤ C * Real.log T := hC T ht
        _ ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self _) hl.le
        _ = _ := by field_simp
    exact squeeze_zero_norm' hb (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul |C|)
  have hm := (hfrac (a+d)).const_mul (1/(2*Real.pi))
  have hr := (hfrac a).const_mul (1/(2*Real.pi))
  have hquot := (hE.add hm).div hr (by positivity)
  have hq' : Tendsto (fun T : ℝ => (E T + 1/(2*Real.pi)*((L T+(a+d))/L T)) /
      (1/(2*Real.pi)*((L T+a)/L T))) atTop (𝓝 1) := by
    change Tendsto (fun T : ℝ => (E T + 1/(2*Real.pi)*((L T+(a+d))/L T)) /
      (1/(2*Real.pi)*((L T+a)/L T))) atTop (𝓝 _) at hquot
    simpa only [mul_one, zero_add, div_self (by positivity : 1/(2*Real.pi) ≠ 0)] using hquot
  apply hq'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), mean_spacing_eventually (q := q)] with T hT hpos
  have hT0 := zero_lt_one.trans hT
  have hL := (Real.log_pos hT).ne'
  have ha : Real.log T+a ≠ 0 := by
    have hh := hpos.1
    rw [intensity, log_expand q hT0] at hh
    change 0 < (Real.log T+a)/(2*Real.pi) at hh
    exact fun he => by rw [he,zero_div] at hh; exact lt_irrefl _ hh
  dsimp only [a] at ha
  dsimp only [E, L, a, d]
  rw [ell1q, intensity, log_expand q hT0]
  field_simp [hT0.ne', hL, ha, Real.pi_ne_zero]
  <;> ring

private theorem count_modOne (χ : DirichletCharacter ℂ 1) (a b : ℝ) :
    NcountL χ a b = Ncount a b := by
  simp only [NcountL, zerosInL, IsNontrivialZeroL, zeroMultL, DirichletCharacter.LFunction_modOne_eq,
    Ncount, zerosIn, IsNontrivialZero, zeroMult]

theorem primitive_dyadic_density {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    Tendsto (fun T : ℝ => (NcountL χ T (2*T) : ℝ)/(T * intensity q T)) atTop (𝓝 1) := by
  apply normalized_of_RvM
  by_cases hq : 1 < q
  · exact mainChi hq hχ
  · have he : q = 1 := by have := NeZero.ne q; omega
    subst q
    obtain ⟨C,T₀,h⟩ := (RvM.riemannVonMangoldt gammaFacts).main
    exact ⟨C,T₀,fun T ht => by simpa [count_modOne, ell1q, ell1, Zeta23.l] using h T ht⟩

theorem character_dyadic_density {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive) :
    Tendsto (fun T : ℝ => (NcountL (χ.changeLevel hMN) T (2*T) : ℝ) /
      (T * intensity (χ.changeLevel hMN).conductor T)) atTop (𝓝 1) := by
  have hc : χ.conductor = M := hχ
  simp only [NcountL_changeLevel hMN χ, intensity_changeLevel hMN χ, hc]
  exact primitive_dyadic_density χ hχ

end RiemannResearch.ImprimitiveEuler
